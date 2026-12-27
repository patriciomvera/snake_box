import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s41964 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211535) (lf 7674701299961603538964) (lf 90117)) (node (lf 1368103) (lf 1035923580867362862) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 837756398552432670) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1022425976996937748) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1384581) (lf 3227973) (lf 7674674293757002055728) (lf 1384581)) (node (lf 95119232770189) (lf 136348368306240) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198019) (lf 95663954493486) (lf 13893198019) (lf 13893198019)) (node (lf 1941707) (lf 1044959920468590648) (lf 1941707) (lf 1941707))) (node (node (lf 14026940557) (lf 3252619) (lf 1153035866433257532) (lf 14026940557)) (node (lf 1466419) (lf 1117018059967332359) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 1116994970222854202) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958563) (lf 6789140486433576091660) (lf 958563) (lf 958563))) (node (node (lf 1302559) (lf 136347495137287) (lf 1302559) (lf 1302559)) (node (lf 12819325107) (lf 918836583665713180) (lf 12819325107) (lf 12819325107)) (node (lf 12691900403601495359512) (lf 1026938369496318038) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905641238713) (lf 7010555459613533536270) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597573) (lf 3490079) (lf 8191102048734865047574) (lf 1597573)) (node (lf 3825541159) (lf 9060483124) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 8412643126002923978782) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 1022435872735952918) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476787339) (lf 3457359) (lf 1153025970023153712) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 1026932871938015239) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 7896134300734210031662) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2072813) (lf 1044959920871243838) (lf 2072813) (lf 2072813))) (node (node (lf 10182836931263069331460) (lf 3383707) (lf 1153042463637340222) (lf 10182836931263069331460)) (node (lf 93091568025198314593337364) (lf 86864908501020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 963882476215304256) (lf 14027432137) (lf 14027432137)) (node (lf 1859763) (lf 7231970430594467725324) (lf 1859763) (lf 1859763))) (node (node (lf 14966841503) (lf 918821194328277022) (lf 14966841503) (lf 14966841503)) (node (lf 35738221977629) (lf 138546787123228) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718491165) (lf 1144052852273938528) (lf 68725718491165) (lf 68725718491165)) (node (lf 14020088513050675347516) (lf 7969849201842958352398) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 565253) (lf 3375405) (lf 8117459187627968741398) (lf 565253)) (node (lf 15637815465) (lf 927843786880041018) (lf 15637815465) (lf 15637815465)) (node (lf 8486430125394151096454) (lf 9371729710346070769708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 140752723410980) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1171471) (lf 3342685) (lf 8191201146618365050936) (lf 1171471)) (node (lf 97318524477583) (lf 1135020364855738446) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 1144016568389681204) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2089199) (lf 1022438075651555408) (lf 2089199) (lf 2089199))) (node (node (lf 204823) (lf 139646903238663) (lf 1153043564893814872) (lf 204823)) (node (lf 16577454247) (lf 927836086473162780) (lf 16577454247) (lf 16577454247)) (node (lf 134154915709076) (lf 1135024762163740736) (lf 134154915709076) (lf 134154915709076)) (node (lf 8523817079) (lf 8191345237617185357836) (lf 8523817079) (lf 8523817079))) (node (node (lf 6510092317) (lf 1134993976442454046) (lf 6510092317) (lf 6510092317)) (node (lf 1564735) (lf 1035945568885194780) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 1022431474018287628) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457101795695841518534718) (lf 1153040261392826382) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 204807) (lf 3227961) (lf 8117414159328276348964) (lf 204807)) (node (lf 6862972516324592599178) (lf 112159246352448) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399367) (lf 1144008871808335916) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899593) (lf 1022431476434206768) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7600842271574514024582) (lf 3424615) (lf 1153043562746331192) (lf 7600842271574514024582)) (node (lf 35737416622125) (lf 125353251864672) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644899552838074382) (lf 1144031961552699444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906709713) (lf 7674485122781442850828) (lf 15906709713) (lf 15906709713))) (node (node (lf 1302675) (lf 4295196679) (lf 1302675) (lf 1302675)) (node (lf 11511308765289616048152) (lf 1035923578652311580) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653084887) (lf 1026932871938179148) (lf 135804653084887) (lf 135804653084887)) (node (lf 2039929) (lf 8559964868217642598414) (lf 2039929) (lf 2039929))) (node (node (lf 12013887651) (lf 1035922481221517356) (lf 12013887651) (lf 12013887651)) (node (lf 17114325167) (lf 1135043453861691420) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018385) (lf 1022431474152505358) (lf 53332690018385) (lf 53332690018385)) (node (lf 3416479) (lf 6936768486617095995412) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155655) (lf 3195157) (lf 1153029266679037972) (lf 155655)) (node (lf 10847144904496058220550) (lf 1144009971924451374) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11953832472922519257092) (lf 927828389891932190) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076771388835266596) (lf 1022439171136667668) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1646737) (lf 3162439) (lf 1153022671488221232) (lf 1646737)) (node (lf 130304007577765) (lf 138547525812288) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663115) (lf 9371783754641110941742) (lf 1663115) (lf 1663115)) (node (lf 1958059) (lf 1022424880169648188) (lf 1958059) (lf 1958059))) (node (node (lf 3422740499) (lf 3449251) (lf 8191345264005464424508) (lf 3422740499)) (node (lf 1532083) (lf 1144039658134208519) (lf 1532083) (lf 1532083)) (node (lf 8781650092016033906830) (lf 927843784262795322) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974947) (lf 1153011673955860492) (lf 974947) (lf 974947))) (node (node (lf 4228112399) (lf 139646903238684) (lf 4228112399) (lf 4228112399)) (node (lf 1548349) (lf 1026922976333217820) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 1144031961552781398) (lf 16711885001) (lf 16711885001)) (node (lf 136904835801273) (lf 8191147080333092323342) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597575) (lf 3277089) (lf 7010591492808599076886) (lf 1597575)) (node (lf 7046766629) (lf 126452897726516) (lf 7046766629) (lf 7046766629)) (node (lf 98531217785703672605851654) (lf 9150548917749667250206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 140752723296278) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 3244369) (lf 8117504237917893689392) (lf 1155085)) (node (lf 26941189316623) (lf 1117004866700378188) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 1026916379263762478) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 1022435875822960708) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256524826167014998022) (lf 3506559) (lf 1153035867104346182) (lf 10256524826167014998022)) (node (lf 12416606375) (lf 927828389891653660) (lf 12416606375) (lf 12416606375)) (node (lf 16443482329) (lf 1135019264605519936) (lf 16443482329) (lf 16443482329)) (node (lf 8121131109) (lf 8191201122429109239820) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365592719) (lf 963857190602063902) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311901) (lf 1026932871938015260) (lf 68723839311901) (lf 68723839311901)) (node (lf 2072797) (lf 9372063008604333998182) (lf 2072797) (lf 2072797)) (node (lf 141304224719069) (lf 1153025967741452302) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1613957) (lf 3408175) (lf 8191291199919214952470) (lf 1613957)) (node (lf 3154485291) (lf 102263641866298) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 94564442865708) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 1022421580158320678) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81605370723237347941498886) (lf 3375457) (lf 8191210153817619808312) (lf 81605370723237347941498886)) (node (lf 105015105904807) (lf 117656804655190) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854107422429315212) (lf 6442975284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 1022438076188426328) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410069) (lf 86870478536732) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974287270054) (lf 1035922479140667420) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 48934106587159) (lf 136347495694400) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800663) (lf 6936642382528994508814) (lf 8523800663) (lf 8523800663))) (node (node (lf 10625756948515482959888) (lf 783720902088310828) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 35738356146207) (lf 125351037239324) (lf 35738356146207) (lf 35738356146207)) (node (lf 14967038159) (lf 1044959917515800588) (lf 14967038159) (lf 14967038159)) (node (lf 141304358887615) (lf 1153043559927758862) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 598033) (lf 3391803) (lf 1153029267752779812) (lf 598033)) (node (lf 26941055082509) (lf 117653516058629) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270277) (lf 963864884700430380) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 1044959919931719728) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3288473615) (lf 3309929) (lf 7969849227131725791292) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 126452763508832) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609573945543) (lf 138546787385396) (lf 122609573945543) (lf 122609573945543)) (node (lf 15906513073) (lf 6493920523659648335884) (lf 15906513073) (lf 15906513073))) (node (node (lf 1532051) (lf 113258757996572) (lf 1532051) (lf 1532051)) (node (lf 16711622809) (lf 102258474123292) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415255) (lf 9371972922318135263308) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466033208) (lf 6936714440123032567822) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 55528894308389) (lf 1144008872412823596) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592317) (lf 774706003769131038) (lf 4362592317) (lf 4362592317)) (node (lf 6510321745) (lf 1044959917650018318) (lf 6510321745) (lf 6510321745)) (node (lf 3178761) (lf 7231952420594004721684) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286731) (lf 3326229) (lf 1153035863748902932) (lf 286731)) (node (lf 15503532199) (lf 8926003252) (lf 15503532199) (lf 15503532199)) (node (lf 13758931139) (lf 1035914782559436830) (lf 13758931139) (lf 13758931139)) (node (lf 128108474179749) (lf 1022408384944848918) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7379454317793767374980) (lf 3342663) (lf 7969840213335401267248) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 139647037456448) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 95663954591790) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986468854513834) (lf 1022439173821022268) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 12013707411) (lf 3375485) (lf 1153043563014766652) (lf 12013707411)) (node (lf 12550824083) (lf 1144040758250029158) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 1035930175722487866) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 8117360102938608271372) (lf 811059) (lf 811059))) (node (node (lf 52228882882575) (lf 783713205506916382) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311931) (lf 1144016568389681180) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827037) (lf 1035953265466703968) (lf 1827037) (lf 1827037)) (node (lf 9187586568371679461560) (lf 7231952417295469838350) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1335443) (lf 3260709) (lf 7010609507207108591638) (lf 1335443)) (node (lf 11342766245) (lf 138547525812276) (lf 11342766245) (lf 11342766245)) (node (lf 118210990497987) (lf 1035914782559698974) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805189808295) (lf 1022420480512458788) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 8191345257408394657840) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 963883579015348302) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793849485) (lf 1144009971320225838) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 140752723673156) (lf 15906480301) (lf 15906480301))) (node (node (lf 10671562903) (lf 8925904903) (lf 8117540284307098763344) (lf 10671562903)) (node (lf 16577454265) (lf 1035914782559158300) (lf 16577454265) (lf 16577454265)) (node (lf 16443449493) (lf 1035941170838618176) (lf 16443449493) (lf 16443449493)) (node (lf 7852564533) (lf 7969849200743446724620) (lf 7852564533) (lf 7852564533))) (node (node (lf 6509813789) (lf 86867861291015) (lf 6509813789) (lf 6509813789)) (node (lf 68723570745373) (lf 963883575726948380) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690001999) (lf 1022407284762116108) (lf 53332690001999) (lf 53332690001999)) (node (lf 1153060609204256956) (lf 8117459183229922230286) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 319495) (lf 3244337) (lf 8560289131788860375062) (lf 319495)) (node (lf 11611234467) (lf 1116994971095728186) (lf 11611234467) (lf 11611234467)) (node (lf 7047028807) (lf 837764095133827116) (lf 7047028807) (lf 7047028807)) (node (lf 15638257893) (lf 1022435873809694758) (lf 15638257893) (lf 15638257893))) (node (node (lf 113810124972175) (lf 3490145) (lf 7969885253729721565240) (lf 113810124972175)) (node (lf 131403384938639) (lf 1035945571099918422) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523106831) (lf 139646432968756) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 1022439175968505948) (lf 16040714415) (lf 16040714415))) (node (node (lf 5973155865) (lf 95666571690012) (lf 5973155865) (lf 5973155865)) (node (lf 1107989973884518550) (lf 95661001654300) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 65426915254295) (lf 1117019159478976576) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130775) (lf 1153002877996924942) (lf 16712130775) (lf 16712130775))) (node (node (lf 2617548835) (lf 94566925991980) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 139646433230876) (lf 69823216705583) (lf 69823216705583)) (node (lf 14966972575) (lf 1022407284896333838) (lf 14966972575) (lf 14966972575)) (node (lf 1153061708849987774) (lf 8117243013746342936596) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 79791760605869320014184452) (lf 3522875) (lf 1153018272770555942) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 6442975239) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 1116987273641721900) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 1022420481854636088) (lf 892971) (lf 892971))) (node (node (lf 5435957261) (lf 3506539) (lf 1153025970828460092) (lf 5435957261)) (node (lf 97318524526761) (lf 136348502524000) (lf 97318524526761) (lf 97318524526761)) (node (lf 131405666967695) (lf 1144050653250650164) (lf 131405666967695) (lf 131405666967695)) (node (lf 17248690353) (lf 7305577262904345001996) (lf 17248690353) (lf 17248690353))) (node (node (lf 4093878293) (lf 6442680327) (lf 4093878293) (lf 4093878293)) (node (lf 11585104751533025091634) (lf 117653515960348) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1108007568621101254) (lf 9298122896727891165262) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 141303956299961) (lf 8560027918612425900046) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88255274414891845003001860) (lf 918829990421299246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738222010417) (lf 783713203023888414) (lf 35738222010417) (lf 35738222010417)) (node (lf 827491) (lf 1022399588717477908) (lf 827491) (lf 827491)) (node (lf 3293449) (lf 7231970434992514236436) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 1153049057888632852) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 113258623778868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 918821191845249054) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003056068993060733092) (lf 1022421579084578838) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155211) (lf 3539277) (lf 7674701315354766327856) (lf 1155211)) (node (lf 6936768500368374268044) (lf 112159112298572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140365) (lf 1135002771931004974) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501005) (lf 1022424880303865918) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 3473789) (lf 7969930293024530235454) (lf 1220629)) (node (lf 31339638464533) (lf 1144052852743716988) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396644407632368042000) (lf 9371972912422530613306) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007267) (lf 7674674273965792755724) (lf 2007267) (lf 2007267))) (node (node (lf 12819095703) (lf 86865713807365) (lf 12819095703) (lf 12819095703)) (node (lf 33539064438813) (lf 6442975260) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810525) (lf 1135033558256894048) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 7010609502809062080526) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1089541) (lf 3227943) (lf 8117423158830949711894) (lf 1089541)) (node (lf 11879653541) (lf 102263641604154) (lf 11879653541) (lf 11879653541)) (node (lf 127007486173379) (lf 9371972897029367824414) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076843046387410583718) (lf 1022431475628900388) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 774698310208405636) (lf 3277145) (lf 7010609525898806263864) (lf 774698310208405636)) (node (lf 97318524510375) (lf 1035941173053407310) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510062301325) (lf 9372080992216517935150) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735119) (lf 1022439174492110918) (lf 8523735119) (lf 8523735119))) (node (node (lf 14429708439) (lf 8926265351) (lf 1153042464845299792) (lf 14429708439)) (node (lf 12819259559) (lf 94561490010140) (lf 12819259559) (lf 12819259559)) (node (lf 16443285653) (lf 117654187327552) (lf 16443285653) (lf 16443285653)) (node (lf 16980549861) (lf 1153025967607234572) (lf 16980549861) (lf 16980549861))) (node (node (lf 4362313753) (lf 1035914784640122910) (lf 4362313753) (lf 4362313753)) (node (lf 16912982202) (lf 1135020364117164060) (lf 16912982202) (lf 16912982202)) (node (lf 53332689936415) (lf 1022420478901846028) (lf 53332689936415) (lf 53332689936415)) (node (lf 14093884496544902529118) (lf 8191291195521168441358) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1368199) (lf 3424565) (lf 7010591500505180471332) (lf 1368199)) (node (lf 12550791339) (lf 1144016568860000314) (lf 12550791339) (lf 12550791339)) (node (lf 5973352521) (lf 963864884029161516) (lf 5973352521) (lf 5973352521)) (node (lf 15638257833) (lf 1022418282294476848) (lf 15638257833) (lf 15638257833))) (node (node (lf 6420178585566483398790) (lf 3424613) (lf 1153035866164822072) (lf 6420178585566483398790)) (node (lf 8781505959783715651726) (lf 1135024762902249558) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 1144027563506122804) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248936145) (lf 140752723886174) (lf 17248936145) (lf 17248936145))) (node (node (lf 12416393365) (lf 9060122652) (lf 12416393365) (lf 12416393365)) (node (lf 66524279119913) (lf 927837185984806940) (lf 66524279119913) (lf 66524279119913)) (node (lf 65426780905495) (lf 1144050653250650176) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089207) (lf 7674521152677973508110) (lf 2089207) (lf 2089207))) (node (node (lf 11476967587) (lf 963864887183458348) (lf 11476967587) (lf 11476967587)) (node (lf 12819325087) (lf 1144039658134208540) (lf 12819325087) (lf 12819325087)) (node (lf 140202699579551) (lf 1022420479036063758) (lf 140202699579551) (lf 140202699579551)) (node (lf 17249067257) (lf 6936714443421567451156) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1384583) (lf 3522881) (lf 8117414160427787976742) (lf 1384583)) (node (lf 97318390292645) (lf 126450682822661) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 9371981911925203976236) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 1022431476971077688) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3359091) (lf 1153030368875036732) (lf 9731956877)) (node (lf 11879702673) (lf 139647037456480) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 963872580610555962) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153052362329948336) (lf 1153002877862707212) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 6241624093) (lf 126450682527749) (lf 6241624093) (lf 6241624093)) (node (lf 12819341499) (lf 136347495333916) (lf 12819341499) (lf 12819341499)) (node (lf 1108007568553853078) (lf 1135020364117311566) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283625) (lf 7969741115451901263886) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8412490009117514285188) (lf 95666437881902) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238779568176) (lf 1026907583170379806) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1859779) (lf 1022418280415428628) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 8560136008302017871892) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 8117423157731438084116) (lf 155653)) (node (lf 56628003266595) (lf 1116988374025961518) (lf 56628003266595) (lf 56628003266595)) (node (lf 1017924579749298371) (lf 9297996769550045495326) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 107598678076773038304280644) (lf 1022431474555158548) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1646725) (lf 3260741) (lf 7969822198936891752496) (lf 1646725)) (node (lf 103915460059277) (lf 136348502523968) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695947) (lf 1144009971319865390) (lf 1695947) (lf 1695947)) (node (lf 1941675) (lf 140752723574840) (lf 1941675) (lf 1941675))) (node (node (lf 14027202705) (lf 3375481) (lf 8117540273311982485564) (lf 14027202705)) (node (lf 3959857203) (lf 1135032459349426276) (lf 3959857203) (lf 3959857203)) (node (lf 8781587041621250719886) (lf 1135009369000771642) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958547) (lf 6936714439023520940044) (lf 958547) (lf 958547))) (node (node (lf 2080563215) (lf 136348502523932) (lf 2080563215) (lf 2080563215)) (node (lf 12819325099) (lf 927843783054671900) (lf 12819325099) (lf 12819325099)) (node (lf 12691900407449987383320) (lf 1035945568885276758) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141303956185305) (lf 7674638246268285353998) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1138823) (lf 3178785) (lf 8191147084731138834454) (lf 1138823)) (node (lf 7046766631) (lf 125353251864628) (lf 7046766631) (lf 7046766631)) (node (lf 56630687899719) (lf 9150512888952648220702) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 1022438071759241238) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624270987) (lf 3490127) (lf 1153029268558086192) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 1026932874287022156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827885064449117683724) (lf 927837187193028654) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941709) (lf 140752723623998) (lf 1941709) (lf 1941709))) (node (node (lf 10268876947) (lf 3408255) (lf 1153043563148984382) (lf 10268876947)) (node (lf 93091568025196665124454420) (lf 837756396002066460) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027432081) (lf 112156629106752) (lf 14027432081) (lf 14027432081)) (node (lf 135256306630834) (lf 7305757406889440149516) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 105014031999119) (lf 918821194462494750) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723839311925) (lf 139646432968732) (lf 68723839311925) (lf 68723839311925)) (node (lf 1567320846489067596) (lf 9371981942711529554020) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 14020088513050675216444) (lf 8117423154432903200782) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1155205) (lf 3440941) (lf 8191246163922941165590) (lf 1155205)) (node (lf 15637881001) (lf 963872583764852794) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 837764092583641132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 1022413883576811558) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 43433863667727) (lf 3162463) (lf 1153024871048380472) (lf 43433863667727)) (node (lf 131403519221927) (lf 1144027563976278094) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117504253868195217548) (lf 112155286831156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958095) (lf 1022439175163199568) (lf 1958095) (lf 1958095))) (node (node (lf 3825410071) (lf 86863432089605) (lf 8560289170271767347292) (lf 3825410071)) (node (lf 16577454231) (lf 963864884028997660) (lf 16577454231) (lf 16577454231)) (node (lf 134155184144532) (lf 1144031961552699456) (lf 134155184144532) (lf 134155184144532)) (node (lf 8121147495) (lf 1153042460281896972) (lf 8121147495) (lf 8121147495))) (node (node (lf 6510092313) (lf 1134993976576671774) (lf 6510092313) (lf 6510092313)) (node (lf 35738356244527) (lf 1117010363385823260) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364353055) (lf 1022435872064864268) (lf 69825364353055) (lf 69825364353055)) (node (lf 141304358953183) (lf 8191345238716696985614) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 139269) (lf 3277113) (lf 1153024869706203172) (lf 139269)) (node (lf 1417261) (lf 113254932676613) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 918828888426643500) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899561) (lf 1022435874480783408) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1187857) (lf 3457383) (lf 7231979464182001549372) (lf 1187857)) (node (lf 35737416622097) (lf 125351037239303) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912858300615) (lf 125351037239348) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906709681) (lf 8117206980551277395980) (lf 15906709681) (lf 15906709681))) (node (node (lf 12550660235) (lf 9060220956) (lf 12550660235) (lf 12550660235)) (node (lf 11511308769138242289688) (lf 1116988373152940060) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 122610110881943) (lf 1035940071327137868) (lf 122610110881943) (lf 122610110881943)) (node (lf 66527500640313) (lf 1153003977508569102) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1351717) (lf 1116987274514333740) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 1144050653250650140) (lf 17114325151) (lf 17114325151)) (node (lf 6510338137) (lf 1022435872199081998) (lf 6510338137) (lf 6510338137)) (node (lf 3514795) (lf 1153018271562596372) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3227925) (lf 8117459186528457113620) (lf 286727)) (node (lf 10847144907794660253702) (lf 102263507337268) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 97926681079912863791333380) (lf 963857187447767070) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132901) (lf 1044959918052671508) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1384601) (lf 3211591) (lf 7010609521500759752752) (lf 1384601)) (node (lf 103915728511117) (lf 139646432968709) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 918829986595995694) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 1022431477239513148) (lf 1859787) (lf 1859787))) (node (node (lf 5570224147) (lf 3473785) (lf 8560280145480326545468) (lf 5570224147)) (node (lf 1466531) (lf 1144039658738401380) (lf 1466531) (lf 1466531)) (node (lf 1712209) (lf 963872581281824826) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 6936723446222775697420) (lf 974931) (lf 974931))) (node (node (lf 6375596047) (lf 139647037456412) (lf 6375596047) (lf 6375596047)) (node (lf 35738222026805) (lf 1035930175722176540) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711884953) (lf 9371972927815693402198) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360920) (lf 1153018271159943182) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1204363) (lf 3326241) (lf 7969822184643240591382) (lf 1204363)) (node (lf 3825606697) (lf 136348368306228) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821732469624815622) (lf 9298122870339612098590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288167) (lf 1022408385884373028) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 42334217805837) (lf 3260753) (lf 1153035865627951152) (lf 42334217805837)) (node (lf 34637904994319) (lf 1135019265209892940) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301387) (lf 1035923578652721198) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676909) (lf 1022438074846249028) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517438318590189256710) (lf 3539327) (lf 8191327255104513048646) (lf 84023517438318590189256710)) (node (lf 12416606359) (lf 963857187447488540) (lf 12416606359) (lf 12416606359)) (node (lf 14832836757) (lf 1144026463994478656) (lf 14832836757) (lf 14832836757)) (node (lf 8121131061) (lf 8560136003903971360780) (lf 8121131061) (lf 8121131061))) (node (node (lf 999903581552427150) (lf 963857190736281630) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 33538661785629) (lf 1035940071326973980) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353229) (lf 1022395190134030348) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719037) (lf 7674728318260832927758) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1105927) (lf 3457327) (lf 8191327228716233981974) (lf 1105927)) (node (lf 3959791659) (lf 1026922978548154426) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 1135001672419278892) (lf 4899528773) (lf 4899528773)) (node (lf 13282128667113555558440) (lf 1022424878693253158) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81605370723245044590043142) (lf 3408225) (lf 1153025970560024632) (lf 81605370723245044590043142)) (node (lf 96218744414351) (lf 1026938371710943318) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 125351036977204) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 1022439175700070488) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 94566925828124) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974287270038) (lf 1116987273641295900) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232775721031) (lf 138546787385408) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 7010429358823966933006) (lf 7986798679) (lf 7986798679))) (node (node (lf 10625756967207314849808) (lf 94566925893676) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 69823350956079) (lf 126450683084828) (lf 69823350956079) (lf 69823350956079)) (node (lf 17114587351) (lf 140752723214348) (lf 17114587351) (lf 17114587351)) (node (lf 141304358756543) (lf 1153049057485979662) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 335897) (lf 3440955) (lf 6936768496512700645414) (lf 335897)) (node (lf 33538393350157) (lf 117656804573248) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012101) (lf 8412679162496524402732) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 140749300326448) (lf 909421) (lf 909421))) (node (node (lf 5435957263) (lf 3359083) (lf 8117423179721670639676) (lf 5435957263)) (node (lf 11215908654132681342992) (lf 126450683084807) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 131405666967751) (lf 139646433230900) (lf 131405666967751) (lf 131405666967751)) (node (lf 17248886993) (lf 6789068428839538032652) (lf 17248886993) (lf 17248886993))) (node (node (lf 1532043) (lf 117656804573212) (lf 1532043) (lf 1532043)) (node (lf 136351858360472) (lf 4295393308) (lf 136351858360472) (lf 136351858360472)) (node (lf 135804653068487) (lf 9371981929517390020684) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496542763149099064) (lf 7010501416418004992014) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 55528894341157) (lf 95666437521454) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356228145) (lf 9371720695450234617886) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510288977) (lf 140747018625038) (lf 6510288977) (lf 6510288977)) (node (lf 3211529) (lf 7969822183543728963604) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548875) (lf 3162391) (lf 8191345242015231868948) (lf 548875)) (node (lf 11745419427) (lf 9060220980) (lf 11745419427) (lf 11745419427)) (node (lf 125907840311491) (lf 1116979577060065310) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 1022413882503069718) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1138699) (lf 3375437) (lf 8117414165925346115632) (lf 1138699)) (node (lf 130304812884133) (lf 927853682350473292) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132458688525) (lf 1026916379263500334) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501029) (lf 1044959920737026108) (lf 8389501029) (lf 8389501029))) (node (node (lf 1237139) (lf 3391869) (lf 1153049060572987452) (lf 1237139)) (node (lf 31339638579221) (lf 1135043454465704056) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396576851988690042896) (lf 1116994970223116346) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 679987) (lf 1153018271025725452) (lf 679987) (lf 679987))) (node (node (lf 52231030431759) (lf 86870344499230) (lf 52231030431759) (lf 52231030431759)) (node (lf 33539064504365) (lf 112155286831132) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810635) (lf 1117018059967332448) (lf 1810635) (lf 1810635)) (node (lf 9445854497302006923448) (lf 8191183109130111352846) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1597587) (lf 3309861) (lf 8117414151631694954518) (lf 1597587)) (node (lf 11879653543) (lf 139646903238708) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 1116979577060327454) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266394310) (lf 1022421580024102948) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017453136398098436) (lf 3178841) (lf 1153042462697816112) (lf 81000834017453136398098436)) (node (lf 91277957943850287122169870) (lf 113258623926350) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301381) (lf 9371972905825460846638) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 1022431477910601798) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429659287) (lf 9060220933) (lf 8191327260602071187536) (lf 14429659287)) (node (lf 12416508055) (lf 1116979577059786780) (lf 12416508055) (lf 12416508055)) (node (lf 16443482309) (lf 1117005965339246656) (lf 16443482309) (lf 16443482309)) (node (lf 16980582645) (lf 8117423153333391573004) (lf 16980582645) (lf 16980582645))) (node (node (lf 6509813785) (lf 86870479077406) (lf 6509813785) (lf 6509813785)) (node (lf 139100906021037) (lf 113256140750876) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701911) (lf 1022408384273760268) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153060609204125884) (lf 1153030365788028942) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 581639) (lf 3260721) (lf 1153043560464629782) (lf 581639)) (node (lf 12550774955) (lf 1116994971229945914) (lf 12550774955) (lf 12550774955)) (node (lf 5436416069) (lf 9297996777246626889772) (lf 5436416069) (lf 5436416069)) (node (lf 136904835916005) (lf 1022438072832983078) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 113811198713999) (lf 3514795) (lf 1153030368606601272) (lf 113811198713999)) (node (lf 7010555477762724118670) (lf 1117010364258517078) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784527) (lf 112156629106740) (lf 52232238784527) (lf 52232238784527)) (node (lf 17248936169) (lf 1044959922884509788) (lf 17248936169) (lf 17248936169))) (node (node (lf 10268893333) (lf 3489890309) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 837765192095219740) (lf 1515577) (lf 1515577)) (node (lf 52232641470535) (lf 1135033558256894016) (lf 52232641470535) (lf 52232641470535)) (node (lf 2040055) (lf 6493929531958414721038) (lf 2040055) (lf 2040055))) (node (node (lf 2886000675) (lf 918828890909671468) (lf 2886000675) (lf 2886000675)) (node (lf 69823216705567) (lf 1035953265466703900) (lf 69823216705567) (lf 69823216705567)) (node (lf 17114587295) (lf 1022408384407977998) (lf 17114587295) (lf 17114587295)) (node (lf 1148553160883421374) (lf 8191029990041315360788) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1106053) (lf 3350935) (lf 7969822193439333613606) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 9060483136) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262142083443769540) (lf 1135001672419639340) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909411) (lf 1022421581366280248) (lf 909411) (lf 909411))) (node (node (lf 401425) (lf 3539307) (lf 8117450201319434911804) (lf 401425)) (node (lf 97318524526737) (lf 138547391594592) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609439695047) (lf 1144052852273938484) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153052362330144976) (lf 8117234002149041668108) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 6241361941) (lf 9060483100) (lf 6241361941) (lf 6241361941)) (node (lf 11585104751533025091626) (lf 6442876956) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 999917878962077846) (lf 9371909873022863589454) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 136905775456473) (lf 1153011674090078222) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 125905692565667) (lf 927837189676056622) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362575929) (lf 9371729702649489375262) (lf 4362575929) (lf 4362575929)) (node (lf 843875) (lf 1022407285298987028) (lf 843875) (lf 843875)) (node (lf 3326217) (lf 7969840197942238478356) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3293463) (lf 6789140491931134230550) (lf 1138821)) (node (lf 1384489) (lf 113258757996596) (lf 1384489) (lf 1384489)) (node (lf 15369576645) (lf 9298077834343338311710) (lf 15369576645) (lf 15369576645)) (node (lf 9003074083391570215076) (lf 1022424877619511318) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476770955) (lf 3359055) (lf 7969849220534656024624) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 112156629106695) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59929625468997) (lf 1144009971319963694) (lf 59929625468997) (lf 59929625468997)) (node (lf 8389500973) (lf 1022435875420307518) (lf 8389500973) (lf 8389500973))) (node (node (lf 83417800140907063963435012) (lf 3506557) (lf 8117504245614475083838) (lf 83417800140907063963435012)) (node (lf 64325255864357) (lf 1144052852877934716) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448525) (lf 9372062984415078187066) (lf 14027448525) (lf 14027448525)) (node (lf 2007219) (lf 8560117989505461846028) (lf 2007219) (lf 2007219))) (node (node (lf 14966579351) (lf 86870344597534) (lf 14966579351) (lf 14966579351)) (node (lf 68723570860077) (lf 125351036977180) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057741) (lf 1144040757645852768) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007675) (lf 8117414147233648443406) (lf 1007675) (lf 1007675)))) (node (node (node (lf 106501) (lf 3260711) (lf 8191210135125922136086) (lf 106501)) (node (lf 12416524453) (lf 918836587491065914) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 9150620975343705309214) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 1022435873675477028) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918813498284261508) (lf 3293529) (lf 7674692312553558081592) (lf 918813498284261508)) (node (lf 105015240155307) (lf 1117005966212005966) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306155323533) (lf 102258876825652) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 1044959921408114758) (lf 8523735087) (lf 8523735087))) (node (node (lf 7895918115861830975622) (lf 125353386082309) (lf 1153043564356943952) (lf 7895918115861830975622)) (node (lf 12819259543) (lf 837764092583575580) (lf 12819259543) (lf 12819259543)) (node (lf 134155184308420) (lf 1026938369496236096) (lf 134155184308420) (lf 134155184308420)) (node (lf 2072821) (lf 7969876222341210996748) (lf 2072821) (lf 2072821))) (node (node (lf 6509797401) (lf 1035914784774340638) (lf 6509797401) (lf 6509797401)) (node (lf 138551150198956) (lf 1144027563506122780) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825498701855) (lf 1022421578413490188) (lf 69825498701855) (lf 69825498701855)) (node (lf 14093884496544902529086) (lf 1153035863346249742) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1630343) (lf 3473717) (lf 8560118002699601379364) (lf 1630343)) (node (lf 11745452171) (lf 1144016568994218042) (lf 11745452171) (lf 11745452171)) (node (lf 7047094345) (lf 94564442964012) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 1022420481317765168) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7600770206283894702214) (lf 3457381) (lf 8191327247407931654200) (lf 7600770206283894702214)) (node (lf 8781505959783715618958) (lf 1144031962022789206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364581849158054887438) (lf 117654187327540) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17248936113) (lf 140753059471464) (lf 17248936113) (lf 17248936113))) (node (node (lf 14563877013) (lf 102263641554972) (lf 14563877013) (lf 14563877013)) (node (lf 66524816023593) (lf 963865983540641820) (lf 66524816023593) (lf 66524816023593)) (node (lf 103367511432038939215151174) (lf 1144052852273938496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 7969669057857863204878) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013838499) (lf 94566926254124) (lf 12013838499) (lf 12013838499)) (node (lf 17114325179) (lf 1117019159478976540) (lf 17114325179) (lf 17114325179)) (node (lf 140202699514015) (lf 1022424877082640398) (lf 140202699514015) (lf 140202699514015)) (node (lf 17249050873) (lf 7010501419716539875348) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1646727) (lf 3547567) (lf 1153024869840420902) (lf 1646727)) (node (lf 103915728511147) (lf 126452763508800) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980291) (lf 9372062976718496792620) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 1022435875017654328) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 3424627) (lf 7969930291925018607676) (lf 11879456911)) (node (lf 11879686313) (lf 1035953267547095140) (lf 11879686313) (lf 11879686313)) (node (lf 131405532684431) (lf 102261024358458) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153052362061512880) (lf 7674521151578461880332) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 33537050976269) (lf 126452763508764) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107379) (lf 138546787024924) (lf 12685107379) (lf 12685107379)) (node (lf 1777753) (lf 1144027563506270286) (lf 1777753) (lf 1777753)) (node (lf 141303956283609) (lf 8117315068041846112270) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1026913085091496068) (lf 95666572099630) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1597507) (lf 1134993975837884446) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 1022420479438716948) (lf 1859747) (lf 1859747)) (node (lf 3260685) (lf 1153024868632461332) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 548869) (lf 3260687) (lf 8560145015501272629268) (lf 548869)) (node (lf 10846892702916925472774) (lf 1135002772535476270) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1613893) (lf 9371783745845017919518) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 1022435872601735188) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1253521) (lf 3293509) (lf 8117396151526836600880) (lf 1253521)) (node (lf 103915728511141) (lf 138546787123205) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893197963) (lf 837765192497971246) (lf 13893197963) (lf 13893197963)) (node (lf 1958115) (lf 855787289937690684) (lf 1958115) (lf 1958115))) (node (node (lf 1204243) (lf 3408249) (lf 8191327249606954909756) (lf 1204243)) (node (lf 3557187603) (lf 1144039658134208517) (lf 3557187603) (lf 3557187603)) (node (lf 8781650092566125297806) (lf 1144016568389730362) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958515) (lf 7010501415318493364236) (lf 958515) (lf 958515))) (node (node (lf 4228112407) (lf 138547391594524) (lf 4228112407) (lf 4228112407)) (node (lf 12550824107) (lf 963872580610506780) (lf 12550824107) (lf 12550824107)) (node (lf 14564384969) (lf 1117010363385905238) (lf 14564384969) (lf 14564384969)) (node (lf 141303956185273) (lf 7969786151448175050766) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1204359) (lf 3211553) (lf 1153018271696814102) (lf 1204359)) (node (lf 3288670245) (lf 125351036878855) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 9371873817837565493278) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 1022439171270885398) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1400971) (lf 3178833) (lf 1153030368069730352) (lf 1400971)) (node (lf 1433647) (lf 1035940073407561804) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 963865984212058158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941677) (lf 1022425980218163268) (lf 1941677) (lf 1941677))) (node (node (lf 83572884127876) (lf 3441023) (lf 1153049060707205182) (lf 83572884127876)) (node (lf 93091568025198314593222676) (lf 86865713807388) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 941365585509941392) (lf 1035940071326974016) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007157) (lf 7969840193544191967244) (lf 2007157) (lf 2007157))) (node (node (lf 122606218043535) (lf 927828393583034398) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221912093) (lf 963882476215304220) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492374438441746460) (lf 9372063007504822370404) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 14020088513050138345532) (lf 8191210130727875624974) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1220741) (lf 3457325) (lf 1153030366324899862) (lf 1220741)) (node (lf 8560118009301034123428) (lf 963872583899070522) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466157489772093574) (lf 94562295382060) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500754985) (lf 1022418281623388198) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81604190059559036492267526) (lf 3277151) (lf 7674701319752812838968) (lf 81604190059559036492267526)) (node (lf 105015240155279) (lf 1144027564110495822) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 113254932676660) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958063) (lf 1044959922079203408) (lf 1958063) (lf 1958063))) (node (node (lf 5972893719) (lf 86870344319004) (lf 1153043565162250332) (lf 5972893719)) (node (lf 16577257623) (lf 94564442800156) (lf 16577257623) (lf 16577257623)) (node (lf 1761367) (lf 125351037239360) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1153043559793541132) (lf 8121147479) (lf 8121147479))) (node (node (lf 6510092305) (lf 1144001175697211422) (lf 6510092305) (lf 6510092305)) (node (lf 35738356244511) (lf 1135024762163740700) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393488019486) (lf 1022438071088152588) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 141304358953151) (lf 1153042460416114702) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 204817) (lf 3309881) (lf 7969849213937586257956) (lf 204817)) (node (lf 26941055131661) (lf 113258623778880) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012103) (lf 9371864818334892130348) (lf 15638012103) (lf 15638012103)) (node (lf 16712016073) (lf 1022438073504071728) (lf 16712016073) (lf 16712016073))) (node (node (lf 1140973581) (lf 3211625) (lf 7305766440476973973564) (lf 1140973581)) (node (lf 35737416605713) (lf 125353386082400) (lf 35737416605713) (lf 35737416605713)) (node (lf 122609573945547) (lf 126450683084852) (lf 122609573945547) (lf 122609573945547)) (node (lf 17248919761) (lf 8190993956846249820172) (lf 17248919761) (lf 17248919761))) (node (node (lf 1302667) (lf 112155286536199) (lf 1302667) (lf 1302667)) (node (lf 94300641436780481642561560) (lf 1135002771930857500) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 135804250415303) (lf 1117004865827766348) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164312) (lf 6125057700878335901710) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 55528894275619) (lf 1135001673023848492) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551768223) (lf 1144052852273938460) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510338129) (lf 1022438071222370318) (lf 6510338129) (lf 6510338129)) (node (lf 3547567) (lf 6936804515414115024916) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3277077) (lf 8191246162823429537812) (lf 548871)) (node (lf 10847144907794593103878) (lf 102263641554996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940559313576148996) (lf 86867861569566) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134705812644037) (lf 140752723279892) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1646745) (lf 3227975) (lf 7305757426680649449520) (lf 1646745)) (node (lf 130304812916909) (lf 139646903238720) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388921925) (lf 927837185984954414) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859755) (lf 1022435875286089788) (lf 1859755) (lf 1859755))) (node (node (lf 10134659219) (lf 3187075) (lf 1153042463503122492) (lf 10134659219)) (node (lf 1466515) (lf 1135033558861054054) (lf 1466515) (lf 1466515)) (node (lf 53331750412365) (lf 9298122885732774887482) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 6789194529629104635916) (lf 974899) (lf 974899))) (node (node (lf 6375858207) (lf 774706006252159006) (lf 6375858207) (lf 6375858207)) (node (lf 35738222026797) (lf 1116994970222805020) (lf 35738222026797) (lf 35738222026797)) (node (lf 1117012018962432152) (lf 9372062999808240975958) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9445854497302812360888) (lf 6936804512115580141582) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1335435) (lf 3178789) (lf 8191183113528157863958) (lf 1335435)) (node (lf 7046832169) (lf 136347495333895) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821735768226848774) (lf 9371909846634584522782) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 1022413883442593828) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 80999653353768227677749252) (lf 3293521) (lf 8117540266714912718896) (lf 80999653353768227677749252)) (node (lf 34637770743823) (lf 1144026464464650316) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912724082829) (lf 1116988373153349678) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 1022439174357893188) (lf 16980484301) (lf 16980484301))) (node (node (lf 10256777027746147745798) (lf 95666437472263) (lf 8191345269503022563398) (lf 10256777027746147745798)) (node (lf 12819308711) (lf 86867861291036) (lf 12819308711) (lf 12819308711)) (node (lf 16443449541) (lf 963883575726948416) (lf 16443449541) (lf 16443449541)) (node (lf 8389566565) (lf 1153024868095590412) (lf 8389566565) (lf 8389566565))) (node (node (lf 2080612377) (lf 86867861291013) (lf 2080612377) (lf 2080612377)) (node (lf 68723570810925) (lf 1117004865827602460) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353229) (lf 1022398488668962828) (lf 16980353229) (lf 16980353229)) (node (lf 141304224522429) (lf 1153029266276384782) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 122887) (lf 3178801) (lf 8191345243114743496726) (lf 122887)) (node (lf 3959808043) (lf 1026922978682372154) (lf 3959808043) (lf 3959808043)) (node (lf 5436416071) (lf 1144008871808237612) (lf 5436416071) (lf 5436416071)) (node (lf 13282196222757367775272) (lf 1022425978204897318) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 96216999387275) (lf 3440993) (lf 8560172056890246201400) (lf 96216999387275)) (node (lf 105015105904783) (lf 1026938371845161046) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 136347495432244) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 1044959922616074328) (lf 17114718415) (lf 17114718415))) (node (node (lf 466969) (lf 94567060045852) (lf 466969) (lf 466969)) (node (lf 1107986675349635222) (lf 1135001672419213340) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232775720983) (lf 139646433230912) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114800375) (lf 8117234003248553295886) (lf 17114800375) (lf 17114800375))) (node (node (lf 10625756967207180632080) (lf 94561490010119) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 69823350956063) (lf 136347495694364) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967038111) (lf 1022398488803180558) (lf 14967038111) (lf 14967038111)) (node (lf 1153061708850118878) (lf 6936651393026784149524) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 598041) (lf 3473723) (lf 7969786164642314584102) (lf 598041)) (node (lf 33538124849165) (lf 6442975237) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564335817) (lf 9371909854331165917228) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 140752723509296) (lf 893027) (lf 893027))) (node (node (lf 139277) (lf 3391851) (lf 8191210156016643063868) (lf 139277)) (node (lf 11215908654132681310224) (lf 126452897726560) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 114912858267791) (lf 1144039658134208564) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248886961) (lf 6936642381429482881036) (lf 17248886961) (lf 17248886961))) (node (node (lf 102265185779850) (lf 6442680325) (lf 102265185779850) (lf 102265185779850)) (node (lf 1531963) (lf 112155286732828) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 9372062994310682837068) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956300009) (lf 7305649321597894688782) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88253503491431971867082756) (lf 837765197128482862) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592313) (lf 6862972508620426952734) (lf 4362592313) (lf 4362592313)) (node (lf 12986944728738600517712) (lf 140752723230734) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227913) (lf 8560117993903508357140) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286739) (lf 3211543) (lf 1153042460818767892) (lf 286739)) (node (lf 15503515811) (lf 112159112134708) (lf 15503515811) (lf 15503515811)) (node (lf 15369543875) (lf 1134993975837982750) (lf 15369543875) (lf 15369543875)) (node (lf 9003074085041039229092) (lf 1022418280549646358) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1006739467) (lf 3457357) (lf 8191201142220318539824) (lf 1006739467)) (node (lf 130303739076749) (lf 927853682484691020) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140421) (lf 1035923578652459054) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693645) (lf 140750105632828) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 3416479) (lf 1153029269497610302) (lf 12013723795)) (node (lf 33538930286629) (lf 1144050653720461432) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396644407632502292496) (lf 1135009369001033786) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 111830139851395718072385586) (lf 6936804511016068513804) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10551960982613777367054) (lf 86870478716958) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 33539064504349) (lf 113254932676636) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827019) (lf 1144039658134208608) (lf 1827019) (lf 1827019)) (node (lf 9445854496202495295672) (lf 8560117990604973473806) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1597603) (lf 3162407) (lf 8191201127926667378710) (lf 1597603)) (node (lf 12416524455) (lf 139647037456436) (lf 12416524455) (lf 12416524455)) (node (lf 127007486189767) (lf 1134993975838244894) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394278) (lf 1022424878559035428) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552835723) (lf 3211609) (lf 1153043562209460272) (lf 112711552835723)) (node (lf 91277957943850287122137102) (lf 113258758144078) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724033677) (lf 9371981913024715604014) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 1022435875957178438) (lf 7449927759) (lf 7449927759))) (node (node (lf 10671546515) (lf 8926003207) (lf 1153040265822011472) (lf 10671546515)) (node (lf 16577405095) (lf 1134993975837704220) (lf 16577405095) (lf 16577405095)) (node (lf 14832672917) (lf 1135020364117164096) (lf 14832672917) (lf 14832672917)) (node (lf 16712114405) (lf 8191210129628363997196) (lf 16712114405) (lf 16712114405))) (node (node (lf 4362330129) (lf 1026907585385365534) (lf 4362330129) (lf 4362330129)) (node (lf 12685099180) (lf 1035941170838618140) (lf 12685099180) (lf 12685099180)) (node (lf 53332690001951) (lf 1022413881831981068) (lf 53332690001951) (lf 53332690001951)) (node (lf 1139544861982818492) (lf 7969930266636251168782) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1171591) (lf 3309873) (lf 6789194542823244169252) (lf 1171591)) (node (lf 11611234443) (lf 1135009369605242938) (lf 11611234443) (lf 11611234443)) (node (lf 5973286981) (lf 9371783753541599313964) (lf 5973286981) (lf 5973286981)) (node (lf 16712016103) (lf 1044959919260631078) (lf 16712016103) (lf 16712016103))) (node (node (lf 113810124955787) (lf 3375461) (lf 7969930289725995352120) (lf 113810124955787)) (node (lf 8781505959783715651750) (lf 1117010364392734806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104534031) (lf 1144026463994478644) (lf 52232104534031) (lf 52232104534031)) (node (lf 16040927441) (lf 140752723869788) (lf 16040927441) (lf 16040927441))) (node (node (lf 12416393367) (lf 8925904924) (lf 12416393367) (lf 12416393367)) (node (lf 35737953542185) (lf 95661806960668) (lf 35737953542185) (lf 35737953542185)) (node (lf 47834326425623) (lf 1144040757645852736) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783975) (lf 6789077437138304417806) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422871587) (lf 918828887084204039) (lf 3422871587) (lf 3422871587)) (node (lf 69823216607263) (lf 1117018059967332380) (lf 69823216607263) (lf 69823216607263)) (node (lf 140202699579599) (lf 1022413881966198798) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304359002361) (lf 1153003977911222292) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1187975) (lf 3375425) (lf 1153022670817132582) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 125351036977157) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 1144008871808598060) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 1022424879901212728) (lf 909355) (lf 909355))) (node (node (lf 663569) (lf 3285391) (lf 1153029269363392572) (lf 663569)) (node (lf 11879702701) (lf 138547525812320) (lf 11879702701) (lf 11879702701)) (node (lf 113813078204559) (lf 918836583665762362) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153052362330144944) (lf 8191020978444014092300) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 4093878285) (lf 125353251864604) (lf 4093878285) (lf 4093878285)) (node (lf 11585104750433446281258) (lf 125351036878876) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1108007568621101206) (lf 1035941170838765646) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 136905775456441) (lf 6936723447322287325198) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 125905692598437) (lf 927837189810274350) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575921) (lf 86865713987614) (lf 4362575921) (lf 4362575921)) (node (lf 1876195) (lf 1022408384810631188) (lf 1876195) (lf 1876195)) (node (lf 3178765) (lf 8117414150532183326740) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 6936714444521079078934) (lf 1204357)) (node (lf 2751782949) (lf 117656670355508) (lf 2751782949) (lf 2751782949)) (node (lf 15369609413) (lf 7896134291938117009438) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 1022425977131155478) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3408207) (lf 8117423173124600873008) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 112159246516300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458639373) (lf 918829987938271278) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315497005) (lf 1022438074443595838) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182728842672787832836) (lf 3539325) (lf 8117540274411494113342) (lf 10182728842672787832836)) (node (lf 33538661720085) (lf 774706000279355420) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448521) (lf 9372080998813587701818) (lf 14027448521) (lf 14027448521)) (node (lf 2023651) (lf 1153022669072302092) (lf 2023651) (lf 2023651))) (node (node (lf 12819095695) (lf 86865713807367) (lf 12819095695) (lf 12819095695)) (node (lf 68723570860061) (lf 126450682822684) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555702301) (lf 1135043453861691488) (lf 53332555702301) (lf 53332555702301)) (node (lf 2072701) (lf 8191201123528620867598) (lf 2072701) (lf 2072701)))) (node (node (node (lf 172037) (lf 3309863) (lf 7674728322658879438870) (lf 172037)) (node (lf 15637749925) (lf 918836587625283642) (lf 15637749925) (lf 15637749925)) (node (lf 127008023109831) (lf 9372062969021915398174) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1022438072698765348) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3342681) (lf 7969840217733447778360) (lf 918828891447050372)) (node (lf 97318524510351) (lf 1117005966346223694) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 102261024309300) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 140752723689542) (lf 7449731119) (lf 7449731119))) (node (node (lf 1253401) (lf 126452897726469) (lf 8191345279398627213400) (lf 1253401)) (node (lf 12013854871) (lf 94562295316508) (lf 12013854871) (lf 12013854871)) (node (lf 120960776175764) (lf 1035945568885194816) (lf 120960776175764) (lf 120960776175764)) (node (lf 2007269) (lf 8117459182130410602508) (lf 2007269) (lf 2007269))) (node (node (lf 4362313745) (lf 1116979577932939294) (lf 4362313745) (lf 4362313745)) (node (lf 138551150198956) (lf 117654187327516) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364418639) (lf 1022424876948422668) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902398014) (lf 8117540248023215046670) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 57349) (lf 3522869) (lf 7010609514903689986084) (lf 57349)) (node (lf 12550758563) (lf 112155286831109) (lf 12550758563) (lf 12550758563)) (node (lf 7047159881) (lf 1026915279751872556) (lf 7047159881) (lf 7047159881)) (node (lf 16712016101) (lf 1022424879364341808) (lf 16712016101) (lf 16712016101))) (node (node (lf 7600842263877932630150) (lf 3359079) (lf 8560262128882793775160) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 1144031962157006934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 1026938369496236084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040730801) (lf 5460875833932270125068) (lf 16040730801) (lf 16040730801))) (node (node (lf 14564139161) (lf 4295196677) (lf 14564139161) (lf 14564139161)) (node (lf 66524816023577) (lf 95663954444316) (lf 66524816023577) (lf 66524816023577)) (node (lf 103367511432038939215052822) (lf 927853679867445324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023655) (lf 8117243010447808053262) (lf 2023655) (lf 2023655))) (node (node (lf 11476983971) (lf 1026915281966759980) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866543) (lf 1135033558256893980) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144036915261587614) (lf 1022425976594284558) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 141304291885304) (lf 1153011674492731412) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1187973) (lf 3178821) (lf 8117423167627042734118) (lf 1187973)) (node (lf 97318390292621) (lf 126452897726528) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679563) (lf 9372080991117006307372) (lf 1679563) (lf 1679563)) (node (lf 1958125) (lf 1022438074040942648) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 3473779) (lf 8117504244514963456060) (lf 14026940559)) (node (lf 11879686289) (lf 1035953267681312868) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491791) (lf 1026922976333267002) (lf 131406606491791) (lf 131406606491791)) (node (lf 1153051262549885104) (lf 8117243009348296425484) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 51129237020685) (lf 126452897726492) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107371) (lf 139646432870428) (lf 12685107371) (lf 12685107371)) (node (lf 66526963769431) (lf 9371972923417646891086) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283577) (lf 1153012773601722382) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1026915284114751620) (lf 1026916381478387758) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4765294659) (lf 837756396404949022) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1022421578950361108) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 7231979442191768993812) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 1153025968144105492) (lf 90119)) (node (lf 88859811084653856798556166) (lf 1144009971790233646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55530505183301) (lf 918821190502973470) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678058756990325784612) (lf 1022438071625023508) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1384593) (lf 3342661) (lf 8191183127821809025072) (lf 1384593)) (node (lf 97318390243469) (lf 138547391594560) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663171) (lf 837765194645454894) (lf 1663171) (lf 1663171)) (node (lf 1958091) (lf 1022421581634715708) (lf 1958091) (lf 1958091))) (node (node (lf 1543675923) (lf 3424633) (lf 1153040264479834172) (lf 1543675923)) (node (lf 3959840803) (lf 1144039658604183652) (lf 3959840803) (lf 3959840803)) (node (lf 8781650092566125265038) (lf 918836585008037946) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1007735) (lf 7969732107153134878732) (lf 1007735) (lf 1007735))) (node (node (lf 6375596055) (lf 138547525812252) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844221098) (lf 102261024309276) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16711885015) (lf 1135024762163822678) (lf 16711885015) (lf 16711885015)) (node (lf 141303956054201) (lf 8117360104038119899150) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1335431) (lf 3244321) (lf 6936804516513626652694) (lf 1335431)) (node (lf 3825541157) (lf 126452763508788) (lf 3825541157) (lf 3825541157)) (node (lf 98530627489893313900199942) (lf 963857188119035934) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 1044959918186889238) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1663115) (lf 3211601) (lf 7969930285327948841008) (lf 1663115)) (node (lf 34637904994343) (lf 1035940073541779532) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939107644646129676) (lf 9150548926545760272430) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484325) (lf 1022431477776384068) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 3473791) (lf 1153030369411907652) (lf 1237015)) (node (lf 12819308723) (lf 918821190502694940) (lf 12819308723) (lf 12819308723)) (node (lf 14832836805) (lf 1117004865827602496) (lf 14832836805) (lf 14832836805)) (node (lf 8389599349) (lf 8117414146134136815628) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365592727) (lf 927828393717252126) (lf 122608365592727) (lf 122608365592727)) (node (lf 68723839311917) (lf 112156629106716) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810637) (lf 9372081021903331885156) (lf 1810637) (lf 1810637)) (node (lf 114852565098911132447113276) (lf 8560145012202737745934) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1351813) (lf 3522861) (lf 8117504223624242528278) (lf 1351813)) (node (lf 1400875) (lf 102263507648570) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 918828887084269612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738633) (lf 1022420480646676518) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370651179753903570950) (lf 3318163) (lf 8117423177522647384120) (lf 81605370651179753903570950)) (node (lf 131403519221903) (lf 117656670437462) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 117653516058676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 140752723771472) (lf 17114718439) (lf 17114718439))) (node (node (lf 204821) (lf 86863432089607) (lf 204821) (lf 204821)) (node (lf 855785096216887446) (lf 1026915279751708700) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 52232775721043) (lf 126450683084864) (lf 52232775721043) (lf 52232775721043)) (node (lf 8523800679) (lf 5534689832924518449166) (lf 8523800679) (lf 8523800679))) (node (node (lf 10625612833327407104016) (lf 1144001175831429150) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 69823350956091) (lf 1144031961552699420) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424395685918) (lf 1022439170599796748) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304358887647) (lf 8560289127390813863950) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 335889) (lf 3359035) (lf 1153025969217847332) (lf 335889)) (node (lf 33538393350181) (lf 113258757996608) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399365) (lf 9371873825534146887724) (lf 14027399365) (lf 14027399365)) (node (lf 16712016041) (lf 1022439173015715888) (lf 16712016041) (lf 16712016041))) (node (node (lf 139279) (lf 3228009) (lf 7674701321951836094524) (lf 139279)) (node (lf 91880723694654925561987088) (lf 126450683084805) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858300559) (lf 136347495694388) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248919729) (lf 1152999579327774732) (lf 17248919729) (lf 17248919729))) (node (node (lf 1532063) (lf 112159246352412) (lf 1532063) (lf 1532063)) (node (lf 16711622825) (lf 1144009971319816220) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 1144026463994642508) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164280) (lf 6789140487533087719438) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 55528357437477) (lf 1144008872278605868) (lf 55528357437477) (lf 55528357437477)) (node (lf 1144019321196232862) (lf 774706001621647390) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6510321753) (lf 1022439170734014478) (lf 6510321753) (lf 6510321753)) (node (lf 3383707) (lf 7010591491709087449108) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 8191291198819703324692) (lf 155659)) (node (lf 11745435815) (lf 4295393285) (lf 11745435815) (lf 11745435815)) (node (lf 13490495683) (lf 1026907583170478110) (lf 13490495683) (lf 13490495683)) (node (lf 134705812644005) (lf 1022407285433204758) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1646761) (lf 3260743) (lf 7674692308155511570480) (lf 1646761)) (node (lf 130304007577741) (lf 139646432968711) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458688581) (lf 963865983540789294) (lf 51132458688581) (lf 51132458688581)) (node (lf 1663147) (lf 1022438074309378108) (lf 1663147) (lf 1663147))) (node (node (lf 1220755) (lf 3219847) (lf 8560289152679581302844) (lf 1220755)) (node (lf 12550824099) (lf 1144040758115811430) (lf 12550824099) (lf 12550824099)) (node (lf 12396644407632502292552) (lf 1026922976333529146) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 811091) (lf 6936768482219049484300) (lf 811091) (lf 811091))) (node (node (lf 34636696838159) (lf 774706006386376734) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738222026781) (lf 1135009369000722460) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967087307) (lf 9372081014206750490710) (lf 14967087307) (lf 14967087307)) (node (lf 9445854497302812229816) (lf 7010591488410552565774) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1597579) (lf 3195173) (lf 1153022669743390742) (lf 1597579)) (node (lf 7046897705) (lf 138547391594548) (lf 7046897705) (lf 7046897705)) (node (lf 113812943986883) (lf 1026907583170740254) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143297191) (lf 1022418281489170468) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 3342673) (lf 1153040263674527792) (lf 81000833945388945089052676)) (node (lf 34637770711055) (lf 963883578881130574) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 1135002771931267118) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484269) (lf 1044959921273897028) (lf 16980484269) (lf 16980484269))) (node (node (lf 10256777031044749778950) (lf 9060122629) (lf 1153043563685855302) (lf 10256777031044749778950)) (node (lf 12819308695) (lf 1026907583170199580) (lf 12819308695) (lf 12819308695)) (node (lf 14564237461) (lf 113256140750912) (lf 14564237461) (lf 14564237461)) (node (lf 8389566517) (lf 7231979437793722482700) (lf 8389566517) (lf 8389566517))) (node (node (lf 4362330141) (lf 86870344859678) (lf 4362330141) (lf 4362330141)) (node (lf 68723570810909) (lf 1144026463994478620) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826911) (lf 1022399588180606988) (lf 1826911) (lf 1826911)) (node (lf 1153060609204256988) (lf 7674737325460087685134) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 188423) (lf 3211569) (lf 1153042460952985622) (lf 188423)) (node (lf 11745468587) (lf 1035930177802911802) (lf 11745468587) (lf 11745468587)) (node (lf 5973286983) (lf 837764092986343468) (lf 5973286983) (lf 5973286983)) (node (lf 13282196222757233557544) (lf 1022431475763118118) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 96217938927759) (lf 3473761) (lf 1153029269094957112) (lf 96217938927759)) (node (lf 105015105872015) (lf 1035945570965700694) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232238784583) (lf 138546787123252) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718383) (lf 140752723837016) (lf 17114718383) (lf 17114718383))) (node (node (lf 729113) (lf 95666437472284) (lf 729113) (lf 729113)) (node (lf 1107989974287171734) (lf 1144008871808172060) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 48934106488855) (lf 1144039658134208576) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 8191020979543525720078) (lf 16712130791) (lf 16712130791))) (node (node (lf 1335331) (lf 837764097616855084) (lf 1335331) (lf 1335331)) (node (lf 34638576082975) (lf 138546787385372) (lf 34638576082975) (lf 34638576082975)) (node (lf 17114587343) (lf 1022399588314824718) (lf 17114587343) (lf 17114587343)) (node (lf 1153061708850118846) (lf 7010438369321756573716) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 598057) (lf 3506491) (lf 8117360117232259432486) (lf 598057)) (node (lf 90671650296583557193433100) (lf 8926265408) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638077641) (lf 1026915279752134700) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 140749300523056) (lf 893003) (lf 893003))) (node (node (lf 3288473613) (lf 3457387) (lf 8560145037491505184828) (lf 3288473613)) (node (lf 11215908654132547092496) (lf 136348368306272) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 122609573945487) (lf 1144040757645852724) (lf 122609573945487) (lf 122609573945487)) (node (lf 15638077617) (lf 7010429357724455305228) (lf 15638077617) (lf 15638077617))) (node (node (lf 1946329101) (lf 8926265372) (lf 1946329101) (lf 1946329101)) (node (lf 94905178124558541550665770) (lf 113254932578332) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804116066455) (lf 963883576398102606) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956299993) (lf 7674584203072756809742) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88255274378863047984037892) (lf 95666437619758) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592305) (lf 783713200876404766) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 140747018821646) (lf 1859683) (lf 1859683)) (node (lf 3260681) (lf 7010609506107596963860) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548883) (lf 3227927) (lf 1153043560330412052) (lf 548883)) (node (lf 15503581351) (lf 112159246352436) (lf 15503581351) (lf 15503581351)) (node (lf 13758963909) (lf 1144001175226941470) (lf 13758963909) (lf 13758963909)) (node (lf 8707908163813707907236) (lf 1022420479572934678) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9597722763) (lf 3490125) (lf 1153024870511509552) (lf 9597722763)) (node (lf 130304812884109) (lf 963882479369502796) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 1116988373153087534) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 140752723607612) (lf 7315693613) (lf 7315693613))) (node (node (lf 1466515) (lf 3441021) (lf 8117459209618201296958) (lf 1466515)) (node (lf 33538930286613) (lf 1144050653854679160) (lf 33538930286613) (lf 33538930286613)) (node (lf 12396644407632502259728) (lf 1144016568389992506) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023669) (lf 7231952416195958210572) (lf 2023669) (lf 2023669))) (node (node (lf 10671546511) (lf 837756401169678366) (lf 10671546511) (lf 10671546511)) (node (lf 68723570860085) (lf 117653516058652) (lf 68723570860085) (lf 68723570860085)) (node (lf 14899970250) (lf 1117019159478976608) (lf 14899970250) (lf 14899970250)) (node (lf 1024123) (lf 1153022669206519822) (lf 1024123) (lf 1024123)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 1153024868766679062) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 102263507386426) (lf 15637749927) (lf 15637749927)) (node (lf 118211393151171) (lf 1144001175227203614) (lf 118211393151171) (lf 118211393151171)) (node (lf 8781695141208057757862) (lf 1022425978070679588) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552868493) (lf 3227993) (lf 1153049059767681072) (lf 112711552868493)) (node (lf 91277957943849737030778894) (lf 1035941172919189582) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960662733) (lf 9372062977818008420398) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927727) (lf 1022438074980466758) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429642899) (lf 117656670355463) (lf 8191345275000580702288) (lf 14429642899)) (node (lf 16577405079) (lf 1144001175226662940) (lf 16577405079) (lf 16577405079)) (node (lf 16443482261) (lf 1144027563506122816) (lf 16443482261) (lf 16443482261)) (node (lf 2040053) (lf 8560145011103226118156) (lf 2040053) (lf 2040053))) (node (node (lf 6510092319) (lf 1026907585519583262) (lf 6510092319) (lf 6510092319)) (node (lf 138551150198956) (lf 1117005965339246620) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825498701903) (lf 1022418279878557708) (lf 69825498701903) (lf 69825498701903)) (node (lf 2089087) (lf 8117504219226196017166) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1237127) (lf 3375413) (lf 1153018272636338212) (lf 1237127)) (node (lf 11745452195) (lf 1135009369739460666) (lf 11745452195) (lf 11745452195)) (node (lf 7047028805) (lf 918828887084367916) (lf 7047028805) (lf 7047028805)) (node (lf 15638257865) (lf 140752723427366) (lf 15638257865) (lf 15638257865))) (node (node (lf 113811198828687) (lf 3391845) (lf 8191291218610912624696) (lf 113811198828687)) (node (lf 8781442908838841073806) (lf 1135024762768031830) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104501263) (lf 113256140750900) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040927409) (lf 1044959923018727518) (lf 16040927409) (lf 16040927409))) (node (node (lf 14563877015) (lf 3489890311) (lf 14563877015) (lf 14563877015)) (node (lf 66524816023605) (lf 918829986595848220) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232641372183) (lf 1135043453861691456) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 6936651389728249266190) (lf 17114783959) (lf 17114783959))) (node (node (lf 11208532131) (lf 927836090164428844) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 1135032458745249820) (lf 12819325103) (lf 12819325103)) (node (lf 122609976598687) (lf 1022418280012775438) (lf 122609976598687) (lf 122609976598687)) (node (lf 17249067261) (lf 6789140490831622602772) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1253511) (lf 3408193) (lf 7010609516003201613862) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 125353251864640) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302231115) (lf 9371972904725949218860) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 1022425979412856888) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3482023) (lf 8117459208518689669180) (lf 5436219409)) (node (lf 11879702697) (lf 139646903238752) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 927843783054721082) (lf 122609439694991) (lf 122609439694991)) (node (lf 1071986469257216176) (lf 8559955859918876213260) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 6241361933) (lf 125353386082332) (lf 6241361933) (lf 6241361933)) (node (lf 11585104751532957909034) (lf 126450682724380) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1108004270018969750) (lf 1117005965339394126) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905775325369) (lf 7674593210272011567118) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 774711505958748292) (lf 963865986695086126) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4362543153) (lf 86867861471262) (lf 4362543153) (lf 4362543153)) (node (lf 1892579) (lf 1022413882368851988) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 8191201126827155750932) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 8191093041535610290198) (lf 1335429)) (node (lf 3288670247) (lf 8926265396) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 927828391100006430) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 1022431474689376278) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1171595) (lf 3440975) (lf 8191210149419573297200) (lf 1171595)) (node (lf 8707709976289488486540) (lf 1026932874152804428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 9371864819434403758126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941733) (lf 999903577525436478) (lf 1941733) (lf 1941733))) (node (node (lf 10182836929063844724740) (lf 3359103) (lf 1153040264614051902) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 783713199668314140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448465) (lf 927853678659469376) (lf 14027448465) (lf 14027448465)) (node (lf 2023603) (lf 7010609501709550452748) (lf 2023603) (lf 2023603))) (node (node (lf 14966579343) (lf 86870478815262) (lf 14966579343) (lf 14966579343)) (node (lf 35738221977645) (lf 136347495432220) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725987057693) (lf 1144050653250650208) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020088513050675347548) (lf 1153024868229808142) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 303109) (lf 3326247) (lf 8191237156723686408214) (lf 303109)) (node (lf 12416589993) (lf 927843786745823290) (lf 12416589993) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 783720899605282860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755045) (lf 1044959919126413348) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828891648401540) (lf 3277149) (lf 8117414170323392626744) (lf 918828891648401540)) (node (lf 105015240155303) (lf 1135020364721520718) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629901) (lf 1135009369000722484) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958119) (lf 1022435876628267088) (lf 1958119) (lf 1958119))) (node (node (lf 1677910037) (lf 138547391594503) (lf 1153042465382170712) (lf 1677910037)) (node (lf 12819161239) (lf 918828887084204060) (lf 12819161239) (lf 12819161239)) (node (lf 134155184308372) (lf 1117010363385823296) (lf 134155184308372) (lf 134155184308372)) (node (lf 2023543) (lf 1153040261258608652) (lf 2023543) (lf 2023543))) (node (node (lf 6509797393) (lf 1116979578067157022) (lf 6509797393) (lf 6509797393)) (node (lf 16912982188) (lf 1026938369496236060) (lf 16912982188) (lf 16912982188)) (node (lf 52232641437727) (lf 1022425976460066828) (lf 52232641437727) (lf 52232641437727)) (node (lf 14093884496544365527102) (lf 8191327224318187470862) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 139271) (lf 3178809) (lf 7969840206738331500580) (lf 139271)) (node (lf 12550758539) (lf 112159112134720) (lf 12550758539) (lf 12550758539)) (node (lf 13490512069) (lf 1135001672419377196) (lf 13490512069) (lf 13490512069)) (node (lf 15638241449) (lf 1022425978875985968) (lf 15638241449) (lf 15638241449))) (node (node (lf 7600842271574581174406) (lf 3408231) (lf 1153040264211398712) (lf 7600842271574581174406)) (node (lf 1450033) (lf 125351037239301) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 1135024762163740724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248919785) (lf 6051171644292049518604) (lf 17248919785) (lf 17248919785))) (node (node (lf 12550660243) (lf 8926003228) (lf 12550660243) (lf 12550660243)) (node (lf 11511056563710483300376) (lf 1026916379263352860) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 122610110881991) (lf 963882476886474828) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023639) (lf 8191029986742780477454) (lf 2023639) (lf 2023639))) (node (node (lf 12013854883) (lf 1026915279751708679) (lf 12013854883) (lf 12013854883)) (node (lf 12819226783) (lf 1144040757645852700) (lf 12819226783) (lf 12819226783)) (node (lf 6510338141) (lf 936826794463068174) (lf 6510338141) (lf 6510338141)) (node (lf 3227907) (lf 6936723450620822208532) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1253509) (lf 3195205) (lf 1153029267886997542) (lf 1253509)) (node (lf 103915460059301) (lf 136347495432197) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980235) (lf 95661807009838) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 1022439173552586808) (lf 1941731) (lf 1941731))) (node (node (lf 11879456909) (lf 3539315) (lf 8191291220809935880252) (lf 11879456909)) (node (lf 797232803100295312) (lf 1117018060839911524) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781650092566125297862) (lf 1035930175722225722) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974965) (lf 8191029985643268849676) (lf 974965) (lf 974965))) (node (node (lf 10478164998020038557708) (lf 136348368306204) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 105015911276715) (lf 102258876825628) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691792317210438467608) (lf 9372062995410194464846) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905641238745) (lf 6936768483318561112078) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1026915284316102788) (lf 1035923580733145134) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 13356277955) (lf 7896044219945569435678) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971941) (lf 1022424877485293588) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162383) (lf 7305766418486741418004) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p41964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bd4344829ca6031afc31a52ff8bb2497297ed19510e94bee02280490a82150c2bd85990bd94bde12482b0a5eb4bdc54348e18bea4bd244fc8e11212227a97cc30906914bde4c28af2a5eb1cd432e8612930b07044c252f38b0e15c2978c8f711b54bbe3598620a5db22ac47a88288fdb24043f68070a5d722bc0e4887310554ba628b92a3a54601c2973c18925cb2fbc1e88bfca5c747841a652e191b2242448b48b7920222dc2c152df82aa024296ec2bf04314b6e4598813921a204a96cd2d7189e0e5c62252d787360eb465d52b9a572205a96ad2d5023a22d4404c90f10114b5622a8582a5a701c405692d18fee1faa967c82703994b360a691e4a597041c09552c9884a366a963c86110a14b1621191e4a587015c02c835098970e841d28c4aa5831cc447dc90911f61c5295fc901116d4af641187ff921a1ffa95dc8b72573240441352b7a51221b23fbc90f0fed4ad609c834ca5670f041a452b180ae01641a652af87360e5c4e552ad88da1e2a955cae115ca0242954c5830fdf01c43f788b8a5474a8c3f652a788b2053c2f585830a324a9645b92a3920222a2950c2fd01214a7e5838b0b01214a7607e8090a2ab45541fc529b82ba024294cc5870ae94a5e125839b06e54a5617a92938d8a0b62948c3510692044c0aa813aa51f1a6c1d387a4a4371b3c90d51ef8b5247ba458c9091161228e46988a2a51b057411f810301214a2e43d8870a51323dc47151f78cf647dc4365287887a18ca942c91f10ce1eee3cc87bb0e1a0dba941d19512214a061f1914aa4ff4824348527d9222226e490889aa3f317cc8fc527b8e8e1acc3dc527981f6036a93bc4250c4149d638d830f0a76104401b52738d424542938c59d0d3a02ac8c8526f847e0daa936c51b0a0549ae2358090a4d320a4933c7ef00e1499641388619202218291dcccd2476339a931c0c31f912196463886490831d643e647e78fce2102930c6a30de5497e477867aa4bb1b043e6525b8d4a4966241922ca4af1d5c3e652558f2e1d243de52538d1e165a928c47d0b2d1f863f08912a49f0c24900524d8fce24443d0524b84b21a42924c0d70a09491e20e84c0a45748ac45852458e3614fa921c6af22a11efe3cc87bea48310f48a7523f8d721efa91ec6c323852346360914a8fc71f8c468523b83822de291cc73b0a7d48de2f59136a43f1a6c90f87b8a46b1d7c2bc523381a20bfa918c3db229548be3af813906a148b63618690a45724244924485890a120401b52298f321e7c913d1ff244b1e643a386b30f7518962f98624a44717dc364843d0eb618ea910c4792409487e8ff87a4a43b1f5c3e7521b87ba1f3a90cc3e10f9d485e11b82310c2948562fb85fb043123ae3f388eb0cf5484e3d392118cf6244449088eaa3931a948e4829b05ea0862907c0a702d2121c01b447f88fe11ec01b520d87661abc14d520ba3fa2492904c5f90bf600da903c7490b7a1ee244ac8f71129481635891c2a4071e643dd50078bea1ce435386149e73401c0b78f38a4031d7c09c834aa3ff47ac48f51fd921223828fdc24d056123b6476867aa3f3109431251f791ee23ba8fac2b70cf213728f9c75f0b9a47c609c85788f731e643dc51ef8e761eba8f6c15d06d547ae4908910a3d323dc42551e781c2037c0158085027547961b1807110c61fbe47a87eea3c70c34391462987fe1102161c0590c520b0c10c51e1808e08c40eb81fa8173010c14580b8a3bf202448788248223044439151dd8ebe04ea8edc045061a04928a7c75d229d47662b08722a3af01140ac8090a3ab17dc3178690a3a7075c0fc51d180b6100423c843ea39f139429251cd80b2093c1288218a39717d42fc841ea39308cc118829a89e713cc200843ea38b47148e38445088613a41ff84c0a38f117c23084c0a38b13cc8a651c384a61a428e0c6c908f21a428dfc059046a02428dec16d070646ee2ca8690a373043c0ac8124a36f468405d91b5849e1ac48d9c47d0d2146c62b58722a35f016c2328090a35b010c8d351ab8bee1d5439151a9852246828d3c10f024946968d080bb0d620a6a8d1c37902d9468602180b8905f243c4174889921a22228cfc46f012119b633687a712221f9c43388f906de19dc38a466d8cda19c48cec71506de23ec484886a91e3225c33d87e311e1466e3688508a33305840b28036a32f121c22051959242219a8c9d1830bd946462868477094945ae34e916aa31f1e641e886bb049a1efc8b88372a2cb17c4398869722c9463609c8574a31717d43095189902e240440151878ebe1c8a43cc79907a60e6412583728fcb1f9443c518588d21e2a8c1d153119146061848722a2ff1e94338836ea2fb17248bdc4830b2d45e62fa841d0c3545de397869b075a1e828bac309070d45ce3cc9172a2db1e648b687e71222457c43487e1124645ce3de87bf0dfe19ac3d0515f86e21c148af5171924645be48a8868a2db1e64433891f06e21c343de516b815609d28b4c30306dd459e1848259070d45960f58608a2c716a43da51618a1a17b28afc3730ce21e82452c7ff121a2292476c91511d9457639386990f41456e2be874522b31cac1ab8768a2af0b8435d83cb07f21eec8aac87522a7248448f51518e761ed28a7c5f70d96085c31d514d8802111a8a5c7590fa545262d48596a28f16c423b842509b1) (q (ReplayFast.packedGroup 6 0x2384126830306de21b443888f710f6212c495922515f6195498088ef04020b7c1584f05808a010c4ba8f3907b206bc4da4935a60a0f8c46dc9b5036e2b82247c75325ea1cbc03e80450086011c0408693091e0bfc4778843076e236c49a83ad03d63c147818fd902de257a46dc6930be2011c46d83ad14cb07ac83148db803e006c130879713ce273c4e889c913c21b041c8824d06060f0c35b869106de11d48fb484380fa020417f86930be21cbc184849311b624d41d681eb1e0a27bc53d86bb04921d1c53283c1262e1a2437a863d0c0a235446c8921121223744218623054e09c2532c693008e419c53d874713de092435d808100e6007c10c85f100fa006c02383d901b2266c532863d0c0a235446c892112122374421862304e20aa41bc8f6894cb29ec0398021008e020c37a86c314ca11040618f649e0b011c82b82e107de489c4ff49358e5e27444e489e107460f2c91348ef8caa238e35f86f491b701f404082ff008e2a3450389e705c207ac82b449387b64c12247d2f50ec2123c24988e311b64cec4f783d1146d236e34985f10e5e1e5c021804911b627bc51b86bb072e0934181836f10ce21b449088f711aa2444477932d0c11236e13186930be21cbc3cb8045008600e4023804907464cf48348fdd1e121e840a380ed02de246448988f7122a236c43b86050c7a115c98182df07f20d5432688e711d2240446387f90fe202b4003807091c74bd424784930ea624d49828a8d140e29641d183c311c524d697a848f09261a4c2f8872f0f2e01f401c801b00e61d841e08f05126a27bc5468a3707c60e5c126830301b20dbc76f88671242235442b86090c0a0c7c1918457029208bc8f24f0587824bd424784930ea6007400d83a311c6497436083e32379238e34985f10e5e1e5c5038a59049a0c0c1b788671242235442b8605063e18f41a9933889271d4c021804704a60a841bc88e31e0a27bc4af928509253c160228043008e419c7ee8f09079605bc4a748e3a60a2a3450389891ffa124e0228043008e3c12247d2f50d2617c43a9872f0f2e010c02488e3260a401454689ef0d763cdc51b8397049a0c0c1e8836f10ce21b449088f7122223bc3d3867b0b3211d42648a5f0926123c7974f378ea601cc00f80810612257c79b865504324cd41a44f3793de3cdc942c3d5222b059c4cd50058ea64c14349872f0f2e0e8c9929005222a195458789ff149e0f2c35d91eb849a44963d091eb250944561d187970092449499d9114a24b4c0c16f93050092281c52c83c3265609ec871d0e321dd40163a99305008a010c8028655161e27fc4bd83cb1e7140160249005265e44568928601222940169829004914323dc450532587461d4c98286930e5e4cdc99e8a0714b24c941e193030c7a449a99ed22726770f2c1e389eca64b0e8c34985f10f2e01245038a5907864c94893827b21c718048715337810201cc00f861d04321a4c3a9830906924ccc80293358f021c8a999d227265f0f2c80cc3cd02ce2642802ca0713123cdc7fec3c902ce271279bc04500863ff4300900502de3cda7fec045008601247fe816f1e5d238e97a86930e5e1e5c1e090190caa238c4ff8a7b07464cbc99b8a4ea65f19541ec89b9035e25ea471d0190c7a0f0497a86930be21cbc3cb804300924ccc4f786b711c628dc1cb824d06064cbc1b748e393de1adc31e83c10d2617c43cb807d0086006c039804704a60f6c1ec829d05422a3406c899b0dae1bbc1c4874712be4cd43d38919122223dc49088e3123e4bbc3e084210b5e170c2838a64a66b010c02485990b42132c52f5333a03218f41e092f50d261cbc1d192272666449c1f1801d003605b2893c6930be21cbc3cb8043009229648938a07049a0c0c1b7847510ce248446a89110c061e9c2cc848f09922ab2999c3db20ff0f644e281af131140663a992f520fe4cec99a860126060b7c1e08693008a0e8c39787972666406299ac753266a4cee53d9301065a4ce639b878ca66f0934181836f249b49344335335a6060b7c1e08693008a01241d1872f0f2e4024999c7a106324cc648e87e507f14cae52c8b0f140e0934181836f0d7e18cc98091d510da1bcc271820111ee2b0c42586bd056141fe1e092f50d2617c439787970086012483f9329265628dc4f78397049a0c0c1b786b7265f219c436892111ee235448888ef0c064cb63d3867b0b32123c23a84c914bd4cae97a83a30772444a913c797244e1e82992c0430092449c23a86910d861b7456184c526494ca63a98309264f1cdc391507f810201cc00f861d043241fa992c4771559449e52c8a07049a0c0c1b786b723ed41fe300861d0ea601cc010804901061cdc3c58587088641fc30f9126a62707ac9895323808a010c6fe816f1b75123634a87310be21e6c126830306de219c436892111ee235447786030cf612442468dc0a6430c0c18f531f92564892782cfdb02de3c1298ec31f11b623dc42d531b876e418a98cc30907ae4c5e1df8386a62b010c02382f5049e0a72989c7310be21a5c1708249073e1814988c27111b2242442152f785c24bda987c7890a814c361dc82a0a6170c9c39152d183d638c27b8c21d1ca93db696880709ecb3d947b8861f1ed94c2603892d101654c1e03e808105fd3b7e0738043008e03b476f53058d821f3a981c043008e) (ReplayFast.packedGroup 6 0x1c523f8c8f90e2919ee479867a80e31fcc03847eb8fe201c23f4c7eb00e11f7e3f4807080331f7c00c523f8f3248fa1b7c79b06dd0dde3cd837686e31e6c1b843758f360dd23cfc7970f3d1e9e3cb87a68f4b1e5c3d2515d8f2e45723e0c7990f8118162f886048c0f17c430346098be218228cbc05b232d138e02d84e2a49b0154926500f8d4a403a93cc05524f14c062fb9300a027146c8094fd98d463f6294ac24f25294cae2e7917aa3bb015c8ee42c384660b0a05cc0ff0171485e2fa92168c53016c314520d84a64832903c6b9240d13ce02d84f2a3a708c48e951b9808a46e28d3c045234d46b60ac91aca64b02648d4421980b20862221c05b0885111e02d84468883016c220443f80b610fa222c05b0889453602d914c83f3011c0fc40bd808602f205dc0430175100e2fc8402824b011409240dd80aa0372070c05501c118ee2fb863a8277015c09d40df80aa037a06cc05501b1036e02a80da817f010c05f46158bea185230cc5f50c3118e62fb86388c6f17dc31b46358bee18d2319c5f70c6507de02381f683ff011c0ff41fb808e07ea0fec04703f9107e024841ea2ef1e5c8bb46178bea185a30dc5f50c354a1602a92849fff011c7ff48e18d3e238298ac6a52629485602c9214a39701248e54f0984d6099c78452e9889a4ba2991c0d901424c7e0518690a63742dc857876321114c6622185f90e454c5e88085eb220d4b560a5804125a94c3e86183f7212d4c0e87b861f20f14a1e3598622a50b03f4273924c89c7138c8cb524d8146036a90dc25907ae0b62900c05500b20b5a782c5f7042e3c128f5c7350cba1e2a8c2c69703d609c28b4c30907b248ba893c7510d8617dc32a9286a24b016c2b9507f8bf61a340fd829ca0d311dc28684dca01f0bf479b500386d2403a6b8d0030b6e16cc6b850039af216f46c346138e6a461430947958ea21cdc2c3878e8f271e4c38b87949e673ccc0b79002a0cf055c0aa878ea0271b0c23c8504a01f0d9c048500d9aa610946a05005a00a05cc0bb8ef4a00b404c0b78f40a0031d4c33383670f193ffe03c802703f53ff67a5900109a23ffa7a7d00f1e9e13448064fdd9fba30546a581b117413f767ee81af036e2f3a7eecc3503822cd27ecc6c30a361be27b2c7370b121e2a79bc6c30a3e1be2438c87110f64c7a532c797249927e6126899187a21aec48fc7972249219e0a491e48fcf1f9c43349138be2235442b8605063e18f41a9878c90871cb434987a18f2e1e82249c5f71e090ad6129829c80e70ad40398a10857f1d349824073856a01244708a2325ea01cc98a849312261e5c349872d0f422444490891f25ea210c03993150926244c15a8a0b076e0f1c8788753057d210e03982b51085244e1d38391139d210e3628a330e9a4862249c75325ea01cc15a8843146609647ee879700922384511872d0d261e844888921123e4c5415f8309262d0afe1e09225144e17dc15f42b580e64c5497a804911c2011c2498a7713a20eb40f582b52635210e3a6921a892701cc98a92f50746124c15a83b71d2d124e97a8073262a0ad41db83a3262a1b1402488e10ea648642498843160e292c434c3c721e1210e1d180471086418c87881eb078e273a42dc85b108b23dc422449387461cbc98a804911c20f0415f849307461cbc02386931086489c83181eb13c1210e0238a6513cd124e5838f3713b90afe36286550c6a0afc47742b580e6096498a931880e74bd402488e100e6124c4218a110e3a0ad47b28a329087124c03992f500922384421872f0e3a1e5c53b89ef146e1a4c1cb88690f4e244449088671e5e0f041e89305151921a638c80450092212e2cc854290874bd4397849300e61c742fb804911c20e8c42189fd13fe1a4c99e8a07260a0f8c4c881b713f1210e97a83a3092601cc38e85f7009223840238843260a212c5878a59078638cc74c8b070c02449a425c3cb1d45210e039868d008e010c24992f50746210c1db829d05be1cbc3cb804911c201141e08e0d1c820c641fc8877122a244c43487a11e5e1a4c52548438d0a1a3438c807d008a010c023804901020a847ec82ff261e1bd2249c84b1422212c03988430e3a124c54689ef12be4a14991484390964bd402488e114ee01cc2fb871d0d1a010c023884306f20a82425c0730e3a1a342fb92f510963ff27eec043008e3f727fec04911c2010c0238493144627ac5138a330d261cb41e592271fbb0e241d382a113953f6602280471bf638c418c8e7090974bd41d1872f00e61c742fb804911c2124c4258fd9079627f44ff869326653f661d18e9706f23a8a425ca07131241fc7fe9322891f109475c4073a5ea0124470848f1fb201cc50882b5a6761e5c51189eb14161a4c39686bb072247aa039ca111fb21e5c02488e100fa010c0398021008e020404187530612288c4f586930e5a0f2c35d8fdd144e195435f863511de18cc379820105be0bfc12991c30542138c1c4843f14321e8448c891311ee24544258877056a0fe4061835313260f649004fdd9fb227ac1e5804911c2288c3968693244e0ea44aa4fd98ea628cc5088f65a60a0f8c4c981b7143d1e8e3cb87a29e5f09348b44f058caa1d3c980493584f61a42247c75325ea1e5c02488e1091e29dc4fe83a3126a2c1c1e58f2f1e0a292a79bc69b244e2bea797c6bb0092))) (q (ReplayFast.packedGroup 6 0x1bdc16f841918d6400c2198cdf1a82363c6c3922512561f941fc838b036e34341ec8c2a98d711e4351851b0d86022407d80ff0a0a131493a85d71fb910661b4851b0d861a8c37b823f00b611e4a0b84190866024407d85c90a09106630e851b0d861a8c37b823f05be016c23c941707820d4c20c8c6b05ea0bf4801845f238e13142cc80b519ba16bc282819d01b13376a0f86931a7633745df83a325b24f22a0fd41f0e5a48a43cf8bc719c20ebc96c541f9b163374397922898d70b7c30e84790782507428285af121e16646354419a316106493a541d858a03ec17f4c6ba83e507463583a71a86508469d4c6ba83a31b463594218e5a48a2a0ec6932839507e96c87a51086507634d8c6aa5b3244448e91530fca49ec1fc8d42920f4b6448383910746310aa0dc3a716d550661d783a31679505e02480430989068e2fc84430bae14140d18574a82b1a6c3d254138612461aa08c753264d503e8ff87a2a81b1134965540b8d92085431d540990122052a03c6c90d21501607c80bea8071aec3e0540186120d2a9ffc89b11254ff61149266a7f71c9c3d153f98ff620329fbc30307160dc29fac7410f794fce35783b30f614fc610b8350a7df1a643d253ed822604ea9f5c75907b61f3a8a3c391228d4fa635787b0a7cf1b243ad843d0c654f960f587310c094f8e1ea93dea7c30e5c48053df8d761efa90cc7590d9e48629eec30b04314f6e33887a6a7b3093c14f53d7849e0b629eac24f0d214f4e0f5831ea7a310842bb53cf86f61c8a9e6c4850d214e4e3649392a7971cbc34d93caa6e71cbc9b953cb875a1e9a868c6bd21a14f261d7872f0f454f1e06186bd05651fc63f88910a78b03d4934d269038d4f0e06186bd20d14f06393933ca77f1a3c14f527f82d605a41c1927ea77b022420f53bb8f8a1c8a9dcc73d08be107a9dbc53f0a7a1cf420f53b5882214ea963d2c705dd412e82581831f7d0a4e1498690a76716ec35c923f031241a29d8c30306e94ebe1c693ad84960dca9d5c6d10d214ea646c886aa74f11a42c653a5876247229d1c5a702d6487a9d0c253070d4e7e22d822f273b4a8c289539b879a1ef29ccc6930e5a1e7a9cbc0a101c14e5604d91a0a72710f427f5391a2921a048f7538f8eaa1b1c3e6538d8d360e9c3d0538ba2e21ef29c4c8cb11921f848a993878f3e19ac3dc53858af61d929c1d1ff0f414e061809326a6ff076c0fb537d81fa0b629bdc3ff087d4cce2d3935126661074238858d02b6150a96ec59b267a143496e891aa6f31e849418370819b096c06682d8a6ef21fc2055375822647729b9c3af0f4d4dc6204888700e14dbe35387390f5d4db6394860291a7234c48146138cc2184a20cc6a90832462a9a7c6a7269d4dae04f80d8a6d31ccc96b84710f1d4d9e39b85890f1d4d963f08904a42711dc90953638e5218fc3b353618fd620f4102535f82b204929aec30306e14d6e04f80e0a6671aa49995359822204929abc7eb26ab2154176535390fe10229a8c5a7083a14ea9a7c7392315491e3549246a69b027c93c534b813e036a9a4c11302d94d1e3a687cca68711f49a15345890645229a1c5a70b2d4d063679256a67f0c0c1bb533d8b364cde34c879ea66b1aa439e9333883a462a486c50d12194cbe126839d0f4e4cb69418372a6471b3492b53098afa4502977c6ad0b5a1eba974c55f0b194b763f185eca4271e5c126839d24254b5e399878ca5971fac42a82eea54f1a642cd9228a52f1a4c3d352918afa1d92947c24d06ed4a1e36687cca4ef03ec06f50d1849223a2280c6870a0141ce839861f21a149d61ff8442a4bf18fc3b249138e62244a90fc31124e946f60d091bca3cf014c97451cf80764c228e4c797243d19b63cb866ca2ff1e5c8bf51c580aa4c8a83fc5f520fd46de9619290a34b01648e4515f808646da8abc0432349451e3cb915e9e5f1e648ab46138bea184a490c0f5254d24563a59276921f016c8e2490d8d6a451a484c5f3250d241e1d392d692031e6c79748ff809e4b2a47ec5f325dd23e602c92dc91ef1e6c94b48f58f2e4a3a479c05723cd239e23691ce91bb02648d143738f360dca301c5f10c05046e01e811a8c4317cc31041ef807e07ba0f8c03f03e107b601f81ec88170104205440980821022206c041081902c601d80b0815b00ec05640af807602ba059c03b016504b6027812c8257013c095412f809e04ba094c04f0251047e01e811e818b013406240c9809a0322063c04d018d032e02680ca840f0144103420980a20822102c05104090836028820c824300f4090420b80a2082a08ec03d023910a602984288857014c215442780a6109a216c05308591ef63cc87bc8c4717cc31148d7922a235a3f8c9210fe1234e49088dc910723d4441483b91ea20ea418c8f510611fee47a87fa90a723d4429480591ea2012455c8f51155223e47a888e8033240400c488d9202239a440c901110120e64808838902f240440b480b9202202a43dc9011119217643d885c908f21ec423489791a6225a410c8d31041207e469881e91d323dc92f48d99212241a42cc90910b1230648488d890e721cc460488790e6221a45ec873117922be43988ae912321cc44848c7918e23a242ac8c710a920f6463883c9067231c419487f921e21fa461c90d118520d648688348e2b23fc38a47f391fa) (q (ReplayFast.packedGroup 6 0x51ee029804f208551e636387d285d31fac42a82e8a8ef022c2c654758eb20f8c3e85473810a1632a38c129002a0812a37c465088951b638b853ea8d719f434384c6a8d31ac49ea5467896614faa32c4510fd947c63af91f0a8c71d7436582170c695186340868f05350d3e25684bb0d210d1e1a7871f068d517e2c687370e9e1c8aa2ec52d0e45516e27680dc8fe74a243f95459a6b2150aa2bc107023951560ed81faa8a7183c0fd406d80da01a403781ed1066203c3fe94518236513e00780aca89701b40348011002a512a19bc33706561c8aa26c33d0e45512e05693f9023951263af8574918b2014462544789d215b421f5445813202eaa21c095018e02bc400c7f7100151066a68d2b0b36356aa1ec11b281204aaa1dc0850a4950d61868036819302540645431812e03e406d47bba2a646543dd542d90ee21d48b791530f75508e390871d06994e763cd92d911d221b449387baa5b31c24388926ba406487e8b8836ea363026c08080ba8f8b08e40fd4515847607e2166c04924d50aee6678c5f0726340a0d4c8d90ecd018e361851b08f206a428286a300c61a4415d86f704861e1428a87c5059a1302219cc51074e3452166c0a1059a10ca615d1050bca43ea3e2c0a1059a03e406c86a3097a0f8c3ee9151050646823d4d2e10c0515ae386836e8a2b0b3405084c7086716b4a1787dc85771b0c28d84790352141403186a30dda1a443e284c50d86146c23c850501f613fc3518331185610cc93a41a980c61a8c28d86c30a2a1bdc15d81a928690aee28d86c30d46145437b806308f2140c2b5877d0ee230ac02d823f08f21a4415d87a9064e46c498c456b8a361b0c35185150dee018c2b58c2b86620cb4980456b847e11e434882bb0ad61ea6044845f05fe09f4262456b88f21f2c3ee8691057615ac3d48c2a8ad7016c3e58479282e243c263856b0bae026c39d83e7243e1c8a28ac2430f0a1f2c3ee873b0a2a14fc6c7c15906d514563c292d88a1f205c094420b843e082a20cc50f00d2145209ec75d0c75018e23c86a30a361b0c2fb85f500c61e14121866908ca50f427f40638832146c35186c30dee018c0ce813c83471aec126891e827b1b0c28d86a308321bdc03185f7065a08fc38e85f50bf611e4281850503461f2c22f91c7098a507c09e876125b104f628d84790d86140c2fb871d0346117c2248505091650c2031c5f7065a11e424584cd2876510428287cb288a04f4262944324ea1f742a2856d0ec250b4027814500c611745fcc4591d89018e2c088bb1172231c455806300ce144c72782231d89018e32680631d8904f62668479065a50eca2085050f96511411f85f50bf6122ca0f813d0ec22fe40288d8f1bd23b1471f80eb029e116401f939c9b1f014422e82230c9a223446388a900c638e46f0814f007e039c3f540638a260194031944697f338ac7278e551ba608a422c80eb0c9a144c46388ac827b17ec2fa823f283e03fc23c94410a0a1f2c02d832d282e122c26687dd1b1e024409e8bf91c56393c72a8dd3007e08a422c804d288d2fe638c823f08f2510428287cb0fba363c07f805b23ae14fc25e9417012204f42fd85f5283e122c266805117f237a47578ec51c7e03ac0208455273b08749ce4bf980a211e4a0b823f00b603fc28287cb0fba363c048845d04462fe26c7c47928452fe611f84790a0a1f2c2fd85f5283e1f74197832d0e32122c266813d02b214fc25e87ad1b1e00f4a238ea71c72387c6f08e8b0306180418e8bf8a88f03d49ce5445847e17d42fd848b1d7e3944766822308b6378c0758513115220e4446864d0ec21f74a21941f1c76074410454438b5a131aa20c71d0bee11e427c80fb058a10cc06c9275012e1312a1dc4792882140a20cc51b0d4611e4361861d0832140c27f81a9287617d4a1e86f7288303ec162936aa87f3ad4728861f1d9950f63e58785048619a423592d9098150ee28d84790d86106428184ff03521a8ca1a86f704861e140d4869101420b3406c9439810a0daaa1ac0fb058a471220cc51b0d4650d420c543790661faaa1ac4790c3a151493a85a7098150c626681a7286224847278ea71c723b146f0814f00a2088c020860101ce50ce3f588c70c9d50c66f18ebf1d5239447668e21009a03ac020822302824e72a16c9211c3d50a60e08bd898d7367c31f8d948f531ea43be87dc8f8b08fc63544198c3a11e4351851b0d8610643e286f70486119433485f528521414a16869101420b34a17c36b07c6021406c542d8a361b0c35187c50dee187420c8465048619a42fa8331064e1f7439c8722a8574d943d154298bea11e43e587dd0e7230ae1988327236230aa3e2c4190a361a8c23c86c30f8a03ec07f8505098e1f2c96cc5ad0fb91f1630e86a30a361b0c3e292d8a84f093415947c588f21f2c3e28505058a10cc93a84c5012e0f8c06c527588be49d2219c23f00b611e4a0b8433012205542ba542591b2249296cc41925b1508e2d691c6a84307440f6541f850e07e296cc7dd047e0dac0ac873b0b5a14fa6c7cdf51b9a37fc701805101d601049ce4d0d9c160c7471f4cdf871a0e645b54cdd99ba0e2c1c983951679337666e8b3b0742313a66ec3ab073e2dfa635c27d283930ae02d931924ea1ea4260441980b6187428d86a308f2505c36183c106a61f6c3ec87850efa) (ReplayFast.packedGroup 6 0x54de233841ea74f0bec12186f489ab13541d987190d5e1ebc3ed87d72a6e4e9c03c80812aaa54940d88c12aaab0704a9bc5f717c62de45c68b9f17b60f1ca9b53a78e324e9c1b58d8f02ba14fa9d3c719038206c46099555026204d409c81250a7e4e9c2a152b18e3a1c849585517808a545aaaac71d0e4217dc2fd834b069a0f7c10c55539c7e382c18c8e80aaa301240228542aa9f248c8b78370aa9b12d429d554b87a221c448055499da605cca8c8e0b2a8f01dc8d35545aa8a37140b78e06aa8b05cc0bb8dacaa7f05cca9f55439d020fdc734553f9bf205cc1fb953eaa8338bc3008e74aa7f469c6fb553d9cfa0fdc732553baa7637140b794f51c0d54ee0bb817329ea36b2a9cc5f50bee343c6718d912a6f17fc91255359172160aa98c15d012208fca985533826e0d32a98c23b053954be196878caa5b0404292552b84320d32956c71d0e3211bc95655298b7a307aa92c1652a492bb62e18d6e891f1c74342868b0bee015c02a805b15da15e42848ac9091e2ad2a93c23b03f554960b09208aa47051c1119486aa431cc4300831eaa3f3a0c1fb8e6caa3b3ae4765854f1c49513617a86f489ab135438c86af289a1f6c3d7551b8e3214faa8cced302e605dc7058dc92a2f043ca89c099241151363d694278d5e47ba516c1af186d13561d98ce7179a352468984d5145a367c2e99508945b16bc2fb8d970e8e0f1c35987c10bff248c8b793f689ab1a2ca8985f71b2e1c74a8a8d9f0d661d1c6a483b31a2651343cd85f51b26339c5788aef07121a1434585ef0d5e28b431e86f50de60b7c17d828502060bd490a8cad049a2404436928b23d224ac15982b10f82030430f94270a1238dc6bb85ff09aa23a2a13c71d0e4217dc38c846126320244099857502ba0d32516c5f71b2e1c74a8a8d9f0d661d1c6a483b31a26513467383890d0a1a342fa85f90d5e509ca8b8421145a119431086690882237c17d916f0df2240427682d71959545e38e95151b3e17dc6cb86af2a2e35dca8c8d85091f16f424755198e3a1a142fa85f70d5e15c423886692a06021c17d85250df1545e342868b0d1a17d42fb900f0a1213fc377846f0a3619a411e829d012e02eaa13c5f71b2e1acc3a386850d161bd476b82df05ea32b4480886d23d24a24a1388fd0182108426b85091aed54563eb925caa271eb42cb550f9a922f34a84c1af186551361e083c3078e32b46cf86cf22954d9e39c87b4944b1b342ed914a867b013c19e8f628fdf1fbc2bf456f863214e60928f50867b01447be8ded00a63ecc19e8631289a014c7d980511efa0cf43168fcb0c6237b438d873d066647847cb8f730a723f04a2e85311f5a54247a8433d80a23df40298fb300ae37b41a2833d06663e5c51285670ade1e547e0873d23c228b47b985391f9528967cb80511efa014c7d992751f5a4d9c39b873d23c23dcc5168fcb0a7218047e08a250a625432516c23714594d9e0298fb324ea3e5c0288f7d2632023c231846526ce3f04a8791e12a0a5446355918aaa1f3f2c7d68f730c322c02516c4650cd114e639e873716021d8c7d68a2d0a72543618c8f50aa1704340924b018ec618045804883910622e2a84c3190c022892a83c4830a0915be2b78722a3bb4774a26550583ae07daa81c73b25dd540607f91a0a0d70abc83554ff86121d741a554fd83f6478411e8634a9f7186c11e918aa9f3169c010871b27461044a7bc54329eb056c8d354f381fe040c26254f18ee21df439154ef8dd21b7434854ed8d8248c2a75c6a129894fce39993f2a9d31afc32a86f2a9cf150425e853ea9cb1d4c1a554d7a7061ee237ed4d702ce2c7a37dc6fd0cfa1bea48ac5f31229538e35091eea9c31b049f554df8f3e4d943b254dd8b961f4aa6dc5d329b32c7ca6bcb5d036e2d52967c7ed259d53563a9918089b311dc26c54d38d5a16b48a854d18e6e504a8e0c5f72381533e49288d90ec953368a9927aa2f31cf48bc54a78d2e0d5c0f594a6a9971fe405654c981de0b9c05694c78fee213a469c76511a61882a62c5a922a1530e901867506dd4c861ab9320a9831d6492e54bf8d82495aa5ec23d03fd52ee235841ea973194c3c854b7884a481c2de892711421362a57c7d523dd4bf697e83f896c72d8ca578b5f0e622d42a57d4af16ca1a9c8f794af0fb62d92a5ac24b06dd52be3978b5096c752bc5b154b3883a2382a58c63d266952be3958b50a95b11f4a55c487083d52a62088402835306a449254a78c0a1d9c331c8d71209198635484c10992462c08086630cc20242a52c5f5264d528e39783970f41528623e84c0a93f0c04a08549d883a150aa4dc66700e60242a4cc65508891dfe3bf87730e45525e1578204822b04543915495812e03e48d080bb28620364265c4790da251a2261c1570ace04ea25fc4cb0d02130a258c4bf09621a42975c0f525d61442a49c865101d081e30f8206a9231aac30a548f81ea209c45481c90a2206042669430a91b03b401d8147024220343fd9267000e02ba41fc891107d522e4098835025208140c082a501b1522601d80f10fbd521e076803b009e041c3f4880928fd5216341868f098d520e0b780b2a9031b8436a8690a8ff05bc08e547d8f1211c4334947d0c3501ae43f880900de01ac08e8121002e07a4206547d8f121a7c334450791222072280c5010a0d)))) (q (q (ReplayFast.packedGroup 6 0x56e61f983f51cb139ce1f983e91ce556de76685e31dad56d604f9208aa27560ca8955b18d1a56c2aced59d1c5e39c418e8df8ab67039c6f055b185421f1414f55af8e3210142a055ad862e052408d55ab827e565e0838128ab27564c75784531d893dc6acb8f711c7d56a618e9420ab4f053c0a38e04ab4b499c406811cab4703e404b80d8ab43011c02182a08f8b17d42fd87c4ab3f16b420f559dab3a37ec18a8df2ab3b0c5c18c8e30ab373a2c2f58e8cab3312e405d55978452088c7155595808200fc71a559388b6115c753559181da03d46e0558fa7ee2f32ac6c7ed0fd21fe4a28c80928a1458e5d5863f175106a635787190352458aaabd5571b7205bc6fd555782e2555aac1c02300ea02eaac0cec50bd63b32abfc7190a8155f6028957b809a374aab0c09701b9556e16b82d507be50c2aabc1751b5954fea9f8e69043e3952a9fc22d0446390aa9cc4632ac1549ea938ebf0bc63b0aa93c5eb0bca3b2aa8dce050bd6380aa85c819025553de700854f1be150e60439438a85b0234047836aa39705040a38e2109aa381283fc68b0b2d3a7609592db0afd2bae092853e95cb469c03b951689ab054ca85448d8ffe0312101c5fb23c207ec045950b284507962fa85f7048619a4046836a835341fc26a876107660e2434686af091a472c0d48ae504062b8c14e81e5047e1eb41b5808d02ba2baa571c5f50bf6549a101d1cb09aa41fc57293f7037a06e40d485f71d3a1eb4ab9951f0a560a141018ce506ae36dc0b78df8840717d42fb85fb04c618fc321864519c62b8c56f87e905f60bd41ab882f043232a471781ef040639129fbc5f50bee2f2c31f8bc89d3b54ec74e81771b861d8c6db4e9d9cfa1d8c7644ae58352472c246907f09aa1abc5728e9d1d020d5c76d8a21143e2dcc3d695189d3b1d8411f8d8f06d602340ae951b0f5a2baeab4958295cb1a342fa85fb053a549caa141a9a396123483f84d507661abc021829105162b945758edb0f5a55243eb81a895d70e2434281e50f5a1bd20f2c7610bea1c643d781e50c7e343c3eb8c6b078e54e20f2c3530bea17dc6888ae715d636446728bcb0e52191c32481b9037a1fac3eb883d1b360f1c9fb8e3d1d3a079419682091ca54fde181817306424fdca06d19510ad2b9634285f72a3e550c3d6953d15ca18fc6728bcb06ae503437b9541011a5602572c5f519c62f24572835702e6545c6fc51cb891a41fc26a85f50bee2e645378a731a8a351c31f957b2a31123683f84d50ec20ecc1c4871d0d0a1a2c2fa85f70d5e18f48e594f70cd20234237846b06d654cc3d686f905160bd4262848d0f9e0f04a168d451992351c67d8d232ab63242a16c71d0d0a1f3ca9f8ba7035e0f8c60c448d891a54fca168cd2aa7f3b1c75884971b9512362fa85f71a8a33246a38cfb1a9a348c64886b307a21232a99c7190a7553de8e587190d5e54cc3d787d729ed54ce3578241011e13543b086850f5a55f437c54f7848208dc121808b09aa17dc31e907f07660e2438e8721035250346648d4719f6353418183490782553c912540da34e50320d4c5f50bee2f2c5e48b7317a22e645c387430e520f1c1ab81a92449472eab784d50ec217dc2fa868b0d1a1c6435784710cd201e404080870116090c11b82410b1a0a742d487af0dd6472c2978125098200ac05d51cb8e32150ca9991caa81b54fca9e507f8d5e503483f86eb23dd41fe38c86af2aae1ebca06957f08da13543b094f70092472c25a958d0b1a022c378907eab1b55fcaab940d29ee11b48e584b500921c6435787af0d161bc4ac685630b2d563683f868d053a08ec2fa958ba3c2508aa7bc7192aae53dcabf5589828204aaaabd57f0d5e13543b086850f5a14ac37a828505f647b434285f50dea0a2c7418e0d1c82555c6e5831902de2dd2ac3c0f325955616029804f1c3955fea0684d52afe023c23784672b071d8438c853b0a821eb46c79574aaff13543b0940d2afa17d42fd87192afe07ecac186f12ad255d46c78540ab071a1434687190d5e1bd414e87ad0a76560625a91caaaff13543b0940d2afa1a1438c86af01160bec37a87ad234e14faabec6af2ace1a342fa85f70e321bacab78669048255a4a81808b053a150405d802b024955ee3d68edaaaf30554abbc71d0bee17e42bb857509d21102abacedb2ae73b3c3b18e82a85b0d5c741540d89aa1d843579573281a1a142fa85f70de61be417d84710cd15036ab984d50ec20ecc1c486850bea17dc35782630f5a5034aba87d70dee0bd416f828b2a7655dc5ef8b9d16ee2e2c5b083c70d760d5c126942d07f155de31f874316ea2e6c5ec8b8916be1acc1e3920322e22402abaced30bd23b12068c0d10a0950362fa85f70dda55bc23886690116086c12182370b1a503473e85e91cf150360a6940d1d82177c7618563284550362f280f50bd23b4471e8e652a7a394cab0803f00a2503475b5573aab21eb4ab8d5710bd617a476455719d82179c75f44d58b521352a99c0b524121c743909532aadf17d42fd823d03f555b62779430aad70bf437c5569aa06472aab3c07d010e0404081907eaacb11c4aac5563918e1faaab0c5f70bf2157c221555f82021be2aaec2a905d125564aa89590121556e35b848caab33b3c2f58ec6aaaf1a142fa85f90de61bd476d82851c82180475895558966) (q (ReplayFast.packedGroup 6 0x571aae4c1412b9158062259600abbb088caee55d180a65742a46c16f2919529e39894a6a633016c98c52fd87164bf2b3dc45d2d7558fe3a0967aa96f177cb1f54878282521aa3ec6b9296d4b66121947c8ce719cc96c53338e7a4ccab58c1492d615ab623396ac816303bc05855f381d657caaf6c4572bd956a610e95a8a397053c8e555138086544aae1c0fb2b854e9e35293a6ab7f0d4cadf547f828e51faa21c0e52885081e111820699bf0e4c66f5419875a50629b1c74326c54f0e2dc93c2ac9b08f4b2655f5847a5af2a29c23d28a5575e23595f489eb120c27a5421843a5082ab3c67f2acd56c633f95b0a88f067caeb49158d6a2452a0fc461288d502e3ae940a8193039406453518472507a97fc73d26a124263a3890891ff04fc47f48fd8e8e23f290ec75725fd23e611988f8909b1b0490e448d81d20bb4246884c96a71bf45a956cf81f25b3a278c09709e1572e07d95ca867b013419e556181f25582512c3e3144951e63aa9478a6f7117c9bd44e388c2138a314c45f0c51474e02391d2adcb1b4406b82dc9f27060c0c38f92adc70f6c8ba4fe582de3f92990c72b26414bf61e192fd2bc94f6617a93d8adc34a2c48e87a2a4bb1d3492e56dfa32a0dbab6ec3db057d5b6e3ed93f2adb319ac338926aadaf0adc33c84e0a53708fc94d56d5820202fab69c73d0c315a6e1c5969a91cb21fc47256d188c213a4222564d88d65932b67c09728621b4406c56cd832e5b2c368936aad97065c9a556c98eb618e20f7c1d103dd5b1e39a8614a63f03ec06e95cb263d18ae11b862b0eda19a2b62c0fd09de5b0e0cf934aad831a0428256bf8da2140ab5ec61103f55aee11796b982a21fb2b5bc6a50ded5ad607f967cad6703ec9b548a581ca025426985e52be62294288544f823a098ca27544ba89601b2b58c319024152f608084b928895266274855f29321632059c6110166098ca5e40b38fee08f43088069089202cc24581fb006a57d2b57c67d0d120a6ab56c049020212d40488029083d5aae4298828ad531d442bc519f8482467ab53c0a7014a1a42b2ac1012ca95a9641281c8ad47040c29256a189de03f4292569f8d8611e4b4ec6a30d215a6e18195e5281a0c829dcd46d0a7e14f49dc8576ad3305a401b48839106102292ec7d924b95a5e1d1835710864d949b15695857a03ec8e2569388ee127ab48c5f90bee1c742b8968f88c21102b46c0e7104e200c0e583cb019551ce8d3853c8e0f1ffc40980c7001e04a216dc08928e50b4e16d868905a519ee38487070cf55a2e658914f1b354d9e3539366ad1324ac3df5677acee1302b43c75f0aed5a161cd8b86ad07482439b83ff0e460c3c01b568192324bc4304567f8b96165a019c02f006605b2b3ec099234159ee39394d6acf335c46d0512b9f7e44cc268912aacef1ac48d084beaceb1afc31956739192454c90356718b9a165aacbc1072b2d515e09f9456acdf15b409d566d8d3e1852b35c7170a8157ee21f95fb088559a604a9668a2f31aa48bc566981ca02bab33c2810d2159960e88204acc70d3c05d56618082114c933565f87fa112c204565d88da0242b2dc1232c1959662318090aadb0694ab6565788c213b421f5655896a02eab29d26710520722accc1012b3104563bd876f02290a8e291841e85330a6434182a2aca30134ad2564f8a8a04b2283c5070855593630886689107220c2bf564bab124ae40e5564982ba5852b23c4710b1959160fb951103f5590e25e80baac8312d4292563f828e061cae4563d8eae1754af3563b889a109ab1cc243012158de0a1822f2c6b04a41b195d390ca206aacbc13f2ba6565ab19c0952c630394063562f8cba58b634f86f4ac57045409d5629838e49941b1562782ba46fab12c33b06861c8a15fc7d9057d588e2668510ac4320940e6561f833e5252ae4c1072b91587604b80f90175586e0cb93eca6170cc498556198a620cdab0bc9c7138a0242b0ac24306d5584e236858cac2302648ab560f80a65192b06c01d004a0242b05c01b00460242b04c44d099e1442afcc19b2bf151463fb9450a927524c0905607893a02bab02c46d09d2157c21f56039152229c40587f70236003c0574111824a1cdc088560180a60ff49b855ff848619a2afec1872b1157ee36486348137026c04e8690abf3158c9f655f7807a0734412882710121fb4004811cabeb184420f55f389a6062c06355f1855e0312a82c2312a09569601e95a4abdf00f40a584592b4957b61fe861f085157ae0ce936aaad71a94ab555e98e761eca9f6c15727d913c607c91a089cf139c2788690abcf1b343e955e587160f0c48055e38e4e1e82991c5d5264513d62e88596858f13d427d8690857b0af4163869084ef066c9f640b184d202c2137c26f0ce209daaf0c4650c5a465a95dc1c9257615fa307c60f23c1577e0ab85630275577602884510c3e1fac41e8208a7fb00fc0a2804f08ba4ff2aedc21d03a207c2aecc24304761852aebc4f9269557562c387370a81574ea04811caba3223c9338005084d573e29295cd8d461322ae5c0a1057a0372ae4c1732b8f07248ef811cab8b117c27c937aa33f040c8cf55c38582086401680dcab83010422a9266963f2cdc59183d1163d56fe73983ed1d0d56f614d82a101fe02eaaddc54f1c4d56e6adc8e5b07ee39c2a41c0ed2905) (ReplayFast.packedGroup 6 0x11bc292584789065bca42bc857064161163cd824b2e7d610e23e85ab2ce15cfe23b973eb0830f54901583f8d720f4c2e1954f0f8160f61e994b4b0770c0c3a0926b87a21aec126926ab0731744b88538b87a621e42e0938ab06f5a9c0b6583587a6553c901583381820b7246ad19511a960c6a6e86872cfd60beb798c72b05b062c7cc48eb8d7a11dc475582ba57204bac14c689053d462e34f918ab04f1a9414e56ffadfa5bfc2cb5825a2a64654a6158238d72170c3dc5821a2de0dd2c0fc6a5053d5d8e2f99762b03b18fc9f246258d6618924c8c39b04961a6c4c8532da65a1e8ac0dc24d06e9606623e967e9f430f3c0618fa0adc30e5cb7047f186061fc4a5155c38466570ac0bc3cf2d7960563af81390b9a15d2c09c5cb2e9550d61859434945b28b45e85811a8c259fac04d7c330122e1ac07c3c722d96036352974b07c2093c17a92950b9e174ca18829eb01759fc3439256b0130e445e75807a20e444c3b190c2b00b5b54b9786f8b0071d5cb3f868b09125dbac00c6a10fae1eba797c3570e823cbabffc6c10fa55ff62bc8463232d42f684883f721795fee8b893aea73b1ae423b939caff3174cba557f785c232c2bfac6cf29b9579e2e795e6a9bb1d5ca6e570982a65c22bf9c3cb2fc55fc635087b4afdf035c16957ed87be32babf5c3df2ded5f0e1d4838f1a2910cebe18432afd3093c35282f52e355ed6bda8ce907422f3abf3c6c32fcb146c37b47158f321c52809c0d720255f8e35d9202afc30f7cb854c6b98d6366abc6c75d260154a628d978d2e8d2bb657685c12a512bb65768c26af9f1aecbe757df8bea1ce48c057dd86120f5c92592c324115f6e1d487a2afb32f3c9cc8bc8afaf5eecbeac3a9170d46d636291b49e5f0e7c797467790d619da38ac6730e2a23ec9458677924a530a339c6770ce55f4e1e58c86afa306ac04f80dcaf9f1ae465156e1adc22402be6c18b1f3d5f2ebe58ce9073e31cabe5c3a3074e3122a07c6bb07960ea4a079202a4971b1492557c98d360e9cb7356f38d8a5bcabe3c3c7078632c2be2c23305fd5f0e1c8838d18e55f060b5816924115efe36791b4a50f173c94357bda02a05bc7a157bb87160e3c5b957b986ae5a6a92bc5cb24ad5ede3ac83e326095ed61d497b387462dca940c5d325015ec61be8690ae23146cb8857af8ca21bdabd6d5e517ed5eae1e183c517e13efe06185bf1f7d5ea61e28372ae8f1a8c28d9746af4f146c23c84c4af4b1a646b057a387c617648a550a78bd2429a1f2c3e50bb6579abd0c6c70c654f5635781a927a95e7e1f1834891e323c4b4957998eae1b3cbcc579d8e721a9c30d57998bb25e62bcdc6cf2f330f943e9579787862fcabcad2790426483a900c2590d8a0bd4900931507ae0b540b581690426482490796f2af2711f4263449f912a127abacc69b271a0b84124975912315e4632894629ad718fc6b5485d90ba2472bc7c71d06120f640b192c302be4822bc6c4f10a055e2e04d80bcaf1308b4b295085aeea4212bc3cbeb035e2d3abc2cf6d2cd15e0e22d87ecaf031d3c319577f8e361c7c3c8577d88ee23a2909c6990d7a484abbdc63d28c55de602c805b0c7520ee102883b10315dde0478218a78f0f249e3577587da4272bb9d2bd03915c561ed9714aee30f048a544db8182136abb7d1e302d95db62419248a7e30f7c9f8576b878609341b95769871e092cba183ef275d5d9e0558f26aecb17cc35a88e8aec71ad447546d18da2120c348532187164c82bb0c21706915d7e3ae821706993fc60b78ff0aebb0cb416c575b8e1a0c82bacc84504e55d5e28584c0aeab0804b72575384020d4c1a457518d8e1d5431a574f8d021a3c150574d808e010c14c574b8d9e0f848a55749871e0e345a64f8183163e02ba3c479098d46ce35191b2ae8b0e248b3574381561a74139574188ee129a7facff502de3c9ab9fc69d11d15cf611f82feae7750e41a5502da05a40d40c58f56a05b061c0c18f9c9f273e4c816818b1ea92fee1d08bfaae730214af54f5383163d4ab9bc6cd24615cd65ec81af18713bde0b881751ded5cce04d80ba9dd705c40ba8eeaae6356f404c82a0ae5f03fc05f572d8cfa1a1c260572b9f36060c819516787ae459ab94c071115e1442799cf3302e605dc77757278c7a078c30a572580b610ec01b5723846a0862b90c6cf24615c7e080967ca7e31d749f8571d814e0264263571b853e58749eb571980ae01540d5527985aa49e416e571782ba0d1a90bd21704315c568ba8689229553ee30d94fb03ed5c4e1e685c124a949263689248ae2311e4351901309e2131ab87c6a50df15c360aa813aae17085c3ae9463069218f41a98766ae13043409d570788fa1a8c93f5705908624448ca91530e5a1a4c9bc83730e1a19d490157038d261cb43025701890649fab7fc489006d5bf62438596a40b11f490256fb871607aca5a940d26415be61cf82e104924612b71d3eb0d125b8ab7bc6c5049e0bd435282d523c20a6ab6fc9110cea5b7ab7ac25322e95bce12786a50d215bc6232843ea47b1a94241923caddf00b412895bcaddb02ac1d58f02add7026405e56e9908e2472b73d38324055af6a51928327c15aee181839506e152d61818393296957de0a395f6a9371994a4d46618e6a1982a2fc5f728bd220e22a8882ad1b0624b4655c7828e))) (q (ReplayFast.packedGroup 6 0x10ee6a488791b3a509c21d54c38606530a43ccbcd19ce543c6898d490722246c4218d930bea10ec43795e52ebe32b48da8d64887724a448d8c7110f265446568ce7087645dcca7487998e221bca878d13071a21e4bb58cac90f321bca878d1312522bbc90c8d9f078e4894c9f8d9706021c34a3192030d7235dc5e68879026304c4619443baa1e344c1e3843b31fe48949018d970d72453ca318d770dd610f46c285c12eda30caca8d50f1a260e34494886f12360f0cc4f87050e1a4e34bf9994f9b3a1f5c6cf594d878e15aaca5c63b0c6a1004b78585986064f841cb872f30b13f3611e81f89e933f340c18f48b29316846b259479f32060c8185945a06e060c7cf4f8d9f1a060c81359438e76504aca0c4150a854e0e9c198ffa47e1efc3de927b1aee1aec3a48d97195a49046c258558d6a47e2c22c73d23c55d7e2d0869926e5543e0b3950ea63b2f340d78d488cf71aec1e587c0887710ec3a48d850e8e365c9208d770d721b2ca3185f70f6e092c3868d490fba19441e386a1327e364c348928b0d2e11d433d443b8e8e365c3a48d850e7e1c3437f8af115de1a24c228cad28c6453c10b825704b618f421d9855286a04dcbaf8ce706a60e4c328931d1b25611634787471b2e1d246c2870d0e121bfc1e886bb327e21b4945892b0f7e16bcc7f8d770b8661144c88c331aca610c6ce593f84960dbc1c68d488e271c4c38186750cd629941b7470b8e261c2c381839130c70f1cb6fd6d930c65b7c3d0593d878a3522c4ed89d17220ea468e41318eba1b24bbc821707be035cbb693f105a604c48cf593ba5060dd2030d283313d0066405801900c2046ab6bc6bd018616e4b6b59399f2e060c81759379816070459552618d824982c9ac63f122964ce1cd88f72506210a469c745084a1ad4469593187b65ffac97c39d26f14a463a29290b25b119422046218d6e18829ecc6a527b164ae1ce8ba2ad471bccb5186f4b2531a3c26059278fba62d2be2d0a30c02415a7f8c0fb05825f12790cff11e41649631f88fc91a718fc46951fb8d7e4c04c5f820123f5610635d9840b2471b0c27f592184ea03bc138591f844e5c0abf0c7250e365f82c8ec43709fd4996932835ea7bf0f2c9ef591b8b764f8ac8cc7491785645e8ff87beb22b0f3c1b9591387a21efac88c39d179941e68498f9b055241e2c87c0ff2889502e1e98372a72710f4c389393281604dc242590d8e925fca2b5c7bf0f7a19d42b5579b8ba65e6ac85c6690df5642649393e2b20f0b8413756af8d4a5abc37c50e3a1c64172c82c83110c5640e1e38d48ae0b0f1cb8252138b42484a9edd16f0fc24f6c1b9575387225dac94195e28c47245c46c891925121d0c392871b0e2e188cba98766b2031b148d958ffa7ce1bac9c957618e361c5cbb058fd886e15e28fdc2df23f563ee351924ab1f3108410086248c271cd4360874d0c25558eab1864cb1ef027c9a458f589fe63ce2318442b1e3084c12b82d4a51b101429d51eba6ae08ac11687668c271a7c32e962f23d6184c379928d0f1963be9fc9456b1db0d5c1fc58eb879a63a62e1923eac7311bcb1c50539f92060c82958e786ae1cac3b358e58906628ac71c4830ba24522c70c5d32685637e3eb97b6b1bb1d4c3c858db8ba623461f188d0b1b31f64bdb4d118e821ee25c5cb8b1a2133fe08c832497172e2c0e08cfeb1af17349a158d58d825e8ac69c73d0c2963461ef81aab19f1bdc37d86a10fb963361e68b90a8e3205c41c9470b197025406258c985165ad2c63c05124cd631639987aeb18711a4024805501f64a6a96ac16f25a963061d99242a1970fbc86558bf8d4662f63ee86f4b17711e428d84c0b1734d0c2fa933323b24bfac5bc57d25b962d628d86c324c14eae12c93aa894b19e425252e1ae064b849cc58b3919e17b2c25c6c5049e0bd4c25586d8d8a093c17a986d053d62c674e80030fdd62be1c7838d169d612ec2582d6b15b041cad258ab872e0e44668584f85f6613ac0ec69730395d261c89748a9f300a4a7c57af8d3e5ebac37c74930dd18963a38624af4f1a8cbd3576d8ba25db29f2c69727c95a0e02d9682a63b1a5c9f281eb263962a635186f4b14f051cad258a588da1492bd0c7552f41185e3288616b147035c8cd48f188ee23c2c50c50d2d2550f6083943cb13f09341b7589d871e0e445f258718eb661c2c4dd1490d024542c4cc2f52d6d625e31e850b2d6d62561c5831eb12711741745891871e0e2c5bd588f87fe107aa88c73d2a21623631e944d8d4a1b14a26588b8d86140ac44c6b92e7d531ea6382e689b3143426c57af8d7e5ebac43c6990d262ea2c42c73d266a107431e93850a754f3636193cc9d3b051474e5883ac3a1412c40c099006d61fe0eb95f4aefb1a64bbe587d883e150ac2cd85910d561ee46c8676b0f311a42a1571b849e5c6ac3bc7290d2a1812c3ac24f0d8a0bd416a58738aea1d6c314515f8136457a8b0c5b722c161c621e8578b0df1ae42de87c0b0db587416b586b84f20a2434858698d7e18dac33c0c30b863e92c32c39d1731618eb6c96e6b0c3165493f585f8d7e1d6c3288632a4c74d6c931585d8d4a1bd2c2dc36f25061e9ac2cc859063d615e628917719796156b92863ab0a708fc8eb58518092010c264484d8e2e2132c27c23b2d5e4e9ac26c03102d9612eb0e829cb093) (q (ReplayFast.packedGroup 6 0x17b424988c9299a2e2a466c6c300b6015423c926c8c73293452485af0af6265c31c8a57208a1c0c37f85872942291452985ed119a232445891530ab6481c2128a0c94a729242cd8a528c7329344cb8735149216bc02d80590af61a9c2c38a4529424f6c2cc87af0f061dbc3ea93350c72296c51e8b8b28fb11dca3e53dba7b617b2a50c50d14a54f6e4649153240e52bc52d5045932e293452485af0af64b74529d4b31479283652d93db1715265e52989970e5628324cbc07700f61634524904514b61764a2c8996a08b29345298a490b5e15ec3a08d11124a24a446c87e30eca18f499a8a3d22c216744ad4a4d8b5e016c02c857b149a52848228a5729561f5c37587db14b661a45298b8b0e521d04688863f299d52ae8228a57099a01ec03a94a12a061492822ca4d0e5a16bc02d80590af6411452d95092956294c3a08d11124a23643b2863d0c7e5b245c554ab949a0164a55550980f6293403b80590b1a52ae24995091715411602d805500ae4f6c5c594ab0fb2161c52284251f6641142e98183132d52ae03b807b0b961632a50ca4d149216bc2bd942714ae1cb4a508a532956245c48888d922a6344452d93db1716497e3a1925e9a231ae468854aba9562932a50ca4d284e295c02c8493171654243ec872d149216bc2bd92dd147a4984351863d2942237c48a858714895286349872d11ae1f843019399080a1664a505509949216bc52d927b12461f84a55d3990b3e256aa13d4e3284e265c5249459836e28e2a13c5cd00ee01ec3ed858ca7b71b1c3aa9778a75b13447ae5233a49248ca9c1d2491a92628a98ec6cb042e652c9ea5211adfa46628fdc6552f0109ce1d3869b07965f8c1708249124e248c42287e104e605dc3d251f98e6653528afc6ab03e65bba836c05700b615e26cfc75f06161c8a6cec2ab20d9365e05d80bf0d4a026a6bbc3f507de43c26b2c05b2cb1344e347868330a1339e23c84b507fe140a656c6af0f6931c61cc93ac98670804c194bcd82aa09da578c92322de249442c8927108a4bc434b824b06060e4ca5a873103d64f94138831f32420c8c1e3860908ae08b443347e7abca1f9cb7c4aef8d76247a315c3d30c55228e491870527b5225e1bc834a8e235334488462b873a45b226dc34903320d3221dc16f1e3d07d6366850882631c440fa847d026236742d588a31b3e2f34a878d130b2e339c2d78303072a0dc4945892b31fd07d6a878d1319ce0c0c5e6839503ea0dbc945892b0262367463881a91aca228c6cf8af115de1cec2d484db31fe30cc2d798e322925bf46bb8489273a5b6439f94350e4507d667381311b3a31c40d486a11aca228c6cf8bcd0876225ca878d1315e22bbc12386710cea19e41268cad0d8a4f5417a86d11aee1cec8f785a903ea612c14e820122be022404281010dee18f431597af1b2e489490589088c5752ac315945883eb16a439d86c527aa122424382f503ea4784c3a82d723f2633c0ce9284a3f308f4aeb81fb0a8614ec018815b024907d62d486a123de1cec0f981f5006e47e437b95f50a86048c8d351f983c60e54181850b0dd659142029693094605f41b8886b2516216449583230dfe480a6c9c8590ced31c66b288a31b3e2f34a878d1318e2092c1cc869d273a35dc98e8c330262638c6ce4d4988c2110a451c1311b3a21be3eb94e28d9f1d64a8a45f386061cbcc2d4131aa1e344c4378c710d3617cc6568131114630ca098d8db026117ce09886cf250204c490c950f1a262f344378c7104961a6c6c992891a9217ca6c9c39d10da24641ba8d858e0a1e826a4c86f18e21a6ca878d13049604c45e6839d07821f2c6a483728be704c436785f322953526945891d268665243d245f382625fd46c2950f1a2621bc638824b0f361f0c2e78d7723f247ec6cb85f30d6a2454b9f863d1aca4cd46c999330e231c446a451fb82625fd4367950f0c6a18ec2328033087d47e61008a65042e365a532c74b30a921be0988bcd2a1e344c1ce886f23f635942d087a512322444944919514ca32b4bfc8c33327a0dcc1b898132e960f8433a870d30ea36142e78201042e35dc8fc8d9694cb04c453298db186547ee09886c1026248448fd8caca42335240988bcd2f7e1c74bcd9508a3f7509c532c86f2a1e344c451d81719cd21be34c8d650b4e1a646b2847d0d26364c098967f26651c46a878d13078a0f1c1e18c3310de367a387c5d52e951c062f886932422210a337ca6506e919b638787010e121c4433644a9849a6452250c4a90cde1282389c5f70bea19a226dd50f1a260f4cc7f85c30b8235dc8be8d848263339ca878d13026219c43358d9f1a920e441e3870b0d26364c34c8d650f3a0c0c397871506de1cfc3a3886d1b2e47a4bc8865123f632b2098d50f1a2664446cf950f1a26640c6cf84db0d7235dc3598d970d7632b4a878d130e262bbcbc894632482364c6c2872d0e924e0c38a85c1060204c226dcd9f0f3a543c689891f048e19e4126824b195a31c435282f5327e24446cf915324061d246c292251b2e1b1421d88a30fba1be4285914f042e490421082d709b635dac9fd50f1a26528c673521f878e247e48f993f0e0a487ac9fd2030dfe247ac7cd8a331f25b92a13d281186521e61e296ba90df5fe4656443b99ce3524a878d13179a21e46ce886f08761f5c6cf83c72d75) (ReplayFast.packedGroup 6 0x47a43f5827125ee20ccaed4cf185be17dc2fa8da30e861c9c5848b050e3a1c8417d82f7046631dc65983490d360e9c9c6975904921adc1e08919122e21148f488d901da09c497b876922b2576c1ae9436987b1824cad85f50bee1a4c9688c3d1b522c5c6c683892bc624644228d6d05f60bdc63d8cb52df233c26b6c5f7187a36a431e86091ada4b44cad92b132be35fc342867f0fba1bccc7f95730206054cb2e4d8d8bea17dc6788357074639c26bfc5f70bea614458b8ea30fba3a5a68dc28b314530f631f81310c124b44caf995b0bee1f7458b8d1b036e30f268dc63d0cfe1a14379863f0bee35b42fa85f92f1e04e468d8d8d07223a5cc288e410c023ac4233841f24ea146c75e84251afd35b6587863f162935ae6b58d6ca88309a46de52d18c7a2c2e33f86853179182631e86850cfe182437a8b0b0fb9395e1d692d098f731ec31f8c7896172c2c31e867f0d0a182437a86f732b61a3457187871cae3344998884322ee0e2414d8c60a6632a4454682a31a9a3344571869306a61a3433f8919112a2c446309567053a400c054851d0a4234dca2091911a552c4648b88590e5a1c641d681eb1621395e31e867f0d0a182437b93311cae519e02482a2a6632be40e0898a9caf18f433f86850c121bd43c387192372150267fc71919db166429d4b1199fe1502585c63d0cfe1a1430486f50dee656c2fa8b0716162c443c38d4f19da0a8e2fa85f908ce0a8c8014ced8bea33b439783a3160e0d4c38c85410a7604642cc87a3122e2164190830332c92c4631e867f0d0a62f4304c60932b64cc472b85f7162e2c4431e867f0d0a1bcca3395791d2d519e081823f0bea17e438c98511b1e39043008eb10092119c20f929b28cd55e62fa85f71d470ea4a574e578c7a19fc34293310de6182411f85f50bee17ec5828b091b46369432186452af23af430f8e57065a0ccc10c82c11d4638a46f6818f1b1e3834083813f025220640739266aaf317d45858b07020608fc38e87210bee1c64230929f253655e498c53318c121f7261cc5f5160e0b7c17c82fd196631dc9c683a7123a1f941fc83c307923464bc78c38962f355431f8d5896232c4431f8b168c130b7c1a9995b0cfe1c6499886090092011403998ab8f0e1502998c71d0e4217d45488a3516164b0c1d183c119834cc4421460995c618f43b082df06a6656c2fa99610f0e1bc430482f51982353c6768cb325fa6592660d95b0ec218f457199610f0e1bc430482f506a662ac660978f145b543c5164cc185ea0b7c6608ceb1a2e4bf46584cc1b2d633041d19966b2d70e44cb3c3b92b3562ae3498cd1193665ac68298ab32ce528acb5cd4d2f1e305ccb4c1b11745659e488919525ab0c0cc0d460985be0d4ccb386930e5a4b546688c61075a18248bb52d58e5a4b549c688430746313296ad96919d631341d392d4b2d31cb434983a30c1231d496ac3bf2b35182648b88591232211497881eb1c7638e4304826f063e0c942f5830525a9659e2fa8d4f1b2a33b41d197352b365e3c1db59659a325e3cb9a56e9a71a5ba4b7c59639746543c5e859618d0a19fc37992ad0206400acafc71d0e4217dc2fd834b11f2508ac51c68d0cfe0a7417a82fb31456576346867f053a0bd417d9214b2b736846ad81c117c9656671f82691b91655e5a781eb17b1369e6d381eb18f9655601f8227259d035606a8504b2a705c40bc8e0b0a563b4aca8ceb31d4a125c6df594f9b5e387c24b8e1aa51b1664946594b81f20242ca4c303072e0c7ac9fd93319a164f61ef8ea0b26707ac71f592d9c8239b41348dcab22b390474183191c19644611b9214b20717dc2fc992ca58b39a40298e810bee550c0a680f31aaa4b146a154298bea353c6ca85f5285163fe2fa85f71db639047418e0d063233c2b2cc7210e3a0d241bc809f09b659641f358a38e3a1c842fb85fb04320d2426d83e6b0ab1c7439082c505820d22c28c5f50bf60a14c19c23903f15fd60f58e4090b70c0c398824b03d6461442d831eaf0338f43008eaaae7f11a429f56ef828e03b43f692670ff2203405696d9801e51fab60c64123c95a4e0c48de92b6b044cada56739bd23a841578e54acb31a14346820f05ad543e0db81c1166d503e2fa940eaa1311bc38954cd8b4e11f435184c10992148cb3e4cf199e233b431f8ceea95f2f8c5ec863f17bd52ae34186890de95286076814702de071a90dc6c52435509e0b981771df1503e39e9412a53b11b494e4625a4f6482c31253db8e4e503a936c69b2bc544e689f85eb2271493e01a82150881461e33e96c0a2d3372c0b78e0ca2770efc8b35135875a0ec44aa512f93120ec458c512d87b245a4927823500fe0dac02280492ba944a62f485e7226941161c887a4989f50d48c3489f921a227c48a4a578cca199c0484a5382da00b4b7f4a4d989e02ac5bf4a45a26e3f0c268912c941b3eec26b91288c7318e452448c9a27644bc2688fc88c73232452b863900ee01ec506858d147b1f6c9c84a0d8c721d7c83648c98c72016c02b9235141a296c31c807700f615ec522858d0b664d0c51e859b149a290424188c8949b59cc8b04a0d8c72265a0fac48303e9265e03b807b24ba16343ab906c8c73509c52b8639148216bc03b807b0af6172424185cf0b1a296c46688c99492016c02c8055147a166c36185030a16))))) (q (q (q (ReplayFast.packedGroup 6 0x3b6a2f9cb0b141217cc44b85f50bee1c641218669188211c42a08b1b2a2d2c2e5048b1b0be6225c342867f16161e145f580ff2abd2c2e504889719e60da41b38ae30be6182434285f50cfe1c645858d0d1d26632437b86f52d5a62aa585ca091636545c2f94a098be62b942f988970d0a17d42fc8a091616310462a8cb3083e320c11f98be99671a1433f84670dee0a2c20b972e9907225c5048b0b188231541c485f300860d4c38e86850e4217d42fc8719083e539cc5f815d05be03fc94d929f19820f049614c418bea17dc1218c40961728242f988970bea17e438c836706d25ab458598c918aa11ac3c48c7da9ce107a585c6850cfe1bdc3c286f8941317cc44b86850cfe1c645048c5516166324c5586f49617282462a85f331922c2a62ac6091d260e8c1d48b7c9413225c5048bf38f1255fa504c897048631522f9ca090be62fca62ac5f50bee1c649628668989b36e474484971d153106235866897e7225c304868d0cfe2b8c0f2930d076e2fcc68e45f39412225c30485f50cfe2b8c1b383690be6310413183b71a3a0e9c7498e310cca2fac94f81eb1469310650488970cfe1a3457186090be64c3444b86090cfe27a41db8c7d17d62fce4838e928be70d4c346867f190617cc14e83b718fa241c5f945f38bea0be417e83b7188231dc63e8c4d18aa0f0c1268693120e17ccc2c8db902ee655a641c263076e34741d38bf39d261e1474b4a09912e1824751949b112e282403e978f15c62fcc17e978697e71a3433f829d2f0d2826751889706a618242fa85f717e6098cb9e8a09196a0b846418cb2996b17d42fb85fb1cd236d412199111f9a19a4232846b08e200ec0768e431c5a11242378e5f1cba398c028821d1cc20ff40a787e9092e4d4a641c697197232d465b83a71a35282644b82632e7a18242fa8ae306d259cc5038a091966320c52b9932ace7225c1b483670c1217d417096731cd2199494f5673912e182433f931305c228d45f58e68a937098c2fa83bf2372555c5ec86fd26262df25f9cbf31312070457b4bf3af1e5e1c7518bf306f256c25f9d78f112e182438e868d0e4219fc961936b15c60a74cae823f06a20554048926f0cca3a84b39969317e53a8e44b868d0cfe3a8c9b2978f2f0e0bd4571829ca6cb4c544f34ea384c644ea68dd5e326ca4d8a5f5c3690f0a526a44bcbeb1a363a8c346867f112e597614e83be912f346c5f58ea300864ac438e87210bf617e404c80370772044c44b56598e865a5aab9c23704312306460891722ed3a8e2fa95b91a9e3a8c6ad4d1b97d61824caf8d1b2ae5369e6d383f31d021bb4741557389aa56746688b7d19e60ea46d34d1b97d61c7439083bf051665741a48d1b07b2658cab99579982e543c61b5573835e06c46a6556388e21c4a68dc3bf17d6346a6d3ce930dda3a5a68ec5f51ab631f46798d1d071a369c71855418112021c38954379cca38f41348dc4a853396471782691b6d4b46113822b1c592fae5f587c52ade2c2a962c4710a812fae38e871917d655bc3c84beb97d64ac4342867f258a1bdccaf81570b1236a2962c04725621c7434285f50cfe17ec38c86650cce3f343c1956b0df20244959d06732bd2fae5f58e2b8e3a1c643c886eb0f1d2fae304846d0ec21c7439085f70e3255bc740878d0de2550c7348a8b0456161c96293191d752c1611580f305dd18263048b0528522fac715871d0c7a1c643c8846d0f1a1bc439085f50bee17ec0fd81fd23c2086c131834d1b1a4acc6aa8a8f15161904968814d2b0e50da959c047256656e2a1bce5f0c3e390a968ce450c3e39da959c71d0e420d3495885fb0bf2596408980369d471a3433f829b1d4538ae38e863d0c121c645828beb0f1a1bc4a1492b132b61a3433f8e2b2566545c14e52b3877e3a8eadc8cd11caf395c6304e2b8e3a1c6431e8609160a1e345f586f128521e443b085f71c56149caca9541045e053474683f701e6355454796c09d1b38b43008e5c9c571c7431e86090e322c143c68beb0de23a346688e2b2b713a36304959d1c571c7431e86090e322c143c88beb08da1e34378868d0bea19fc2fc83bf053a35b46bfc4b5083d35b638c854297d7656ca14872d160a1c7438c863d0c121e443b092b10d0a1a2c2fa867f0bf21bdccaf81571afe36346d48d6d009214bc20f8527098e02a407f809105f60bdc1198e2b1d1a3a8c6308c4d2b3a0edc0db978f17d54a8675b85e91d653a8e39681eb19a2320c1d397589d1b353463a97cb2eb232c2715c5f71c7238dc71e8e2b0c3e17a46cd4da98bea17ec0238239254207e26b6c6850cfe18f437b92b10d1617dc2fd8d6d0466086417a82f930aa0244b5f8a33282e2bdc4f38ac303d62ab42868e389adb550431e95931ad936362fb85f90ace110a6bfc71d0c7a182438c8b050b121e426b6c22f2b2a053467880511ada38e471b80f50c3e558a6b6c60103a23a9c75280f52bb933c671586011c9530f634c859b0f492c1631e8b05161530e674687631ce12c1630485f5187a369431e8b050fba55d2582c5f5187a36942fb863d0c12353ccaf8da30c8a190ccad871d0e4215ec0ab8cf118724a7c17c82fd18ee0e9c90a92b3160930e6342867f08da1f743794b058bee17d46d18cb30d6e353c16f872716122c1463b82ff0d364e3412480e3187224641ae8357108a) (q (ReplayFast.packedGroup 6 0x7e43b0871d0f1e18240ab8cd114ae07ac07185231c6a38bc695840725a24b32304c5f305461c7431e81a918c217d46a787210696508c1e0991107ae341466893e511aa52d2302c1c30cca18f42fa85f31a9e0a8c0d48c610d2e2a3454887190fb619fc3d883890e3a334458d8a5720064aca2f9c5fb0bea0a8c0d481c30e321f6c80081f90cfe1c74342868b0be61814958995f26d21e343c781571b1a55a4377885b14ae53cc07f80fb05f2140c15187db0e3a4da4ab487190f1e36342fd85f5035240040fc85f70c12368c6be8d6932a210943ca8d8a8c131c7438c878d0c7a17dc3048a3519de335466c9951084a1e5467046098f2a182251ad31303d6315464f485b8d1617d433f8043160e279c519941703d6315455646058be60a8c0d481c30e321f6c800867f0e3a1a14345836917e61bcc95681032c16583417f8c650c0a5f740e089888c0b0da415187db0cfe1a1437992ad0bea1c648008103253e18141a982df0f620e2451a996114b2216c5194a35946a216c52d4c6585461f6c57b8af932c12fce0e18369234e0a8c0e187db0cca55a45f949e9ac164682302c2a30fb606a44f389e932c21bbc3c4955918e917ce15181c30fb619fc34286f50c7a1be42fa81a90e321ec42f9807d01fa0ed4bc7921b2a1e31d46ca8ceb262632c22f9c1c305461f6c33f86850dea199438c90012a3e0da4b06935f05461f6c33f86850dea1994ab48bf32a3d070e2f98c65162e0a8c2f98c65038618140d48b4f17a2319c3758e6905c20fbca87993d16cd319e15181a913122f44342867f0dee319cab887ad2b3662bc5c8978f2a1d319e38e87210bea17dc23895ff0e26022c11b950f256a1632632c60518ca1bc43768ec50546070c2f981a9169e2f444c4950f0bd25e3c7698b910f5a0e347494c65838618145e88edb0dde55945844a0988e22c22304c5f718f231946368c67084a65420e1c6050be60a8c3048b17038639a40e083f515ee2be450441c38be6070c3048b17054606a42fa85fb1f9a31acadc87ad2a7a07040bb8c752cfa36d41fb942898d717cc0e18609162e1bac15181a90bea17ec7e685f70e32310496c81c103521c6463a853b0b5a0e943d680bf189a359a58bc6850cfe1bd437c951f112f090ca8446098c0a182437886ef1db5182630285f3054606a4342867f112e2c2437981c115ee2be43044b0984821c4a44bc5f30c0a0a8c0d486850cfe225c37984712ab231d4a81972f1ace02ac6e54897810601ec15181a90dda0704304d51918ea1eb41d28e928c0b17dc2fa94af0be607042fa85f718d517be2fa85fb3065070e2f982a303521a142f785f50cfe17dc2fd85f90112021c03e80e303f219a430286090dee0404291851f083e565444b8b091b4631dc6d28d951ad235f43218645036e070c34e86b508ee5cd4933978f103234643cd824b11da22744868d8b025e04e46d78e1304d2383a44bc5f50bf2022420f85fb0352021c0fc85f718f635ac74688971b6202aca5748978c025102304c0890bee17d404386690bf60a8c0d481f90d0a1a2c33f80ff02061bcc3048c7b112e53cc6b58b172f021eb462a86011b7a09b47444c559c7236c424b8e34962f2c4430084951c712c466de84991d4d225e34585f50cfe17e4acf84c7083d18262fa85f71b2a0704a574605811217dc2fa80870cd217ec15181a903f238fc03a807d0be61a1433f860501fe040c6e486f30c1231d41368e930f5a54645e84609811217dc2fa80870cd23b142fd81a903f20704ac085e91da61eb42958e931a1a2df2302c0890bee17d404386690be60a8c0d486850cfe1bdc734860918ea07045a745f3854606a42fa85fb1ab217dc6a78b170be618147e68c61112e35345888cd103d638e42f58e3a96230a8c2f985f51ab217dc6a78b170c0a1c74345872108e257fc389808b046e16341a685632291225e15181a90bea17ec6ac85f71a9e2c5c2f986051f9a318437597f519a118162fb8d550e8617d46a78729054606a463086970d0a19fc37b8e690dea182444b857b0eca242c978860504d259f46e44897854606a46a685f50bf63b342be8d43112e38fc0fc808f2aee2e8c09c81b1182d225e0d48c610c121c6413382691d2637243d6954d017d18262fa85fb010e04040fc99588be717cc2fb85f51a9e2c5c15181a918c219fc38c88970c120a8c5468a911746654c504d5190f5a3a4a44bc5f30bee17d46a78b17112e1bc4ac08d4c912f17cc2fb85f51a9e2c5c15181a918c219fc38c86098f626144c9f45f38bea17dc12086692a121bb423895591a990a8e2fa85f70e32225c5048243054619a46208d8f25890a8e58883890be6356c2fa8d4f0d262a345488a09112e1824342867f06d2295c3c4878519a22c6c37c82a32ace4cc462a8c6096370b7c17e82f918c2326c0f593e504924c42588c5f3151a356c54885f51a9e282444b8b1b15c60da452b8cd116220bf472b4b118be6225c58d8cd114121e143c48a8d15222b8c6ad85f51a9e0d4c342868d0cfe1be414d82a318c22c4462accff27952c6e2f98d5b0bea353c39686930bee355444b8a0904860d4c38c8d590cd231042389363120a1f84676879e941317cc44b8ba3151a18245048e0b0d0a19fc5718cd11a1a5524749816f1b926324585d4bd0ded28268dc88968be72c2c3ee85f30c12) (ReplayFast.packedGroup 6 0x65cc2a96b2841701b475388310ffa03dc075820b1cba376c725886184660b0490a47fd80da3a9c17380cb1cea052401e86850cfe499c0298051009a3a947258ddb0ffa023c232921505821bda3fec03d00da3a9c17380cb1cea0524933804d1bb6014c75288ab0bee17e42208d8d099a13e47548ead0bc2145a173c44908b2113467f8ea880db032c73a8149023201b407980ed01ce39746de8ddb0f8a010cc6480552d8a56d4ace8ead1c3639c40c3943c80db032c73a806d07ee3ac40c7c6f11cb901b60658e75031e17d42fd806d06320c5c71a8e89008e3ffc0fe91e10522098c7258dbd05ce02b404992090226335470d42e78ff21ff442a8ca0831f08bc1158eaf0dde3972036c0cb1cea052465b81c7030221843fc885105ce063c06581191c6a39d40a48e5d1b1601b4b8f8dbc80db00f413480ad28a22734008806d0fd1362e346867f0e320a74a5e854285cf17d42fd87c51cba07f48f082632ace392c17382a505524dac6ed48618196218473a4cb7819639d4413882910a6145471a8ca1819639d43e28e5d0456052401e85f50bee17ec2fc956f03fa47840fd8eaf04c6392c047960f05ce3a94154844109da376a430c86102920d7a28ac82710c206960a4822706320d7a065c1190e32150c6508e5d01e632dc0a380cb034a1a3433f94bd1b7a1454a288ae31c6a0a7418e8e89077e35ae3d68eb09ad308b4b074d1d812a02b265bc0cb02de05cc6de94bd1d553286065818f8de23ac2065cca11cba032c725803d00a20694417820b043e051c0c78cb71d3234741548ddb00aa0a9440485fb0bf257ac04f807d01f200dc6de810528fd34760c787ed10a21a2c33f82ed05d20fd413185151d623a246de96eb06f2130468dc7ad077532de10f8051054e0fbc9ab45158bea17ec13182690a2a38d2650cca11bb6346c6de8095034a20bc0658e4b041601440c78ea70fee00f40a38cb702de38d4b34821d0fda209c4018d690312347474c4d69818e14340e44d1d9cae0cbc70d4d1bb19217ec2fa93511c6a032c72581a5105e3a2466cd5a904c65ad2650c1a5101201545718e35028e328402180972412041465c8e89063a05c408d4ca18196392c0d2882f04162b8c0c7814710121fdc6de816f289e38d410e80fb047e0bfc1528d6884173a9c2fa85fb01ee03ac0788e5d1bb636f465c935119b23a2471a82632b51032e0c78ea7046a485406580f701d639741608dda831f112410540cb81960ccc70d813f065a3a646c5803d24ce206465040cb846a4854152832d1d320ccc70d85f50bf6346c40c88051a3a39741608ddb031e632c0658dbd099a13449a88ea51c6a640c1148eae9a3b17d411291e11c69069640a81a51a370ccc1968e1b1d3232860c295aa8847090c3c49508841717d42fb8ea708b2564c75487892bfd0696725883704160cbc0d284231d5e088c650820503a22b8c71a4ca19d320a9415782a71bb6397407d819726d5182607a81c888473ab474c871d0d0a3ac4725868b0d1a17d42fb87850dd657fc3768ea708ca11c472e82d51d4a13fc2b88ea9054e152c2678ca0834b051c1978e99106e00f42fa85fb0846346c6b58eaf0c12368c0d281d11c6a011c1048ddb01d2039468e420980ae56d20d2d497041208146ed861f054a069406f84f91d4935ae211832f1d320554028883704862b8c71a81d1292e08146ed82a5054e069406c8e5d0036025cb058dbd089235ac3f44d1d9b7a4d4472e4d1b843e088c72e8cef1d5d108e0aa80570112108c10e821f1c6a36a472e442381c602241978e9900a220dc2fa85f70fd2182475795ff15c61e2471a8ea903a21164a4b8ea701fa376a105ce4b00a220dc40a803d0e3a1c842fb87191c360d4409f81072b5604b42a28e571cba087c7388ead1a3602240718d1d26321fa46ed8ea50552108c1054d1b9a36060c6ed4d1d8e3a1c842fb87190112038c07e93191a3a1fa268dc0f30fd25b1475394471a3539c62a285f70bf215342ab8ea931e63a9272bc1831bb6384e07d8da5858a57aa6d1c05104461fa26c5c051009e392c1998e1a9afb0d84c8281ec9ad703c40728ea71bb601548cf4d6980a238d4aca81d126c134767538d1b889a3a9268cc63f1d5d1826224860908a233fe6c68ea499df1bb47584ced88922c24ac94ce1852213c266cc0972a0133561a98201024e508a65cc097017132dec2885ef1d12098c0ba80ac996b02542fb85f92be658c475384cd09ae5a3c7524cb38442081264fc0e701e63752641ce732b7e39c263dca7727ca274263cc2372a1131de02285fb0bf2027c087803698db1cbc3d04c6b8496616a633c823038d31967088e270c3e387262ad51700ea59f25fcce091b8e521c7124bf390b63aca58dc4cd0c512a3e547845d08b63afa547cbf91d99296e228844f1d9928d62fa85f92aa9216e762861f1c9d1a5e349872d2d024e62304c45708ba3aa2302c5f70bf2110c2e484408be73a943008e3682c73b6c75886011c81057e0af816324110a8ec4e8d053256356a0e1c2a30e3a1a1433f81c30fb617cc5488a8d0c0a1bd4cb092d68c0b0a8c0d485f318c22a3454885f50bf6070c38c87db200207e4342867f0cca181437c860920060404c9646098d0a19fc15181c30fb6181437c86652ad206a42f98c6115162a3c5468a910bea353c2fd87192002))) (q (ReplayFast.packedGroup 6 0x296c75a845d1d7539760a781411c41395e6de95851bd2378c6f28dd11b56373c6ee845d029e179c11480ed1c9b153c3f74e4b83060624713832f1d4138d602980511c99386e76284991b91308e6118eb69bff1264b344ddb829e053473d4dbd807e00ec6d84da9843648547b84d8b81ea56ca6bfc8250bee17ec3f481cd1ee2320c47c95b89ad737347008e0309a24baa6a4c03d007e37ca68ccecd2b763aea67fce2708a23872677c785188132de02a80490d1617d433f85f908d2149c0ae841f3296131a65ac24323ad3286276862898fb3b142688eba98ef04fcc564c558dd6372a61dc44f2d71308e764854f1c4530862fa85f90e325cfc20f4be18d261cb49134bdb8a9e3a725eac6b329ad2d2e2fa85f908ce35fa1b0c3611d86134475c4b11aa3a2c442a5854d1c392c4675a85571c4127362fa85f9013212f49de96429003015c0898ca08c0b17d42fc871908d631f21b0c4d309ae3aca0f8c801015906b62318d8c831f15fc4598813025d01b638e805700b615da00ac06d0b220052065c22106c100560d680cb00da00546ff85f71d56082c6ed804d01ce07c430285e71d523ac4a9c95f90f061e1c7528e1b1d5e39d40a08c2108a208bc0c7951700b225f430f8e4a831f36f401d926907ee063a302c0151bfe082c6ed810f035a01b402285fb0bf21c644b99199165a060c70d95df0a7507c600a8dff0d16043c75581ad0cfe3a9c26085e92a262c445d341ad835a3aac00a8dff02ee2b946de41ad8b2201b2086d3fd2a69032e0d68131002a37fc06581f11d4d032e0d681311d622d2c0e1806d0b5e17d42fb86051d52179c75580cb17b62f5493d89230fc24e640868be081973ac45a580cb0fb918160d6813100da00546ff85c50b9a158c2958e1b1d5630846118b32835b2d2c00a8dff035a01b42e68605139a54ca302c04502b6163403d9524835b181475281ad00aa005463b8dfe939b16a44e6460580da00546ff86052a72023c2328ea91d5e1d8c6c78e74835b376c03680151bfe1a143458719084206b42e485030b2214ec2e2c15b2c2506b62108b4b00da1c642ee81ad1d4e17147588c3b1c36158c29d85a90fb930ee75880151bfe1c742fa85f7024e060c2bb852b1d56308c5978b310c7e1bac7574c23802a37fc0e081771b7a267ca8b45c5969601b42ee8421002a37fc38e8c231c3615dc0c18b2d136614ac75581770b89308e03687190ac6164429d41ad969601b42ee854501ce11342688c23183e2ecc28b8183035a22a470d92bf2bf215fc7544c23802a37fc0f8c5eb0bd207c47544b4b96963ac2610c0151bfe060c1058dda969701b42e585f7002a37fc2e997091c361f2c74c818516962cc461881c118212d2e03685cb0ba6173c3e58e99002a37fcb848e1b030a2d2cc9b8c26969717dc2fc84471d4a2d2c00a8dff2e12386c2fa854f084a3aa4610815b0b1a18fc2388eae969730ec6148425184527363ee8eb0918b17d42fb91628ffb17a40bb8ba6821b06a43d680cb1d1200546ff8983169604342e2d5171b7907c62958eaa819706a400a8dff019631546de411f89725b52065c1751ad63a22036c68b0b2e00546ff852b00da3ab42f18ea880db3ab403680cb1d5207c400a8dff297a36f4105811f1bb5082e02a8c7683e315142a580d51d49047e75685f70bf2047cb488d6f088e135c752411f9d5a13340c58cb5118a171206ac5f70bf23522065c0150a5637fa036c11f1d4e3ab400a8dff008a043c2958ea9029e032c06a88b30ffe204c03680572b6a48246ed80932be501b6754814f1d5a01b40978e1a823f3a9c75680151bfe17842958ea8821b09b41358e350bde397206acea71d5a00546ff84590afe39c4065810d1c35032e75680151bfe0114342868b0bee17e42a28e710a96386c75280572e12111c06a920880db00546ff8045030e062c70d82091bb500560658e75029201b400a820b1cba27346de87fd07ee03cc0b98eab297a3a9c08f8ead0bca32dc74c818d24ca072a08fc06d002a27346de81731d5652f41058e5d01e6032c73a87fd029233bc75495f91c36041c0f8811e99df046438c8cd58af6150265bc06d002a05c474481731d56082c72e80f3019639d41fb89cd1b7a052465b88dd0b2204140898ead1c36061c738964a996f082c72e80f3019639d41fb8149030206640d081cb1c363ab441181071ce2204cafe49cd80da05bc00a420b80da0054105816f1b79082e036801502e26324744406d819639d411582271cba1f1471a401580da3a9c0658e750292005470d8107041636f43fe811b03e203dccaf8e5c8ffb032c73a85f50bf60c6418b8e351d120b9e14881fc8417005470d810700da3a9c0658e75029217d407881f102360c64ac58e3483e3041c0278ea7019639d40a4803d0bee17e4403880d1026499c224844d1d4a593c221401580da3a9c0658e75029200f42fb805705ce082c431880d01ea1ff46ed804d0fd220bc4e68e350632046c082801503da07c46508dbd04d239745bb836119de3462650c5fb0bf2010cc4049cd80da3a9c07a82e70ffa376c06587c51cba013473a8149007a17d42fd91e103fa392c131955c8ffb015c3fe8e35008e56d23fec20b101a1ff472e806d1d4e03d41738057019639d40a4803d0632046c00480152b6a1fa4021882f1b7a09a40f647fd8196) (q (ReplayFast.packedGroup 6 0x112446a88f90466475c0488153069523567348dd51cc9112600a80490172119c0ea8e43019a1ff40a7806d0bee2c6c70d803b11aa328463e8dbd08923db246ac06d0172005423387fd03aa01240668b1b1c3600ec721814f14b638d446a87ed0ff236f2066c1d50172015c01280772562395c57180cc9b7b07543fe814f0bea17e400a80b908ce107c245806d009217dc58d8e1b1b7a02bc93a80932aee04dc9044e438bea17ec10d81fb1ee136f601d80af2cd200446f48dd32bba377258dc71d0e32400c3c8493d91aa005405c846703aa2bf407987fd029e17d42fc841f091601b4024893d18fa36f470d84491635386e6e48dc51bab179cac74dbd8e3a1c643c88369024531f62fa85f908ce107c2fb8053009a377463cc51b0c51112622e84491bd12c6e01d85f50fda473c3fc826304d259a48e98dd095fb08b4112822b1c7e2b8c74044498bea17e400a8467083e122c2fb8a5b08ba18a427484cd08923b5a49ec0f305be07543fe814f0bea17e400a80b908ce107c245806d2a7e55f449e803b15fa39546e9845d2f092bf603680b90bea17e400a8467083e1ff40ea893d007655f416f953f01e6053c2458afd1bd2379422e8da30bce473c3ef92cf0fee0b8441a80af0022081257ec03b0bee59a415487f90fea1fb43ff8a5b1636032249ec68d0d0a0b7c16b8dc51b5624f46d941d58ffa1c6400a80b90a7e01b4342868d0dde39cc30388d505ae07546d98dab1b8a36d449ec2a90bce2d720ead57d002a119c377814f0bea17e420f848b0bee00ec0ea8e651c8637542f3966912e61fe43fb8e8d104a39640e482211876062c72f8e6709d218a246ac719041614fa303c059127907560a785f50bf20054233841f091607547298dd30bce59a44b987f71d1a2094722837787ee07320eac68d0d0a005423386ef05ae18f42fa85f9083e122c10f8afd2cd20aa43fc87f516be2d4c5b188390ffe0814c6581d103a607540c4837711aa181a57ec0150e3a1c846f285e712e63a3426a834c8ffb1ff474480b8927b31e47468e2a8ffb1c6400a80b908ce14fc2fa85f9083e122c0368dc301da2bf43fb87fd00763b3449e8a5b1ca2472c6d14afdacd22bf249ec0b900da370c3fe8ecd1d6a17d42fc801508ce107c24587190a7e24f457ec20b1bc524f6076803b0bee17ecb3487f90fea1ffc49e8219054a632c0c481831d360cfc710493d843608d46ed960e8ffb17d42fc801508ce107c24585f70c52328427484cd1bc63b2c224c18b2885048e342868d0bee17ec11a8219237e0cb4081937c817301b4345867f098e02e40918ec91b8612643fe4123817200542fa85f90cfe01b434584c7083e117c2358449011e55c40a781230afe22e4455893d115603d428c8afd0076126475b805324ce08bc1148e7d15c638f257ec5f50bf636fc02981fb1ce924f607a80150bea17e433f868b098e107c23584491da6386c28c4123829e02e400a85f50bf219fc036868b098e107c22f846b0892023c046807b184255c402485f70a8a048ca8c8ed31d76346470d97091756060421292ea824719fc34584c70e3a1c64091822f0452181449e87911cfa05dc24c88c5175924f65718f711c6e153c1998e0e8c0b36c45718db6824718142fa85fb024607ec6de460589aa5612091c14f01ea1fa43fb820b0c0a3adc6df81231bb918162a2854f20fe09dc6d78e231b9e048e0bb8dfe817300542fa85f90cfe01b434584c7083e117c2358449011a55c475f8dc11d8a3acc0a7803b01da014c05c87ef0a8a153c2a58e1f04ee3b0a05cc22f045239e45718e3880db00540248719169601b407180f501e6362c7308055012e4824302853f00aa012404b9209024602e2302c6050482048c166406d8e3201b429f410d9d8205cc701406d9d3200545a586850d16082c400951700b601b4ac1850309163a940868de91a3231f4558410d80b6200472e8a8f2ae2043449d88af117a146475f8eb31c3e153c2bf493b809617d449e863f0c8a24ec038493d809617d42fb8afd127a1924038410d80b6200472e8a8f2ae2043445788bd0b063afc6f18eb509a21442086c68500b2012c54795710cfe1bdc4008e5d0bea17ec9a898c91ee204340388179007e38c2752c06d00b601642fa85f712fa25dc4b5943f17e6346431f8920817300ac5a580490d0a1a342fa867f0bf61bdc75280b926a2540420b95bc9d4b00ac01286850cfe1bdca8080ff05f60242086cec91c7a04347114e99802a181474c805b2a2d3a8e22c8511254a15fa74cce990bea17e400a846b083e122c3028b4b1d4e3acc7528ea29d4f3a642fa85f9002a11ac20f848b0c0a2d2cab8871d1d4a3a8c40095170aee387c2a78ac89d4b01e4a8b4ea38e261d844904e998bea17e400a846b083e18145a595712a2e3afc02a805b119a378c75a84d115693a36a338c40960b0fdc5824e898dd63b3a73acdbd1b92370c6e28db1029e179c73a40cd81ce17dc00a84672aee49d452d8e5d2b0a2d2c6de80cd1b92370c6e28daf1b7e36c42f3854f1ceb08a43f740cd802a2d2c6de80e70bea17e4233841f0916012434285fb012a59a43fc87f50fda1ffc10d8f711b52016415280370122031408180cd03064b441968e149caf17dc00a84672aee49d438c853f16962b8c1058e569ce703cc0768db49ce3370c2f38dc494b7) (ReplayFast.packedGroup 6 0x3fc5a5806d0a4e11a40248e071c0637ec2f480f50162015c0ab8d8d253602447008df90436014c226814d07e64b3a058c015000a14bc6f8995f02820054002852f1696380c2938e070bd203fc0368c21091611a402498c32536373402d81831c0211346b5406d802a0014293852f2a8a63240368e0702f237ea036c015000a149c0b981711d1d001600a806d0bea17e4002846b0b4e107a002c5f50bee17ec002821b01623b3405c822d0446398c72893510b020862058c0b1000a033400a806d146a2a3c2fa85f9037608a428884bd083e117c302832d06662b8c6f98e391c66383c71b85eb020e06145ed46058bea17eca9f93511ee1144600280cd0a2202c400281bb0452033410d822d0ffa019c19986048ffb2b8c71646058bee17ec10c82a5065a21842c08df31b6238cc7078dd1030a632c8c495aa8b0317d42fd81f930a24f62288cae31ee111261998f7130a2391c1f4832f1c9106ee0588005019a01b47058ae300ce00547b88da91c7e0cb4152822506663a847348e27030a2184ad58de910322014c6589cd1b9102e676682291c75001600a806d0a6a001400a806d0b02001400a806d146a2a3cad38e051d7e03d406681bb007a3b3475a960f104e02e4024816f290e072471080572b6a0cbc6f181891d3506ee05c801500da28d40028ebf01ea03341a98a8f0bea17dc2fc862908be133420f8535091612f4ad38e050a22370c302816f115225c43f640b9800a00540368a35151e17dca93893b1b8602e493a856d0a6a3884a43951a817303341a9893b0c0a00146e1801500da28d475f80f5151e075475a80b9091600540368a350a6a569ca8d87e902de1fdc057800f2b4902e600a806d146a549c75f80f50bea17e420f8535011a569ca8d87e900e205bca4387f711225694710800f002e09dc05785450a1a58ea002c01500da28d422480050bd6033400a806d146a2a3c05c81d5029e17d42fc81bb007a1fa403887f71012224442d841f01121ff446a94451b812356759947f290e005c70f842b06662fca42dc01500da28d42f5848b097a216c6e041bb800a00540368a350a6a546a002c0cd002a01b451a8a8f017207540dd814f06a617d42fc80050916107c29a808d11aa24ec30287ef0a8a260470094f70a9609dc704498183aa053c1a9860525521fbc046854527ee05bc6df854f0a9636bc13b8dc6927701b44e6801491ab005451a8d8b2c3a5642002c01500da28d4224806d002a28d454780cd037602e400281d5029e0d4c46a893b0c0a01c44578a350a6a1464701493d81f65b0a49dc015146a14d425e8e031c021344b0e8dcc91ab01b400a8a35151e033405c81d5029e00f403888af0fde14643fe485b82de181eb6c80ae8c0b00fc01d860483ab38d41999584800b053c00a8a35009217d40ea86070ffa144445488af257e160c49d80050a6a380401e8071009a5614ada8ddc800b21ecb078005085218fc56f47fd8a8a005451a8eb30a96153c7618bcd1c3d181e00a8a350893038c6c59591012e590a0eac14f0afe22cc44481d501ea03cc6c58eb31cc210b4430885a83ab15fc45c8ea32ba23aca05cc01500da28d42fa85f70bf218a422f9275099a107c2a28535091612f405c959103a902e603680150bea17e422f841f097a14d451a95270bd6546c05c8dc083ab053c2bf8ea3117a3704701803b02de25c403841bb829e00540368a350bea17dc2fc8ec52b0203d40dd862908be49d4266841f0a8a122c75141bb829e00540368a352b0206ec6e484491d8a03d45478ebb00a600ec3f68827039206043f48809019a14d43f78e0b0a8a3464a3f8155020a04ea0ddcebb00a600540368a351d8a03d4ac0814f151e14d4705803d0c0d033600a806d146a2a3c2fa85f91bb606ec06681d51d9a3b146e4958101ea14d425e8e0b083e00f422f8ebb00a6181e3f788011a31075600a806d037603346ed8a35151e17d42fc853503aa39ec73c8db71bf217ac07a84bd007a107c22f8e7700a61fbc2a788011c2907560dd80cd0e3a1c643c8806d002a07542c0c9cd1b8507560368015146a1d8c09885eb139a37020ddc1bb045a08bc1148e590f8a38ba0ddce810456089c73487c51c7d033606680ed00761c7438c87911bb600540368a35151e17dc2fd81d51d9a3a0422485350376382cafb83ed2a860d5c750812111f22034c638e54889300540b785351c150756036801503aa11240b785351bf11126066871d0e321e44ac741d5819a1c7438c8791002a01b422481d50a6a3812224c0cd0e3a1c643c8816f2b1d06ee4c092a8819b00540368a350b22549a05cc0150bee49d42b694871c3d02c600a853500db1c64036853f017239c48dc80b1019a02e40dd81bf03621c6400a853f0bee00ec0bb8ec91da639f422e8763045e082c6f2804d012a59ec0388803117a58c42c084cd0c52135461140b9819a1c6429f8449007603b40bb8ec9029e082c8dc8de51cfa01340588ed308ba1d8c11792a8816303340bb8719002a02e4233853f0416379404a91b91cfa03b42fa85f9083e122c37786072ade3994a9e8e5325a238f41548269298e02c2224c719017214fc03691b918aa36dc6e1871d0e3237243c881d58ec604c2066c7fd0e32005405c84670a7e17d42fc841f00da012438e87210bee17ec0ea893d019a148c58d8e1b01da)))) (q (q (ReplayFast.packedGroup 6 0x36427882a504c60baa058c015000a14bc0588e0b002a001429786eb1c1902c600a80050a5e2d2c6d6803b0a4e5514029806d1bee03cc610848b08d20124342868d0bee08b422880b91bf2057409180b11bea03f430f82d71b9a59a415487f90fea32ac3f687ff0366632a05cc45100da0054002852f1bee08b45a58dad0076149caa2805301e6381c610848b029a0fdcb0792cf0ff2177cb348e092d8a3732058c06d002a00142978df7169636b4293954508d20124346867f0bee05748df8df50c3e02c46e68055253a54c411d8df304d22d22058c015000a14bc234815d009246fc6fa861f1b5a149caa2806d1bee308424586850d1a17dc060966905520b5c3fc8a0110720244103823b03a237ca036c015000a149c2978c2108d20124345867f0162131c08186ef019a382c2248e0100da08bc1118df92c4e37d2036c0cd002a001429785a51bf205340588dad01da00ec33f852718421a2c26386ef1c1602e4081806d0916014c228960f259e1fe41f696691bfa36946e645a581620054002852f019a36b4076803b08d219fc2938c210d16131c3778e0b020601b4245804931864a6c6e680570096016cb348df11c021fe40a09464819b02e400a80050cfe149c2978c210d1602c426386ef0bee033407680e71b9236ac6508861318636fc6d987c51b6e187c6d8831919c903360a38015000a11a433f85270a5e308434580b1098e1bbc081806d009203343fc880b0242515c3e285a52aa6389c02b929a8b4b005400280cd0ff211240a387c50a4e14bc610803d0cfe1a2c05884c70de23af472082292c1d112600a80050cfe149c2978c210d1602c426381bb8bee31e2066c67f002a0014293852f18421a2c05884c70bee169422480cd18f236fa066c5a5089206ec0a380cd002a001433f85270a5e308434580b1098e1bbc036848b009259a40578093000e003cad28811296e216c02b81132411216e2fb8cff1942373a408c005002a20446ee95391bcd20462fb8ca12d8a3ae22d2c0cd002a001433f85270a5e308434580b1098e1bbc036848b00923724b348de900aa5b14ada85819dae52dc713444980a6051c01e867f002a0014293852f18421a2c05884c7020601b42458469009211440dd8c770fd25694404800f015e36bc3e280571b624a6cb588db6837719fc00a80050a4e14bc610868b0162131c0818469009208bc1148223037636dcb138db283770054002867f0a4e14bc610868b0162131c377806d091659a4a4182630bde3dc44308dd0819b0054002867f0a4e14bc610868b0162131c377806d0916381c6e28ed30376051c0768eb700a611440669669015e520c6f2800f04c62184ad285ef1ee1033600a80050a4e19fc2978c210d1602c426386ef1da606ec75b84511b8a03b47038147007a02e403687f90fee202cb0788251b46515c11781cd1c46112473e40b9802a001429380cd037602e475b41bb802a001429380b11b8a19fc2978c210d16131c036848b08d217dc3148ca12a7236342668de51da2388c0c89442817300540028527016203346e280ed0cfe14bc610868b098e1bbc76980b9028e00f4036848b08a206ec6f296690ff21fdc405960f1b46515c1178e531c460ccc73e41bb802a0014293867f0a5e308434580b1098e1bbc0668ed31b8a02e4024805510c256d472995231c45033600a80050cfe149c2978c210d1602c426386ef009217dc2ef80cd00aa328443087c51ee25b14ada8ed71d7211445fc40cd819a177c33f8015000a149c2978c210d1602c426386f11db1033605c8015000a11a433f85270a5e308434580b1098e1bbc08180492a7257e40668dab1bd237746e78451290e08bc1118dd72c4e374a066c0b9002a001433f85270a5e308434580b1098e01b424580cd037659a43fc880b28ae1bc471441bbab2e36ba066c0e7028e00f400a80050cfe149c2978c210d1602c426386ef00da122c2fb85fb030606246d78cff1c4e3864b3488f90fee368c70840b98cfe005400285270a5e308434580b1098e1bc470640b1b19203fc2fd85f526a200545a5806d000a11a402486850d1602c405c98c32536362c02b805900b6140c06681bb0b0238746e78e0f1c2e134418e8a1a8b03051c00a80050a4e14bc610848b020e515cae3880d102220240c1883110e620946f28dd11ba63764ad485a5074e07320ddcd8b002a00142938ec11bc2387c0c195c8819b1a2c342805b0a06016402580571b16051c00a80050a4e17dc95080cd1c723a2c6f08e1f063a060ca1e8a29084a286a066c015000a149c2f4844d1c7a388c729821d18ed02e60588147002a001429785fb0bea4d446a4806d0a4e5674090880d101e219405c81bb019a17a42f28e3d1cfa3b4411395391d6e014c288c44d24cd033605881470bf617d49a88015000a14bcace806d0242203c4328b4b1cf238e4066822706bd07162289266837700545a5806701ea07141af8e788173005400280b100da051c2fd85f526a214bcace8121101e21945a580b900ce03d473c80cd06bd02e600a8005016201b40a385fb0bea4d44297959d02422024412880b169617dc0e68c8311f2033405c863d1b4d033673c83f31d1502e641281cd01720054002852f1a92149c610848b08b6368c6bf948f2af502e674083f31d2502c600a80050a5e17ec2fa93511a92) (q (ReplayFast.packedGroup 6 0x74402a8043012e4824082882d00ca200470f406580ca019c071948a802b02c407380150de237b20ddc4ed0375005638c94bd000a101402a801483ab001420285f30c3e33c20ddc5f70bf25a3a086c3fd084d033641d8128816303cc07a8c9f1ce6398404b80b12b323992058ce73193e01542cc806d800a101438c8015aa2e150a002c01500da00147398b4b05d500160588147007a01b400a80050a4e14bc610846900921a2c33f81bb03aa131caa2810d102a03341bb8ed3059a071ca9e8ed502ba048c3c3858d1ca615146d188ff08a2388c6c68eb6859b033400a80050a4e01241668e2300ae57e4ada8ed103163792166c015000a149c06683771da60b340ea8dc50162521c0c384510c0d0dde0668015000a149c2978c2103aa19fc34584c70dd63b52166c015000a149c03680cd1cca19fc2978c210d1607542638643059a108c76940cd802a0014297852703aa551433f8c210d16131c06680b1028e01b42fa85fb0bbe181c2d2821b0c860ddc3fc880b0242515c2c081fb0dd63dc4aa983331c4d190e116822f04521ff472c4607802a0014297852703aa551408688150cfe308434584c70162122c2fb88110c0e041ca2b8183101a56243fd85452cd249d46df4607802a001423486071d7236347124607aa7257e470e45a5819a177c00a80050a5e149c0ea9545021a19fc610868b098e02c40a3803d00a610843f4845106ee1fe440594570b021bac76b95f919fd160676c95f91c510dde00a80050a4e14bc610848b016219fc34584c7019a0ddc2ef954500da17d42fd96692906098c2c086eb1f9a64b22c0cde92d8a3b5a1bbcdcb0dd637220eac801002a2d2c06680b1028e00f403680050a4e075440683771d82399471185e5009e3b4476a953925421134933822d04563b4c6778e7c86ef00545a581d5101e219440680cd0162051c03680050a4e17a42ef8e611c3e3b0c763804f2a724a841bb8e7907ee08ac2c0835e86ef02c40a3803d002a33bc7628377038916062fa85fb062e0c6474582e71c71075606680b103aa05cc2f494571c3d075606680b1028e00f40368015000a149c7608e651c46179402794571da206c4a9c92a1089a075493388192b5507562fa85fb043608940fd8e3c837703340588147007a01b400a80050a4e14bc2fa85fb104a20a4086954502e62d2c4008ec11c4617940278ed12a724a842269267043607ec71e82251cc9043600a80050162202406685270a5e3084245844928ae04345a588011c3e17a4711410d819a005400285271b8a36bc2ef95f91b8d03360588147007a01b400a80050a4e14bc610848b019a2d2c7399545021a06ec0ea8825104e11246da8d691b7d075600a80050a5e149c0668b4b2a8a01b473980b1028e308424581cd03aa202422494571b6a16046d783ef065e36ea0eac0b1028e005400280cd169601b473981bb021a18f401e8469009217d42fb85a502ba048ca9f81d50fd2114475e87870262191c3218d908377033400a80050a4e14bc0dd8c208b4b02c40a38015000a14bc29380cd169655140368e73039206040e6810d007a17dc2c085a50b0e49d49f695850c0e08bc1fb87e908a2397a303c0b100da396473b8e15045a1144a4345a5802a03345a58581000a01b40868e730162051c01e85270a5e30842fb81310a3618a42d28e591cee08b402984510fd11696058806d002a0014293852f1842122c11783f706ae397c228948c8b0301b46da83f71b6d043600a80050a5e149c0668b4b2a8a01b473980b1028e04342c085a5104a0734375951e8b4b0054002852f0a4e55140368e730162051c610848b101211240908db7063255bc6d84581821a0054002852f0a4e03345a5954500da39cc05881471842122c6e4954308925882086c015000a14bc29380cd169655140368e730162051c610848b08d21c740ae84231b9239a40868421089220940e681c907de392c76d8ea11bd21e1c19796c50af21632224c7f71012181a166c21b002a0014293852f184211a4115821f1d023914291871300b2162c16640cd8d0a19fc03680cd0ded0dde0368005002a1a1434685f70bf6086ca9f8cb72eba0862086c0b1002a001429384691da63aeca9c8d8d0b0103360028015019a1e2462040cd85d602c40a3803d00da0054002852708d214bc34285f50cfe17dc37c87832c9a19a4045821b046e03343148e3506ee202c3f68449089a043473c96b11c7111260588015000a149c75b8e371cee05ccb58437785d602c40a3806d002a0014293852f1842122c41388a906ee14642268e5f1d6e39dc1fb817303990dde17580b1028e01b400a80050a4e14bc0868e6106ee39e2175c06d01ea03cc73040cd802a00142938469017345f42c640b180da005400285270a5e308424584690bee381c6fb80f3016218a493a95391b1a13342c38e091be2177c0c38141017231046fc851b07ee380c0e592ed083102e600a80050bee02c4293852f0c5201b461086850cfe5f92058c06d002a00142978df701e6149c7038c2109161a2c33f8e010162131c70185e9089a146445488011be2050405c83f71bf238346778e0b045a583c5718d4881730054002852f0cfe149c610868b1c0202c426388011be2050404c848b00da37dc0798e03089a381c2f48519115e20ac4568855039606040c18dcd01f2) (ReplayFast.packedGroup 6 0x142cbb689bd036225fa252c2790c4604c42c0931513c62c4c554859b2732246442288950d2a28ac0f583ad12fe45ac05584a48c47188c0df8ae08c4706fc53b81c112e9181e2db8d108be7518c58643e5a8c62ada13cc0430092079ebd3807d0086012404185a708fa573c25f417f8b5e4d0a06ec3e50d8a070c06e817f155903761f281bf01ba2c1a0dfc04700921cf434f861a82ff169c68991b281bb0f942c08b1907ca2bdc9b28279162a0a949e089191222246c44a8845232a207c0df817f0a1a2b0cbb680dc817301fc0228049010602e429e417f962a2bdc9e0891b103e24448ca8919108a22542cd879d02fd06fe57b859b0f3a142c0bfc17f01bb03744e2417f928200e40b38989225e29640559769049612840bf916b2e86101c0a381bf03ce4d5a13cc3e5008a008402495d50e6e09e42a18af70b3216a42d38b1913122ab434c936511c202ac8978b070e5a1e9c48c889523222b0c24185d11e0a4e0a2d2c5f1258113ee0f596ec84f30f9413c89c487cb138c2d285f309f60f944de80450092181c29e859909c617cc2d284fb07ca26bc2a087250e7a1cec4c989b513821a4c3cf891711b21c3c4d4857d0e8a45644cd46078be6169403f80830e1e163227dc07f008a012404184fa8be7160430385a509c6011402486230a7a17cc2a085990b4e26944d78725128a268499b8919112a49c498a898c8c4701fc04198130b19181e2d284e300fe020c4e097990b1a17ce02280492cd65e6a2d2c74d09c65e6c4cd89af03822512271c5a509c606c44af45a589c629ba2c0c73b0b525542283c391312113ee38b87570b1a1502271c1b7035e25ba21ac14d1fd50b062e780da83e31a6c63540d3812a03940f898ca80bb017404880d3086a138c06b83df004216bcbb698e50886518c10b82c089c7034c21a80d707be16bc09c81aa886b16bc02e80910042034c1ef84fb0272138c16891f30882518c21a961489f713ec02e80910a0e2abc2d98ab28a0f16dc2de8ac689f7017404885af2e962b0c27d8adb0b622bda27dc05d012216bc06983df008a008402481390ebe5754271857908825854a3144e38ebe0d1c10b84410af1117e3ed98c4886b518c10b8789068d0b463af918c858f0dacbb042c18dde0b4a069c05d012216bcba5960b2c1a034cb0b82c10906011402485af268645244d089af138216cc4d4816d248257541eb940f137226f44da87470d664f04393863f122e188c46c93850a810b064d282898b6e26ba069c05d012216bcba580d304f32bdc06ec1b11311034e2d7974b00ba02440698483008a01242e085bb158e49048be95d526864524574859902622a6457987270d32063491440d381a6170c2dd8ab281a72b0c2dc8af680bb16bcba5805500b6037402e80d31589017602d85af2e96037402e961723e22b742d88af882f7016402a868f0d0e0b7206ec05500ae16bc06e817b31a209e44d585bd134d09e62e085c3156105ee02d80570b5e48d206ec05b00aa16bc069c4832335017602d80570b5e16fc91a8adc801b0034351800d28f61a7c02e817b2092014481080dd001a1a7c8e9901f01a63bfc24b89d5154209a430090230dc641420bdc05120420374006869f23a6407c0698eff28f6118437486e1311e408c828903f04d218044ef40dd8d4a0032069c00d0d4a01342788f5e80bf03f4276852480bb40fc00cc45f311d00360268f5f00a24084a3d8e25001a022400c82cb05a2034c1448690803301740268f5f001a03f407d808701120144810947b1c4a0b1c92782190c5e006202ec04d1ebe003407d80fd010e0144810947b0d12077410c80198c5a1bda006c051204251ec0268f5f1c4a0b0406e82c703ba141c27184390c5a10d427d84ed0dee0034af5903a801b0144810947b0c6201347af80a1009638941e0800d1fa63fc4131827904fa09ec80f8eff001640d2006c04523ae50d41a5400b80ba00340058009000e017c18e817b0032532a283c05120420844271d47b00a24084160804d1ebe037471282c703ba13ec2768219046608dc37b4435811e10d410c40dd81ba00bc01680a101464754bbb8440858301347af8051204251ec71282cb05820b4416386912bc21bdca3184e285135784a31919684f309e414482c1058e570c317931e88471d4c1a8437785d6326c1e28c8885d70f4c1e68c84859b14c4391420985d61cf45c482cd06ee2e441048b7e86ef2e1c39b8b8d06ee15f45c28b7f0d825e8c0db8b2286ef2dfc39d8b8f0e6e2e345b483570e7a2e2439283a30d261e8448b88d926c62e2c48c88a123d21b045c3871722b21dac3a2863d170a5e8431a97a328c64f9c210820116462d4c5c183c92dad0bae39b8b8c859b1cec5c7420996d20e8c3a083570e4a5a5c4218b8b122e244446c91530ece5fcc31e946316a5041659181b716fd025e04b800481630014a5e8097880a35b2034c005080a54ca032d5af0009005603480ed01ce02c400a95911b561bbc4308dc91b6606ec6df861f00ca36bc00281bb1b7e0ff410596c51b5a371c0c385570a0e23fa032c0ed002a02c4ac886ef1b92039c6d588611b6606ec6df861f041200142fa85f7008e2bec3008db0802b02c407a80151b1632e402a88611d16393c03285fb0bea4d4471c951719b2380a032c0f5002a17ec05885f526a238e46c588611c9e))) (q (q (ReplayFast.packedGroup 6 0xf0435289ed13920c0ca5a81eb232a244a425c01d0036212c3ec97b729c205b2425c86100920114aea88e1034601fc03e808101064a7c56d8b0f03462a341d181c30e5e2bdc425859b13ce1e8c48c89111142465448695e5158648f452c48618e6e1cbc0d180b90bee21845038a8d15ee0e8c2cd87a312224654af294d514b1218624986550ea61f64a9782be90971cbc0d196e9151920ae84b8f1304da415a3fdc7af0d5e0ed2398c30906a11c3e39893d28be70c0c93544a582de2552203c6a10e66101a0d1c1a30b022bcc54381a31309101e3ed87b085130e5c13ac3d11095079e3a4882a834706fc0d181e7017209d44f589c913fa07ac05c89c913d61e7402180470be6253a13ac1a311520a240f3827513ba272c3fd86bb0d32210c4889153080e276442d89da880f011402495d5225a278c4c68741308109d60d188a9051201140248275105a45dc4889153080e1d043a48aff2baa2b2a203d84102ce26d213ac07f00fa0204041913504921aec0f3879900fe01f4040808310861c0448c92f104ea02ac248916512a909d64218919108a079c12486bb0d3201fc03e8081010609d40f58a1f12aa216c50e912d0362264a144c1e70d320a2425289cf080e292a252d2af13f1101e2f886bb0d321e6412484a51322246450592f1108a23a41d681eb22ca124413a428983ce1a643cc80b9007224b44f589c913fa27b443983ad22ee07ac2f8824b0606246448b88fb25e2211442c88d90e1645949f28271324265241918407045e05248f591e48347079c34c8861112222a414481a32d7a0e4450842898d4a0a241c495a104a628dc1d18a0a851322a444886bb10c2079c34c87a12dce24443a087490e8e0a245218ad3159e0c242fb94108513454c1448a370e1e2942144c289150225fc0b381af137922a6396872f1059224643081e70d3202e44f5872f037e27f44f783a31086489c48889ff22a646542fb887324061ae44f994c3247a27b2439c0b9008a01243a08749140657544fb4861817221841e883c713dd218605c886113da40644f7486187960f5488a8a3690b71d242d994d683cf02e413c89f1142a079c1e58a5e83cf06fc54f86930e5e02e44f886bb2d7a28ec52f83a310865b9c48887410e92454c0f38289152d215635f91fa90970934577483b8736247a0f3c0430092079c554482d837e288a415c5b30f71185e34f86168e1f454c05c933b244a1aecbf987bf0e921c3c12683910f751c3e5278a43224e28fc2db8a46851344b414487472fe661044cd4289a25a1aec415899b13720f2c89387bf05121c3a415d3e30b76170c57491271565207e1e893e08c2f011c024861690231a8c35289d28d2b46548a985bb07a615aa329c6a300e5117e8aa87be81bb1a8422f40b98b021a5405c80dd262a279206ec263077d02e634a80dd009202e402295d515ae207c491916f124e4a244088a2f127e1cdc3b08039008e459c52a8303262a27941258af116060dbcb69861b0ca60f041e9863d0d062c344e0891512125d5455f481f810201fc03e808300ba02e406e927b1e0a2c32408ca2f0712459c52a838b150d1a5640f8695103e02e439b8049008a204442593989023020403f807d0106017406e891122a649ec408931513c1207e05c873700920114aea808100fe01f4041805d01ba010c34d8811103e49ec5678a270e92481c8bb83ad0f722adc48c891b0cea2384bd392f1108a1f8c57d8aa522ca07ac13a849725f62ba240fc0490172248c3f09177103e2384511481f8d361cb442197450949204678280b88d2b02e402488e10d29202e0278c768ffb1cb499e47fb875e252a34ad31513b9188e24b90d88be70efcb7644a5a2ee1e841cd8a0a87cb0f1ca5a40b981ba01140248081010609e431185fd094a1d0405c8a9907ca18f4334931513a6160455587fb0c0e2a4c2f9853d0b324b840f58a148be701fc041869487cb09e405c8623094a1ca406e874100fe01f402280490102020c02e9463154a18fc93d89250ff6236455587650e76335205cc581017218f431184a50c7e0f943fe807f00fa010c02380490102020c2f993151016272c51393e712aa163450e80ab0afa3cec3008f06901712943fe93c11222454c48c88450c4602e431f863d01ba1d0403f807d0102020c02e94630f72278433a81eb075a45ac4bd45f38c46129405c863f0c7a17ca1f2c623094a02e43fe863f0c7a17cc31f863d01ba4f0448891530c0e0f92318c60723fe4f0205cc7fd01ba12943a08623262a18c405c860713ae160455f859b25c207ac50c42c783d64b8205cc0dd094a1d04311807f00fa0204041805d262a18c493d87bd0782160405c8599058e2c344f092e103d6289a163c07f008a012404080832482163416385408c631fec2c0863113c91ff631184a50e52160457987fd0172166499b891925e2202c50f93e5262a276a405c623094a18f431f946315d11ff6559880b15d25dec06e858115e61d0403f807d0102020c3fe480b81ba1604579874100fe01f404080830c7e1ff63fd805d1a211fee39480450092249449188d90fc21d949cc857b0b3214f23fad16123063442387c16713491a56920858c8c63249c49292f111b21ca4022804927ca1d942bd85410e7628ba317c2590612490410b875d2dca46da252c279155204c4252850d1576) (ReplayFast.packedGroup 6 0xbfe235841d0cd1097600d825d2d310906c5a8fd90482146c35186c308f25d1c26080ff080a0014910924b05fd13de27e84f70d2121860cf85dc9097196447140a1a50a037c06d852501421b14b4e482d803658e2402d41928362ce23b5c805111e031c00984268e030ff4225840c8d6f062c0e44657807603943ef4653acaa566429e464989da036a319c1af06ae0482311c4f92861186eb6a80bb051e026a30bc75d0ebe1c5c2c0d275088a118c29d44e38226066446e44a58ea24bca1dbc34727ba0d2a1c9d48528d612fc14e86112d6d0d7688b8fa309a2446a1adc7710efa478a183c7370a7d0c1615582a920f90b567c38f7b054e3e8a15ac2b51b4216745f242b58b3616845e84279872607b61258303327506fe10b96e5263906d67fd816f1e59068e1fb90ca817303f4a2d40b588aa1022041c6b104aa02d414e4081813e05b40cf934280ff05c4ad6407da3be0732039c3d70d8a096416a40498036024494d82410f19011e00d8103233e4a6c3c640458d3e1974b634043829615340c8857f25b623fa01cc01b00ae4b7a010c6a30d7e148432b86f2803f211448c87a4803b18f4ba8401b803e160400d8a2f0f2e02e44f58a11034628cc024801d145623843ec8655144601cc513872d0d461a9437186b7142a272c12482e1074e5d6438084912145007600d8581145e0074349882c803b007c02286ed05be010c131801b142202e44f5802114160f0c2c08a2f07221c9c00e8931034628cc01c95e31232245c488891d25e223648ca87e5105a627c1fc97030c061c34183835d06b607b4bdb87651066264c22a81b50fd50116010858100860ee4ba640438036284405c89eb0042282c2c08a2f07221c9c03f807d008a0204041930713960edc1709759094a3f82010c581003628bc393801f003a068c51986c1017227ac50880211232245c8f488d929c20f6c37686df143e0ad494889cb143a092417097a32c7a264c9e38a188043006c5088581145e4e344e586a504a656841c488431059007e0d1801b14661b045088581145e010c023802114461cb400f89050fc2210c9c683890722272cad8974f14161a948e1401f8b02006c5178a11003e28ac0108a230e5a00740d18a330d82287c9488a1d2f4606dc4c9401f8b02006c00e80b913d628440d18a330fb201cc352930713960b8485b401d8346006c51980b913d628442c08047009218f40108a23003a28ac3ec80730d4a4c1c4e582e12f89007600d863d0042288c0d18a330c7e289c43084e31325006e03f808104f20dac00d81a3162a007458386171122008200ec58103462c6454683a306ae02e450386531086279c48886a5232a579452c82b502ce0b7c4e283c91981006e040807f04f20dac425801b003a06fc53b401d803a18f404080830bfa19a400f8a3729c21bb436f82b513a2230463d42b58086011c15a401f8eaa0c1200ec01d0c4628da00ec7590d8201fc00e801f14f618cc43083db24620c24b37834a803f02e400f80810c3a086430d46238eb2008453b83058d2602e44f796bd017227bc36083c1079e1f4c2e9899a8043011c02496d28037011c02480212da609e4040807f06d6212c00d8021060a007c05c821914062bfc349861b14a20f0cb5e461b8eb20f6c97c43058172280c1d186c1010617dc30b87550c662bfc4218919122221148ca96f92bca278c52886a523860f6c918830909e615b41a5402184f202e4040807f06d6212c00d8a030746010c023863d037e2bfc989884313c6244435291952bca294412994e10dda0a7200dc3a30e5e02040418357004217f434988431232245c978885911b2006c31e86690ece4f94b8186030ed61c343a281e908aa0c8418286ed0dd6052c01c862302de186a311c04300723c3478c80f30bd624e43f7461b81da5bbc0038009015a4fe4a3f4305808600e478e938f02de521cb77902f00a624dc2b690d280370d5c01083a31086245c46c936310b22464978872f017201f402280430072006c02380490c360364182905b1e3643347f68f9527ca1dac0f4816f009a1154b77430586ae0114021803900921924323830522ca3fa478b8f91028e05bc076804d012a4b4a182c6470c920d5c0228043008e1804a908fd71e023d9c76f8305028e05bcb28461b90c22ba40e0897a8043011c024861b2da6186c1ab86c1017201fc00f80210102020c57088db10c2086457d97a308861634565857d20e6437230dc07f00fa0204041861b037e4aaa30dc3570c36010c02486a30d3e1b7c3708a9f219e188c78e461b8e5e0e8c31e80b900fe007400f80470092020404188a90b1a22bc30b861b043222b438b871b02760d32457c04500922b2c29e92910b3250aa456c0b9003e011c024808101060864334861b0e2e1c6cbcf48a98d825e8c4488617036e26d2448c081010606fc33448738d82495a430c7550d82008404186332f46289421f484b8b024bd2408c3032bca5034c4a46538172011c13182e103d64c1c82a42798b02068c05c804911c209e458c8a0516062a1c3ec82bf00e61a944f287e707b6295213cc04911c2160405c884b0ca609e43ec82bf00e61a8c4088a9f13e21f9c1ed8a3a84f3068c13c8aac8ca716040d18a8d14be1f64329484b8d321cdc02488e10b02068c05c87531096281c4fe89ef0fb20afc1d1807329c2)) (q (ReplayFast.packedGroup 6 0x27ce49989f314ba11f4330c5a7083a4bfc2c5866093eb47f4a58891493e7010434c859b13e2298cc5093ff121927c62e7925c93df1e944ae83af141d1e3e3a6878e93db02640b649eb87220f1c901892322de1f843d1870522fd279e48a920b240d279601f80410d2d278e35087db23dd27863eb91ee92f325e457381c114f1277e9e0927d2785277601d80412e81276e2d792509063043c0cf816c824756a418e8831101a046a00dc01b0245276600d929c82bf006c0af49d78036295a4eac01b1ac9274e00d8c4e93a3006c52949cf803648424e6c01b2725184e00d86129397006c9e649c9803661824e3c01b2869271600d91989387006cb7f49c180365c924dfc01b2e0d26f600d97009373006cb4149b7803654624dac01b2a49198600d8660935f006c9d149ab803649fa4d4c01b2005121600d8484934b006c907447f803611fa4d0c01b237d266e00d91ae806f006c01b4091803602424cac1451c99264e847908d09a23dfa4c8cf2d04d2418a4c6c37907711e7e39692968ce319c433a99170f3d26260a181288a23014c288404388b2010a224c0ed089126160298c3a93031d7498e48d38e52234a4bfc73d317125ee352984a92eb1a94c36493f8d8624fa12ec0a504b90bae1ea82ea92df1cbcca4495f8bf6367a08dc13f023522a60c688a88c9303f4324410d889604324a7c3a724d918be1eb862e801709b4005494b8ba263920fac5cf03e9251607298ca801b013c006479382b2056c3c94941ad4e46f249fc4792a5124ee181989492631e5cbbe48ed8f326222471c3d530cd236e39796e0915f1d249c5489d87ee5dd2237c46f2931178602096008237041c08d451181ea14420c8c191027e041c2ab876b2a15010e2f08042911f223c89181891f91223e0c6818b1f5120fe1f690c2906f20dc60b85b91a6d20de2dd85b71811201640283b107520ebc62247b5a3025dba356c39d265913f63f0916f0606528c338836e89371d24c31435d803605ac34384832f290c4e00d97c08367015402d81b30906622a159d1db0599083639987b483a7413c0c18fc4836706cc57c89c70362262a0d9c313115e00a403d888f0b6e06cc0e989a3083e083427e85dd11b624b42bd87f5137d08364d1859d1291074e18981b3136e1ab44e186930e5a11f4457888f0b6e016c02c86a3098210149a185dd125a26fc688892725e2180c31e863f30d226ea0d9c8af111e06cc0e9847d041a16dc02d8025004601542f48183030a17ac27e8de51f7a0d742ee85610d461304a2e838102d908362f4805b00aa015c9d6904083a7074c49888ae8367074c457893108fa223c0d980c3115e01d401280232cee05b4202800531f606c44a841b3911e22bc2db83130052015403d8fb91f7617740d98fab083e1ab449687dc836701d40118405036611f4b3b41b380b601547d7844b07fa22bc44785b703a61ae4189820d124e47a445084dd0cf206cc9a9883683672a8c02d80551f5e112c02080571eb201647bb804b004e01e40fd8a171ede07a40f59665036606dc0c2958705650836c758a6083a722bc44785b70d720c4c3cc805b00b200a402a807b0916143423b841f11c624ec8348fb91f5e3ddc6ef8fab113a22842ee849b07fa112c47689270a8a074cc8d927b085620fc106493b8a1a238c2458057030640f424e95831df5223e44788ae91c7015402b893a8d5b01d401280230d5a5e4ca6998c9264a05b490691a0862722bc189893f134e286c397894112461f8499e88e3152925062dd805b323649ec55c914f13e924fe189893f115e25042cf88e312cd250649f88af0b6e0c4c27e85dd1282238c50b49418b6e016c471985f154e49ec49187e12792259a49fc8af0b6e0c4c02a80570b36143427e90471f6e17740c189950e5e4b7499e857b1222244c8a98607137d24ee82381831f6d24e6011816c926306c44b34313862624c44e189bf0fb64dba498c8af12624d9c49c491380b6015c4894931862622bc4478931127306dc5444937925a1772498c8af12725164498893692731a9c39c936f00ee00940138079076607dc09286150a7e1e0c0db8a8292634dbc2db83d3247e248c8b796bb0fb6260a447c9a7036e299a189c8af00ee009418989a71582286c39c936707122bac3b0807700f615ec2c68741281e290434a890322b2299a189c741115e181c49288d90626270c4ca8739111e15ec8ac899e911f01dc0128aea862722bc303892511b216dc3a0805b00ae0c4c518888f2d0e15ec8ac8a88911f1d8403b805b00aa01ec2ee8ad90b1a15f48954313915e16dc18985dd111e13f2189c607124a23642db8077004a00a402b88e3126e0c4c09293b891c711f492343138af61ce43a085f500b60154395893111c61da418083130c7a47647a7852f269d24de0db8a12926315ec9b383890d721d0401380790e56238c31e900703ee6304c1a8638915f26cc55a88af0bba24b409887413046249446c89310af628848ac8a729263016c02b9686925b016c02b858712271d442bb4909829e05343b448e38e82533cc1148db80b6015c29d88d58e2e15da457c9b30b8613f42e18055115e3ee49a18a9d0932560c77248c180b6015cb5448af80b6015c0c188ada086134482448a980aa015c448c189030a3d7a447c05500ae17a47dc8183209113f602d80551489) (ReplayFast.packedGroup 6 0x24d61f790c6851b0a3449a4c6f875e0e841ca8d0298d71a144c687d298cf319c1c783a91805319e5fe839d1829317662e81c1035e300262ecbfd036233ea62ac1af1831313e77b8f2b02de3fe2620c08f28ed30ee77e816f1fa10c1618282d498470574a16858c98430e541d78d02983b05bc0b98f3c97f31cb43374bf3835e07044d942a18cfe1a341504bdbadfa4d0cc3e4bcd8e7a17d45874b4b84fa0a3c3484b47acee02ea58dc681277d19f633e982896332c640ba817102f23bca58ccff502e605dc7764b15a3c65a9c2e9816c9627118c222429384fe0a4a587c15b26b11006ba897a108024752586c3f707de4312583c16f02e63b8a581c3f707da427a57fc73d328200da57dc73d2921127e24f891895ef0f6ca004295852a599a2d2c5a510d52b6eba583e315b52bce3c1964695d32ba486283e921752bc68068d3495df0534b144aed8f8a08e4142937f0e452bae35394fa8caf5914a2a865685b30ca4391868d05b12ba61f683f321cd2b9e00282991b6a396c7348a2b1c592b8623192e885b30b6490a4adf9d82177c7614add8d0664a256dc759076d2b66a82951123c10486079812095af01e44e34ad3828260ac0e34acf80821fb43fc849d2c0e004c9b84acb946a07f432bc5fb0e451006200843e8193195c3ff80c8958f01641198090958b2b1480d831d204d2b1618b831920392b0e7c781851ea903c67c581832049039607880e51f7510d60a78434958339b43914abf80b2024255dc1d119652ae607680f501ce3b8255bd08107da4262559c183030e3e22090c0e701ea3e0a03ec14700fa0482550caa1214e42b2550c5eb0bce42a254fcaa1153e3d1a557c5e921551ea6421872d0f511b2e16f86ca840b08ac10246cb87ea4c3a1b2c6cb2ef108160a4949306c9073e0e78204955b051c0e34aab84d22842514c269145104b6083812c95534dec2a14995809e2652553c18b03064142552c1831dfd2a8e06387ff18cd2a860c181891f9d071602981c4822b045409d4a9f830a3d2a003c7f7000e02b254cc6a331752a5e2c68545152b23fc549d40928ad2a3e2318567151b055c2c64a8b902656aa543c7cb0fb92a1683a821f21112a0e18b831d20b103160e392bd01891aa6b9791a10d52026a540c14d32a929fe117978294f704fcad595d306bd0e3666e8b6916720e345b5400f8552003a53cca7914f62fdc0e08b2094f706dc0d78b7294f32fd466481b116d529de5f48be703822c720c8c44d099e064253ad8ef015929be7c584d1214929b646484d3099e3eca4c8c2270456415a415c82b1e1226422eac6cd0baa6472534c1011b2d23b620880368f4b16dc35c86990736092c8e487a50e1223b448c4a63880600da1b7c39b04961a6c6c2836e8c271f6430946978e9e1a5a52fd7fd0ae920ee125883a94bb16a499549d980aa276252dc1d903ed296638d853a94af00f4ac64a55809e1c1c06380010fbd294e25e944494a304042339640949f053c95d4a4b82265c32523c1072bf91fc63cb87f089370c0c1c5872f093529163a0939a9487162c2c491a730f928fe046812513f128ee02b8059068d08de02c8237012128de2f29010946b076c0fe4a338d0219f402a805b0a112816aea8019094910ee21d8171140928be794816f1fed28ae1368a298c022842513c751253116d62dc85b51ae5288e5108c25186e16c46164a2195da16ec2db85b31839287e3619506943b0e542f94a1ba0ba42e418c8fee887710ec7f74a119422317250cd50d1ee5285e12683d106e528562e6895f139d284663781c1168d283e181838b06dd282e11687ee940f1d34bcd4a0582ea3bba501c6cb04b20f5c10b862f24f2027c16e4a01874e092c90f49ff860616924fec651231504d610b813493f361e429f49f7878e17fc90149f58b0e04c24f9c26707e20c54622428182020a044f7c09b2cc5279601d80ef24cd26261f681cb257226224eec5e7029e220a3fac5b70fe913f61cb84fc890b172424249cd81ea1da43b28909273d0d7612c83d702f60d724bcc74712f2059c608497982ce1d1c59881c11861033608c853e802308bcc8f400f843e51c440180c5001e0044066495d830a04ba3b9c0e52ee6251238fc71f12fe4cd43b992fe8d93120c8be85c9297a620a09ac6c9027a10e406b83df05ba096c12b89c7006e04d49f8493387a2500a02fc46100bd1a5e399865511de53a4bbc92d70f1611b40ae80468cb71d3c32d8f648cc315ec2ad46598d7e1a8434840d18a3e0342108c2110cb25e32242d3e7244608dc10a843d0eba1b24bbc89cd0ae261c409b8157090a2764284401f8d320ec42d0801f22d5129e02a80f91969128e981910a894325e45368a7f12ba128454285a909451286251893314d229b425085a714b912864f2869914ea011432e869f0d2e0104002803b09422774253850b14c611d436185c90dee141411c986b057a48ccb5944a3926629a453689f522fa298c01d80410cc2297423b86990a1a128c34bc895123227ba330c03f0082494423e85af0b962a2c93d8697124629d43f08660926729b449989f312bb166406e8a850b3e25724f9ca7513ca27ca4fac0dd150924ce49989f393c62a12499ca6d13e62a2c2d9927b12461f844fa8a630906198649989ef0cc229724f7c6990b3627ba4fac9271142249448689f514b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ad439b853b060e1a942ca81a11dc22ba434886db0c2d2ba634482511dc6271417d82fd081e475c2f48ae89dc75adc3c28ec89dc31bc41838617a3723b22281c5030b3e167469445039726166c5d044239d6a108c30b85030bb9185e28d969f0c2e5d1a463c5e707d2447a30bc68904fa5c3a281c1651d6a06840cd85d10846140c12891b32252094435286dd05360a7c0eb865323720d1a281c16502c2271447684110c2e14f452c947302b20d2a211c47d1d6a1a943ee84230bba1b0c28d969f2e8e587c13e88c70a05108e75a87dd0336068477081db8d4a09448d986db0536076c0eb84229dc3271476fc73727693b262f383f507e6420a75ad6fd1d361f749a18737060e14ec08789c31d6328fc8af841e9d5f09442634ead93da60dc34484c69d37177c74d4eab8bce17a48994ea98fba4432753d7cb1a96316c1d88b9894d344f48a288bb029e17ac89b86f10dd61b648589143045a11747538a691e813a9e01d826b02ea2584ac34921a9663512463c90f0caa38da45dd13d0bd60fd489b86f12161193e882814f124243fc37886eb212a443c1f7822d08ba49542c1892311761f8446388430c9d3a9639694d69d43122c3ee8761124243fc37886d9126a0d3c58d4e9b8bce450274cc5e722093a3e3ee8e8d8bce441a744ccfb30ca352a73dc391071e2f3a73bce772fae619467d4e779a2a33a41c58d4a95b72cbc599863f166124d636c89348a0b1a9491640bd8d021a1c37c4083810623b204ec4f1017a5b5404e85048d8f1764bd181390d8e2b6a6decc9119923534c1d8cfa95bb0d3c37c4523960a03cc6de44c99ace02ac63a425f8d461a3c12f8add0992148c8d044c7898e1b643484e75800a127424a8dc09ce70f7c1a34e718e820f1c181987b22b139b6a5a917127e91cc618487310695028607e80a09ccf0574937473182ba50e4a1689a10e6124d63728690913b227449a90849aeb1acc35c97cf229e35d2624c7bd124645bc3f08e671cda13f41b78c489cdb33a4a5a8c729ccf615c68a4e639a2a1ea46874e6188e211b437b4e5f849619ba72ece5d030a060c7d14e5da07206247ae4e5b8d8614226cfc46d2d4111a62348d9e9caf001422b844b1d7539461e788da9c9b172c92e4501a5165a2217cc05500b6140217bc2f705f20242725c3bb1c930bec17e80909c8f167c9e44bed878e0f2c5f64e4391ee285c62d91b5192138f620288e09c771b1406793d69c731a6413a4e378d465f9a71ac3c3313d38ce06886811e6d38b68b889329c530c0cc1f4e059c0a32ba710c6931421387e016984c9c3b493415e430580aa0c1270dd01702de3d123e8c7570fa10dde1bb904d03063f0a1a4c71b06913866c968b3c9c2f0c6482b4a7ba112409453d8fe28af327042bc4d699ad23f8a708c5e50391383e11e829126fd10ae444842a9c0f2fcc4cf4e059b423454674954b1b31380e26a8da69c032ca45dd85bb1765283650690529bfb515c4038dfb902604b235bc0e70d6d10d60a384348f531a4c3d445b58b7616d2068c6c301a11a5e350869692bb05044ae4831813e20c26fbc3912e0935ce0ce8d729a93045c6a4412d827e04b257bc75915ed17563c49648890312042ea46598bee19620f7c21d03dd37d611d81f69be30e049dd46ab828a62c20dfc75d037d011e236804687271aac1c94d7d844e35f21bbc18703163d72175c37705d60f3c1e48d049bc33e0484f4ddf878a63321f6c053009a3ec20d1c1a307da42826eac68b0d0a14126e9c37b02be1c8a6e7cba3172a16dc5cc4dcd81e60fdc1158aee8c1317a43044dc380b600dc1ff8542983b1cf4a4e4a6d983a29b256bcad726fd2c0e581908707de43226dfc5f90bee1a2c34298f49b7b5aac0e542f3828e0472178c2f305e202426ddc0f501ce3ee26d9c7490f7248ac2ae4dadad6a2c62536cef102ee402a433c03d10cd274601681dd22ad241e07e936a8577241c15d493992722742506c18b030e3d8a464ca6d141a23226bfc1731afd03de07580f71f1536a607680ae9b4f509cbde47fb8ff61cec1dc47fb8ff60ee26d2c19d26b5368e0ba81711df12ace5598f53204530ee8028da3030e30ea6d1c18b030e05cc7a34d9f88da12fa6c6c23d28a9362e16d944495ff2bec0f98afe9b0b40940c290a09aff05e47fd4d73859e4d6a6b6d59d16d535ae81295971fc535a60b78f129acb0c3c01b4d4981320dec0b643a7ae922cec1d38b8e9a332fbc5fe8c1511b62fd2689c6b105061a4267fccff216d0fb61f6908899ff41c430f90a4996f32dc1c64c4399ba0e94621400f81d2003a678c73327d133be16292768d971b2c98783f32111012607f8048961f14c45874cd980f601dc2c648f3a43223ca644d7c5216d0c1607d804885ab0c1416a8c892139032615580c899ab06140c48f5699430494088802b234232aa63bcc7702f2328263bd09302ee3c3a586cb0d1dd205d47f04aa7954e31dc7b0400f8286003a586c16f02e23c3a55bcb0d156d33069a196ea997348c41dd4cb7871e0ea41d28c52996b0504567444988925a92583cb071e9932ce33f868b098132ae33f868b0991298e4028b4d073e2dea082c105170d23b623f88ed14c532860ba8f10993f05944e34c89855e41ba641c251139d31f6885860120c131ee5bf8b5516d6236c5d04c79ae9654aa63bc1871f8d) (q (ReplayFast.packedGroup 6 0xf1cc37892322de06840cf976b252a32ba1f6d76b2fd907e6000851d03f2069c0648fdd145a45ec1f641f983f2032400085af0a3e342c68b8c010e920f34624436f924645bc3f0836e8a3f000406481a703f2147c51686658b5e603a326c32d31b9147e6c38da118e630d44578bce83f3069c064800103f23f748bd8a2d0a3a0fb6510980e83f3069c06480010b5e177424185052de6091c0fc83ed0a3b31745c343edb01e28b20fccd871a2a368461a8caf0e9238b4bd441a780026024064c0011a7235346a580c91d123aa41f681a7221216f427a8d2e834f440c6a68cfb1a72174469781a707a2324428e8f051a8e109487b937b088e111487988e1006a023c3328d4503f231f228ecd4d19f6440c2e881a707a2324436283c10d4a46d417a971a834f34bc69c90eb30de069c49190330fc2153c3cf90f71a8a4dec47043ed9d52352c6a68cfb1a7230341e985c121d644241f3888d1e0a316c6a3869b04961acc48f40c98002352c0648b9906b716840edd3431a45032600080c919f6316c6a5869b0b5e3a246a68d390e92076c2e88d2f0d722e642d08d2325fe3a946a241db8b5e352c6a68c0d07a645b2064c00119f635346a58d390e923a242d78b990b42348c8da8c9107a224cc8b88e428003076c1ad800102ce032428f83ed1de2103c92988bb185a24d21f6c1db06b60004064851f02ce1774361851d2272309437383ec8a3b1b0c28e8ee1137a0fd437490b28a3b1b941f6c9c91de503260b391030a3a17ac0a785950bba443487e8935099a146c27484ef0de21bac1c196eb21ee0fb47cd9093221643ac793844f045a032228fc1db091b20145d08c5f0756333a000c35b03b6000428e8423996e0aea000c35b03b6000465b91031d5217ac87e910d0de2424c1f783f721d642fc0d0842280030aec8818ea9029e17ac3b090fd221a1bc43759093221603cc116845d0c9a147c2ee81810342066c0cf90eb20663e6c155804f091a00049ab451fa12608b43b0851b09d213bcb6a885507da3c9c2509357286609a483c85fd23a6418228ed1030bc64422281d1030bd643f2211c5dd0a3a147c4d4440f8846178c2f29130874f095c49a435b83b60d6c74d8a691d1e103c92986d92366311a1adc35b02ce076c2ca85dd0d860e9c2818b1b1d1a1b944d58ee88a07076c1ad81670bba1b0c1d385950a06311c35198fb23661304bc995a319ce0972623ca63074a16741d08c468a07076c1ad81670bba1b0c1d3859502d2146cb7585031d6a4d7c58c8a628a071f743788935070a53c476443a78a065334208825d23650d6e0ed835b14d20e9c2074e8f8bbe3aaa534c5df1d310d6e0ed835b1d1a0e9c15d8e8c86b7076c1ad8a69074e3bba629c08d287530961fa8aa094d30d6c3ee8a6916361b642818edf236627140f0941094d3076c15d435b8fba17743618a69184a2c6c37886e5306e0d6c2f390bc984b29a40ed83a7ae920e9c1d2859f18a52c6e2f385e921f529a62ee87dd0906140c18386a3021e3ab20edc1db04a648f40b385dd16363bc45348c2511764422534cef1106e4424534847d1d1d2c6e0ed923d02ce177474d81db247a059c2ee96fd02d605a401b830f28221f72207d3430a05076e13181db081e440c754814f0bd6178c3b090fd2212443437886eb2126442c079845d0c9a0fdc1f790bf21d61df4985488d8bba611c1f3464d845a0bbc428888d0c9a1874b6884a12c1e43da207c1db16363bdc2078ee103423bc2207cef71636076c20788bb139e094492d82a31ae216dc2d983a91761103e3ee8ef71636076c352840f0d1e11f424484872b7a3bcc0d38753138e1c8ca52877d0ef2231a779c3f51de53bde0ed8ef71de2165477b8b1b03b63be44e7825124b60a8c6c691449df35bcc77b8b1b05463be40ed85d1033e068477d913f22420f4467c857d1a013beeb799139060e1cdc29d937b08ce215477d82d50dde1e4c7244efb8e6e504480093dc9df3321464c839d16a93bde0ed8ef708fa120c77c82a31b1a29a277cc5951def2c6c0ed840f139e094492d89350546108c6c6c5b70b6634b2207cb1b0ba21f7439b853b033606840b2937b081e0c1c087873711da09449af91b30da66372207c737060e1a9420786890da61b6c14f91ad31b9103e42a87370a760c1c352869104a2271420784151b1a0bec17e91cd23ae0d1a6c6c6a50d2236346cb91b1010e5adc8e68785068d363639b8307053246e4c6e876d1b1a4c9a779c3e9223a42742f586f122353b8e12880369d1f496c49a883708452c6e58d81db1d1e3b8c778d13f0bc64512771c5952de60f9c770c3e922413a3e0ed87dd1dc2165c45d8c2d890630962da8a21185a16c46124b1b83b62c6c7478597090620dc8a24e8f8bba165480796f326d60f9c7e2912105d64b9c60b4b1b8fba0c1c352810f127260dc36185dc884748dc89e428185022c6a0edc4230bbe3a6477185d11d1e3a3439b853b26f6066c0d0816102ca3bc428181db11d93bc62ef8e991d1a3bbe0d08ee98bce17a487490fb07de1bc48484ee38846177c74c8e8f1dc30c1c3528ee09d6b179c1f990de918f5dfc3a992e28c2f0cdcc6e442388463ad435285030c2e44a446385dd00661b0c28e9837021e4eda463c1a1118d185e75a86a50fba0c1c30b8ee18bba1b0c574c10f306d185e21185030fba) (ReplayFast.packedGroup 6 0x59c2c48e890eee4c9c1808c830d8638cc37a8a331351057e05e815e848b1e244eb86cb14e502f66bf86a503f2123c12285970d0e0a0405e4245891e35fc35281f90a4e2384122867d05320a7cc2e82510cce07ea122c52711c252f475686fb2d5e021ca2a877e83f31e1c3b781f9077e3a9c2c58af326865bac122843ba9ea2c62122c48f264e4d0c0b387370b12162c2cc852b0a4e164c4708a2f06022b2c64180d1048a02444ea80551cb509165868245067210ec10783ef1d49320e74c96791dca24448ca8ee106ea092c62d83c718e907e6a7a93431afe162c57981f91632165c4e48d7683f31dbc247932702ce35fc2c58af30e6e149c2c988e12de6166418093430d4a07e41858c830cfa0a6414f94fd048e3814772891122a646541ba8d0b1a2e33ecc868c8699071a94a5e8ead1906021cb22829a9aff059c1dc415f8e6e0eec1bc971902be53523bccd7f0ef24432247c1c3091e26d2772cb1b0f3e4dcc6714ee1a2a646541b88d0b1a2e61bc6844ec982ea05c477a4eb581fe3ab2758cc492cf20e7474ccd0b1d32345a756d34328893aae05e8af31aed035634280d50a113a9667d8d4d07a23242750c6810d0e1bca74dc5a931353a662de8d0895572aac8454e8f99623534746c3c31a2d3a263a993389d0b1a04343847d2e65339e67390c107ee42526c6c0950552363273dc221045641c272fc03d00763bb2721cd4119f20e5c6634e218bea61126c6c22b2991360638c871d0f212aae871905d15563c7a6bbc6810d0e1bda4ded505137935d69bd91d12b99052e28d86c32c5a54da0a2c14502963f3a6b8d239060e1f72673c3f507e6421a66fc7810eea1c8a65bc67d2d6d320e34186890ded31f62c785d12b961a421f4cd77212e0fa48504c739b1a350c2d88d36954b2a947724c699f4a060c81d4c4998922f4262ac0990ca531265de85bd1765311e3978e5e985b043c49c4c259442362461b85bf1af5295652a8c2507620e746284c2598e60e6468a4b1b8d265e9252acbcf2d0a2d12383c7451b110ad615a8d668c371cbc181866e8a1f040c30d40038e0e29543ef88030006143a53bc10114ee5b52551c14d028240aa545c2ab054e3de2534ca691f79186e30d8b4b14ef4e541a74a698bd63eda516d50514b65b92500c3d1251d27fe0ba81791e851de66bf817120291db63bc876d0e45272608094449077085c1a3479b9076179c3cd49bd94b60b5a4d5c0e7154523ee545882291772c7c1e983d516a5223634d8e2090771e6c2f491188f3744742f5911a85030a04a3046658afa234a327d4bb2a6e1bda000c0690001103e747840e800349cc00045518f3627fa28fccdd19be3112281cb1b0a0510ce6a292ff1a450e9e0d0934286b739ecbea40c9a25244e2000c0010192059c1d38ea706b610cc2a885dd145a288488491110fba1d8428f85a1035e193c6134551800203241d3835b08663a9c0b384830aa228b428f81af184e29dc3a4827317e263ecb7597671831154600080c9074e0d6c21981670a3e168499487dd0482315228fcb4517a22ef4596971312461f848bb8b728867059c7ee435b9d4e059c6a58b9906b6177421993291d5110ce2d08d2315325a7c208825c874f03240b4816b02ce0004129923d0bba5bf401b81f906b628b45109109220a3f7453c872f22221f7437483a70b4206bc7508c18874f2ef45d98bc90e921ae434994d686b734e46a68d4b173230342e0835b221107e6bda8d4b1732069e1d78cc88193000406481a703f21544219851f18a2342c68b8d150e92443447a8b87122209cc8a98c87240e342424185d124920e9c4e7451f834e0004064855108663aa40fc851f1b1222345e884830ba20344c1c967d09923c9a28fd1030a3e199488484f5078e43ac0cc883b206623842a6937b18d235d41f6451f878e43ac8818d870a3e174488481990a9a40ca28fcd870a3e35e22a8c1f9034e032400085490aa2342c68b8d15170e34241d4920712461f849f7879f115f341c97f8d0e8aa307e42a481a70192000473d8ea90aa23624446cd7b111a4dec39b853a911b43dc42a92c88aa30f1c2a890ea90770f1c87581991bee40cc2a68d808dd307cc02245518e6e14ec0d096fd139e4d0c0188eb08a93120c2e88c830a090fb634d8a00834f032400081f907da069c6288d0b1a2e34543a48b870b4209cc6838c87299a095c20889c4834f0fb40fc81a7019200042a485511b120ad46b384f5268653340d0816102ca066c9bd8411006e095c65883c321d240c42a790e484af095cc804551878e19948bd93430aa21a6c41d86b91aba16845d9455198c616845a245499b0e368428f84f51af1147e63983c72ff661ba1f6c1f9034e0324000851f139e094492d83ed1a16345c68a8d090b7a44445c387dd0b421d8432743ed83f2147c064800107da152415a93431acd15264e7934322be37dc5e485a11ac10fb60fc851f139e094492d81a7019200046c38da11af20f1c6b890ed30de248c8b783ec8a3f07e40d380010ba2147c6858d171a2a342490389230fc2210c6878b870b424bfc683451f83f2069c06480010f36147c3748d89056a359c8da92ff196206840cd8d9507865dac74290e920621cb4349886b0a921544ba988fb293e04c2374c51f0b5e069cc0780c88a3f07e42e881a7019200046c38da11af2))) (q (ReplayFast.packedGroup 6 0x32c44a588db2d7a0ad434994b31b2904d6040814502be04c439382b30eba187457c839d03e632c4b458135048a5e44a31937b0e36365431e835b0d26184448241f3828a33ac1818af906523654328873d13fa59b498084152a0a07cc4e24329849a0e74349866e82bf124c32a8328828b10cc0a2893107821e9c1ef893107820e743f8815f0606160c34c869319a652cc6714433828a02041e083df086604c4159866c88671cdc24986550c9909163939791042e5c2cc3a89050fc21c1a0a2c39d028a091409882b306ca02043d383c70a8e1a6434984328a8f091409882b3073a05141b287a7078e1c9c04087a11222454c1dc87dd1a8e3a54883854724f51e9e0988727073a5b7c2c183030d321a4c669933319c50d9639380810eba5e448a7821706ca61d409a937b0e0e245c46c835a8e0f210c3d0869b14210d6ea31863d2fc21d9c2a0835309aa20ea122c1451e0a24c41ce83b902be09141e38d4706b61a6434989211a450d6e1e38cc906061acc3d094d7123216bc1ad9289090663e4123866e848b0e74743949f2dbd057e397815f19ca3324a5986b3048a27aa2c1d6df2dce0c0c3598ce4828b051445f85828a9718fc2a599248b0704c43938931073a160c18185f30f4e32944fd89b50e0d22fe0a289310ea60e744a583b91d0e4e043f8d26b2dbe1cbc6404145873a02040c085f7028a04c415987270cda0f44652858306061c1c3d3c6990d2632749998ca88e0f1e844889153240e328c33782470496496c61f466d82621c9c1ce96df0606160e1ce8c8104ea17cc93586990d260c04669897f19c5051624986550772252c1ce90e921de11743b0875d0bee1cdc3c88369066604440a290311fde160c96d95aa86531d742fb873728220ca43c8454b8a961d92308c72d11ae1f84301928d0f4d151e1e38d391992151c2d1c72f0fe111a64da932682bf1cbc3968ce2817b1d3c39a94b88103636c0408bd1017a04c40af8b990d4215ec0b394c5170e0e247388b7282bf02040af44198cda484a159c7410e0d02060b3808129d6264a040c1670102285c35080bd0e7633642d4816102ca47bc37694f513f20acc0d08bdb15fe0ed2159c081142e16a41598f3312960bd41da4081942e02f416d808103421a8439d98e30b520e9c8a48ead314a1a3c3438eab1aee39840ad8bdb0a86184414e83b481030ed405e8a170d4247bc0b08cd9136a16a4c71873b0f3a0e2409882db184653d451f8543155228bc2458469096a02048da894b1b7a227455b85a3117e22ac20c81731ff928be3509445314a3ccc4a586c5049e5bccc67829d0c2252b24a5c94b1d1d285e0b38993817a264c3ee83b9140353d43bc49d7a6aa206a234c0972e8e11a4476cd750d4a05840b2847d1d5e23b24c9c5a7132602f429582db0772511433d81b4932702f43ee46758cea19ba0fcc94b1d1a3a9205ec0bd0ba607e24a5cea52f8e5f4a498c7490e8e360a3bfc3d11c5a2402122c5a119a507e605e824517322f442c885d101ba2ecc35c81f88eef0ecc6564705878e553c3df4245848a070c57c80bd033e16442e8816701ba35ec68b8da1073a1c1463a8d4d07761ddca66852f08224dec6d68b19138a5c7c12b97f713251dde15a84c92dd63c9a382c24502ce345c05e859101ba36841ce85d11af6067c0d0929519623534126976b07861af4436928b123a1c14a5988431b291c166d082b51ace19b4498424593c6059c122867baf86352c1ce8cfa848b059c05e85d10b5e091468a8d0b1a121d2435c867b18a21a6ca6b872f197919ee0b38d0b0e9229240b28161017a16440cf81a10b5e4a546438cfb0cf6248c3f088431a1e1974470852f15fd091605e85950ba216bc122980f078e361c57a8d7930de26d4491916f142e31c4c178cae848b02f42e885af048a34bc69c8d4b18b61a6c12587490d72481ca6b89230e0a6082122c167017a17440cf81a1252a34bc69c8c911d4a0914c37466787120e641c78cad18b5123e7968177221910ee8b88a00817b497405e42f99c1205bc6e342b3b19203fca699444817b28f40af93430e6e162415980bd09ea5bf42cb86810d0e5a8c32e8a42817b0acc2478167017a3ad49a1852b05f210ec70d42f98b1616249a181670b32149c47082f90b26034456384930cce0bdc02d894a8ccf199c68b8d0f1a2a2e2c64383a907962f82333c38f1c0a2c6c8228911232a5dac6588df7195110ee2c585890b32149c47082f90ea63ac474c96791636411448891952ed61cdc2c4858b060a4c9c18086671dc2092c1e083c718ea4a5465842f994e6352c67d8d4505ee2c6c3968c911d4a4cba159c48f02ce02f475a858b0ede0be415983b916310be6247876f264e0c0405e86e70db61bc40b38eb5268616242c585990a56149c2c988e10d22091c0f0843b05f2199c140827b1a350be60b281672eda0be472482608ccf59e474c8eb1163664ec822443b9a9633ec6a28b1b073a2fe21adcd391a9a16f46974299a00a1eb4140cec9145d0946bf18245a2e2285a05eca3d017a057e5cc8bcf02be2ef20fccbcf17a22ef43a48167170e0d6cc0789eb1892166427a415f97a2059c5c3849b16e502f651e815f017a3a9c0fc93432dd610ec247934302ce162c2cc852b0a4e28bc4708251048a1dfc71983011905094629388e10a5628bc2cc848f2686) (q (ReplayFast.packedGroup 6 0x22543f0919102ea4fba251c59d0fe91116060906886430f44280989e85e31434a3e42a381a2020463982a30fba0c84222816707723084178861112461f847238d5715e215f487c8b13220d11166a0859f0b790c8615180d1010231cc0b383b918420bc41908d2d1a8234fc15ac59f05690c862228d351aae0c84903872b124a11a646c94630c7a4a42222c7490b3e1cbc9e48917122223648a992070f7234cc35d92912ef63232178cc731a6e35646a18d5b0e5615f42cf92dd088a3aa2151c0d1010231cc1518167077211a425185990b3a167c6948d5b1512354c5788737074e4d0c430862502c208040008a3f05a6162ca7a82f11b59128e61083b918e616f42c08611124e248c45092890fc24f2469a8d530e6e279c4868a65094634a2308d27b240e34c22c0cc730b7a308469b8d5b1aaa4f2448c88a12512243448a8a650e6e34ac251c63d0402169c2c084a288d33c14151c08108d20a8a2decd431a8234f438893c888d3167c6a0816706410a8e068808102ce11a46a18c8f19f20f441514469984231cc190846927910c866ad8c990642340a234c91122a64654234854799364b5468244698e92481c3dc86bb1919034651280d08547350467c8c8f0b3e236a068d8e30ba20a8c0688081077e12343ee854908d213d2151d8e305450aee2be8925125223643f19291312e17b2151c54901a202043ee900f0546120c2e88167093651144da82bb0a8d160e1df90968a9317449a140d18ba24d0c06841eda31e31fa068c1ed01a202021ceccbb073a333a068c6c30906174424d80d10a921f6c2038cc7136a1a5c69e87470756120c0b396f30a9733e450e8c8e8a93034424185d10936059c4da85479a82331c6908cf91c861cbc34c830304ea19bc647824b2de63162068d8e301a10eae0b383b481a3120c2e8849b01a2059c4da9445057716cc1dc83ab05763ca42a38c57198634a467a869b0606311a2a3c2bb149a02ac62f8c450d321cbc181867510b50eae2d987490906496cb7982470756330c67a80cf19150eae1d58cbb199e31fc1ce8e38875716cc3a48c210756340c0678c9887571a64baf872f1222216c8ca86bb276232120f6c0810546638c6308cd10756356c0b3859f1a0a07b49e542a3b1c6059c151451f9c2e422224dc05500b6396a234d1110bc6179488391010a5627240da42a39a0a33441818a911ab60a8c0e184830a925bcc64d981b25162474baf84458b4e34aa20cc4191ab510ce7f28f1488370de47994419875e0ea466844038d6a1094450928909c230cc53243679ab60e846794365874263b21adc389071e32b428f432993023492192c38f0a3d0c863a48a1c856b34448ff93fa85671d04bf141f9873a168420c415fa38e1112067c3950efd033639e918a8103636c040409d819a0c82040c16702be1a8404083b52989020604e8b7317a22e1c5de874902be2e64bdd85f316ba1a8404081a92de646d424180cf026216a439d853b03f214fa128c3d104a10916945892b2fc5057e0b3815e842726d48da415f813a2f3c5b98bd1177a2e1c24d8b98828b5c8c1a84135a20e40dc2a69110813b059c04e40cf81ae037204ec0cf013a345cc718e990e7602042d4853b080a33ec002853f0232342468587490d420374a6281310712344449389252512216446c8cbd0e560d5cc738321064a18f418081e30e46401c3ae8d0f326a2e2a067c1450386362457c809d0d4204d4098873b0102638c2d491ef1ae235346bd866702be4d0c1d38245019e46e40cd834719621d74100976b1b364adc532415f8d4247bc2d48d71298a1cec29d83b502323534350815f19d632c439597b881af1a8436283df05ea4a54b8d8e3b01ae1eb4b8798492899051604e813502621a84159873b0102638c2d4853b23de53146b88667080a0ed408c800503f246d49a181450b5e463c64041f982320acc0af814519b6320466b817b8b7a463a0afc405000a1b141ef82f52de661d471d8489090e05ec109820f0c9e00dc20d965a828b1cac1818dbd12960d5cc128856826b278c04e40cf8b4e4ed464f8722813b19ec0a283df026a345c68587491a2a292465e872f19f60ee404e81310fba0d5c1b290c3171650e4a1686b302be16bc1f48ead30a606d204ec3df0d8a292468b80810e6e1d4c7828b8b0d660274022865d11c2637420d836906ce26a417b80cf1c7626f204eccbd0e5e1b1468b8d0b0e92292468796f70d263144a6b81eb0b5e3a648098469013a341c51a80ab1e05051609a8c871a2e342c3a48d15010239dc65e81f9028907ce39e84150806462c210863d11f9057e685813102be343c3a494d70d324ccc683415f8e92210c3498919122e535c94488d90a95051639786bb2dce1a6434988ae826b19ec09a8d87028a0f7c6d0874902be352c1dc87dd10d1057e6748f051a96366435989f6828b368433d8caf07a21d241284135826a0f040a2808107be32c4126815f02621c9c1d381f2848b169c12b93b5138904d60a2813519d507ce15a86ac826b07cc09881451b1204d46cd874b073a0ca46ca869f0e7a091448b885911b23534990972731cd09161228130865359646a64245a2ba4ccc6b341f3828a02040afcd4d0e6e0e7467583b90e5e057c0f980450cba52cc0f198dd056a0d4cbed885d12dd07ce6758d952fd6210c13c8c7482bf) (ReplayFast.packedGroup 6 0x46e4a7a839d02da022c034851f013e07dc365882b328a2f9a068c0cf0b2a1644068810f237253d41ce80690506490c067816d014a607c36b851e8507033c068810f02da02942c894f500d2469c04591b909aa16541dc87fb0d5e60dc3e396f30a0a19641f387f081a303442c892430506033c06888510b2a164454387dd0b96173c3e187c728624a5406781ed108e1a944f681170226026404b8e211696150c29e8653080a1bdc281863d1cc65eac336cd4b0f5235122a1cc2306950a0e068827f8b221de2068c3b90352033c2ca803301a21f5c3d5827f13da026414180250a0a19b213fc0cf0b2a0ee40d480d12de61f5c1f387ab0d5e387c2c880330b2a0a342a1853f13f257e413f428d8db60a3213fc1612de609fc3d9841f2f5e485c1a395d923d909fe49a86eb0db2095413f8afb0c9e274c71b85dc81a30ee42c880d08daf1b6c37398368a3f0294a7780c90a3e1b5c37196a690a3164458c48479fde05cc875483b897254b23f8c3b70bb91ece35197928cdb274c2ee45bd8e7616f491c4523829e2a8a220c5f70906501a1cec10f13d90a9e3af834c84df471c2204211854e09ba067c211073a4e44067866d0b0e08440b383b90f661de48dc85228f67148c0b3866d042250e41ce852b1d5a0ee43e04395872a0862291c39d04224e44291479586f20ed22d5c03d00824022291c5ab0a45189607a96608a471e541ce85231afe033c108854503021f0407f86250f821de47fd903711fe511452994bd1032122c87a87b3220222ac22980f50a311e561ce883b019d148e10880cf0f2a35fc10886cb019e1514291854b2186425c3f88cc10f82135441dd4f528911fc611580f30342066c0cf90f1206e3e7c4ae82ab13ad148e31287f104c6084436580cf243a060488890c3212e053429185df0bca178c7549101220e14ac3fad4bd0f811fc613186250422033c2a290c3212e2c144288817034243c44ae819b206d1f066d181b48f671f040b887b322211f0651b90168f671794880451f826239dcc0344fb9fc605cc85944db8d86461c37c42699e62426c134906488c729ec28f8fe285471e1c73342159a46332462d84fb1a89084606782a30ebe1734c0a91f322fa59c4b7e906d08c611043458489139e08444e389d3042a1dec8f684da8c5b18b4ab947a782ee05cc76e4711820227ba363c4d5144d1ad636c8a768d571d8cb1b42a38546033c1ce85a90272289c3ee4697892e3a8a219ceeb08650e762e680ce854f0a9c1ce467ba0ee422c1548f98876f1d7c1db45019856178c28046759e1605bc7ef466f8d163a12336d815019d199e14182970d211996c7e80368c9b1c5c2ba462582ce07b2308c04f0d551766a3186288b7b025c8ec45658aca1c8a018c0350062110404681248af31d6c2bc45ab8272033a192ccdd0649152e24688051895151e028804d1ee911165418fdb062a3f9a1cec2ab1ee90e560eb89d086b73fcc0b78f2483db31bc0f6839c865314ac2ba4325864a310c65d42bb9fe60c6482f42a3819e28941f181392f321764be881390eae176404385750d8e1e1c8f6426fa0d63dfa109c6c52fd107b61c783a9197d033e067808082c301e403b836b1475035e2d480d18ff657a2067c1c101020a8cc6f80cf054603446968c731a8607b469f84070c4a1f6c1c48d3d01ae4fcc0b08c590e8e1e6435c8cc708ee1434938869d0156224c44c915311365d8c42387c109ba091c15683c10182323c94986c505be0b74137950503d6011469d40d78c4a34f43a3840707121f6c06e8cc70d4233e41da877f191e1b1417a93d50df212ac06b41ed82ce033c6a180d11a5a181c491916f124e22843a086b918e6331c1518cf90a960e5418183df03da3164125837483db06a48da9295088a34820b0d5031a41033e2de861101020aec2d882a3019e3344666857d0946330c0b38cbb0b563344509873b29a60d6c1da821303d9033e04082bb0b620a8c06881670e7616a4bf88389076a1fec0d480cf1ab215f40b08d2b0b3a14342f688cf119622848b7890d1aaa26042a341619522356423e933302c2353c51f88d30c9a3552067c2a3076a06a42d487fb07121cec04082bb0b62034435c87490f72248c8b78329266646d40b08a3f019e199c2f98d010cca33f2333cc970cca324a067c1a9236a11f41c485a9019e28e45c5864d8d7e344c47640cf819e0c0c1ba8c95048e1962194c7490b621934333859d19ea033c19446678e921ae42d887b912521f8c336866f0be634043338cf48cdf1d2435c85b10f7224a43f18c8b0cce325a336c9810e921ae42d887b912521f8c6928d510ccf15f48b0464d8e921ae42d887b9124a2364493928911421094532890d0402349c67a857d0e56033c6d987691916049c1a98e728c4b1f6c35f86968c23278c15143298652322a15dc2bb0b7b637c15142bb85460aec39d85a90f660eae0b387fa8577034469b8749010231cc5338cc505461cec2d497f10576167468f8167136a33dc1da80cf236a323215dc08101a216f469982a3198a1cec2d497f107561cac69b874918e60ecc67b80cf191a1b1417a8981057618422dec7db054514062f590fe8547636c1518cc70546333c15180d1010214042cf8cd1198a481c49187e12732332c2c0d4b32665140606880810546167c6688cc51986481c34c89271246)))) (q (q (ReplayFast.packedGroup 6 0x217424d87a690bb629451080751369215e2bd80030e621f640e147318bea1cc42fb927b17a62f2c5e08bdd0bda1d2439693888e63248c49487e10fc617b4bec460d8e3a1c6400d878d2ade006c306430580361cc438e8719060a1e341b087ad077e16242c592b11c91195e0a386568e6319fc34283050ded195e0a68df8860b0d8423887830e6263241b0871d0e3216442c583050cad1cc61b0801b0f061834342867f0e61195e0028ec71db237b46e58453092e2292306d51f040b000c3b0871d0e421c645608e0d1d066454102401b86c2000c38e85f50bee17e438c878702ba1e2432b885708da006c2c38f7131e6395c42e94bd0f12195c3c3868d0cfe0a7400284050bea183242ec04700ae25f44bb801518ca07544058e0a90af0d843c48787108d213604591a68caf0014202871d0bea1c6411d8656900300142fa8db91c6228a474947af80f601d429246e38d1a19fc571965c898b0a8400284050d1619fc26285f5189a38c45d48b6d03d62cfa16cc32d05b1147e37192d1044a38ba17cc053009a377206ac00508a6115475f40b187960f54592400386c253d400180d50162555a06ac09701aa1eb433f91ee81ab16441b0858700061a2c17c89b500aa01d406a85a731490be628f859105f217dc2fc83610b0e63cc342868b0fe21ebc0e147f18e3a31aa3d7ca210a1201543d3c3130771147ea5e800289cb3b442f28ec088270014202810f0a561e9a001c36100061ebc5728003819e0d842c384e506c21c743428dbf0006555caa282f91442070c9a387d30f5a2632001c36109ca36fc2fb85f931e6147ca1887f10f0e200400181c30826021c75644138e421c742fb85fb18f1000eac28413002a0014202959314423b0c73f8eb91dae379c71284d1045e060c00147f189ca0d8434293470fe2070a423c6850cfe1bca28fc0cf06c21e0c342851f268e070c2c387f19b7e1f1e5108ed88a3f0d8428f8ae50f5f14aca9d47a79966544a398c7c50df1147e28f85912a89147e1b080970b16169c1b0878308e21c74342867f0e32560c02486f886c3019428f873104161e9c6c08e2b000a101438e868b0cfe549c2628dd5320615c404097091622309c6b78d5f06c2653c0c38de68f4f46e403247318a3e019438e86850d16082ca8b880100f6016c8368b110a1201a4564883b2a4d1c4e2d985b715611b8e9688e588d133b2c75f95f31bc51a0e1488df48cdb1a1433f86f88cb3044c4f6460d82c664b4508451f8b2201a2068c6850cfe0342272c591012d12be03d80790e25107e706816f3192372a209c141029a38521f3cc3718020f1c60643b79826302c2be8c0c870f1a843d741458d121a0c57440d18ac61392044c5cd010100c61f380310bee19fc2fa868501a25ad4b3e971f0112021c33486f681a300c4346872101a205141c383e703522a1c5728e9702e238320a2c145076e1eb401883e70352001420296eb2e3e32ca1dbc3e7006205140d4867f0e321a149779804828b0efc01883e705160a441db84130f96164401883e701a21c844008005080a1c7434585f70bf6026457b814528724a54b628b4688270f9c01880d105160a441db868527d50ede06786850cfe1f7437c86f503ca542453c808b234e645214bce7b150900c62c8803124e600c435083e701a20df4c6483b32dd60a5c36087d715b90a5e1f380d100620eccb3e808701120df4b75971f3192033c35085430f4e12bc32c851f26de642a018c59107ce034401887dd0d820a5cb3e808528721b8c57b42978d4a16548e1403181a253841db829707ce03443bc84d5234e46e42ca808b00ee021400094452cfa1724c7d9205135e1afc9d094130ebe23541a6803111f20e521dbca01052f0efc20f80d1052e1f743609204852f1cc4068841f06fa0f9c1df829731920de41c480cf01322b7436086bf0a860edc0d986fb0f4e0324202846b0cda104c30689d28cdb18f4aff81a30cd90ede1f380d1019e52541bc98c906fa4a4c1df8297083e2b7435f86c10a860edc39887c6876f13548d391b901160eda3e3cc5507cd1cc6068841f06fa0f9cc6480cf06f20efc14b95f90f8e1f743e187308f8f2b7436085430ac21cc220fc3e7288a0214a1c8087011227241df8297319203441bc837b06fa033c20f87dd0dc61f0c1a5441f883e1be410a86fb0bba1afca0786688f4f165426046e38b9609da36bcfd503063d42329c74127b5167634f94fa8a8749642ee44e59cc22a3220fc6c30d22139437c43e787ce164420f43e78b220f9a0a2c14506950f9e1f3927307ce2c648dc84d501a22bdc3ee848f93fe123a1f3c0d106f20f9c2a1884d3001150e06780d107ce1a842ca97b10d8617748f7851f8f56504a1f3c0d1077e1a941f386c10b2a5ec21f3c0cf0fba369c8d3808b2372380c1df86a501a20de491e85950bba492c1f3441faa7601a21f3d4ff076d0a0e141859d0b3e306a141cc190b4230d2016c7a7160d00ae0168023005609544e542158d4a1b04b9981012ad5034606883b50b2249cc14180d1076a0c9406785951c3e16440198a870fba1f0c3e383e7021e469ca7a839d02da02340458069014a5a9c0fb86d7126a46cc34f86df18ee140c20f821507de2aaa1f3c0d1076a033c42889ed2cfa044c08b973a850703441da8325019e165470f85912bd21de426a810f234e) (q (ReplayFast.packedGroup 6 0x3e00380050896114c75b8ec12a7206ec0d683771bca003c71140d5800e394c0288e65000a0104965935704c650dca0281d48127000cab14065918a000c5d64063892a1462024c007000a101465986852dd6511407f8048809b041c0c195c680931624b5b401b80d2001e00385910017000c257805b00ae1c742fa85f720da33645888ad515922b34568863f2b6d001e2d4804d00161bc4026801b00ca012400580070b22000ca93813100c6024c7538c391d25024e02685910016006c024800700c6024c17d871d0b22001c39085f70bf6135463c409380061f72031d527000600142028ced0e3a1a1411f87dd0fa60f8419780631d4e5cf4a0e80ff06a1018e57180630541013600d8065009216440018847297a0d84026401b8006002c003820d00ca01242c8801b0de2000c026d57504ce04c200dc0030016001c1068065009216443429527026255d43d687dd1972000c0058007041a01942fd85f70e3a1a142c880492a4e04c4aba87ad0fba1f4c47c801b30a217e4145810f0416657c01b8ab902a6024c2a2804c80cb0124005859100061a1434586ed0dde2c2423284ff2a4e1c742b886850f9a070c04087c6809314ac003400b8b52002c346867f00ca0a7c024826b0b22000c2fa85fb0fba07f4346867f053e17d457388012e2a108a032c003000e0124135800b0bea1b8c3ee82030d0a1644005867f0d1a0a7465c40498016001c2c8868d0cfe012414f80650dd614ac06a952704160c4c52a835080cb19fc00180070d0a1be442695088093002c346867f2ade0a74177400baa2e001e00381e50016058caab8065035217bc136959d000617d42fb8b7516ee2de459c80490c7e11ca136c67f0e320a8c3d8406583ca058caab80070016166400185f50bee01943e2959d05422dd45bb8b7916722dec024863f04da4b820b1c16306260ed2177c3130775058e003985100ca001420285f500160bbc378841f02c664545ba42ef83521644001871d0d0a19fc37987dd131a5ffa032c065000d099e76c85e31d9d01960018e6700c9079600396b50b22001c2fa85fb26a2079400580030d0a19fc0d494bd0de61f74151959d11a229e20f2c0070d0a19fc145811f00161bcc3d683be8017000c5048064800f0014020868d0bea19fc0f284c50c1a0a7caab8015088e2b9c400826707ea284400584570c8618046d88df305de051c42780072b0d002e1338e3f1c16372468682250016051ca258a568c1b0794342867f16150c16001958e83cb13142fa868d0cfe17ec306829f2aae3f340f283048c1b000c2fa85f70c1a08f4334847100c9183626285890d1a58422c4c0032a8113160018591098a1eb43f887dc898b1a1433f866d098a1bd433f871900061c743468721112e542411e829b1c822b0474b89f31d051316135866d0006542411e8b17098a06a408f91691c31131633680032a1208f444b83b9322a059c53c44739c7e09b61368dc885470a8c03244478bea17ec0fe436195c618320f2c00303c90d4600284051d1636e46268dd9114a3a42173cc6705cd018e07f85f50bf64d442fb86ed0e3a15d400284050d1a1c842fc985308e6111c8d28dd506a2018cb0e42e7966a2c8c1c88b2482a717dc376820b1baa054c00284050e3a17e438c9709088e374c2398e4a809b376c06a82e706c2000c00285f5009a378c6eb8b011ba10d8606a800500821f7c3f787ff0d110b9e00280411d9a37a402687ee841b08fc6c741f1873607c2102c68d0bea19fc14e9437142107567328e5305523792001c20d2562000a024c0051c621804749400385ce000a00dc01b045e088c722401b9d02088472a40038092081437884c5000a101434582050cfe53cc245820d0f8a006cace836100921e0c00185f50bee17e4aea85890b1663cc5638b7516ee3dc40ea80150cae178475d44c58036101c1b085890b16083410287c5003656740018e492e5e1312024c20d25620d842c582050f8a1c7438c820d0f1a1bbc1b08471003619fc3d880031c9201248d3959d098b2dec40284c48c1b0a8400285f51d2e3b6c6e58a2b1c81083610283610f0e1e240ae871d0e32001420287c5000617d4423804702c625da102c005080a08143988cab15ca0832182d5b91ad908363988096840b006c1b0857b000619fc10287872b721cc41068587060a142c3ec81c317262e845cc859b0c191cc600d840706c2081400284050a5657543c3801b060a142c2cc95b90af6000c3ec81c30c1b2e5c5cc85b30e61081610282e7a9ea0d82102c20504d719fc34286f484cf099c1358db0840b0d843c4951f2ade081200dc361000a101438e868b0cfe006c17387a702b6215c65594f30516328228fc0050896114c75942e7803617dc2fc83610b0e63cc1c48003000a10142fa851f0f0e1e0c3d387d90fb6070c42b8cab15320b9c3068b9b173a2e5c6e78ba10d261cb43a58bd48c1b550ca8b85f50bee01644be81d512ed0b9e2fa85fb05cd147e00d871d0e3218341b085870f12215c24585f70bf263ccab7851f1d7a001402080152c020534741485780360d842fa85f90e32290a182c6850cfe0c1437b47a78036025a306c78d2372025a182c3610d0a19fc3c186f880370d84295871d0e32006c182860d0dde1bc43c6460d8c1a0d8418287d90b32142c2c387ad10ae16bc34581c32686) (ReplayFast.packedGroup 6 0x2e8a1f7c18907de0aac00d48578d0e163c9a34657a0ce195a427d3a931cd1c3e0e0884f01022fca1d6c3ad0e1d213e02b9124908f4d6c7cc480189ba2284c8447f1878e02723e6c65126025414b36409d80d215ec181838b0cee21643958357013908e6516950504725fba34ac5bb07a60e5c34a84fd1222248c8b947c7974a34840e08d5e81474e5c05180e08f8b1d4419247b5a2e2502a3d8cb550bff2d745a98b630bfe2d941c887b112224cf442187a316ae2d7c2cc871f8e3e4bfc5e68c1c8f632d4c2ff8b6507221e9c5b383c716ba454c8ca9225329a2d842d985b716b612145ac45ff96a22d4c1c583030f4e2d9c5ae85a90bfe2d6c8be8b590b6e1c1635c87048bff2d4c3d38b67078e2d743a485b30bfe1ef23d3cb530f4e2d945aa839129b61d645b1934316ae2d4434c830326f20f04bff47a78fae5edca6c47a5985a14fa025c33500951db636d82fa8ed71a6c3d0476783f62f1c3a28be289a3469c802445f84aa3b8a075c0eb09a21daa0f2c72729bd07560f281d487971aec1e5845e8e971a941894731872209d2132c26511d1028e05182fa842b1b0410a98048e430de41be87208e4708ac96383628e4311940d1471d81fa4d2a001c003237500ae001802a8e23000c3884215800608522a1c0030a8505160018144851b000c146471980065ec22b2c0030ac9199e00186668d6b000c35a46f980064d6237ac00319bd1b8e0018c7c84af000c12b46d180066402287c0030a1d1aa6001876c8d23000c5a5468d800624d2345c00324b5141600185048d13000ca784685800647e233fc003306d131e00184c68cdb000c5874657800658aa149c0030525190e0018b14822b000c08a463380061aa227bc00309ed186e00193aa8c2f000cc7d40a18006028219bc003066d183600187b4859b000c16646058006365a300c0032c3117ee00194108bf3000cb4a45f78006274a2fac003328517be001924a8b8b000c8da458980065a9a2b1c0032f7d132e00184ca8a3f000c3684513800646ca273c0032de51396001923c898b000c90244b180065a7a04dc003013512be00184e6857b000c15e44738006587a088c003022111c6001930a88cb000ca77444780064772215c0032301107e00194948833000ca344413800652021c6c00309610d86001945c869f000c1a7435180064712192c003264d0c8600191e28627000c8e143058006250217dc0030d210be6001872285df000ca6842d994061bf2151d27b0e922f02150c0031be10a56362989884db0624814426ba40244ea133c76714161da212fc69f0ded08fe1bc8f9c83cb1ef49f193f503c907560ea87bc846f000c9944235800605649ac4231800603ec70e420da096062c0c38f5a8417298c246420596422cd41d18b248407000c30b41fd875210620fdc741323107963a48ca683ab1d043a48c28838706fc6ef83d316fd06fe59283c7164506ee0019624835b000ca0941a9800653520b1c003279d057e0af8bfb1829057e1d783a917e9054e00182952f15052e1cb861a81ab16cc98440d18d760c82065d14d02bd0316ba38d74812f052c37d409384a6097a00ac1410029001e1ef800680db0e44c074069871639c2032c3250719018e0a180ca809708d416c40498eb231e200dc0e7018900560c28988801f051c319400b889e2652003c24f037d00162cd87a48007003c00185f50bee00140038977130618fc4be4007801e000c018800a800b003c02b8015000612bc02d8059000e00142028e271d76050400d848b195618142f0401b801e000c003806919b2151400d800b0b5e12bc03a8023000a02ec6e480d5093a259a00dc003095e016c72b8057002a01640258007000a01047118e531d6e3b4c0a0822307fa187c21587de801f001c0028405001e018c655400f8006006c003800f0092025c0369517000a115c02080150126177c06a8065093a372c6e386f12a72367c06886431b6a0be46d58daf0282060c93483f7237236da06ac00302ee00c46e34093800e000c34583050062165a036c049001e018c73a80d500ca17a40bb8dc080c7001c0364049801e006c00380970092018c00a8007136e000c2e280052a2e372424e8965174e177c76d8ed70de254e42b18e691cae389c57e8cb480c7000c00d8007012e01242e2858922fa6122024c01b001e001c0028049136e3b1424a85e9174d0126049823d043617d400185f708e257fc003809702b6162411b8a09002a001402480630bd22b7c7278e791b8254e4028814d02ee147c56740638d1a19fc14e8e75002a00140208a9b174e318c0bb94291b82053422992a300c5003e0038005080a025c00795171955003e0a981631392003a0b1c0070de23b52007c007000a006c04b815b001e3b4c22b8015008217d42fd8e650c86058c5718e7d2a7a05340d482311ca60144965826303f906a62fa85fb03f5058e0038005080a5e041024153800e006c04b80071d82056c007800502c61394a9c8eb702a600141fe80071d823b4c22b80150d0a19fc20486f710fe229c28984cd09a224f46f24163800e3b04769800501aa054e24b84131b89035600181310bea17dc6b0863f1ac5003e00380150006001402084050bea17dc504858908e2024c73295ff046e086c11e8e7d2a7a394c0a68051001e4b2c9ab80d5286e0a940ea8a992ac1))) (q (ReplayFast.packedGroup 6 0x25c11d9057007e021c047808b134241c402880bf215603d410d80cb0fd220bc0c095db019e49a40f7839f2a06098c2c140cb810e01e40478141029e409485789a9151d02fe84482430696025c11d9057007e021c047808b134241c4028821b023e428c64480bf2a5a20ec24584bb315242cc42586c52ac23e2c07383552d1e032c1fd85450816277443f90af0fd2159c0a0902486ab42dc8528cff07fa192c472840a817f42241a580871fb21b0c9d380be823f2944361811e812f42dc22d845708a242ac85190a514a20ffc04b434ba1120d2c1d58355034242d21d5d1b91ad10d568448f1301da08ec82b803f010e023c04589a120e2014412190b7043606041d590af06aa115c851852702650d560c0821b2112090c85b8087011e022c4d0907100a208ec82b803f1e2603b41d590af06960d54b2985df21660664295902510163f8a1aac141065e40921a5cf130476415c043808f0116268483881d104360604850834b1f160d540cb90248757053c22e85e32ca50d560c08354825f04bc2a68359833e42d21aac127237235a46b5434b81da41c404a95f1100620e4a4b43458a563f8a1a0cb730b762df2199c82706b222da17fc9d5214906460c896091f16122cb0e421989d24dea0bcc02b165904ee19783332c360bfc850413381e202640158133214204ec812817904320cccb0d82ffa0e23e2c16982af0f6108662ea8567066633fcb64832b245e2cc20bcc0f1027640948dc8099216600ac85785e702f24914199922f165905e60408a4a827703c48dc813a826703c48dc8fe301320cbc8128a93005603c41979025237204ca09dcfe3013200acacb40f181b603c436583790ff504cead58fe281e3036c04c90b300562c940d090b50bbe2e6206dc09903462dac0d1809901b6425caf4848d17425bd4071c39716fd036e04c802b03460eac5924099a16600ac27d817902ee425c78991b9021e026406784d511ba35244f681a306965394a7f87171826469ca7a808b010a14ec98d82ff017500ae0c0802b204a03c40c390b501b6107c78981770a29036e0c0802b01e240940c390b52d8a42ac06d809f01c6235c099834121662abc09d81cd1e2620a424c8218868300ac812818705e7164485a4133805640940c390b50b2242cc01580f1026640940c08187216a027c07181b7027646e47f181071e265b14855849901b6086440682f2843322ac28c4155914e146209dc02b119e03c2099c181005603c409d802b204a061c85a80f10302055410c81330d9636141bc88311fc6041c2c890b321125b1485580db013e038c02788d70932629c14b83551ae6580cb114219805603c48128187216a5b14557851482ab00ec09dc41f1e2504ce0c0802b204a061c85a80f1013e038c46b81cd1046222484496c52156036c0278a8120ae209c02a8d85259e29fc10d8297216e075c1678d730c1e086431684cd06821874852832108520fec01b40db88b2113422990af214a428c27c855f26f500ae0c0802b216a062c0c68f8b214213540598113065e027c7f1908902da0de484b86cb062e2daa059c4d5083e35a2015c0b3215e13dc05990af005615142b690a509aa3f8c01e8133089e014c46b80db0fdd04ce07a80ed01ce42ac789956d1f15036e0c0802b0226036c8448297045e264485b860f0266111a06dc15506660cac8388223216e1bd4b0a402b8226060409d808d01b642ac01581cf89de0282015c0b3215e036c855834503025c24089813b011a00ac0aa8fe3067a3e2c073818921420cfc14b81cf09ef179c28a434588aa113c85190a507fe507a0e7d089007a235c933800fa59e203400792a8805713ec0158d6881b70604b848fe3007a044c09d8155016642bc46b80f50bd611640e7802f01b60cf47c5818921420cfc14b88e909c6164436584fb259d036e85784590bd603d40aa90892e123f8c01e80850116023446b80d901b6133427c90a5229e014c3f5833f05960d140d184f7119608bc4c890b70c1e182c32b8668919703d47f1803d2e524b3c245961d1ad11fae852829723cd073e0c081130276021402b81cf214206247c5809f2d9a4dacc788036839f02cc857845901ea0604089813b02aa5c247f1803d010a015c46b833f20e20a5c02887eb0fda20f441381cf1f1623a427185910d9613ec46548e981ea3f8c01e87ed0ff23c4c6b48dff0a2b164485941cf813e036401b82a5039d02ceafc80b281c7038c07a80db09de42aa059c8e9214223b40ab8181216a062c7c5811326ea130c19d833f059a06ec20f8f1301da3f8c14b90b503163e2c04f908903023c4c6b480b323461b2a059c03d214a014c46b88f9039a4b3c412851508a2112c82b90b70166428a47cc5df0a5242ca476c8e9065e4282474c18d2bf242d246bc14f029a05040a390af211240943008fe291970604465841f1f15233e0c0841e919703040c5818901e242d4850832f2bf2164484490af029a42cc2f381cc823f040425a86048057566408f883b0d4a00aa462c243133522b64568f5e917f17ac86d48af8bca178c86a48a59e8a178c79f4393a2f24cd4a6995030b5a0a4414286eb0725226635085ee912f0de4b9543a5891a0e941cf880516f521a617c832b0ae9026e35184790d863f6404d86912a01218643085078a0e2e82430c391072e2daa42ec3d10786) (q (ReplayFast.packedGroup 6 0x201c34e84910ffe031c4a285b121a262ca033c15b26ea0cec1664051826600fc0158015297a42ac59680438bca0bca01fc017215e005401580990a5635a401f94bd083e42d48558f8b09a6179426d8c1e802f005c2c88132807f164404c40178056005485a85e3002e15142a690252e123f8c01f8d6902e2292c84b84e30346303201fc015216a178c0bc4017a16a178c2bd801511ae00ac6138017214a15cc227803f149e15fc07a80ed01ce22cc8558f131f16222408f9431214613340864017a16a178c015801508422cb401590b50bc60054613857b11ae39bc7358099007e40940218a27026214d42ba90a30e7e1d5c3ad8455186e30c42bf8e9d116a005c084810b10fe1034c9287290fe5010e04c80151fc635a420f94bd1f16010c855403f813200ac00a80b309aa3e2c7f18d6902e2044ca5e89ed212e42ac1bc80db214100560c080af1f1604ec812804f02820054857803f1e2600ec07680512156027c0cf8133216a178c2a6806700be02e425b84ab09661b1485182fb08aa0b2c527857f075622e414b926680cf0054857813b015e3e2c0cf90b50bc615cc0404051802a42bc09d808f204900fe00a90af007e42ac2f5806e807f02bc7c5803f0a8a0054857813b204a153485a854f214a5714851806710fe017cb2b848b00a101be05a803f815e3e2cb0e803f103a22f440c8015215e04ec8128141009e02bc7c5819f026642d40f785e300de15fa033c815007f0054857813b204a05040578f8b030204ba00ac0af1f16005401f90ab0bca0d6201fc13b204a02bc7c5803f030227640ad815d1fc642240838067034656ac40d8815102621944048823034a01fca509057212e33847894067815e06747c54015827640940578f8b007e060407c90ab13b2056c0ae8fe32b5604ec8128fe3020e42240578f8b01fa2054404807f212e005403380ed1e2604ec0578f8b0302067499281a308c5005609d9025020e02bc7c58015033a428207cc13b204a05040578f8b007e060407a81511fc6041c0c790b5033a428400a908902ba02d447f8819102622ac41181c91ad203e40c882fe831f02bc0cf8f8a82a314ac099413b815e065c7c540af8302039c06780af026614ac7f1813b031e42d40a8902503320fa45568b99104617943ff90ab297a3c4cb1984cd0b62373c3e88b96831f04ec05781330a563f8c06780e7030257e40d0902507d223ec556413b815e04cc2958fe3019e060409d8545031e57e454a9024831f04ec2a280af026614ac7f18147019e039c0608181216a063c81281ab11fe205440987f7104607242f287952156098ca5e8d1d1e25063e09c813b815e033c0408151204a06640cd813b216a068ca3a8b970b662e8a0a8c133015e14ac7f180cf01e30604acb40af82660bcc857814f019e178c35b8827257e02bc22c80f0815f033c857814f0bc61adc41392bf104a1fdc41187ff0266166407381811cde39ac85594bd1e26025405780ad0ee658cc34e82490d7a23c422a80f1816a15fa06dc5e3029e134c22c857f11664afc461968d0b8d02d62a28080811f05040c085eb08b202042a2818e80a30fec05a403f81b621347f1808f215e00fc1a9821b0302068c02890b5033640942318107047a1aac85b4051811e04cc06d803f06a6068c4268fe3007a42bc0a88051043606042f18a7101e2065c7c580e70396209c41487ed2cf6570422c90b7214642ac1ff84b30cbe52ea078c08f215e178c2d780db007e0d4c0d190250a9a0b4469c40db909a3f8c01f808f215e05440c081990342067481290b502663e2c2a685e301ce010c52390ab102652f44118d690391023e01f83530116023c0c080f10a563f8c11d902501b6033c54b40db807e0d4c078852b1fc608ec8128107043606043b082070b0e068485a823b204a00fc1a980f10a563f8c0c080810bca42aca5e80da840f0d4c0d182068477014401f8353043606040cb8199151e3e2c0d1876101ce033c5774207a04a050cb1a41ef897212f48558625214502fea9684eb0c09025e029821b03de499a028c133012e01448528087288a02fa0f7c44f089642bc065c527214502fe7899025030203b406590b5034202fc2a790af0a563f8c06dcd692b2d032e076803b204a00fc10d81810aae02fc0ce8f8b09ae58cc4018817130a291c0f740bf807e40941a981810346033c569409780a2429401f83530436021c0c081970332066c7c581a3216a053407384d7012e5114789803b012a58cc4d588031ad2261429590ae812f00fc1a9819901b5014609980511e26122c852803f043605340768097215612cc2f090a2812f03b401d90a500a6060422694890ffe025cb9496330bca0d647c54097a14a29bc267835880a3122c852803f097212f485590a3029a03d410d85e0807f086c0458087011e060484489a10476090c8389057216e07441a58097017e42ac06590a5068a122c01f84bd214632241fe840b110a21f441e8889040e57b415284cd2ac229ba01fccff215603d482b803f20e201448598099155e594c0a78147215e3f8c297853119125cb430c86371b210d16043944483df0d1485740cb8696021ca228181211202fc85580cb0476415c01f821b04860d2c04b8087011e022c4d0907100a203d4933882906aa42dc0f784bd2f890d5685980990c1107be84482430696) (ReplayFast.packedGroup 6 0x2fa401f8c37165a26cc01887d90c2630bcb6e921918022fc43f38bf680872cb4026803102623034352803f186e1b044f08c3500861c9cbed8911232a01443e983e124622fc4bd68c0080a300fc3ac8c36809b1a9401f8c370fb201348f78c34809b303401f8c370fb21a9436089b30f3a013410a80b70cde144c333869129562fac365404d981a2cb41d4879d00a2309c01f8c370e9a1f649438c1f00de30c421289b30c2630bc92e86a50d82023c379863d28de245403988df00fe1f843d9804d0f3d023e6068b2d07521e740288c27007e30dc3a687d9250e307c0378c31084a497436096d100e601fc53683b9098a314c088407f8fb21a94360885706260ee2039cf2302ee164487b406f8e9a1f64943925d0d4a215432a849311de53a411982fd08c22afc200879304f609f44284051807e393461b403f807e01444f186a50f6e01cc613806f04a613942a18c1f181a30d459683a9240e248c3f0804326864fbc60c406f93c601bc5fb407397ee0bbc4f1806f98020c0c61a8b2d075e1cbc3db83e72dbe1d1c6188f0517e2034446d85af0085014601f82630f6e2cb44d889ad02621d040288c01181a0f9c1c78bf7060601a42f98677304a06e40de885911b221d499098e706ca08a4c49405197ee2cb40288c35075e04c4395803100861e8c48b88d90e821edc60687dd0ca6639cc468bf080bb1c44b5b40518b52630201fcbe9007e3004028813100ba30d40378c2f00e62fc459683b10e4e1dac48c92f1140630c4c0e8bf680e72fa4596874104e63032037cbe9165a017461a83b102621c9c3db876b12324a2434d803f180226cc34f873d00de2fc435d963f281e3094361848305f605ac306825d0eba07cc618406f807e300434f835d0bdd0176098803f18022fa4606805d17e2018e1ae889880bb3cbc5fb4051807e08dc600404d8b3203741414043a6860a0a01fcbe9007e30d434d824b02962fda01fcb2d13c600fc0189342807f278c5968be90732092c1b687b718321a742d483e70062165c9ce8483183d00ae309933280531cf401b84150b39009e0408b2c802f009c7cf807700f601e403a802b13d2098c00b8f9700b23df402b8f63004a0dac0928cf11ea200a47b9831d0246284c1d48a30805301dc01281251ea201ec03c8075005627a40138f9f050e00540b883f512c5009e03b80790046005c7cb80571ec600949af8f51004e00a41b5402780b23df4013802b002e3e5c3418f73043a015c7b1802526be3d4409f807700f601e403a89e90516005401180bb0916016c7d980f302e63f14b2185e11f5900ae7738077004a04947a8816f00f2005c7cb836b00ae3d8c01180298ea61cdcacb81810c19005e02b8f63002e00a4aa38f51025a2054404811b005605bc773402b8052551c7a880571ec6005c02c812d02863df4110881b10ca0d7c419807700ea008c03c807b13d2098ca108f7323520a1c00a83f11f3d00a603b8025004e01e40158f7303ee00a41488f9f062e14e2014c079004e00ac7b981f7002e016402b8f7d04423d8c0a1805b1f660cf4773803b2a8e3d44096831710323e7c142801501de27940e2844b1f9657d47d64017802e00fc02b8f6300b63ecc2a78fc10a8a0d4c0138cd90ec21d4c99c80291f5a14bcafa8a18802f015c7b1805b1f66153c7e0854500ee005a01fc0571ec6016c7d9854f1f82151403b803f002f584c3b08016807f015c7b1805b1f66153c7e0854500ee01ec7dd858d00b63ecc02b80591ec63df411081430ec2018c431892f0a2100a67dd805700b23d8c02d8fb31efa08840a180410052018c28888628053010402d8fb31f76113402b8f630a9e3f041a98059069a0c2431c8f7d0442050c0118029067a00fc18a838b1ee6479456b80e501ee0a1c773403f80b63ecc1fe8041089a1c6c02c8f7d0442015c7b1814300f20cf47cf802b1ee651545768e0f0bfa03dc77387e9092e4dda015c077004a15ba00bc0571ec6016c7d9854f1f820d4c02c8753069a0c2431c871b0f1a0c041a383c10aae3f242aa855902863df403a8023004e00a46f58def002e239c37784130daa1b84b1782470c9e3ffc7d68f7303a200ac41a8abb054a09841318d7d06360c548ce402b8aaa1564110814310be21f403183630e021694507401780b63ecc02b8f630a9e3f0403b85452c261d8402c8f7d0916005c7cb8143044200ac7d6844b07fa17842048885107a21941b194b300b23df47ff8f7315760b8c3778014805701dcb09876100b23df402b8f63096612d4297841d1f8a3b9c7a8817d28ae203c432806306323ffc7b940178a8a153c7e087892c25005600a8599026500568598017215e14ac7f180152156014478980ed007e235c01585272146125c0218448802b0134099803f005600542d38b26809b005c85781330a563f8c23680511e2603b401d803f002a235c015804d1f16015404f80fd01b25b14324928509ce42d4852805d204a041c2ab95891032204c04b88230122071c0ae86cb0e420ed202ec015009a3e2c04f96c5216a005c85780fd01b211b4089815700ba083c039816c809b04cc0288f13002e42bc00a802b009a4094afc93ed0226130c85a8545214a135cb19880310f60434065404d80a23c4c04a8017215e04cc2958fe30b32142c076803f005639bc7358527009a515c54a8a752146))))) (q (q (q (ReplayFast.packedGroup 6 0x2ccc3938757165616bc077d8b70085005e00b80ee8057005c0154029802e00a2097c01708bd04b600b86648003005c0004083802e020a092c01705ed048e00b8e488237005c12e4047802e011a084c0171059025e00b85f68123005c4e74089802e184a03dc017138d01e600b89c480ef005c4e14075802e26fa02dc017135d016600b89a880af005c4d24055802e11fa01bc017006d00fe00b8090804b22bc45f90d680471fd43bc4017807e009401185990b2e005c084803f004a008c2d0859f08fa2a72012c05b00aa1b0c24185088047008c01f811b00b6015c02c92350049016603d8075007e008c9a18525023601dc084879d00b6015402c80790fba232203cc017134e2af40b397190e4e29041e086710d59016601f80232686046c00b88c1022a01642bd8089038201e43a48a6a8113008c00b80cf134d01e635c80dd0a1a298202cc11b00b6215400b870f14ce298453582f114f900963898114804700fc08d807500aa015c1bb8593093601647568017004a008c0c0816d00ea016c02a805700f62a942d38525011222b403c818302ea08fa044c01703622ad202cc5bb0b862ad201fc0770212005c018803f0b3e16840448a9d119a24da01fc017006216542c8811b012e00fc09180cf00b621542d78077036626ec02c850b0e8e1acc2ee80dd0af6244a01fc097002e015c01885950b22046c03b8025004601540448a9d02da00fc46686171cba2ad42ee89fb0702225c3a88913018605c41668f4c812f122c00b80cf0b22165408d81090246016c00b803110aa16bc03b8025004605b404b89bb09ca1d1c35993a5131d048e03b80250046015402b81811cba074c0b681b307061a3208dc077002e2be40e08a9080ef005c03b811b030200c415f874d004a008c0b6811f87020c9208dc077002e00c43ec97b71c0d01de4cb801700ee2344387899e822b02040214077804a008c0c0807702d9042608480171512070457a4109804a0424011816d019e005a088c6c105f5042608494e30fb60582084c6a106f2531206ed1930f7102e63a396de80ef1d641ed807680f3015402b88a918d101de18492c280b323344d1401780b201dc00b8407130d01de05c807712b60f64088407792c601dc1c5895880ef0db405c8025004601dc4c583e302d901de4c1836d01720094011807712a20f7c0b6405981720e2408880dd12b60f8c1ef898b0f6201644c180778e82094202cc0b902220f7c3d883e3131603744ad838912c6005c4c3807700ea016c02c805700f201ec3a987db10aa25f43a3892d12d604241a692d7060218f432e8e3512aa25dc436886b0efe4a242a885530c41042605c8753002e261c399832705f103761ec80b9817203740b040b98b2202e206ec01701ba261a05cc0b9004a008cb8c816c817302e40b389488173258c0db8972802f258c4b98109022a262c00b811f2e3225f41e087470d66480c491816722de1f848a3895a802f005c4a485af022a262c0b3895b00da258a00bc05b00b2005c08d897c802f25cc2d78115131649ec49187e1124e22848f486b303020094011805502da16542c881b30a16048c4b480970c2e1ec406183d50172005c26f86790dd61a3415b83830c3e3e9a091c4e5119a25344b3859b11ea258a08fc05b00b2046e35f813c822b04544688110822b174c088c97312c604260db894881f31ae41f640f78d3609d43d84019a8da14fc29e85710e7a0062077c1171aca05b2072d7cd2221038e42795e481b70d5c3938745072213f443b890512120fe48ad98e722b203cc22e978881b311e435882fa818f07b40578507018d034e36085128197515435440c7815e07b45c740af83da02bc1d1839116d102be0f680e3015d02ee2408437120e07d205cc5c30d72030c40040b78d321ae43cb859b0b6e4cf448c8911112a22848a9919120d248fc9d987b901a60ab438488ea816b133407088e281671b7433e40af83da2daa04ec5730c9a61cc29d409996660d5c59040978f5e06ca03fc5a900fe1cec1c3407f80fe020404b85cd1d35025e03f87ab0f5a02044b98a14811f1d043f8407f8fb60132039c7190cfd01be2c5811480c35d2c648404d80861cec2d48061248663041c4807300624d0c2cb804d090624e4190807f00de600c6c5407f8e7e06bc6a68cfb1a5e38a46644073808601842d498c10e7604c45cc8b73170e0f144378bd10e820272030c5a90e7660040398b45008601849a18ba70d3a16a42cb848317663a6c1c484752dd604c45e887990b86344435c8927124624ac8b787e516e660f45c3837917320f341ab8e9f07f2099479a407380c23a6c1da807300c23a6c2d4859709061cec0b1807f0ebe309203fc0430b52018474d837900e64e442cb848326865bac14c84d109aa02149268aa518d213241ea83cd06ba3242039c04300c216a42cb868726865bac918806f8b52165c241873b009a600c9f682db29ea493461d4061806216bc02185a90e7604c44b68971168a1a84c0094c517322f441c483cd27ea1d044928923125623648b787e500c22dcc395835731ce4564797890907f2117437e82e504b2099c2a2854280c32f440218b99079a2d149d78b8680a301843d0404d8e7616a43d24043807e30dc026925d026230340218be90d821d64ba592312a2a2fc46008c350d365d4a026cc0d0086) (q (ReplayFast.packedGroup 6 0x1ddc5c88055178e456c482916f2bca020e2e287b080ab1a8c3af82f912be0c3406d80550f620bec14682932d36095404181191b85068e1c985ad03461a1c36c9246834716b49b383b503462d3c1c4873916fa1f6c5f18ba3083a2bacbce934f13fa075c0f1863d0dd61bb45ef84bf0e8602a427898e705ae242c37e8845320d068e2d6841d0125067617a824f304d06660fe836683276484433832283230fac138418f8bce17a47da417986220be2036d6f900d905de32e825e82eb5d2c90c81750f8605dc0c7979b02f1063e3eb921882f3300c0db8d0282ef48640ba8d1502ee02043ea804c82ef1f54bcc804c82eb5d2c0bb81750b96342a0bbd81302ea05dcbfc8bfe82ef05d40db8cf882eb05d40bb81c102ee05d40bc8b83144a05f60db805c82f305dc90c81730fb22e320bbcb8702ee00c4ba54177940e14720bac1751a02281c62e8b7e82eb33ec0b98cf7144a2ff40d88b7e82e71c9c2be85b125b902462d48090812f5bf42cb8489012d05c66438c8503821ec2016c41b005a064c802413b887604ea0b7c36d05d65e5c0ae416385d62fb40ae416180f60be20aec2eb25ca305a077c7d9243100760f191e1003a5c0a034c7290e820f1c1c5830306ae01a4b7d85f3304a03bc0a78875120607a41fc98e701e6191c174414383c64c8209ec6c10e9503be18183c70716364c49d40bd8b664a44a12927a80df1cbc34c83a32dcd01b6a3187b080c7161c037405d80c62cd4036891122a6008459b80bd0f621aec02e8b310e8e02c4901405d817a1ec40318b3500da24448a98021166e017432a8b3301620aca02ec021166e02f43d886bb00ba2c740318b3500da24648f4978d04022c9405892f6817b02f45989463017a2cc402e8b1d00c62cd4036891925e218f43288b2f27ca2c8205ec05d00c62cd4036891122a6008459b87470d66480c89d81be80bb018c59a806d1222454c0108b37017a2cc43a386b300ba480a05ec0bd0f62018c59a806d12324bc410b94632f2218f459797030b8a078c4bd405d80422cdc02e81be817b01745918063166a01b4488919500422cdc40f8b2080bb03bc02e82530d4a607c14e80bd026748043d840bd80c62cd4590872f03c60e24592806d1222454c48b885900422cdc05897f305661c343a4897916660c7c595849306a6161c05e91e081df2c940318b3500da24448a98021166e03bc59887472fe60bd43d840ef85b22c940318b3500da24448a98021166e02c4bf982b30e920c24077405d964a094c0998063166a01b4488915300422cdc09e87b12fe625e402e828f05160a1cb9891c1165216dc021405d80422cdc0318b35027a1ec4036891122a602c41598b33164a5fcc4bc82530d4a1afc32a805c827b107c1eb92948267018c59a806d122246548a98021166e04cc5918b2505ce653209dc6bb322504ce0318b3500422cdc036891122a604cc3d893df164904ce0318b3500422cdc036891122a649ec099406380422cdc590804300c61ec409d8b290b6e2c940588151247e2c8c49288d9027a2ccc8ad85f5165504f60108063166e2c8402187b102762ca42db8b2502a22c8c09e96db163904f60108b37008604ec59485b7164a018c3d88b2102a22c8c79781428277018c3d88b2100422cdc09d813d16462c940a8c3030716034209ec13d02871a14599413d80422cdc03187b10d7604ec0218b2501621efc49288d916421d04c73915b0c7a2cac9f3813c8277010c0108b370b662cac2428b31027604f60108b3716621d1c03187b116422c940589225124a23643af86852fbe2ccc56d98e68277008459b874700c61ec45908b23163e0934122933e80c7010c0108b3700c616bc2db93451651018e592813b163a018c5918b2100422cdc1e383b51cda101c599413b8d5e093c09d8021166e2c940318b2316420e2c181868b0e0a2ca209dc04300422cdc2db851f165104ce5018b3080db01b459386990f3a2c841028c6c81df2ccc3e28b2a80db2c940108b37268616bc0368b2300ea03bc59794b312fd03be3ce82051085029eb7e859705f2029c00b409982361044049407582d653e400b4021804221bc10240218eb203bc01083e10f4d008603a8b1d164a21bc59a80210fb22ccc4a7891d0fca1d6407783c105c202641fc40efaffe172c5958b25164221bc59a802100ea2c748bb891711b2010c8ad87d9166501d603a80ef046e2cca077c07504a604cc48b88d9164a2c84021915b0d8203ba099c86f166a45740698b2681df2cac2e5923080eb2c9443780750bfe0ee4c0640db80aa106203ac86f166a008459187d916661c9c1e18943128e2c8404c83b901b6204446d92fd1656078c2cc82df30210086a6085cf10e62cac03a8b330e8a008431e921929c21ec45928b2301c62c8203ac7370e9a03bca6086c10d464c1403a864281df5304593813b29822ca40778b330042010c31e889f0caa2cc2010cb29298216bc4378b35026600845938873165603bc59987370f16010c2bd92dd0e5a022459740ef8b5e21bc59a872701dd0086a6080210277172c5954021826653040108b33064a045c36082bf018b1a8c18240218a8a4cd45978b29008611f42be85a711a62cc436098a924c20084bd0850f018904ce59494c10e9a1d5c3aa8b3316562cc40998b27266a2cbc469857d008504ce4378b350e9a) (ReplayFast.packedGroup 6 0x3e7c19e90c3029a1b2c00a80a9012a0fbc878801b0302651407281132bbe441c056907b1b1a098c4158343007643e4b37856d011607fc077808d09e6110cafd8a5b0c4e182c17d40ef806a07da01dc2a9007608ac0a680f3089e4d5a056c015029a02541f7833f21e1006e04a80a9002a053407981c70036209415487f720f602b413195051055038ea02827d051e12bc17a9560818303d407980e72202425c05dcf9f2c3a13c435884ad04fa12bc15e9560814f430c110822f20f661fc8894087a2260cd4307832080ff15fc2a281148073119c081803880d303d4708404980a23934026807f2c7a263403482a500a201fc05d963d2646172c7268485009a010c1ed8e1f1cee029caf598f7013e021c00b942f0091029e2418a1f205a1a3409b80a5025e098203fc75700a239342e5807f014e04c4010804d00d20a9402185452ffe0304071935b07b639dc8168e5f065e06ec19f84330a5214cc33a8547029a0d6c79082210ec6115462787ef0f821bac55c40e380a2393402680e281830144726804d0182038e1dc85cb0eae64c2060c5cb0eae5ffc1ed80511c9a172c9a1961d009a010c73b86592059029e26a832880ff172c0288e4d26861d5cc18980b26560064053871b059a165c34786810f924d0c010804d131a2c6430289c92dd60bf4b5b829b28a653b470f406d834e352a034d8130042014402181af1921014606780219732009c0718021170e0f140288bd100d22d1407c83ed17661acc5e58485177a0dbcb894069804e01445e88b9900422e1c1e280e300d21ec4127868b176663a449184fd16e5014603487b101de038c5cc80212fae2e1c03487b130260142010c02100da173cb9b406d80d21ec401084830c361a7c5e48b9900fe1394be5802701c62f441e68be110862f2c488848522a65c4c5de402181c601a43d882590da22e9c34c86c51732009c0c0807f176611dc09380c100422f441e698e90d72170c036892712465f2c45087e12c7e210c26e81311792142c34f823102ed00865d9812700d21ec412c86d1174e1b1401381811732038c1ee94dd057e2ef42df8021269a4d2ca1c889d0b222c0a093c0690f6209643628b99004e0604071812707ba537415f929505ba2ef40988b450402253c48c928914ca280c5e54127804e2e640718bd1079a63a449187e100da2d140df938c80db04cc034c02703022e6403f80e3054a0f240348b8700da2f4435d812d02621f74393874105665f244948b45104213945d985c301864d6c0ca8fa9024e0de4bd99944825b01a45c383090ea604b4a528bc8825b038c5cc8b7307461cbc0368bd10d76009c1e4869310862f84b73891117961d248a98855177a63a421e8bb280db01a45c394ed07b61b042e780e317322dcc1d1807f00d22e1c01383c9054a06045d980c30b2a211c3a583be80d32dcc034824d1732038c01383c9141e21ac42c98171732038c349869917922e9c0448131028645e2034c24d1732038c1c8802707922f4435d87310f761a644888ba7037e2dcc3d183030b32276c06840278086009cc6d8bd0804f010c036813112da25c4013812d1792059c5c38b7300d22e62013c75f004d04b639e80e30086009c2e69343174e1a6417c8167170e04e44af830d16e6059409682890af200a452f84e70f6101b602180270ec227d4c0a40218b42166499586c1176611dc0e2857b02621a645b98b990746457448c8917114223643ac9281039200845e581cb0c7a19440368bc883975e84a3184210f621af406183c92d7a13845c385af29d907263cb87432cb25d94c738bc9048e18f439e869f2316105417c82fb091201ea0e2c5a102621c9c34c81c5120a1f843d08b7307462e620e2c5a116e616842cc8b99074645648ae870d0e8a24445de91953062604c1e083db0f62627c5c341bf8e5e2dca0dec043038201720d0c79b0342103a0dcc5b70b36037437f92dc8367518c5bb41a5866e15da0d1d81500b9046626a8d7081ef04c42db8bb681c701fc5e740db8ad21d4cb094051813a009c0988b99078a1c9c0288b4504964e344889195141e2dca028cb990e4e0f143ce86a501b60ee45b9980d06060d5c3d8985900a2078c34998d31791036e3a2879d0c7a2e641dc8b73301a038c3d8409d972e01bc5e386c1177a4a040be406f970a02745c28bc5172e1c2c1c8806f01b603dc5e18727078e07ec38a830316e103de2e287b10e621a4ca598bbe81b701bc3518bc5170a2d0c34d839b01ee1b145cb83ed01f21acc5d88bc10a36036c32a84930dee0ae428940db970a0f1c339870b03f6168c5b8406f978a1f1c0378bbf0e5a2e1406d8b4307361dac4889195172e0f945b840db8f8e036c3d8806f177e1cb434c8b85172e0f1c1c8922710862f0448c8f0528c6085c9788bc30c7a25ec0f1987681b71a6406d8b8480df1a645c2806f0f62036e3988b9680df2e1406d8b97078e5e445e0874700de2dc206dc6b32f222f0204ec36d16e202745e187db01ad027639d85a9011e2e5a036c72707460d5c42187a9122e101442c88d90a7a639c08c975a8033027426a801880ab068c5be87db17c62e8c5e894d300da0ed45c880550d7e1b145ef94af0f621d0c071406d97b22f8c2fa83b3178e1d9c5a7915b294e242c31e94af108a01b202acb7d0fb62f8c5d18bd10e560d5c39d94d30b5a))) (q (ReplayFast.packedGroup 6 0x65140c296b326b6011c878801509f2047487c880d0a22087c115907b065a430a01cc00b04fe00e201dc03b00264404004903700163fec083813f01ea017cca2827f0081017e004903700163fec07a82a5020e04fc0cf8047023a0104406818510a643c416282cf002a41ec10f82ec808f002c20f81b4808304748ef8aac80770104009910100163fec00490371f3e651401d959703820452020c00b1ff6002481b8041008e0704acb4047833e010a020c1af007f06dc010403b801240dc0058ffb020e04fc2a2855f025643e440c844d01d5004e005802300265b1400499450073002c7fd80092b2e40da009c013004252f47969111001240dc0058ffb020e04fc01c803b030e43e42d8811d100e1ffcb198f9f0b4e017a01dc009206e061c0058a951ff500e60049037030e002c7fd85571529004e0939110801f33bc16780ef0029002e007806b0072004c00590f50a5e4c5c2e680428017004c8808039001e011c00591070a56157c88690f90bd212541fe803a802700e400780470026002481b81410202010487a800b220e056c2af8585007e43e410d85e109162722020c03900d6004c007852f0a6a2944883910d0bae179c0214039801e00e4883815b0a5e14ac87a910d00ce17a4880804108ae112c889846f21f1010601c910702b6004c295910d00ce17a4880810108da00fc10d852f21ea01040078047001240dc0a0804f00e2221c03e848b2cbe102487c83fb2c0901f601c91070a56443403385e922022724009406780d6045201cc06b001e011c009857b001643d429a910d0002179c01c804300ce176c22c8a51220101ae009800f001211ccca24067801240dc02186110bb6153c9bd90f88073004c03380392225019e11682290446425c831907b050e541201cc00b21ea01f429a910d0bce004c004846b094e006eca28114801715ec00780470026002481b8141080a006c84b80ff001600e4861815900ce231408490f9262e153c1fe888309165112033d1130452088c8318ad920f5011e07a80e722023e7c27781028073004c07f822f044e0884889906320f60a1c0eb82c30c66474a00dc0f3001608ac00d90c2801715ec009800f015a002481b8141009e570445c84550082002c03f90f90302188cca2401b845a089410f906320f6021c9af4013802616440074013a21a123c009910d001e00240ad852f0a6243d401c85e9220211b400d8181039e651200dd10d0bd24404796849d091e11b40768009206e0504b628f9f2cd21fe43fb8881104a597c0e390f915c2157cb68874f008e517c1f483270035014e10c90f48077114c204887f02a9004e88385e70041003e88880f9001240dc888818700a2010a004c00f001200ec009806701ca0452009c021001f002401d91110bca177c2f19101221a441c2368157151a1cdc295802301b60cdc05390c28013014c883814f0a8a00ec88885e3001243d422a857f117222ac040800f01424402007c00f002643e42308101017e003c0298009097201a626a853c801f00ec8888053220e178c0a78545001243d422a857f11661ffc00990f901023cb407686972202003c27680fd2d95003e040803b1f3e0394b1940098076444402991070bc6151404080090916003c88084b5096600e62478020801f053c07a8ea28013014c883814f007644442f18545010201ac88080f508b23a8c2bf88b5257e00e440488272c3a116407a814f007644442f18f2d0932443429a8ffb0f8251fc0348009031a0254007406b802643e402f80398076444402991070bc601aa009c053220e053c01d91110bc615140408421089e15fc45988b511121fdc086842721ea004c05d910101c600e4252813081c7122c25a84b31e5a123c6d44039817644042a28053220e113c040814f007644442f1857f1166222421383fb021a43d421688b90072574407980ed01ce425c79680e31f3d00e610d864500fa00e488980152bae089483140bb8a8a02040299107089e053c01d91110bc615fc45c88ab014303d428b40538076444402991010bca0084033806b81ca04e40214067832e135420f87c080a7028402980f301da039c84b80bb1e59014e096856721f2014c2b48545010200ec88880670bbe443429585270a523fec01190f50b560be4086888b111221fc3ef8701043601ac2fe945520c5019e096813902ae00ec88880432f9a06344ec90f10436019c1978e131ff6008c36595f6825b159c87c803b22221134225910121ea14bc2938023024f44342ef8020818303b40608f2c814f1d840ab803b2222011c0dd801521e206346e640a1829a051c05390c2810302840938081024e028426a803b222217942d885b72202008ca3a8bc6824f028426a84cd0076444409385e50b724404011805c824f00ec8888043184a23ccbe640a1899a00ec88881390142441c2f180432f9a06342e190f119de369419793410d963532050c139099a00ec888856721f2133c26b91011f3e11b4050410381e603b407390971e5a3e7cb0e9561095a12ec15e40f98bbe178c886852b220d03be10f907a807700ecafc91070bce164488640a78c023fea03ed0c3044e029a007c03d2186053c03e9267001e594a03ed0c3029e088483d833f21e220fc0e6833300f9029e0539062815b4c5c2f394bd2219025619790f08077008426a827e8037) (q (ReplayFast.packedGroup 6 0x179c1578d9c8127179c13440878bce2a2c7c240678d6a5ad40d08aa10556063c5344013a99a104435193430b4e060403387b32e3a59f400b801300bf0d8402f876f05b5004e2d3818100ce1ecca6684110026021c8be84b10002046c1ce92390779021e2d3818100ce004c01093430bba04642d387b32cfa0214a66841103021a8cb8e8017234e1ecca6684112686539c2de88d50c521afc289811b08460ef42814067a99a1044351801308fa4d0c2d3851b0db21a3437585dd0b12046c00b8e1f0cfe0514130811300be14fc2ec88d480bf15841b0401380261cec39285a73032017c999803b299a034c2028411048e046c104842306060dd4436928b25e224748b2876b17ad004e2d398e126861a8ca66886f0d82034c208811b08460ef40a286430a7e1f0c009405fb1c21cdc3a68069064205b405280d28077017c002803b0ec2021c3ce87270042019c8be8b710126249449188d90fc24a449e0863d324e2db2049c05f16fa0084002806722fa2dc42d9803b0e824fd493d87b916ee1aec3d884f500ba0f4c04b4067804200ec043872700be2df43a08005099a254c4ab859901262dc42be85b3271217b404a927b0f7219ac0f286bb0c7a019a04bc62f16d10256393809681271664010803b010e1c9c02f8b7d0e820014266895312ae12145bb86b30126025402e834124f6037404bc925124623643f093c11399025602f8b7d000a12145bb86b3010e00ec3a0816716d227ac5b54093800a12145bb8021010e00ec02f8b7d0af6169c5b693c11222454c93d83410345021e5bd80818b520202041d1f3086e01e2040c02100760014241805f16fa45f45b885b30d861a8417d824716d6638c8a8837d00ba0e245b487b5148900ee002803b09ea020201dd23b000a16642d48b7b0042169c03e803b16e101f639b80718b92161c3638a27140a1974101403b96d6001401d8b770e9e124c42a8439064a077c03c817c8077017c5be85b30e920014359927b13d6248c5b487e109ca23d459c4005800a2dec00d89e32475006e0028b7b00362db43508b6f00be2df40108607124e248c450916f0b5245445b5838900762dc44868b7714f21afc03e80710b2d01f600d8b6d16de017c5be80210c0e249c450803b16e224345bb800516f61cec24384890eba0582038c05f16fa059c0018b69048e0f1c1b9403b8076173453c403b800a2dec2d4873b012d006e010805f16fa00ec5b4801b16e22dbc0028b7b00d7534c02780830769013ea69838902f500ee5b581b70125006e0028b7b308629e2002cb6f00762dc400298d700d6008402f8b7d00e248ec3038927251206b49a1940f009e05ac0b48b75006a006c4e08421324a2dda035c05f16fa01c491d875f268600cc027806a80e3017c5be87510e6e169c2c38070800b00ec5b88b6f00be2df45b68087247601f40108b750e5a1ff405b891912220014450915316d24ecc049c16700b9021e5b6805f16fa2dbc318802080fb1a6402f8b7d0d721d4439b88e10cba00842c38791080a16dc2cd81a531421084449889b09b100ee5b7805f16fa00849038927124622543f0803b16da05cc34c859b0ffa628491d8e3d16e900ee01d872d0e4e2dd4a59923a8077151401d86930b022dd201dc05f16fa2dbc01085450d72216c9a185dd02ce00ea03ac74f00d3059c03a832480bf01f402f87d92475017e03e80210fae2dec0348b71010e2dbc2d887270afa4b745b686a30d824d0c02f85130f86190c1c282f88103020402e4087944a29e2040c021036e2daa03fc861001101f6bdb8a7880d3635453c405f8e762dec36085cf0b96174c5b78b7102e62db42d38513009e10440498032809f1cf45ba85910b5e013c5be8d11124e4a24034404f8e762dec34984cd0d461c9423e86c131c259fc289805d16e200842be88d316ee013c260840526f65e8431e92910cc64db2027c6c1099a1c5c02f820100421c942858521087e5e8431e86eb25221f3c48583c1059247a445087b10d7a013a034c5af1a22248c3f0892511b2249c97887410b221a8c392871708fa1cec5bd884300d215ec29687650082130431e8b772c0a59d2034c73b16f61a8c23e80690d7e144c08d803a80d31cec5bd8693099a1c9438b8b7704de64d431f8b710c0615dc202806880e34d0c9da806b8b5e10ac17c8b69060201ec09d80a50da21ec2033c1b30f61017e31d96f10c69014e06f86c306a1013e06191f4803b17f400e40478f6e070a020c72924bd00f63db816280771e74057403984c60e92011c0cf02bd006e23d94a8802b1a8c260400f888a286a005c717069100260608013001e4c5c00a8009206e002c7fd99450046565a00ac013220e003c00a85e32221005600780132d8a4c5a007c013001600240078015026a006c23981b4803700542a280090035005600780150026441c004903700163fec09f857f1bf622ca00ac013220e002c22c80232201003e0078009206e002c6fe8ffa801f004c8838009206e002c7fd8107027e013c2a281350a9e43e408e880d001e57bcae080532201003e004903700163fec08395c70026441c00490370a9e43e409a8181328a061427c90f1001e4d6a009c013019e002c7fd8009206e03c4009c0152222004c8808009206e061c2f28042802b00ec0099101001240dc0058ffb020e04fc01e80390302) (ReplayFast.packedGroup 6 0x11a00cc04702ce02f402380cf0e76638c2d480d72fe20ed400c8b91177601545d7808f013a456c4858905114245bc48695e517be001c3d8408f8e7617344af8090803316a402398e30e76033c3a0808f170616dc688892511b2456c8ac806f0af6610c2e68018817b0144023c761008e013205dc7551715011e4378047017606dccb440bbaaf2011e01f80ab036202ac2dd80bb16fe011c18193f5124645bc2d480ad06e102ee05585bb0e561cec05d8357061206b42d482f9172e1ddcbf8837d0eba004c5ce8b9324f602f4493863f11422e6c48686a70a864d145ca40bb815616ec3a0872b017e1ee449288d90ed215f401f80ba817f1acc35d86b90f62096401f8b9d172a1a8422040bb8bea2e5a05bca03173902be1e3887107c902b61c4924300c900fe03b803f037902ae0de801c815305d40b840a7842219ea052cde1031a06247c4409b9586060c1364099869e272203fc59305f501de0d781bc80e31b4c36f82fa80db4a1407e85ef00a5016e3ec878e809f056c0004041967a0f1c59d4037877201fa011c06d07420ea4674401d803e008c15f874d0e6e00dc3608321003a0314603401d806e165400f886f182a008c0448c0f0e5a1a4c2f8874d064a0c0415f83c100822ff402187970d8200749958c0908ee166c0f88be70d4a139c0018bef048e1af48fb928e804701045fe801f006e172c605804310de305400e932b1812304c0b98c070056008c60786930175010600f80370b96302c021886f182a00749958c0900820afc6098173180e0264069404187b6007a01bc01f10de305400e932b181249749a18c13180e00dc6058173008500de9a18c07003e21bc60a86c129ba010c1e0859b2e9602b200ec01f006e27c42e7801c806f007c36085a9182a169c6038699008601742cc8c09006e304c0188727278205cc48c8c0b112a5374938919107822f9c05494ed17fa01040fc8bee80830ee49ec4037803e1b042d48c150b4e301c02e8e4d0fb2302c01b89192ebe2fd201bcc09180e010c44a88a124e224345f38c110d4a195432d96a2803f00dc0208c15009e120c00f9148809f013c6038041182a1a842d49151071200dc021873b182e304c3a08c09106e34444938923112a45bc02d807117fa09443af895f17de2fd419086c5060601dc053800280e31cec2d4877700ba49c45f3405b809e301c0218c17181200dc60983b709460172027c037003e4d0a020c0370f3a0104603804f1826305c9a185af1812344449187e10e4e1d042d3892511b2621460793990086167c02e404f8b4e5d1c3ee809a808300dc60987270f3a305c3a0848b0d32016c361848300861f742cd93c1014a245c60588d9090a17248be86c918224a9c02e8041009e02ac5f384e509ce0572020c57b0a4e0794020863d019a303a02dc0371826305c6048631008500de60b89e3182a01c460486b9006e169c0218c07106e030405b8c0b0ea202bc02d8919080a2284aea84d909aa4f4205bc0b7240d00de4f18c1500e2302460b8037180e030405f85fa81831ae42bd80430a1a06e205fca59080a010c02dc4770d3214342cd849f015d00de4f18c1500e2305c9a186a30b5e17742c387c51dbe016c180811717fa04ec5f782570d8a162401b407180e2301c2d384b1153252cc1238411181e046c3498bfd0177052c5fa40718e6e122c05d8071181502ee60b80430b661d2405d8c11015e24448a987b90d763c145f740bb982e010c93d80b792461f84057d33d0e5e2fd2056d4ed1a31029e12383748047092c1268be70ac62fba00fc03100b900763678c13182a1c9c36093432656301c02e80430b324f0434c89171222465400e8c0b0d9253741e0898d003e5cdc5fe401f91ee4cbc5f393d917dd00760538c130e8a16bc2a28043076e16c42d98c09182e4cac24186cd14ba4d0c2cc8c15180e1c9c9e086991232245c48881e525e223648ca863d0ed2210400f8c0f00823044a3c801d0a6e0a8417380ac803b303c60a805d004602b42948bf5131a007415d40ad878246ac150830106e22ff200fcc07182a017434f873d019a044430a81530a4e14d412381e30046007c1ad829317cd029e609872700862364948863d014a305c2a283b7014e301c9a185a7266a11f435185cf181e4e64020891b18221f8cbd085ed26f65d5a053c0a5182e1b0460987270086236494887450a8a0edc3b4822f116226744cc93c125ba246c60487e30b9e120c2f689090a1603d422d87df09fe204c210855b0aba042c09440a58a8a0edc0218c130e4e1e743a2899d13321edc2d987dd271217b428580a511b24a443b489090c7a116c11786fb1d424f14018934301aa165c295990f1c35029648b8925270d02862a5809303d9025e175816f1809025611e80ca8127094cc0f40738b2601ca043d3430062004a03cc0fb22ce4daa033c0cf0075017e1f98008809f2294021403980ba013c0104013807201740108013009f06dc59e403980264d0c2d7847d0b4e638427a967102ce2d3c5a08b4316765334208807904ae1ec48c7804f0845004e0099503077e00e4004401380425334208847d2686169c009805d2ce20e9c0b2819f033601e412b87b100ce021c3d9967d00f6017a043c52d082e11f434681dd03c20be43b797170b19019e351847d00ce1ecc26386f103ba076416a8093010e)))) (q (q (ReplayFast.packedGroup 6 0xac00b803501ae00ec013800f0dd21974470873500560c0c352802100fa0164127868b0151016601587b1242e0164068400f806e00ac00b80270076035c3ec8035001e01f603e84930f62552c021407d8d8a0bd412793d912ea132caad400f802e00ac01b802100961f6401a80d7004e00ec18183c723c202c4bf5800f0f6202742d980d0801f007cc0a91f30ef619b42b28339001d005e01580d7004e005c01b87d90056020c37586d30f061bb43528021007601f43d8824f27b20a6c8f08503071a25d2041c0170d4a00dc3ec802b007601f43d886c5010501f642e83032d7a1a4cc438bd902fe034200bc263006e1f643b0802b008a078c01d83030e5e005c2498f0504021ec4126885d313e6164b5e84fd10d619ac424885905620adc19180e902920fdc3914017806e009c01d865d11c21a943ec802b00fa1b0c00b8083849e0a5438893d8802f1b0c01d80370fb200ac3d8885d2d7a13f434c8923002e4894a598baa802f005c5d7407d804201f45d1808301521ec4b5e88db0d32166438f8bae81530a5452893d881070f041e1808280fb01f41e083d101071ec414a93d9096a084a03ec72f06065b7c07787470b6e2ed202cc5b70b6600f49f3809c806f00dc015c02100fa2e440158a25020900ae082802b171a01f4c6c8b9080572e0c03e8b9100b200ac5c08173015202744ef86c12f460172015cb83010602742be807d1722082436086a3268600ac5c4864311a602ea041c47d00fa2e442d3967e80fb016403e8b8d0e82020c5c180c70c622e02041c07d171a016410480f117024f04488915301d616ec2d9805d013a257c04140f180fa03c45c640eb80fa2e343a087b924f61aec5c587b124820274075807d171a016439393c108d2245a03ec0f300fa2e0a079c05901ea2e0434c80f30b361ae42db87b9124e248c44a87e131421ff420288e1171101f607a80f700fa027207bc0f71222454c2d981e724f61aec5c58f050f6103de02c80f51702166c99b872f007503d607980c70d861d4c00b40f384121cfc3a48747013a2e2c2c3865501cd03ae07580f181e2004a063cb830d7216dc3dc89230fc201642d3871f1712031c42140f18e82016439380f1124a248c46c87e101e6210c9fd8b890b326212079c06b007503c63038b830ec21edc2e285a7268615248be85af11760752077c4fd12460e5c2b5928322e503665e180cf026206c46144069a67a45dc00c4033809a037400440178a9201a4192801301b200cc12a801681db16dc15a40eb9a0e33d40e08b8081cf1e4400f878a81cb092c34d83a3032225ba071c1eb0746092ca5a896f07d6461206fc0a70011002e39e803b06a60c6400591e11ed50146028802080d7035c02c83a316fd0016002806a81bb001410540a1800a028201bc005006d008e002802281b7001413540d7800a2182063c005018d03560028198819b00142a540cb800a07b2062c00518f503060028e76817f001454340bd800a2632058c0051fb9029e00287dc811b00141dd407b800a3262037c005169901660028b8e809700145d04043800a2f7201ec005177100d60028be4805f00145eb401f8efa06a400283b9003d009e00283b8803f1df43c387d900960da401386db0dce00f4c0a801f066e11c40d4848705f600d401780a70002010c37195cb085e648a021c5910355007e013801f00f61a2201ec005011a009c37386db06d2012c3ec87710efa1e1c23880430352031c28185010b1e0bec2fc8689061601bc03d825b007a0162037c02f014e01bc2ee842f3115029e091812504c1023600280270efa06a4063877d0f0e1f6436d86e7030211c40d483690ee2007c344832b00f6023424385f8811b651c81682eb0b220494000806f88620692013c0050f0e1df43ec804b0352031c0468181019e6054013806f000102363c3877d0fb2012c3c281a90ee2001419080c726be05b44f6809f196e023442882810a02287c4348c24811b0014010820b0103140c037c5910a01016687385eb21d1012e002806f00b203f437286d90de21df40d4868908e2012c063830d014e0b4c3d880cf0cfd01be3c3877d0ee2023423386f90a8101460c080b0809b00141df401f8db61b9c2c4401d8b4e1c7a00dcb97174600845ca8b9d05e22e4a00cc013167d001e3b6829e800b014400c81c1003601341b6800700de1a84a6283890036013400c83c700a2007c2d987490f7a248c8b7935d0009001e4f1801b009a00641e3801d003e173404080cf000a001c1c580f702a243b41ef87b081030e2400e89e30036013400c801f019e0014003830301ee1c145db401b8036006600c80670039006e00d81670039006e04089e3003e006c5c6408183820146028801c809b0134437801f13c62f8c00dc00700350136067801d93c600fc00e804d036200fc00c8080816316e470040ad8b6a309204bc05d07921ec2048cceb0b82336a047c0b11745007e52e93450ba2023c048801f010206c46644091b1c600fa047d8e3007e006201ec03d012d01ae3ee87572ffd015618183d306e1011e2e982c08033001c4f18131173e033c0d8801c800f011cc6f8047011e011c0678019174602f45cb85b300aa2dfc18180cf16fe2e5c5d1873b31c616a40568b952fe20344688806b076a1ec44938b93049e0f7c362800708ee100c5ce405582ce) (q (ReplayFast.packedGroup 6 0x1f64003800d002a015c2c9830f0f8a000200ac003000e00341298071013500369f6877b0359001e00187d9000e1dbc3bd81ad04a602ac345920126b600ac1c082f8800f000c00787d90d4a02ac3b0825304c600542a18001001a007c2c9852300fe1a3403880070d7e1b6cb678aa702422acc673820d1f2608bc22e84a125950056001825300461d440b4816b08fa15d434685910aee26e400a402380061d4435282532e62007c01b8095118d003e00187d904a6003c00c8023051600b41464023801e0dec00187d9007a008c1298099006900f6007801900061f64129803d0d1a00b62c9868b0b5e02ac02880450d8e00b201ec37b00061f6401a80238d86008a01ac37b00061aa4b5b401986f21a94001825300da107c024868700321a2c9ad401985ea0674c3a817723c1003e007841f27b20062007c5af00061f640558253001e01641c0868b00471f14022400f80061f6405580230b7603545d1800f006900be01e800f1729000e03084e507ae3694017806702ce02ac02a84d529ea46e48d380a706f21a941eb8253141a164400185950d7e0214045830904a6008402780c9054e02cc232839480ab018427283d71b4a0de403387b1005e00ec35281670156094c02a800900be017400186bf00ca0cc42ee8591065e613c8f685770c5214f2032c065067e01aa02fc009062e3d44061805f172901ae7cb90750316030c1548bbb007a02345ca406780c200bc0b380ab014e019c05e800880cf06c40114065b2720c5c36b402380460082030c02f02ce018403282a500d6029c033900f26d501ae03282a500c200bc0b3935b00cf02ac018806680cb13940b380ab00c2019406d806b04a645d41c48077191a325c0768c9080d706bc03d406582ce036c017806480cf029c4474065807e326a030c25302ce05ac030806501b61ec2032c2a50d160382030c02f04a6059c055805501b61ec40308fa901861a2c01f8b9480c30a9404b808e80ab00bc053404984a61414273935a805f1b0409e83db0b2a452a015c181008a177444881810bba01146344027a462001200eccd5328d0016002802b015606c4058802f003a030401387d9001100be017801d000a00ac018809300ee020c36081db06061a64bb8992e805f0014015806a803b00ac002802f00921cbc055806b0606019400e83c51a990076c9786930d32365400e8d66809302ac65e862b19d500be0608005005602ac017804900aa32f467580610b860f4c66b848519ca1d1c3599225114660d202ac02f00920304002802b015601849e480551222345c8a985c31a1212145c59225079a33ea030c5af0b3216848be92511aba170c6b34055815601249e48911232a21e402a8d4c805f16bc0608005005602ac033806101224f24488919500f200bc6854079a79224448ca85c11a2e21e46a640618106019c002802b01560184035c0ab035e33ea030d3c9122246542d78e5110f20182033c005005602ac2cc85a10b5e4d0c2cb87c7090616fc6ae402f80aa12a46c4974b1949001600b80110016010401785cb297e008400283c100ce604c03c40678b32166cc0c8b928057009c03588d100ce00ac06f406b819e1734005406780d6019a00dc07d0035026e39b820281271c9c397923a8027004c5c9406f830201ba046c00f079501a63c0806880d7032c035408380ce29e203ec0cd01b901e600880c480df0a9405a40698eea08d2032c3d301dd01760c0935b141a0cbc870818b1f2d016602c8f9d031243b202cc18d3059014e7c68f4906322b140c18f6880970e2420f80a1013e043c1c4807902d901160568a228087135418340378e6a1974073402b819e005a00dc04d00110066b598092801f0ea41d1803a8017027400580111746003c2d98020801f003c3d8802b0022012c0058ba30e9224cc491916f103e00ea007c0110016151401080190b8a093c021868b173e006c3a7800e8033019404680188017008401b800b0022012c3ec8b9f00861d641f095e7172a05cc0438b928087012c2e2824f17261a2c0b98b948017636c2a28043006e008402e802b0f620f3c36080110fb20b6c611804517261a8c06985a72686014c33f8589265605149a480bf0f862e5454f809b0642030c005404580561ec4008804b079e166c062404380561ec400898db004201741e786c1006e1f645cf857d0086011424185970b320312022c57d0f62012c02e8b9502e63efc5c986a30145010e02e8011005602fc2e78b95099a0a949ad8fa080230044020c02f0d824a04058402f802e029c01b4011802e00ac1c88011004e037a008c6c10021006606f80178ea6003a008d281007d003e01580370fb20084007806500221ec401d885d12024a2c48e8017009600d403787e7015e00bc02187350f99005e3978068802300dc007806500421f643b0802b1e0a005c01d83030e5e004402281e3003201645a78b49008202e202cd1771232245c488884510b2465407294b4803300ec3978021167a2e8c5ce824b0d361a543598747123e0174a6b83c10472373a008c72f00560c0c032888d0e0e246448b891125e2211442c9195003201644b08b3d17362e7412582c7075a07ac008864103250166032802b00b22d3c5088b4900822f8200cc59b04f2006202cc3e501c62f6200bcf05009600d40378043015e00ea007c0370fb2) (ReplayFast.packedGroup 4 0x46c2a14009802202ac003800b001a1edc00b86a504a6150c000800906f2006444740178072004600381670015001e0088007173e0bbc00b4007801a1edc3b080a7000d00360068ba3002300440b3803e802b02ac9f187bd24f61ec41e680b6800f001c002400f814e00363ac86c1001a022439e800f29ba1f4c018842b0015003e00680890d82001439e82f90d3e000c0bc830f06fe00a424482fa801b001400a85d3001e05a40b58595027a013400695df0036047c15f401b80fa174c05585cb0062308c16d8c410076011c0ff8052801b001400a8595027a01f402685910b9e172c0078307001a00c404382770042314c04040158d82009a007c6c1000a13540b3866d01560054001804d00fa00343e99721205a5ce48d3400d801a1f2c00740158e6e016c03480e6801f00140188003006500362e7800502ce02ac15f803100060084026807d003a1c7404040078006006a000c0010032000c1bc87d90156094c34580070b0e018c015400784a61a2c000801900060de41bd87d90156001c3e2802a800f05a400180010d4a135400386d900e60c1a003c0030002007c26a843504a61a2c0b5816900320de494a800f0fb21a94055876104c6001c2c880731b761b6c0528b03001a34bc6a6806f192100363918024800f010c00140018006))) (q (q (ReplayFast.packedGroup 3 0x241318c3d036e004a00ac0070016004400687b7002e177405580210b76002434d86bf00360054492892311621f843d08c3d282a1c9438187270b320074929801f0a262eb200bc00d002202ac01085bb00121a6c003800b0f6e005c00d8015124a248c45887e10f4230f4a0a87250e061c9c2cc801d003e029c1208bac803f215432a874f08421984073401d8016036403a87c68037003400880070e9200fc5cb4017801a004405580210b76001c005801700330a8c00a4017890600840048263000e249c49192890fc230f4a0a88430b32005c3519711121e24fa00bc011000e002c00687b717562ea42cb81f30d3e) (ReplayFast.packedGroup 2 0xc003807d01bd001e00780cf2dc6001a001c00900060012004c2370009001e247839d0ef10006000804102ce02c4000c021001a004405585bb0012001c00587b700261a9412984e5005e150c000920124c61ec2009c8050013004405580070016003401085bb002a002448891530031002600880ab0042)) (q (ReplayFast.packedGroup 1 0x33c00180ab001200c40078795111e13c470d818d1e710016001804d0012003c00396e30009001e00480070b22003c06784d50156037c0258a0c800f) (ReplayFast.packedGroup 0 0x4004800f000e001400187c10ef2169cb754007800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41964 : (runProg 6 (evenMask 217) (s41964,get4 s41964 0) p41964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h64 h77 h78 h90 h91 h96 h106 h109 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s41964 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,Z7139,(R u1 Z4 1)⟩,⟨Z917,Z4236,Z917,Z917⟩,⟨(R u65 Z1698 65),(R Z4972 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6142,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z166 68),Z3635,Z7637,(R u68 Z166 68)⟩,⟨Z1108,(R Z4458 u96 96),Z1108,Z1108⟩,⟨(R u117 Z1909 117),(R (R Z5201 u90 90) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2740 117),Z6526,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3854,(R Z7758 u64 64),(R u68 Z373 68)⟩,⟨Z1235,Z4683,Z1235,Z1235⟩,⟨Z2025,(R Z5518 u96 96),Z2025,Z2025⟩,⟨(R u57 Z2916 57),Z6795,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z705,(R Z4039 u78 78),Z705,Z705⟩,⟨(R u77 Z1485 77),(R Z4814 u78 78),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R Z2266 u42 42),(R Z5796 u112 112),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3093,Z6973,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3465,Z7224,(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R (R Z4288 u90 90) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,Z5006,Z1765,Z1765⟩,⟨Z2634,Z6214,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z213 65),Z3684,(R Z7659 u64 64),(R u65 Z213 65)⟩,⟨Z1127,Z4491,Z1127,Z1127⟩,⟨Z1946,Z5259,Z1946,Z1946⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6594,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z466 u42 42),Z3881,(R Z7793 u64 64),(R Z466 u42 42)⟩,⟨Z1311,(R (R Z4735 u78 78) u90 90),Z1311,Z1311⟩,⟨(R u120 Z2068 120),(R Z5589 u96 96),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2943 121),Z6840,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u77 Z747 77),Z4074,(R u77 Z747 77),(R u77 Z747 77)⟩,⟨Z1512,(R (R Z4836 u78 78) u96 96),Z1512,Z1512⟩,⟨Z2368,(R Z5852 u112 112),Z2368,Z2368⟩,⟨(R Z3180 u64 64),Z7004,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3527,Z7274,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),Z4380,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1814,Z5072,Z1814,Z1814⟩,⟨Z2669,(R Z6398 u64 64),Z2669,Z2669⟩⟩,⟨⟨Z281,Z3749,Z7694,Z281⟩,⟨Z1161,Z4548,Z1161,Z1161⟩,⟨Z1971,(R Z5339 u90 90),Z1971,Z1971⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6658,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z3971,(R Z7847 u64 64),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u91 Z1385 91),(R Z4757 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z5623 u96 96),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 Z3000 57),Z6878,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u16 Z774 16),Z4114,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1553,(R Z4871 u78 78),Z1553,Z1553⟩,⟨Z2420,Z6006,Z2420,Z2420⟩,⟨Z3237,(R Z7030 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3583,Z7527,(R u4 Z145 4)⟩,⟨Z1070,(R Z4424 u96 96),Z1070,Z1070⟩,⟨(R u68 Z1851 68),(R Z5126 u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2706,Z6470,Z2706,Z2706⟩⟩,⟨⟨Z333,Z3787,(R Z7731 u64 64),Z333⟩,⟨Z1184,(R Z4650 u112 112),Z1184,Z1184⟩,⟨Z2003,(R Z5389 u90 90),Z2003,Z2003⟩,⟨(R u120 Z2897 120),Z6725,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),(R (R Z3999 u78 78) u96 96),(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨(R Z1418 u27 27),(R Z4779 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2221,(R Z5687 u112 112),Z2221,Z2221⟩,⟨Z3052,Z6915,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z854 65),Z4170,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u91 Z1597 91),(R Z4901 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2459,Z6078,Z2459,Z2459⟩,⟨Z3331,Z7108,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R Z7151 u64 64),(R u1 Z9 1)⟩,⟨(R Z941 u27 27),Z4252,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1734 u42 42),(R Z4980 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2585,Z6158,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z170 68),Z3642,(R Z7642 u64 64),(R u68 Z170 68)⟩,⟨Z1115,(R Z4464 u96 96),Z1115,Z1115⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5234,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2745 117),Z6538,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3861,Z7763,(R u1 Z401 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4691,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2029,(R Z5535 u112 112),Z2029,Z2029⟩,⟨(R u57 Z2920 57),(R Z6805 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u16 Z713 16),(R Z4046 u78 78),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1500,(R Z4820 u78 78),Z1500,Z1500⟩,⟨(R u106 Z2282 106),(R Z5801 u112 112),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3098,Z6979,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3472,Z7239,(R u65 Z27 65)⟩,⟨(R u4 Z986 4),(R Z4296 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1788,Z5026,Z1788,Z1788⟩,⟨Z2646,(R Z6230 u64 64),Z2646,Z2646⟩⟩,⟨⟨Z228,Z3691,Z7674,Z228⟩,⟨Z1135,Z4502,Z1135,Z1135⟩,⟨Z1950,(R Z5292 u112 112),Z1950,Z1950⟩,⟨(R u117 Z2785 117),Z6610,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z514 u27 27),Z3885,(R Z7822 u64 64),(R Z514 u27 27)⟩,⟨(R u91 Z1369 91),(R Z4740 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2174 106),(R Z5596 u96 96),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2948 57),Z6845,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z751,Z4086,Z751,Z751⟩,⟨Z1516,(R Z4843 u78 78),Z1516,Z1516⟩,⟨(R u109 (R u106 Z2380 106) 109),Z5867,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3196,(R Z7008 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3538,Z7280,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4396 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,(R (R Z5081 u90 90) u112 112),Z1818,Z1818⟩,⟨Z2681,Z6414,Z2681,Z2681⟩⟩,⟨⟨Z304,Z3758,Z7702,Z304⟩,⟨Z1166,(R Z4596 u112 112),Z1166,Z1166⟩,⟨Z1975,(R (R (R Z5345 u90 90) u96 96) u112 112),Z1975,Z1975⟩,⟨(R u117 Z2844 117),Z6674,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3976 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1389 91),(R Z4763 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2193,(R (R Z5635 u96 96) u112 112),Z2193,Z2193⟩,⟨(R u57 Z3011 57),Z6891,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u16 Z780 16),Z4122,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1561,(R (R Z4883 u78 78) u112 112),Z1561,Z1561⟩,⟨(R u109 Z2438 109),Z6022,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3246,(R Z7035 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3591,(R Z7545 u64 64),(R u4 Z154 4)⟩,⟨Z1088,(R Z4433 u96 96),Z1088,Z1088⟩,⟨(R u68 Z1859 68),(R Z5158 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2716,Z6486,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z340 4),Z3799,Z7736,(R u4 Z340 4)⟩,⟨(R Z1205 u56 56),(R Z4654 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2008,(R (R Z5401 u90 90) u112 112),Z2008,Z2008⟩,⟨(R u120 Z2901 120),Z6736,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R Z4008 u78 78),(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨(R u91 Z1430 91),(R (R Z4785 u78 78) u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2225,Z5697,Z2225,Z2225⟩,⟨(R Z3075 u64 64),Z6949,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z879,Z4188,Z879,Z879⟩,⟨(R u16 Z1609 16),(R Z4914 u112 112),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u16 Z2469 16),Z6094,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3351,Z7120,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3420,(R Z7162 u64 64),(R u1 Z13 1)⟩,⟨(R u91 Z952 91),(R (R Z4262 u90 90) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u106 Z1743 106),(R Z4986 u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2602,Z6182,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z174 68),Z3651,Z7647,(R u68 Z174 68)⟩,⟨Z1119,(R Z4468 u96 96),Z1119,Z1119⟩,⟨Z1931,(R (R Z5240 u96 96) u112 112),Z1931,Z1931⟩,⟨(R (R u117 Z2752 117) u125 125),Z6558,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z3873,(R Z7767 u64 64),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z4708,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,(R Z5567 u112 112),Z2052,Z2052⟩,⟨(R u57 Z2927 57),Z6825,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z723,Z4054,Z723,Z723⟩,⟨Z1504,(R Z4825 u78 78),Z1504,Z1504⟩,⟨(R u109 (R u77 Z2325 77) 109),(R Z5838 u112 112),(R u109 (R u77 Z2325 77) 109),(R u109 (R u77 Z2325 77) 109)⟩,⟨Z3102,Z6984,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,Z7248,(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R Z4308 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1793,(R Z5037 u112 112),Z1793,Z1793⟩,⟨Z2659,Z6362,Z2659,Z2659⟩⟩,⟨⟨Z251,Z3719,Z7682,Z251⟩,⟨Z1151,Z4520,Z1151,Z1151⟩,⟨Z1959,(R Z5297 u112 112),Z1959,Z1959⟩,⟨(R u117 Z2789 117),(R Z6626 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u91 Z525 91),(R Z3911 u90 90),Z7833,(R u91 Z525 91)⟩,⟨(R u91 Z1374 91),(R Z4746 u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2178 106),(R Z5603 u96 96),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2955 57),Z6851,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z762 16),(R Z4095 u112 112),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1520,(R Z4850 u78 78),Z1520,Z1520⟩,⟨Z2406,Z5974,Z2406,Z2406⟩,⟨(R Z3206 u125 125),Z7018,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3547,Z7290,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),Z4410,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1828 4),(R Z5108 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2693 120),Z6430,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z316,Z3762,Z7713,Z316⟩,⟨Z1174,Z4604,Z1174,Z1174⟩,⟨Z1984,(R (R Z5351 u90 90) u96 96),Z1984,Z1984⟩,⟨(R u117 Z2848 117),Z6690,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3984 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1393 91),(R (R Z4768 u78 78) u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2199,(R Z5644 u96 96),Z2199,Z2199⟩,⟨(R u121 Z3028 121),(R Z6900 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4138 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,(R (R Z4888 u78 78) u112 112),Z1568,Z1568⟩,⟨(R u109 Z2442 109),Z6046,(R u109 Z2442 109),(R u109 Z2442 109)⟩,⟨(R Z3260 u125 125),Z7049,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3596,(R Z7577 u64 64),(R u4 Z158 4)⟩,⟨Z1098,(R (R Z4443 u96 96) u112 112),Z1098,Z1098⟩,⟨(R u68 Z1864 68),(R Z5175 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),Z6494,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3808,(R Z7740 u64 64),(R u4 Z347 4)⟩,⟨Z1209,(R Z4664 u112 112),Z1209,Z1209⟩,⟨Z2013,(R Z5416 u90 90),Z2013,Z2013⟩,⟨(R u120 Z2905 120),Z6741,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u16 Z664 16),(R (R Z4023 u78 78) u112 112),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R Z1470 u13 13),(R (R Z4790 u78 78) u90 90),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R Z2236 u105 105),Z5723,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3085,Z6957,Z3085,Z3085⟩⟩,⟨⟨Z888,Z4206,Z888,Z888⟩,⟨Z1617,(R Z4930 u112 112),Z1617,Z1617⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6102,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3357,Z7129,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R Z7172 u64 64),(R u1 Z18 1)⟩,⟨Z966,(R Z4270 u90 90),Z966,Z966⟩,⟨Z1750,(R Z4995 u112 112),Z1750,Z1750⟩,⟨Z2610,Z6198,Z2610,Z2610⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3679,Z7654,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1123,(R Z4486 u112 112),Z1123,Z1123⟩,⟨Z1939,(R Z5245 u96 96),Z1939,Z1939⟩,⟨(R u53 Z2761 53),Z6570,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z440,Z3877,Z7782,Z440⟩,⟨Z1302,Z4730,Z1302,Z1302⟩,⟨(R Z2056 u56 56),Z5576,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2932 121),Z6833,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u77 Z743 77),(R Z4069 u96 96),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1508,(R (R (R Z4831 u78 78) u96 96) u112 112),Z1508,Z1508⟩,⟨Z2348,(R Z5845 u112 112),Z2348,Z2348⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6992,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z7261,Z35⟩,⟨(R u68 Z1008 68),(R Z4372 u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1803,Z5046,Z1803,Z1803⟩,⟨Z2663,Z6378,Z2663,Z2663⟩⟩,⟨⟨(R Z275 u78 78),Z3729,Z7688,(R Z275 u78 78)⟩,⟨Z1156,Z4536,Z1156,Z1156⟩,⟨Z1965,Z5312,Z1965,Z1965⟩,⟨(R u53 Z2820 53),Z6642,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u91 Z538 91),(R Z3947 u112 112),(R Z7839 u64 64),(R u91 Z538 91)⟩,⟨(R u91 Z1378 91),(R (R Z4752 u78 78) u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2182 106),(R (R Z5618 u96 96) u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2977 121),(R Z6855 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z770 16),Z4102,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z4857 u78 78),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2410,Z5990,Z2410,Z2410⟩,⟨(R Z3232 u64 64),Z7024,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3566,Z7513,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),Z4418,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1836 4),(R Z5118 u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2699 120),Z6450,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z328,Z3778,(R Z7722 u64 64),Z328⟩,⟨Z1179,Z4616,Z1179,Z1179⟩,⟨Z1998,(R Z5372 u90 90),Z1998,Z1998⟩,⟨(R u120 Z2893 120),(R Z6706 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z3988 u78 78) u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1409,(R Z4773 u78 78),Z1409,Z1409⟩,⟨Z2209,(R Z5651 u96 96),Z2209,Z2209⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6911,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4154,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1591 91),(R Z4893 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2446,Z6062,Z2446,Z2446⟩,⟨(R u120 Z3295 120),Z7085,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3619,Z7593,(R u68 Z162 68)⟩,⟨Z1103,(R Z4449 u96 96),Z1103,Z1103⟩,⟨(R u117 Z1900 117),Z5186,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),Z6510,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3833,(R Z7753 u64 64),(R u68 Z361 68)⟩,⟨(R u120 Z1218 120),(R Z4672 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2021,(R Z5512 u96 96),Z2021,Z2021⟩,⟨(R u120 Z2909 120),(R Z6747 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u16 Z668 16),(R Z4029 u78 78),(R u16 Z668 16),(R u16 Z668 16)⟩,⟨(R u77 Z1476 77),(R (R Z4796 u78 78) u90 90),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R Z2241 u105 105),(R Z5736 u112 112),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3089,Z6966,Z3089,Z3089⟩⟩,⟨⟨Z913,(R Z4226 u112 112),Z913,Z913⟩,⟨(R Z1628 u64 64),(R Z4946 u90 90),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6126,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,Z7135,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,Z7141,(R u1 Z5 1)⟩,⟨Z930,Z4242,Z930,Z930⟩,⟨(R Z1706 u105 105),Z4977,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2581,Z6146,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z167 68),Z3637,Z7638,(R u68 Z167 68)⟩,⟨Z1110,(R Z4460 u96 96),Z1110,Z1110⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5207 u90 90),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2741 117),(R Z6530 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3858,Z7759,(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),Z4686,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2026,(R Z5519 u96 96),Z2026,Z2026⟩,⟨(R u57 Z2917 57),Z6796,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4040 u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u77 Z1487 77),(R Z4815 u78 78),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R Z2268 u42 42),(R Z5797 u112 112),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3095,Z6976,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3469,Z7235,(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R Z4290 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1773,Z5009,Z1773,Z1773⟩,⟨Z2635,Z6218,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z214 65),Z3686,(R Z7666 u64 64),(R u65 Z214 65)⟩,⟨Z1128,Z4492,Z1128,Z1128⟩,⟨Z1947,(R Z5261 u112 112),Z1947,Z1947⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6598 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u106 Z470 106),Z3882,(R Z7795 u64 64),(R u106 Z470 106)⟩,⟨Z1313,(R Z4737 u78 78),Z1313,Z1313⟩,⟨(R u120 Z2072 120),(R (R Z5591 u96 96) u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z6841,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z748,Z4076,Z748,Z748⟩,⟨Z1513,(R (R Z4837 u78 78) u96 96),Z1513,Z1513⟩,⟨(R (R Z2369 u42 42) u45 45),Z5856,(R (R Z2369 u42 42) u45 45),(R (R Z2369 u42 42) u45 45)⟩,⟨(R Z3181 u64 64),Z7005,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3530,Z7275,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),Z4386,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1815,(R Z5074 u90 90),Z1815,Z1815⟩,⟨Z2674,Z6402,Z2674,Z2674⟩⟩,⟨⟨Z301,Z3750,(R Z7696 u64 64),Z301⟩,⟨Z1162,Z4550,Z1162,Z1162⟩,⟨Z1972,(R (R Z5340 u90 90) u96 96),Z1972,Z1972⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6662,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3973 u78 78),Z7849,(R u4 Z554 4)⟩,⟨(R u91 Z1386 91),(R Z4759 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 (R Z2187 u105 105) 106),(R Z5624 u96 96),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u57 Z3001 57),(R Z6880 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u16 Z777 16),Z4116,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1555,(R Z4873 u78 78),Z1555,Z1555⟩,⟨Z2421,Z6010,Z2421,Z2421⟩,⟨Z3243,Z7031,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3585,(R Z7530 u64 64),(R u4 Z148 4)⟩,⟨Z1076,(R Z4425 u96 96),Z1076,Z1076⟩,⟨(R u68 Z1853 68),(R Z5131 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2707,Z6474,Z2707,Z2707⟩⟩,⟨⟨Z334,Z3789,Z7733,Z334⟩,⟨Z1190,(R Z4651 u112 112),Z1190,Z1190⟩,⟨Z2004,(R (R Z5397 u90 90) u112 112),Z2004,Z2004⟩,⟨(R u120 Z2898 120),Z6727,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u77 Z639 77),(R (R Z4000 u78 78) u96 96),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R Z1419 u27 27),(R Z4781 u78 78),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2222,(R Z5688 u112 112),Z2222,Z2222⟩,⟨Z3072,(R Z6916 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z864,Z4178,Z864,Z864⟩,⟨(R u91 Z1598 91),(R Z4902 u78 78),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u16 Z2461 16),Z6082,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3337,(R Z7117 u64 64),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3415,Z7154,(R u1 Z10 1)⟩,⟨(R Z942 u27 27),(R Z4258 u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1735,(R Z4982 u96 96),Z1735,Z1735⟩,⟨Z2599,Z6162,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z171 68),Z3644,Z7643,(R u68 Z171 68)⟩,⟨Z1116,(R Z4465 u96 96),Z1116,Z1116⟩,⟨Z1924,(R Z5235 u96 96),Z1924,Z1924⟩,⟨(R u117 Z2747 117),Z6546,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3862,Z7764,(R u1 Z402 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4692,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2030,(R Z5552 u112 112),Z2030,Z2030⟩,⟨(R u57 Z2921 57),Z6808,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u16 Z714 16),(R Z4048 u78 78),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1501,(R Z4821 u78 78),Z1501,Z1501⟩,⟨(R u106 Z2284 106),Z5806,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3099,(R Z6981 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3475,Z7243,(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R Z4302 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1789,Z5027,Z1789,Z1789⟩,⟨Z2648,Z6350,Z2648,Z2648⟩⟩,⟨⟨Z248,Z3692,(R Z7677 u64 64),Z248⟩,⟨Z1137,Z4506,Z1137,Z1137⟩,⟨Z1952,(R Z5293 u112 112),Z1952,Z1952⟩,⟨(R u117 Z2786 117),Z6614,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z515,Z3886,Z7824,Z515⟩,⟨(R u91 Z1370 91),(R Z4742 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2175 106),(R Z5597 u96 96),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2950 57),Z6846,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z756 u80 80),Z4088,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1517,(R Z4844 u78 78),Z1517,Z1517⟩,⟨(R u109 Z2382 109),Z5954,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3197,Z7010,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z88,Z3540,Z7284,Z88⟩,⟨(R u53 Z1032 53),Z4398,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),(R Z5086 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2689 u56 56),Z6418,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z306,Z3759,(R Z7704 u64 64),Z306⟩,⟨Z1167,Z4598,Z1167,Z1167⟩,⟨Z1976,(R (R Z5346 u90 90) u96 96),Z1976,Z1976⟩,⟨(R u117 Z2845 117),Z6678,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3978 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1390 91),(R Z4765 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2194,(R (R Z5636 u96 96) u112 112),Z2194,Z2194⟩,⟨(R u57 Z3013 57),Z6892,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4126 u90 90),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1562,(R (R Z4884 u78 78) u112 112),Z1562,Z1562⟩,⟨(R u109 Z2439 109),(R Z6026 u64 64),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3247,(R Z7036 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3593,Z7568,(R u4 Z155 4)⟩,⟨Z1090,(R Z4436 u96 96),Z1090,Z1090⟩,⟨(R u68 Z1860 68),Z5159,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),(R Z6489 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3801,Z7737,(R u4 Z341 4)⟩,⟨(R Z1206 u56 56),(R Z4655 u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2009,(R (R Z5402 u90 90) u112 112),Z2009,Z2009⟩,⟨(R u120 Z2902 120),Z6737,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R Z4016 u78 78),(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R (R Z4786 u78 78) u90 90) u96 96),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2232,Z5701,Z2232,Z2232⟩,⟨(R Z3078 u64 64),Z6950,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z882,(R Z4190 u90 90),Z882,Z882⟩,⟨Z1611,Z4920,Z1611,Z1611⟩,⟨(R u16 Z2472 16),(R Z6097 u64 64),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3352,Z7123,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,Z7167,(R u1 Z14 1)⟩,⟨(R u91 Z954 91),(R (R Z4264 u90 90) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1744,(R Z4988 u96 96),Z1744,Z1744⟩,⟨Z2607,Z6186,Z2607,Z2607⟩⟩,⟨⟨Z175,Z3671,Z7648,Z175⟩,⟨Z1120,Z4470,Z1120,Z1120⟩,⟨Z1933,(R Z5241 u96 96),Z1933,Z1933⟩,⟨(R u53 Z2758 53),Z6562,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3874,(R Z7768 u64 64),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1291,Z4722,Z1291,Z1291⟩,⟨(R Z2053 u56 56),(R Z5569 u112 112),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2928 57),(R Z6828 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z725,(R Z4058 u90 90),Z725,Z725⟩,⟨Z1505,(R (R Z4826 u78 78) u96 96),Z1505,Z1505⟩,⟨(R u109 (R u77 Z2330 77) 109),(R Z5840 u112 112),(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨Z3103,Z6989,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,Z7253,(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),(R Z4310 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1796,(R Z5039 u112 112),Z1796,Z1796⟩,⟨Z2660,Z6366,Z2660,Z2660⟩⟩,⟨⟨Z254,Z3725,(R Z7684 u64 64),Z254⟩,⟨Z1153,(R Z4526 u112 112),Z1153,Z1153⟩,⟨Z1961,Z5302,Z1961,Z1961⟩,⟨(R u53 Z2817 53),Z6630,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u91 Z529 91),(R Z3922 u96 96),Z7834,(R u91 Z529 91)⟩,⟨(R u91 Z1375 91),(R Z4748 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2179 106),(R Z5605 u96 96),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2973 121),Z6852,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z765 16),(R Z4096 u112 112),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1535,(R (R Z4852 u78 78) u112 112),Z1535,Z1535⟩,⟨Z2407,Z5978,Z2407,Z2407⟩,⟨(R Z3207 u125 125),(R Z7021 u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3548,(R Z7291 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),Z4412,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1831 4),Z5113,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2694,Z6434,Z2694,Z2694⟩⟩,⟨⟨Z317,Z3763,(R Z7717 u64 64),Z317⟩,⟨Z1176,Z4610,Z1176,Z1176⟩,⟨Z1986,(R (R Z5356 u90 90) u112 112),Z1986,Z1986⟩,⟨(R u120 Z2890 120),Z6694,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z3985 u78 78) u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,(R Z4770 u78 78),Z1394,Z1394⟩,⟨Z2200,(R Z5645 u96 96),Z2200,Z2200⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6905,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4142,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1569,(R Z4889 u78 78),Z1569,Z1569⟩,⟨(R u109 Z2443 109),Z6050,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨(R Z3263 u125 125),Z7050,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3613,Z7583,(R u68 Z159 68)⟩,⟨Z1100,(R (R Z4444 u96 96) u112 112),Z1100,Z1100⟩,⟨Z1865,(R Z5176 u112 112),Z1865,Z1865⟩,⟨(R u53 Z2726 53),Z6498,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3809,Z7744,(R u16 (R u4 Z351 4) 16)⟩,⟨Z1211,(R Z4666 u112 112),Z1211,Z1211⟩,⟨Z2014,(R Z5417 u90 90),Z2014,Z2014⟩,⟨(R u120 Z2906 120),Z6744,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u16 Z665 16),(R (R Z4024 u78 78) u112 112),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R Z1471 u13 13),(R (R (R Z4792 u78 78) u90 90) u112 112),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R Z2237 u105 105),Z5724,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3086,(R Z6958 u64 64),Z3086,Z3086⟩⟩,⟨⟨Z897,Z4210,Z897,Z897⟩,⟨(R u16 Z1618 16),Z4936,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6114,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3359,Z7132,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3428,Z7204,(R u65 Z20 65)⟩,⟨Z970,(R Z4272 u90 90),Z970,Z970⟩,⟨(R u106 Z1752 106),Z5000,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2611,Z6202,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z207 65),Z3680,Z7655,(R u65 Z207 65)⟩,⟨Z1124,(R Z4487 u112 112),Z1124,Z1124⟩,⟨Z1941,(R Z5246 u96 96),Z1941,Z1941⟩,⟨(R u53 Z2762 53),Z6582,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z461,Z3878,Z7783,Z461⟩,⟨Z1303,Z4732,Z1303,Z1303⟩,⟨(R u120 Z2059 120),Z5585,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2934 121),Z6837,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u77 Z744 77),(R Z4070 u96 96),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨Z1509,(R (R Z4832 u78 78) u96 96),Z1509,Z1509⟩,⟨Z2362,(R Z5846 u112 112),Z2362,Z2362⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6997,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3503,Z7262,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),Z4374,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,Z5048,Z1805,Z1805⟩,⟨Z2665,Z6382,Z2665,Z2665⟩⟩,⟨⟨(R Z276 u78 78),Z3730,Z7691,(R Z276 u78 78)⟩,⟨Z1157,Z4542,Z1157,Z1157⟩,⟨Z1966,(R (R Z5327 u90 90) u96 96),Z1966,Z1966⟩,⟨(R u53 Z2821 53),Z6646,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z541,Z3950,(R Z7841 u64 64),Z541⟩,⟨(R u91 Z1379 91),(R Z4754 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z5619 u96 96),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6858,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u16 Z771 16),Z4104,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z4858 u78 78),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2411,Z5994,Z2411,Z2411⟩,⟨(R Z3233 u64 64),(R Z7026 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3568,Z7520,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),Z4420,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1837 4),(R (R Z5120 u96 96) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2700,Z6454,Z2700,Z2700⟩⟩,⟨⟨Z329,Z3780,Z7724,Z329⟩,⟨Z1180,Z4618,Z1180,Z1180⟩,⟨Z2000,(R (R Z5383 u90 90) u112 112),Z2000,Z2000⟩,⟨(R u120 Z2894 120),(R Z6710 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u68 Z587 68),(R Z3996 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1412,(R Z4775 u78 78),Z1412,Z1412⟩,⟨Z2210,(R Z5652 u96 96),Z2210,Z2210⟩,⟨(R u121 Z3039 121),Z6912,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4162 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1592 91),(R Z4895 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2447,Z6070,Z2447,Z2447⟩,⟨(R u120 Z3301 120),Z7086,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3620,(R Z7596 u64 64),(R u68 Z163 68)⟩,⟨Z1104,(R Z4450 u96 96),Z1104,Z1104⟩,⟨(R u117 Z1903 117),Z5191,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),Z6514,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3837,Z7754,(R u68 Z366 68)⟩,⟨(R u120 Z1221 120),Z4674,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2022,(R (R Z5514 u96 96) u112 112),Z2022,Z2022⟩,⟨(R u120 Z2910 120),Z6758,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z669,(R Z4030 u78 78),Z669,Z669⟩,⟨(R u77 Z1479 77),(R (R Z4797 u78 78) u90 90),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2242,(R Z5737 u112 112),Z2242,Z2242⟩,⟨Z3090,Z6967,Z3090,Z3090⟩⟩,⟨⟨(R Z914 u90 90),(R Z4228 u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1659,(R Z4950 u90 90),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6130,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3376,(R Z7136 u64 64),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3386,Z7143,(R u1 Z7 1)⟩,⟨(R Z938 u27 27),Z4246,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1712,Z4978,Z1712,Z1712⟩,⟨Z2582,Z6150,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z168 68),Z3639,Z7639,(R u68 Z168 68)⟩,⟨Z1113,(R Z4461 u96 96),Z1113,Z1113⟩,⟨(R u117 Z1913 117),(R Z5222 u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2742 117),Z6533,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z387,Z3859,Z7760,Z387⟩,⟨(R u57 Z1245 57),Z4689,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2027,(R Z5520 u96 96),Z2027,Z2027⟩,⟨(R u57 Z2918 57),Z6797,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 Z711 16),(R Z4042 u78 78),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u77 Z1490 77),(R Z4817 u78 78),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u106 Z2270 106),(R Z5799 u112 112),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3096,Z6977,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3470,(R Z7237 u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z4291 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1782,Z5011,Z1782,Z1782⟩,⟨Z2639,Z6222,Z2639,Z2639⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3689,(R Z7672 u64 64),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1129,Z4494,Z1129,Z1129⟩,⟨Z1948,(R Z5278 u112 112),Z1948,Z1948⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6602,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3883,(R Z7796 u64 64),(R (R Z487 u78 78) u90 90)⟩,⟨Z1314,(R (R Z4738 u78 78) u96 96),Z1314,Z1314⟩,⟨(R Z2078 u112 112),(R Z5593 u96 96),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z2946,Z6843,Z2946,Z2946⟩⟩,⟨⟨Z749,Z4078,Z749,Z749⟩,⟨Z1514,(R Z4840 u78 78),Z1514,Z1514⟩,⟨(R Z2374 u42 42),Z5861,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R Z3182 u64 64),Z7006,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3531,(R Z7277 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1018,Z4388,Z1018,Z1018⟩,⟨Z1816,(R (R Z5075 u90 90) u96 96),Z1816,Z1816⟩,⟨Z2675,Z6406,Z2675,Z2675⟩⟩,⟨⟨Z302,Z3754,Z7699,Z302⟩,⟨Z1163,Z4552,Z1163,Z1163⟩,⟨Z1973,(R (R Z5341 u90 90) u96 96),Z1973,Z1973⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6666,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3974 u78 78),(R Z7850 u64 64),(R u4 Z555 4)⟩,⟨(R u91 Z1387 91),(R (R Z4761 u78 78) u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2189,(R (R Z5632 u96 96) u112 112),Z2189,Z2189⟩,⟨(R u57 Z3002 57),(R Z6882 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u16 Z778 16),Z4118,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1556,(R Z4874 u78 78),Z1556,Z1556⟩,⟨(R Z2423 u45 45),Z6014,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3244,(R Z7033 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3586,Z7534,(R u4 Z152 4)⟩,⟨Z1079,(R Z4426 u96 96),Z1079,Z1079⟩,⟨(R u68 Z1854 68),Z5137,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2709 120),Z6478,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u4 Z335 4),Z3794,Z7734,(R u4 Z335 4)⟩,⟨Z1196,(R Z4652 u112 112),Z1196,Z1196⟩,⟨Z2005,(R (R Z5398 u90 90) u112 112),Z2005,Z2005⟩,⟨(R u120 Z2899 120),Z6728,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R Z4003 u78 78),(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨Z1420,(R Z4782 u78 78),Z1420,Z1420⟩,⟨Z2223,(R Z5690 u112 112),Z2223,Z2223⟩,⟨(R Z3073 u64 64),Z6946,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z873,Z4182,Z873,Z873⟩,⟨Z1599,(R Z4903 u78 78),Z1599,Z1599⟩,⟨(R u16 Z2463 16),Z6086,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3339,Z7118,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,Z7155,(R u1 Z11 1)⟩,⟨(R Z943 u27 27),(R Z4260 u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1736 u42 42),(R (R Z4984 u96 96) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2600,(R Z6166 u64 64),Z2600,Z2600⟩⟩,⟨⟨(R u68 Z172 68),Z3645,Z7645,(R u68 Z172 68)⟩,⟨Z1117,(R Z4466 u96 96),Z1117,Z1117⟩,⟨Z1925,(R Z5236 u96 96),Z1925,Z1925⟩,⟨(R u117 Z2748 117),Z6550,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3866,(R Z7765 u64 64),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4702,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2032,Z5557,Z2032,Z2032⟩,⟨(R u57 Z2922 57),Z6818,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u16 Z715 16),Z4050,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1502,(R Z4823 u78 78),Z1502,Z1502⟩,⟨(R Z2293 u112 112),Z5815,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3100,Z6982,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,Z7245,(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R Z4303 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1790,Z5028,Z1790,Z1790⟩,⟨Z2649,Z6354,Z2649,Z2649⟩⟩,⟨⟨Z249,Z3694,Z7678,Z249⟩,⟨Z1143,Z4510,Z1143,Z1143⟩,⟨Z1954,(R Z5295 u112 112),Z1954,Z1954⟩,⟨(R u117 Z2787 117),Z6618,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z517 u27 27),Z3907,Z7827,(R Z517 u27 27)⟩,⟨(R u91 Z1372 91),(R (R Z4744 u78 78) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2176 106),(R Z5599 u96 96),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2951 57),(R Z6847 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z759 16),(R Z4093 u112 112),(R u16 Z759 16),(R u16 Z759 16)⟩,⟨Z1518,(R Z4846 u78 78),Z1518,Z1518⟩,⟨(R u106 Z2391 106),Z5958,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3200,(R Z7015 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3545,Z7287,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z4400,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1825 4),(R Z5087 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2691 u56 56),Z6422,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z310,Z3760,Z7710,Z310⟩,⟨Z1169,Z4600,Z1169,Z1169⟩,⟨Z1977,(R (R Z5349 u90 90) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2846 117),Z6682,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z3980 u78 78),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u91 Z1391 91),(R Z4766 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2196,(R (R Z5637 u96 96) u112 112),Z2196,Z2196⟩,⟨(R u121 Z3026 121),Z6897,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4127 u90 90),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1563,(R (R Z4886 u78 78) u112 112),Z1563,Z1563⟩,⟨(R u109 Z2440 109),Z6030,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨(R Z3258 u125 125),Z7043,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3594,Z7573,(R u4 Z156 4)⟩,⟨Z1093,(R (R Z4441 u96 96) u112 112),Z1093,Z1093⟩,⟨(R u68 Z1862 68),Z5164,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),(R Z6490 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3803,Z7738,(R u16 (R u4 Z345 4) 16)⟩,⟨(R Z1207 u56 56),(R Z4656 u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2010,(R Z5407 u90 90),Z2010,Z2010⟩,⟨(R u120 Z2903 120),Z6738,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R Z4021 u78 78) u112 112),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1447,(R (R Z4787 u78 78) u90 90),Z1447,Z1447⟩,⟨Z2233,Z5706,Z2233,Z2233⟩,⟨Z3083,Z6952,Z3083,Z3083⟩⟩,⟨⟨Z885,Z4198,Z885,Z885⟩,⟨(R u16 Z1612 16),Z4923,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R Z2475 u64 64),(R Z6098 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3353,Z7126,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R Z7169 u64 64),(R u1 Z15 1)⟩,⟨(R u91 Z958 91),(R Z4266 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u106 Z1746 106),(R Z4989 u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2608,Z6190,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z176 1),Z3675,Z7649,(R u1 Z176 1)⟩,⟨Z1121,Z4472,Z1121,Z1121⟩,⟨Z1935,(R Z5242 u96 96),Z1935,Z1935⟩,⟨(R u53 Z2759 53),(R Z6565 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3875,(R Z7775 u64 64),(R u65 Z427 65)⟩,⟨Z1299,Z4726,Z1299,Z1299⟩,⟨(R Z2054 u56 56),(R Z5570 u112 112),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2929 57),Z6829,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z731 u13 13),(R Z4060 u90 90),(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1506,(R (R Z4827 u78 78) u96 96),Z1506,Z1506⟩,⟨(R u109 (R u77 Z2336 77) 109),(R Z5842 u112 112),(R u109 (R u77 Z2336 77) 109),(R u109 (R u77 Z2336 77) 109)⟩,⟨Z3104,Z6990,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,Z7254,(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),(R Z4312 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1797,(R Z5040 u112 112),Z1797,Z1797⟩,⟨Z2661,Z6370,Z2661,Z2661⟩⟩,⟨⟨Z264,Z3726,(R Z7686 u64 64),Z264⟩,⟨Z1154,(R Z4528 u112 112),Z1154,Z1154⟩,⟨Z1963,Z5306,Z1963,Z1963⟩,⟨(R u53 Z2818 53),Z6634,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u91 Z531 91),(R Z3923 u96 96),(R Z7836 u64 64),(R u91 Z531 91)⟩,⟨(R u91 Z1376 91),(R Z4749 u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2180 106),(R Z5606 u96 96),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2974 121),Z6853,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z766 16),Z4098,(R u16 Z766 16),(R u16 Z766 16)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z4854 u78 78),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2408,Z5982,Z2408,Z2408⟩,⟨(R Z3209 u125 125),Z7022,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3550,Z7501,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),Z4414,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1833 4),Z5114,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2697 120),Z6442,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z322,Z3775,Z7718,Z322⟩,⟨Z1177,Z4612,Z1177,Z1177⟩,⟨Z1992,(R Z5362 u90 90),Z1992,Z1992⟩,⟨(R u120 Z2891 120),(R Z6698 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z3986 u78 78) u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1405,(R (R Z4771 u78 78) u96 96),Z1405,Z1405⟩,⟨Z2204,(R Z5646 u96 96),Z2204,Z2204⟩,⟨(R u121 Z3036 121),Z6906,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4143,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1573,(R Z4891 u78 78),Z1573,Z1573⟩,⟨Z2444,Z6054,Z2444,Z2444⟩,⟨Z3291,(R Z7052 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3614,(R Z7587 u64 64),(R u68 Z160 68)⟩,⟨Z1101,(R Z4445 u96 96),Z1101,Z1101⟩,⟨Z1871,(R Z5177 u112 112),Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z6502,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3823,(R Z7747 u64 64),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u120 Z1212 120),(R Z4668 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2016,(R Z5509 u96 96),Z2016,Z2016⟩,⟨(R u120 Z2907 120),Z6745,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u16 Z666 16),(R Z4026 u78 78),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R Z1472 u13 13),(R (R Z4793 u78 78) u90 90),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R Z2238 u105 105),(R Z5733 u112 112),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3087,Z6961,Z3087,Z3087⟩⟩,⟨⟨Z903,Z4212,Z903,Z903⟩,⟨(R u16 Z1620 16),(R (R Z4939 u90 90) u96 96),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6118,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3372,Z7133,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,Z7205,(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z4278 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z1755 106),Z5003,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2613,Z6206,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z208 65),Z3682,Z7656,(R u65 Z208 65)⟩,⟨Z1125,(R Z4488 u112 112),Z1125,Z1125⟩,⟨Z1942,(R Z5251 u112 112),Z1942,Z1942⟩,⟨(R u53 Z2763 53),Z6586,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3879,Z7787,(R Z462 u42 42)⟩,⟨Z1305,(R Z4733 u78 78),Z1305,Z1305⟩,⟨(R u120 Z2062 120),Z5586,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2936 121),(R Z6838 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u77 Z745 77),(R Z4071 u96 96),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1510,(R (R Z4833 u78 78) u96 96),Z1510,Z1510⟩,⟨Z2363,(R Z5850 u112 112),Z2363,Z2363⟩,⟨Z3158,Z6998,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3505,Z7266,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),Z4376,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1808,Z5055,Z1808,Z1808⟩,⟨Z2666,Z6386,Z2666,Z2666⟩⟩,⟨⟨(R Z279 u78 78),Z3732,Z7692,(R Z279 u78 78)⟩,⟨Z1158,Z4544,Z1158,Z1158⟩,⟨Z1968,(R (R Z5333 u90 90) u112 112),Z1968,Z1968⟩,⟨(R u53 Z2822 53),(R Z6650 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z546,Z3954,Z7843,Z546⟩,⟨(R u91 Z1381 91),(R (R Z4755 u78 78) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z5620 u96 96),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6865,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u16 Z772 16),Z4110,(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R Z4869 u78 78) u112 112),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2418,Z5998,Z2418,Z2418⟩,⟨(R Z3234 u64 64),Z7027,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3570,Z7522,(R u4 Z143 4)⟩,⟨(R u117 Z1067 117),(R Z4421 u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1838 4),(R Z5121 u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2703 120),Z6462,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z330,Z3784,Z7725,Z330⟩,⟨Z1181,Z4620,Z1181,Z1181⟩,⟨Z2001,(R Z5384 u90 90),Z2001,Z2001⟩,⟨(R u120 Z2895 120),Z6713,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z3997 u78 78) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1413,(R (R Z4777 u78 78) u112 112),Z1413,Z1413⟩,⟨Z2214,(R Z5656 u112 112),Z2214,Z2214⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6913,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4166,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1594,(R Z4896 u78 78),Z1594,Z1594⟩,⟨(R Z2452 u112 112),Z6074,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7094 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3632,Z7601,(R u68 Z164 68)⟩,⟨Z1105,(R Z4452 u96 96),Z1105,Z1105⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5192,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2737 117),Z6518,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3839,Z7755,(R u68 Z367 68)⟩,⟨(R u120 Z1224 120),Z4676,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2023,(R Z5515 u96 96),Z2023,Z2023⟩,⟨(R u120 Z2911 120),Z6760,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z670,(R Z4032 u78 78),Z670,Z670⟩,⟨(R u77 Z1481 77),(R (R Z4798 u78 78) u90 90),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2248,Z5742,Z2248,Z2248⟩,⟨Z3091,(R Z6970 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R Z915 u90 90),Z4230,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u1 Z1663 1),(R Z4966 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6134,Z2560,Z2560⟩,⟨Z3378,Z7137,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R Z7144 u64 64),(R u1 Z8 1)⟩,⟨Z940,Z4250,Z940,Z940⟩,⟨Z1724,(R Z4979 u96 96),Z1724,Z1724⟩,⟨Z2584,Z6154,Z2584,Z2584⟩⟩,⟨⟨(R u68 Z169 68),Z3641,Z7640,(R u68 Z169 68)⟩,⟨Z1114,(R Z4462 u96 96),Z1114,Z1114⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5228 u112 112),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2744 117),Z6534,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3860,(R Z7762 u64 64),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),Z4690,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2028,(R Z5525 u112 112),Z2028,Z2028⟩,⟨(R u57 Z2919 57),Z6801,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u16 Z712 16),(R Z4044 u78 78),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R Z1495 u125 125),(R (R Z4819 u78 78) u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u106 Z2271 106),(R Z5800 u112 112),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3097,Z6978,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3471,Z7238,(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R Z4294 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1787,(R Z5022 u112 112),Z1787,Z1787⟩,⟨Z2645,Z6226,Z2645,Z2645⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3690,Z7673,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1134,Z4496,Z1134,Z1134⟩,⟨Z1949,Z5282,Z1949,Z1949⟩,⟨(R u117 Z2784 117),Z6606,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z493,Z3884,(R Z7802 u64 64),Z493⟩,⟨(R u91 Z1368 91),(R Z4739 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2173 106),(R Z5595 u96 96),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2947 57),Z6844,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z750,Z4080,Z750,Z750⟩,⟨Z1515,(R (R Z4842 u78 78) u112 112),Z1515,Z1515⟩,⟨(R u109 (R u106 Z2379 106) 109),Z5862,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3183,Z7007,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3534,Z7279,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z4394 u112 112),Z1023,Z1023⟩,⟨Z1817,(R Z5076 u90 90),Z1817,Z1817⟩,⟨Z2680,Z6410,Z2680,Z2680⟩⟩,⟨⟨Z303,Z3756,Z7701,Z303⟩,⟨Z1165,(R Z4594 u112 112),Z1165,Z1165⟩,⟨Z1974,(R (R Z5343 u90 90) u96 96),Z1974,Z1974⟩,⟨(R u117 Z2843 117),(R Z6670 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z3975 u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u91 Z1388 91),(R Z4762 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2190,(R (R Z5633 u96 96) u112 112),Z2190,Z2190⟩,⟨(R u57 Z3010 57),Z6884,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u16 Z779 16),Z4120,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1557,(R Z4875 u78 78),Z1557,Z1557⟩,⟨Z2426,Z6018,Z2426,Z2426⟩,⟨Z3245,Z7034,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3589,(R Z7538 u64 64),(R u4 Z153 4)⟩,⟨Z1087,(R Z4428 u96 96),Z1087,Z1087⟩,⟨(R u68 Z1857 68),Z5147,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2710 120),Z6482,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3795,Z7735,(R u16 (R u4 Z339 4) 16)⟩,⟨Z1203,(R Z4653 u112 112),Z1203,Z1203⟩,⟨Z2007,(R (R Z5400 u90 90) u112 112),Z2007,Z2007⟩,⟨(R u120 Z2900 120),(R Z6730 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R Z4004 u78 78),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨(R u91 Z1429 91),(R Z4783 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2224,(R Z5692 u112 112),Z2224,Z2224⟩,⟨(R Z3074 u64 64),Z6948,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z877,Z4186,Z877,Z877⟩,⟨(R Z1603 u96 96),(R Z4908 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u16 Z2467 16),Z6090,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3341,Z7119,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,Z7160,(R u1 Z12 1)⟩,⟨(R u91 Z948 91),(R (R Z4261 u90 90) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u106 Z1740 106),(R Z4985 u96 96),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2601,Z6178,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z173 68),Z3647,Z7646,(R u68 Z173 68)⟩,⟨Z1118,(R Z4467 u96 96),Z1118,Z1118⟩,⟨Z1929,(R Z5238 u96 96),Z1929,Z1929⟩,⟨(R u117 Z2751 117),Z6554,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3868,Z7766,(R u77 (R u65 Z418 65) 77)⟩,⟨(R u121 Z1279 121),Z4706,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2051 u56 56),(R Z5566 u112 112),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2926 57),Z6819,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z722,Z4052,Z722,Z722⟩,⟨Z1503,(R Z4824 u78 78),Z1503,Z1503⟩,⟨(R u109 Z2323 109),Z5816,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3101,Z6983,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R Z7247 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R Z4306 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1792,(R Z5036 u112 112),Z1792,Z1792⟩,⟨Z2658,Z6358,Z2658,Z2658⟩⟩,⟨⟨Z250,Z3696,(R Z7681 u64 64),Z250⟩,⟨Z1146,Z4518,Z1146,Z1146⟩,⟨Z1957,(R Z5296 u112 112),Z1957,Z1957⟩,⟨(R u117 Z2788 117),Z6622,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z518 u27 27),(R Z3910 u90 90),(R Z7831 u64 64),(R Z518 u27 27)⟩,⟨(R u91 Z1373 91),(R Z4745 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2177 106),(R (R Z5601 u96 96) u112 112),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2953 57),Z6848,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z761 16),(R Z4094 u112 112),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1519,(R Z4848 u78 78),Z1519,Z1519⟩,⟨Z2401,Z5962,Z2401,Z2401⟩,⟨(R Z3205 u125 125),Z7016,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3546,(R Z7289 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),Z4402,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1827 4),(R Z5102 u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2692 u56 56),Z6426,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z315,Z3761,(R Z7711 u64 64),Z315⟩,⟨Z1172,Z4602,Z1172,Z1172⟩,⟨Z1982,(R (R Z5350 u90 90) u96 96),Z1982,Z1982⟩,⟨(R u117 Z2847 117),(R Z6686 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z3982 u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u91 Z1392 91),(R Z4767 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2198,(R Z5642 u96 96),Z2198,Z2198⟩,⟨(R u121 Z3027 121),Z6898,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z811,Z4134,Z811,Z811⟩,⟨Z1567,(R (R Z4887 u78 78) u112 112),Z1567,Z1567⟩,⟨(R u109 Z2441 109),Z6034,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨(R Z3259 u125 125),Z7044,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3595,Z7574,(R u4 Z157 4)⟩,⟨Z1097,(R (R Z4442 u96 96) u112 112),Z1097,Z1097⟩,⟨(R u68 Z1863 68),(R Z5172 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),(R Z6491 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3806,Z7739,(R u4 Z346 4)⟩,⟨(R Z1208 u56 56),(R Z4662 u112 112),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2012,(R Z5411 u90 90),Z2012,Z2012⟩,⟨(R u120 Z2904 120),Z6739,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4022 u78 78) u112 112),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1469,(R (R Z4788 u78 78) u90 90),Z1469,Z1469⟩,⟨Z2235,(R Z5718 u112 112),Z2235,Z2235⟩,⟨Z3084,Z6953,Z3084,Z3084⟩⟩,⟨⟨Z887,(R Z4202 u96 96),Z887,Z887⟩,⟨(R u16 Z1614 16),(R Z4924 u96 96),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2507,(R Z6099 u64 64),Z2507,Z2507⟩,⟨Z3355,Z7128,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R Z7171 u64 64),(R u1 Z16 1)⟩,⟨(R u91 Z961 91),(R Z4268 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u106 Z1749 106),(R Z4990 u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2609,Z6194,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z202 65),Z3677,(R Z7651 u64 64),(R u65 Z202 65)⟩,⟨Z1122,Z4478,Z1122,Z1122⟩,⟨Z1937,(R Z5244 u96 96),Z1937,Z1937⟩,⟨(R u53 Z2760 53),(R Z6566 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3876,Z7778,(R u77 (R u65 Z430 65) 77)⟩,⟨Z1300,Z4728,Z1300,Z1300⟩,⟨(R Z2055 u56 56),(R Z5571 u112 112),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2930 121),Z6831,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u77 Z742 77),Z4068,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1507,(R (R Z4829 u78 78) u96 96),Z1507,Z1507⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R Z5844 u112 112),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R Z7256 u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),(R Z4370 u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1802,(R Z5041 u112 112),Z1802,Z1802⟩,⟨Z2662,Z6374,Z2662,Z2662⟩⟩,⟨⟨Z270,Z3727,(R Z7687 u64 64),Z270⟩,⟨Z1155,Z4534,Z1155,Z1155⟩,⟨Z1964,Z5311,Z1964,Z1964⟩,⟨(R u53 Z2819 53),Z6638,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3939,Z7837,(R u91 Z535 91)⟩,⟨(R u91 Z1377 91),(R Z4750 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2181 106),(R Z5607 u96 96),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6854,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u16 Z768 16),Z4100,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z4856 u78 78),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2409,Z5986,Z2409,Z2409⟩,⟨Z3211,Z7023,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3563,(R Z7511 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),Z4416,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1834 4),(R Z5115 u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2698 120),(R Z6446 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z327,Z3776,Z7720,Z327⟩,⟨Z1178,Z4614,Z1178,Z1178⟩,⟨Z1995,(R (R Z5366 u90 90) u112 112),Z1995,Z1995⟩,⟨(R u120 Z2892 120),Z6702,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z3987 u78 78) u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1407,(R Z4772 u78 78),Z1407,Z1407⟩,⟨Z2207,(R Z5650 u96 96),Z2207,Z2207⟩,⟨(R u121 Z3037 121),Z6907,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4146,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1590 91),(R Z4892 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2445,Z6058,Z2445,Z2445⟩,⟨(R u120 Z3292 120),Z7084,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3615,Z7588,(R u68 Z161 68)⟩,⟨Z1102,(R Z4446 u96 96),Z1102,Z1102⟩,⟨(R u53 Z1874 53),Z5182,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),Z6506,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3830,Z7750,(R u4 Z353 4)⟩,⟨(R u120 Z1215 120),(R Z4670 u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2018,(R Z5510 u96 96),Z2018,Z2018⟩,⟨(R u120 Z2908 120),Z6746,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u16 Z667 16),(R Z4028 u78 78),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨(R Z1473 u13 13),(R (R Z4794 u78 78) u90 90),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R Z2239 u105 105),(R Z5735 u112 112),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3088,Z6965,Z3088,Z3088⟩⟩,⟨⟨(R Z911 u90 90),Z4218,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u16 Z1623 16),(R (R Z4945 u90 90) u112 112),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6122,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,Z7134,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z7212,(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R (R Z4286 u90 90) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,(R Z5005 u112 112),Z1761,Z1761⟩,⟨Z2623,Z6210,Z2623,Z2623⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3683,Z7657,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1126,Z4490,Z1126,Z1126⟩,⟨Z1945,Z5257,Z1945,Z1945⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6589,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R Z464 u42 42),Z3880,(R Z7790 u64 64),(R Z464 u42 42)⟩,⟨Z1310,(R Z4734 u78 78),Z1310,Z1310⟩,⟨(R u120 Z2066 120),(R Z5587 u96 96),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2938 121),Z6839,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u77 Z746 77),(R Z4072 u96 96),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨Z1511,(R (R Z4835 u78 78) u96 96),Z1511,Z1511⟩,⟨Z2364,(R Z5851 u112 112),Z2364,Z2364⟩,⟨(R Z3179 u64 64),(R Z7000 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3506,Z7269,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z4378,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1813,(R Z5066 u112 112),Z1813,Z1813⟩,⟨Z2668,Z6394,Z2668,Z2668⟩⟩,⟨⟨(R Z280 u78 78),Z3746,Z7693,(R Z280 u78 78)⟩,⟨Z1160,Z4546,Z1160,Z1160⟩,⟨Z1970,(R Z5338 u90 90),Z1970,Z1970⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6654,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z548 4),Z3967,(R Z7845 u64 64),(R u4 Z548 4)⟩,⟨(R u91 Z1384 91),(R Z4756 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 (R Z2185 u105 105) 106),(R Z5622 u96 96),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨Z2999,(R Z6877 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z773 16),Z4112,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z4870 u78 78),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2419,Z6002,Z2419,Z2419⟩,⟨(R Z3235 u64 64),Z7028,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3581,Z7526,(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),(R Z4422 u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1848 68),(R Z5125 u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2705 120),Z6466,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z332,Z3786,(R Z7726 u64 64),Z332⟩,⟨Z1182,(R Z4649 u112 112),Z1182,Z1182⟩,⟨Z2002,(R Z5388 u90 90),Z2002,Z2002⟩,⟨(R u120 Z2896 120),Z6717,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z3998 u78 78) u96 96),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R Z1415 u27 27),(R Z4778 u78 78),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2220,(R Z5673 u112 112),Z2220,Z2220⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6914,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4167,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u91 Z1596 91),(R Z4897 u78 78),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u16 Z2458 16),Z6077,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3321,Z7097,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3633,(R Z7611 u64 64),(R u68 Z165 68)⟩,⟨Z1107,(R Z4457 u96 96),Z1107,Z1107⟩,⟨(R u117 Z1907 117),(R (R Z5195 u90 90) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),Z6522,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3841,Z7756,(R u68 Z372 68)⟩,⟨(R Z1229 u96 96),Z4682,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2024,(R Z5516 u96 96),Z2024,Z2024⟩,⟨(R u57 Z2914 57),Z6761,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z677 u13 13),(R Z4038 u78 78),(R Z677 u13 13),(R Z677 u13 13)⟩,⟨Z1484,(R (R Z4813 u78 78) u96 96),Z1484,Z1484⟩,⟨(R Z2264 u42 42),Z5751,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3092,Z6972,Z3092,Z3092⟩⟩,⟨⟨(R Z916 u90 90),Z4234,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u65 Z1689 65),Z4970,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2573,Z6138,Z2573,Z2573⟩,⟨Z3382,Z7138,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41964 ok41964)
