import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s24142 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138550008913964) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 846754801915494414) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 936830091722686484) (lf 5436416071) (lf 5436416071)) (lf 8892402629997261095088)) (node (node (lf 1384593) (lf 131948912164871) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169870) (lf 138004279394336) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 8191102050933888303130) (lf 14430134419) (lf 14430134419)) (lf 1007675)) (node (node (lf 10403094675) (lf 138550142681134) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 1044959920871243838) (lf 103915996995733) (lf 103915996995733)) (node (lf 811043) (lf 140751984590880) (lf 811043) (lf 811043)) (lf 3178785)) (node (node (lf 12617728148) (lf 138553767592036) (lf 12617728148) (lf 12617728148)) (node (lf 1564735) (lf 7305586271203111387150) (lf 1564735) (lf 1564735)) (node (lf 1958125) (lf 1153030368069730352) (lf 1958125) (lf 1958125)) (lf 3424599))) (node (node (node (lf 1335431) (lf 1144009971319816199) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1022420479438716948) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 82467130441750) (lf 14564335817) (lf 14564335817)) (lf 2023603)) (node (node (lf 13624254603) (lf 138553767010404) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 140752723410980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748167) (lf 91263223513120) (lf 119311441748167) (lf 119311441748167)) (lf 9445881521099734106334)) (node (node (lf 10256632912558071889926) (lf 9371783757939645825076) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855638) (lf 1130525566756962392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8707908163813707907236) (lf 140748494667812) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440941)) (node (node (lf 122058542629006) (lf 1144034166481862742) (lf 122058542629006) (lf 122058542629006)) (node (lf 105015911309487) (lf 1153012773601722382) (lf 105015911309487) (lf 105015911309487)) (node (lf 7584194661) (lf 140750776483896) (lf 7584194661) (lf 7584194661)) (lf 3342697))) (node (node (node (lf 1351813) (lf 100060793061383) (lf 1351813) (lf 1351813)) (node (lf 33538124898317) (lf 1022420479572934678) (lf 33538124898317) (lf 33538124898317)) (node (lf 936861435992506508) (lf 8191147084731138834454) (lf 936861435992506508) (lf 936861435992506508)) (lf 16980549813)) (node (node (lf 1171471) (lf 139654889267326) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 1022421580829409328) (lf 11879702697) (lf 11879702697)) (node (lf 14564384969) (lf 140749299908640) (lf 14564384969) (lf 14564384969)) (lf 3547567)) (node (node (lf 3825410069) (lf 9371783759039157452854) (lf 3825410069) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 7674539165976971395084) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8781695141208057757862) (lf 1153018272770555942) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424567)) (node (node (lf 99517413499043) (lf 1144052859119059044) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 675621310113693716) (lf 13356277955) (lf 13356277955)) (node (lf 7584211023) (lf 1153035866433257532) (lf 7584211023) (lf 7584211023)) (lf 3252619))) (node (node (node (lf 204817) (lf 13691297870) (lf 204817) (lf 204817)) (node (lf 130304007577741) (lf 124805710135328) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 8560181045397803286550) (lf 1712209) (lf 1712209)) (lf 16577781943)) (node (node (lf 3288604689) (lf 1135024765384966188) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 855787289937690684) (lf 12148170915) (lf 12148170915)) (node (lf 17114587351) (lf 1044939574134423584) (lf 17114587351) (lf 17114587351)) (lf 3326223)) (node (node (lf 1794203) (lf 1035940076964331578) (lf 1794203) (lf 1794203)) (node (lf 33539064504365) (lf 7674638245168773726220) (lf 33539064504365) (lf 33539064504365)) (node (lf 16175145191) (lf 8191327237512327004198) (lf 16175145191) (lf 16175145191)) (lf 3350935)) (node (node (lf 88859811120682653817520134) (lf 1022420478901846028) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 6493992585651732906004) (lf 1630279) (lf 1630279)) (node (lf 62129454063665) (lf 8191291226307494019142) (lf 62129454063665) (lf 62129454063665)) (lf 16912523271)))) (node (node (node (node (lf 286727) (lf 1144008872412823596) (lf 286727) (lf 286727)) (node (lf 3825541157) (lf 1022431474152505358) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 8560145015501272629268) (lf 5973286981) (lf 5973286981)) (lf 974947)) (node (node (lf 1646761) (lf 16912539726) (lf 1646761) (lf 1646761)) (node (lf 105015240155307) (lf 1022408385884373028) (lf 105015240155307) (lf 105015240155307)) (node (lf 5570600981) (lf 999883785980280858) (lf 5570600981) (lf 5570600981)) (lf 2056379)) (node (node (lf 12013723795) (lf 8486529190285791756334) (lf 12013723795) (lf 12013723795)) (node (lf 846776247694688404) (lf 1022431477776384068) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1859747) (lf 7010510435711887654948) (lf 1859747) (lf 1859747)) (lf 3178789)) (node (node (lf 12819062935) (lf 139654889832574) (lf 12819062935) (lf 12819062935)) (node (lf 69823216672815) (lf 1153006176531857422) (lf 69823216672815) (lf 69823216672815)) (node (lf 1941675) (lf 1153035865627951152) (lf 1941675) (lf 1941675)) (lf 3514795))) (node (node (node (lf 1597579) (lf 963869285229969460) (lf 1597579) (lf 1597579)) (node (lf 3959775243) (lf 1130517865612050452) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 1044917583901622294) (lf 13758980291) (lf 13758980291)) (lf 1859795)) (node (node (lf 7453250302387237781643) (lf 138553901244518) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1022420480646676518) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881943) (lf 972868784883023904) (lf 122610110881943) (lf 122610110881943)) (lf 9408965512754617893054)) (node (node (lf 12282175639) (lf 1135024765921837108) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 6493893502061884063756) (lf 105015642742935) (lf 105015642742935)) (node (lf 57731273252903) (lf 1153029267752779812) (lf 57731273252903) (lf 57731273252903)) (lf 3408175)) (node (node (lf 2617548835) (lf 9372026971011221946454) (lf 2617548835) (lf 2617548835)) (node (lf 140200551833775) (lf 1044913185855307790) (lf 140200551833775) (lf 140200551833775)) (node (lf 16980517101) (lf 140751447654456) (lf 16980517101) (lf 16980517101)) (lf 3506539))) (node (node (node (lf 188423) (lf 138550680018998) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 1130517865746268182) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027648652) (lf 936831191234314262) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8523800631)) (node (node (lf 9961593105863934074886) (lf 9371729710346070769708) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11879686289) (lf 1022439173015715888) (lf 11879686289) (lf 11879686289)) (node (lf 1126021967331868874) (lf 122052099375136) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3227913)) (node (node (lf 10268893333) (lf 8486466144289054965814) (lf 10268893333) (lf 10268893333)) (node (lf 34638710399003) (lf 76969572302860) (lf 34638710399003) (lf 34638710399003)) (node (lf 62129454243941) (lf 140748628885542) (lf 62129454243941) (lf 62129454243941)) (lf 3227961)) (node (node (lf 125905692598437) (lf 1144052859924365424) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161600707) (lf 8191029990041315360788) (lf 14161600707) (lf 14161600707)) (node (lf 7449927727) (lf 1153049060572987452) (lf 7449927727) (lf 7449927727)) (lf 3416479))) (node (node (node (lf 598057) (lf 125358016593927) (lf 598057) (lf 598057)) (node (lf 8707709976289488486564) (lf 103360737280032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178579145) (lf 1153035863883120662) (lf 132505178579145) (lf 132505178579145)) (lf 16577798361)) (node (node (lf 11879456911) (lf 9371981911925203976236) (lf 11879456911) (lf 11879456911)) (node (lf 12282388627) (lf 891816086956720188) (lf 12282388627) (lf 12282388627)) (node (lf 778273) (lf 999906875724562464) (lf 778273) (lf 778273)) (lf 3277077)) (node (node (lf 14698111115) (lf 1035947773545726010) (lf 14698111115) (lf 14698111115)) (node (lf 1548475) (lf 1153024868095590412) (lf 1548475) (lf 1548475)) (node (lf 16175145189) (lf 846773490995888176) (lf 16175145189) (lf 16175145189)) (lf 3227973)) (node (node (lf 127005875314855) (lf 1022431474018287628) (lf 127005875314855) (lf 127005875314855)) (node (lf 98530627489893313900199942) (lf 1153011674492731412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13577312605488242360368) (lf 1153043563685855302) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 837764097616855084)))) (node (node (node (node (lf 548883) (lf 837765192095219719) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 124804502126612) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 8560226080294565445652) (lf 7047159881) (lf 7047159881)) (lf 2023669)) (node (node (lf 1812045835) (lf 138552827486294) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221927) (lf 846766896543399972) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 7674737332057157451802) (lf 1761367) (lf 1761367)) (lf 1153060609606910140)) (node (node (lf 3556941843) (lf 9371981913024715604014) (lf 3556941843) (lf 3556941843)) (node (lf 9002857884217955877012) (lf 140752723673156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 107598678076771388835266596) (lf 1153012775078117412) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309861)) (node (node (lf 14966841499) (lf 139652607492174) (lf 14966841499) (lf 14966841499)) (node (lf 12819325103) (lf 936826793187606542) (lf 12819325103) (lf 12819325103)) (node (lf 1958059) (lf 1153043562209460272) (lf 1958059) (lf 1958059)) (lf 3457381))) (node (node (node (lf 7158066364012550996100) (lf 1080962875541815348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 124804636344342) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 1153011674626949142) (lf 14698504331) (lf 14698504331)) (lf 2007157)) (node (node (lf 1206988890464952324) (lf 138554572316784) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 62125695688721) (lf 1022431475763118118) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609976533143) (lf 96760781733920) (lf 122609976533143) (lf 122609976533143)) (lf 2105597)) (node (node (lf 14429905047) (lf 1135032462503346228) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220161190) (lf 6051198665889813790732) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 131407277777095) (lf 8191327236412815376420) (lf 131407277777095) (lf 131407277777095)) (lf 3211569)) (node (node (lf 11476983971) (lf 1080990369036763238) (lf 11476983971) (lf 11476983971)) (node (lf 17248542897) (lf 8191246159524894654478) (lf 17248542897) (lf 17248542897)) (node (lf 15906676941) (lf 140752387293240) (lf 15906676941) (lf 15906676941)) (lf 3441009))) (node (node (node (lf 1237127) (lf 112162669371450) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 124804904779802) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 8191201127926667378710) (lf 44535523106831) (lf 44535523106831)) (lf 2089207)) (node (node (lf 1187857) (lf 1135007173198659628) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 140754334122032) (lf 16174686353) (lf 16174686353)) (node (lf 9224371956382669815962) (lf 891816085010481184) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195149)) (node (node (lf 1269787) (lf 1135032462637563958) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 140746883858444) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 62129454227529) (lf 8191210143922015158310) (lf 62129454227529) (lf 62129454227529)) (lf 3359035)) (node (node (lf 8412526037914533249156) (lf 1022399588180606988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 1153006176934510612) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194343) (lf 8191291221909447508030) (lf 16175194343) (lf 16175194343)) (lf 3441023))) (node (node (node (lf 1253511) (lf 16913104901) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488437388) (lf 124807857881120) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080978823225868432) (lf 846761396367786010) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 17248887001)) (node (node (lf 14027202705) (lf 8412526041208705155118) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 999902478013808700) (lf 1482805) (lf 1482805)) (node (lf 729169) (lf 1044943972181000224) (lf 729169) (lf 729169)) (lf 3227927)) (node (node (lf 14698111115) (lf 1135033562417643578) (lf 14698111115) (lf 14698111115)) (node (lf 12685058221) (lf 1153035863212032012) (lf 12685058221) (lf 12685058221)) (node (lf 16175145129) (lf 140749299974192) (lf 16175145129) (lf 16175145129)) (lf 3227975)) (node (node (lf 127005875364007) (lf 1044959917515800588) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044291) (lf 1153012774004375572) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507057856689) (lf 1153040265822011472) (lf 132507057856689) (lf 132507057856689)) (lf 119858311241772)))) (node (node (node (node (lf 1335429) (lf 138550143131694) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 1022413882368851988) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 1153006177068728342) (lf 15638012103) (lf 15638012103)) (lf 2007219)) (node (node (lf 5033385995) (lf 16913219591) (lf 5033385995) (lf 5033385995)) (node (lf 96218744414351) (lf 1022425978070679588) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 90163711868960) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14093884496544902529086)) (node (node (lf 12147925139) (lf 8486322028001467220020) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930775) (lf 1022439175163199568) (lf 34638441930775) (lf 34638441930775)) (node (lf 128108474179749) (lf 8560081973902582349860) (lf 128108474179749) (lf 128108474179749)) (lf 3260711)) (node (node (lf 14966841487) (lf 138554572144718) (lf 14966841487) (lf 14966841487)) (node (lf 17114325175) (lf 140747018076174) (lf 17114325175) (lf 17114325175)) (node (lf 2056363) (lf 999903577189630008) (lf 2056363) (lf 2056363)) (lf 3457383))) (node (node (node (lf 303109) (lf 1144013270325116980) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 1022413882503069718) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 1153012774138593302) (lf 114912724033677) (lf 114912724033677)) (lf 2072821)) (node (node (lf 11611021453) (lf 1144046255808168048) (lf 11611021453) (lf 11611021453)) (node (lf 11216124826914795094032) (lf 140754334040102) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798001593970114710) (lf 936845484885409824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260675)) (node (node (lf 2214797335) (lf 1135039059573211188) (lf 2214797335) (lf 2214797335)) (node (lf 9076653868811560468630) (lf 675616912067182604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407143297191) (lf 792724797640802342) (lf 131407143297191) (lf 131407143297191)) (lf 3326257)) (node (node (lf 55528894341157) (lf 1135033565236215908) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750240579760) (lf 1153035863346249742) (lf 140750240579760) (lf 140750240579760)) (node (lf 15906480301) (lf 7674737350748855124028) (lf 15906480301) (lf 15906480301)) (lf 3359091))) (node (node (node (lf 139271) (lf 138550947823621) (lf 139271) (lf 139271)) (node (lf 97318390243469) (lf 1022420479841370138) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 1153025968278323222) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114783975)) (node (node (lf 5435957263) (lf 112161729396780) (lf 5435957263) (lf 5435957263)) (node (lf 3959857203) (lf 124807723647032) (lf 3959857203) (lf 3959857203)) (node (lf 8523604047) (lf 1044938474622779424) (lf 8523604047) (lf 8523604047)) (lf 3211535)) (node (node (lf 155035032051722) (lf 1135039059707428918) (lf 155035032051722) (lf 155035032051722)) (node (lf 9224227824150619963546) (lf 6936723446222775697420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13282160193960214593576) (lf 1153030367398641702) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3522875)) (node (node (lf 30239724216359) (lf 1022408384273760268) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 999880487445200916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911023) (lf 1153043563148984382) (lf 16040911023) (lf 16040911023)) (lf 100064484048903))) (node (node (node (lf 1253509) (lf 117656804573262) (lf 1253509) (lf 1253509)) (node (lf 26941189316623) (lf 124809065988128) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 1044919782924877850) (lf 1728595) (lf 1728595)) (lf 135256306680024)) (node (node (lf 1812111379) (lf 9371765740242601426990) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 140754334220348) (lf 33538661720085) (lf 33538661720085)) (node (lf 1585318751787155488) (lf 1044949469739221024) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3162395)) (node (node (lf 12684845197) (lf 16913104974) (lf 12684845197) (lf 12684845197)) (node (lf 2072765) (lf 1153049057351761932) (lf 2072765) (lf 2072765)) (node (lf 892971) (lf 1153025970023153712) (lf 892971) (lf 892971)) (lf 3440975)) (node (node (lf 8486322024707362447494) (lf 1022407284896333838) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1035945575462789254) (lf 7674638249566820237332) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789224625) (lf 8560289168072744091736) (lf 132506789224625) (lf 132506789224625)) (lf 1035922479140667399))))) (node (node (node (node (node (lf 155653) (lf 138550008184839) (lf 155653) (lf 155653)) (node (lf 3825541159) (lf 1022420479036063758) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 140747420925972) (lf 5973286983) (lf 5973286983)) (lf 9445818464107209818288)) (node (node (lf 1646737) (lf 131950455947342) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122137102) (lf 17180680224) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698569923) (lf 1153012774407028762) (lf 14698569923) (lf 14698569923)) (lf 2072827)) (node (node (lf 12013707411) (lf 1144009971320078382) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 140752723623998) (lf 99517816152213) (lf 99517816152213)) (node (lf 1876195) (lf 1044957166320730144) (lf 1876195) (lf 1876195)) (lf 3211553)) (node (node (lf 12617728140) (lf 1080990368097239142) (lf 12617728140) (lf 12617728140)) (node (lf 34638576148527) (lf 8191029986742780477454) (lf 34638576148527) (lf 34638576148527)) (node (lf 1941731) (lf 7969930285327948841008) (lf 1941731) (lf 1941731)) (lf 3473751))) (node (node (node (lf 1597575) (lf 1144009971924451374) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 1022424877485293588) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 855766396733489174) (lf 15638077641) (lf 15638077641)) (lf 2056419)) (node (node (lf 10403045515) (lf 1080990361923141639) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 1022413883576811558) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441748119) (lf 855775192826560544) (lf 119311441748119) (lf 119311441748119)) (lf 9445881521099734106302)) (node (node (lf 10256777027746147745798) (lf 138552156782644) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93696104730988573316399126) (lf 140754334498910) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003056068993060733092) (lf 7010609514903689986084) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457325)) (node (node (lf 122058542596238) (lf 1135032464785047638) (lf 122058542596238) (lf 122058542596238)) (node (lf 12819325111) (lf 7010555459613533536270) (lf 12819325111) (lf 12819325111)) (node (lf 7584194605) (lf 972891874627551288) (lf 7584194605) (lf 7584194605)) (lf 3359083))) (node (node (node (lf 1613957) (lf 100064618463286) (lf 1613957) (lf 1613957)) (node (lf 33538393350181) (lf 1022424877619511318) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707800064226900869260) (lf 8560081966206000955414) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443547829)) (node (node (lf 43433863553039) (lf 6715398563727063498796) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702673) (lf 1022424879364341808) (lf 11879702673) (lf 11879702673)) (node (lf 14564384921) (lf 104457765847072) (lf 14564384921) (lf 14564384921)) (lf 3383707)) (node (node (lf 3825475609) (lf 138552156799030) (lf 3825475609) (lf 3825475609)) (node (lf 1405154423445192728) (lf 8191048000041778364428) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9076843046387410583718) (lf 936839987327336486) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522871)) (node (node (lf 125905692565667) (lf 1135039062928654438) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 6493929535256949604372) (lf 13624713411) (lf 13624713411)) (node (lf 7584210991) (lf 8191327249606954909756) (lf 7584210991) (lf 7584210991)) (lf 3449251))) (node (node (node (lf 335889) (lf 13691314254) (lf 335889) (lf 335889)) (node (lf 103915460010125) (lf 124806381305888) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965263) (lf 1153030366324899862) (lf 7583965263) (lf 7583965263)) (lf 16577650871)) (node (node (lf 5436088337) (lf 138553096241196) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 1022421581634715708) (lf 12148170899) (lf 12148170899)) (node (lf 139652943790294) (lf 140750239547424) (lf 139652943790294) (lf 139652943790294)) (lf 3178773)) (node (node (lf 12550627475) (lf 138552156831802) (lf 12550627475) (lf 12550627475)) (node (lf 173726931255340) (lf 1153018271025725452) (lf 173726931255340) (lf 173726931255340)) (node (lf 132506789404873) (lf 1153040263003439142) (lf 132506789404873) (lf 132506789404873)) (lf 3547567)) (node (node (lf 96218610196643) (lf 1022421578413490188) (lf 96218610196643) (lf 96218610196643)) (node (lf 47834058006599) (lf 6936714443421567451156) (lf 47834058006599) (lf 47834058006599)) (node (lf 13577312605488510992464) (lf 1153035867104346182) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 139646903238663)))) (node (node (node (node (lf 155659) (lf 819750798618968110) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 1044959917650018318) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 8191237155624174780436) (lf 7047028805) (lf 7047028805)) (lf 974899)) (node (node (lf 7379454317793767374980) (lf 139646903238734) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 747687706351681572) (lf 97318524510351) (lf 97318524510351)) (node (lf 729157) (lf 140747823579162) (lf 729157) (lf 729157)) (lf 1153060609606975724)) (node (node (lf 14161207443) (lf 1135032462100693038) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574692) (lf 1022435875822960708) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1876069) (lf 7231871364596804927524) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 14966546583) (lf 119861129429070) (lf 14966546583) (lf 14966546583)) (node (lf 1432179320012849198) (lf 792711602964267022) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1958115) (lf 8191327243009885143088) (lf 1958115) (lf 1958115)) (lf 3375461))) (node (node (node (lf 1335443) (lf 1026919680013271092) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 1130525562193559572) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 140747554947094) (lf 14698520779) (lf 14698520779)) (lf 1859763)) (node (node (lf 1155085) (lf 1144040758115811430) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1022421580158320678) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 999890383049900064) (lf 119311441649815) (lf 119311441649815)) (lf 17249067249)) (node (node (lf 14429659287) (lf 9371909858729212428340) (lf 14429659287) (lf 14429659287)) (node (lf 135802505322663) (lf 7674485122781442850828) (lf 135802505322663) (lf 135802505322663)) (node (lf 108203214782563847118798918) (lf 8191246171619522560036) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457327)) (node (node (lf 11208532131) (lf 1144052858179534934) (lf 11208532131) (lf 11208532131)) (node (lf 17114325175) (lf 140747018272782) (lf 17114325175) (lf 17114325175)) (node (lf 16175177933) (lf 999917870841004088) (lf 16175177933) (lf 16175177933)) (lf 3285391))) (node (node (node (lf 319495) (lf 1144014369836744758) (lf 319495) (lf 319495)) (node (lf 59927477723173) (lf 1022439171270885398) (lf 59927477723173) (lf 59927477723173)) (node (lf 52232238784587) (lf 999881586957025302) (lf 52232238784587) (lf 52232238784587)) (lf 7986798679)) (node (node (lf 11745239183) (lf 1135006073687015468) (lf 11745239183) (lf 11745239183)) (node (lf 16174686381) (lf 1130525564072607792) (lf 16174686381) (lf 16174686381)) (node (lf 1126021967331868826) (lf 127550328602656) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3260681)) (node (node (lf 14563877015) (lf 1135024766056054838) (lf 14563877015) (lf 14563877015)) (node (lf 33539064422427) (lf 936825693675978764) (lf 33539064422427) (lf 33539064422427)) (node (lf 57731273498697) (lf 8191201136722760400934) (lf 57731273498697) (lf 57731273498697)) (lf 3277113)) (node (node (lf 125906229502117) (lf 138001326563388) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161633475) (lf 8559964871516177481748) (lf 14161633475) (lf 14161633475)) (node (lf 8523735119) (lf 7674737351848366751806) (lf 8523735119) (lf 8523735119)) (lf 3359103))) (node (node (node (lf 79791760605869320014184452) (lf 126457528492134) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 124807186710560) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178579089) (lf 1153040261929697302) (lf 132505178579089) (lf 132505178579089)) (lf 17248985321)) (node (node (lf 14026940559) (lf 1135039059036340268) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 936852083230507068) (lf 12550824099) (lf 12550824099)) (node (lf 6376071249) (lf 140750642249760) (lf 6376071249) (lf 6376071249)) (lf 3293461)) (node (node (lf 14698373275) (lf 138553096355898) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 8191210129628363997196) (lf 16980091067) (lf 16980091067)) (node (lf 15638241481) (lf 936845484885475376) (lf 15638241481) (lf 15638241481)) (lf 3293509)) (node (node (lf 100617059360931) (lf 1022435872064864268) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217785703672605851654) (lf 7231871355800711905300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13577312604388730732592) (lf 1153049061244076102) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 837764092583575559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112161864065070) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 137998641659924) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 8191327227616722354196) (lf 13490512069) (lf 13490512069)) (lf 2056437)) (node (node (lf 2885787659) (lf 138552827502678) (lf 2885787659) (lf 2885787659)) (node (lf 105015240155279) (lf 1022420480512458788) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232775720983) (lf 8191246166121964421146) (lf 52232775720983) (lf 52232775720983)) (lf 1139548161054703804)) (node (node (lf 3556974613) (lf 1135039059170557998) (lf 3556974613) (lf 3556974613)) (node (lf 1098981675319459988) (lf 1130525565549002822) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 130307766132933) (lf 792723698129174564) (lf 130307766132933) (lf 130307766132933)) (lf 3162407)) (node (node (lf 12819030159) (lf 138553766740046) (lf 12819030159) (lf 12819030159)) (node (lf 1564859) (lf 972855590743441422) (lf 1564859) (lf 1564859)) (node (lf 1859787) (lf 855787287454646328) (lf 1859787) (lf 1859787)) (lf 3539301))) (node (node (node (lf 1089541) (lf 138550545784884) (lf 1089541) (lf 1089541)) (node (lf 11745452195) (lf 137998775877654) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 6494001593950499291158) (lf 114912724082829) (lf 114912724082829)) (lf 958565)) (node (node (lf 95117487743115) (lf 138554572144647) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695672337) (lf 1130525563401519142) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804116066455) (lf 846773490995822624) (lf 135804116066455) (lf 135804116066455)) (lf 17249050865)) (node (node (lf 7896026202252887867526) (lf 9371972909123995729972) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107989974220161174) (lf 6493920523659648335884) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 131407277777063) (lf 1153040262869221412) (lf 131407277777063) (lf 131407277777063)) (lf 3244337)) (node (node (lf 12013854883) (lf 138553901924454) (lf 12013854883) (lf 12013854883)) (node (lf 17248526513) (lf 1153030365788028942) (lf 17248526513) (lf 17248526513)) (node (lf 15906676909) (lf 8191210156016643063868) (lf 15906676909) (lf 15906676909)) (lf 3457393))) (node (node (node (lf 1368199) (lf 102259816349703) (lf 1368199) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 1022407285701640218) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784527) (lf 1153024868766679062) (lf 52232238784527) (lf 52232238784527)) (lf 2023655)) (node (node (lf 1140973581) (lf 9371765739143089799212) (lf 1140973581) (lf 1140973581)) (node (lf 8855234388183685070992) (lf 103360737280056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1826911) (lf 936852081955274784) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 1270046982567772170) (lf 9371972910223507357750) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 103916399648923) (lf 7231862344203410636812) (lf 103916399648923) (lf 103916399648923)) (node (lf 62129454227497) (lf 1153025969352065062) (lf 62129454227497) (lf 62129454227497)) (lf 3391803)) (node (node (lf 8412526040113556504708) (lf 1022401787203895308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 792714901499150356) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114734831) (lf 8560226103384309628990) (lf 17114734831) (lf 17114734831)) (lf 3473791))) (node (node (node (lf 1384583) (lf 16913105029) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 138001997414432) (lf 1433647) (lf 1433647)) (node (lf 131955422757008) (lf 891797393312579610) (lf 131955422757008) (lf 131955422757008)) (lf 1153056760913527000)) (node (node (lf 936845489248256140) (lf 1135006073821233198) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 33538930286629) (lf 1044938474623098940) (lf 33538930286629) (lf 33538930286629)) (node (lf 729121) (lf 140750776483872) (lf 729121) (lf 729121)) (lf 3277079)) (node (node (lf 14698373275) (lf 1135039059975864378) (lf 14698373275) (lf 14698373275)) (node (lf 1548469) (lf 8191327223218675843084) (lf 1548469) (lf 1548469)) (node (lf 8855486620552901755048) (lf 1153024870511509552) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293511)) (node (node (lf 6715398561535624495238) (lf 140754333827084) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 963880284776317062) (lf 792714902036152340) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132507057660081) (lf 8560289163674697580624) (lf 132507057660081) (lf 132507057660081)) (lf 1026915281966759980)))) (node (node (node (node (lf 1597573) (lf 138550142418951) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 1130500273425743892) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 738672804677025814) (lf 14027399365) (lf 14027399365)) (lf 2056439)) (node (node (lf 9597722763) (lf 16913219719) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 1022431475628900388) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215151126) (lf 999889283538255904) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14093884496544902398014)) (node (node (lf 12147957909) (lf 1135007173735530548) (lf 12147957909) (lf 12147957909)) (node (lf 31339772698647) (lf 1130525566220091472) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705543946405) (lf 1153018272636338212) (lf 134705543946405) (lf 134705543946405)) (lf 3309863)) (node (node (lf 104463940632718) (lf 1144046255204073550) (lf 104463940632718) (lf 104463940632718)) (node (lf 1564847) (lf 6125057700878335901710) (lf 1564847) (lf 1564847)) (node (lf 1663147) (lf 140750239547448) (lf 1663147) (lf 1663147)) (lf 3539303))) (node (node (node (lf 565253) (lf 1144013270459334708) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 1130500273559961622) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 792716001547780118) (lf 130306155323533) (lf 130306155323533)) (lf 2007269)) (node (node (lf 13758505101) (lf 139654889193477) (lf 13758505101) (lf 13758505101)) (node (lf 11879702701) (lf 124806381371440) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 972874282441244704) (lf 1777753) (lf 1777753)) (lf 3416479)) (node (node (lf 3825410071) (lf 9372026952319524274228) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813353) (lf 7674521151578461880332) (lf 31339772813353) (lf 31339772813353)) (node (lf 135805189808295) (lf 7010555472807673069606) (lf 135805189808295) (lf 135805189808295)) (lf 3375413)) (node (node (lf 88253503491431971867082756) (lf 9371981942711529554020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17181425840) (lf 1153040261392826382) (lf 17181425840) (lf 17181425840)) (node (lf 9298240007367613317292) (lf 8191246184813662093372) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3391859))) (node (node (node (lf 204807) (lf 138550948438074) (lf 204807) (lf 204807)) (node (lf 130304007577765) (lf 1022424877887946778) (lf 130304007577765) (lf 130304007577765)) (node (lf 100948774286038799349235726) (lf 8191237156723686408214) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114783959)) (node (node (lf 2214731789) (lf 1026932876770050092) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 124808529051704) (lf 3959873587) (lf 3959873587)) (node (lf 69825364418639) (lf 140750105313312) (lf 69825364418639) (lf 69825364418639)) (lf 3244303)) (node (node (lf 1269907) (lf 9372026953419035902006) (lf 1269907) (lf 1269907)) (node (lf 9224218816401005428890) (lf 8191102043237306908684) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 132506789404901) (lf 7969930279830390702118) (lf 132506789404901) (lf 132506789404901)) (lf 3178813)) (node (node (lf 56628540203047) (lf 1022413881831981068) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026930679425286276) (lf 1044916484389994516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114718383) (lf 1153049060707205182) (lf 17114718383) (lf 17114718383)) (lf 8926117895))) (node (node (node (lf 1384581) (lf 14630821966) (lf 1384581) (lf 1384581)) (node (lf 34637904994319) (lf 124809468690464) (lf 34637904994319) (lf 34637904994319)) (node (lf 712787) (lf 140747823382554) (lf 712787) (lf 712787)) (lf 140753999036632)) (node (node (lf 1812127763) (lf 1135009372356165678) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 1022424880303865918) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 827491) (lf 140751447654432) (lf 827491) (lf 827491)) (lf 3195163)) (node (node (lf 12684796045) (lf 139651667968078) (lf 12684796045) (lf 12684796045)) (node (lf 12685058221) (lf 6493920524759159963662) (lf 12685058221) (lf 12685058221)) (node (lf 811051) (lf 7674728336952530599984) (lf 811051) (lf 811051)) (lf 3457359)) (node (node (lf 8486322024707295297670) (lf 1022408384407977998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 8191147083631627206676) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141303419117745) (lf 1153043564893814872) (lf 141303419117745) (lf 141303419117745)) (lf 1080958477495304236))))) (node (node (node (node (node (lf 90119) (lf 1144008872278605868) (lf 90119) (lf 90119)) (node (lf 7046766631) (lf 1022424877082640398) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 7010609506107596963860) (lf 7047028807) (lf 7047028807)) (lf 9445818464106941382832)) (node (node (lf 1384601) (lf 16912072709) (lf 1384601) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 17181728800) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569875) (lf 8191147086930162090010) (lf 14698569875) (lf 14698569875)) (lf 2089211)) (node (node (lf 14161191059) (lf 1135024765519183918) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 140754334236734) (lf 103915996881045) (lf 103915996881045)) (node (lf 1892579) (lf 140752387293216) (lf 1892579) (lf 1892579)) (lf 3244321)) (node (node (lf 12617678988) (lf 138553901809766) (lf 12617678988) (lf 12617678988)) (node (lf 69823216705591) (lf 1153003977508569102) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056429) (lf 8191291214212866113584) (lf 2056429) (lf 2056429)) (lf 3318163))) (node (node (node (lf 1204363) (lf 112162266734644) (lf 1204363) (lf 1204363)) (node (lf 3959791659) (lf 1022425976996937748) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 936831191234117654) (lf 15638143177) (lf 15638143177)) (lf 2056403)) (node (node (lf 11476787339) (lf 138553900974085) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 124805710282790) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610110881991) (lf 891803990382395424) (lf 122610110881991) (lf 122610110881991)) (lf 9445881521099733975230)) (node (node (lf 84023517546404981246148614) (lf 138550545334324) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841255) (lf 140753059471464) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003074083391570215076) (lf 1153024869706203172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522861)) (node (node (lf 158331889188880) (lf 1135033564296691798) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819325103) (lf 7674638246268285353998) (lf 12819325103) (lf 12819325103)) (node (lf 7315693613) (lf 999913472794427448) (lf 7315693613) (lf 7315693613)) (lf 3391851))) (node (node (node (lf 1105927) (lf 1080963973643681799) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 1022425977131155478) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697804) (lf 1153018271696814102) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8523800679)) (node (node (lf 9961448974183116652550) (lf 6862972516317008347180) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174686383) (lf 1022431476434206768) (lf 16174686383) (lf 16174686383)) (node (lf 119311374549144) (lf 114354578456608) (lf 119311374549144) (lf 119311374549144)) (lf 3178761)) (node (node (lf 5972959257) (lf 138550679552054) (lf 5972959257) (lf 5972959257)) (node (lf 1405154423310975000) (lf 1153006176397639692) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9076870067985174806694) (lf 999890383050047526) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178809)) (node (node (lf 125906229436579) (lf 9372026979807314968678) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 675621311724306452) (lf 14161584323) (lf 14161584323)) (node (lf 8523735143) (lf 1153040264479834172) (lf 8523735143) (lf 8523735143)) (lf 3187075))) (node (node (node (lf 598033) (lf 117661435469910) (lf 598033) (lf 598033)) (node (lf 130304812884109) (lf 138000520839200) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583965257) (lf 8191291199919214952470) (lf 7583965257) (lf 7583965257)) (lf 17249001705)) (node (node (lf 5436219409) (lf 1135032461966475308) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 882808887701962812) (lf 12550856883) (lf 12550856883)) (node (lf 778329) (lf 936856480001851424) (lf 778329) (lf 778329)) (lf 3195157)) (node (node (lf 14698111123) (lf 138550947987514) (lf 14698111123) (lf 14698111123)) (node (lf 12685107381) (lf 999876089398886412) (lf 12685107381) (lf 12685107381)) (node (lf 15638257865) (lf 8560289140584953397286) (lf 15638257865) (lf 15638257865)) (lf 3178821)) (node (node (lf 100617059377319) (lf 1022424876948422668) (lf 100617059377319) (lf 100617059377319)) (node (lf 56630687899719) (lf 7010501419716539875348) (lf 56630687899719) (lf 56630687899719)) (node (lf 13577312605488510992432) (lf 8191327255104513048646) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 783720896249823239)))) (node (node (node (node (lf 286731) (lf 819750793317302279) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 140752723230734) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 1153029266679037972) (lf 5973352521) (lf 5973352521)) (lf 811059)) (node (node (lf 1138699) (lf 139647037456462) (lf 1138699) (lf 1138699)) (node (lf 105015240155303) (lf 1022413883442593828) (lf 105015240155303) (lf 105015240155303)) (node (lf 5973254165) (lf 1153024869035114522) (lf 5973254165) (lf 5973254165)) (lf 9445872513900345131196)) (node (node (lf 7748434236364146507923) (lf 9371972905825460846638) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675319574676) (lf 1022439174357893188) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 57731139018789) (lf 7305658340891777351716) (lf 57731139018789) (lf 57731139018789)) (lf 3227941)) (node (node (lf 12819062927) (lf 138552827101262) (lf 12819062927) (lf 12819062927)) (node (lf 1432213954964701230) (lf 78069083930638) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 2056431) (lf 1153040263674527792) (lf 2056431) (lf 2056431)) (lf 3391845))) (node (node (node (lf 1597587) (lf 1026919677798285319) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 1044959918052671508) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 738672806019235862) (lf 13758980235) (lf 13758980235)) (lf 1728691)) (node (node (lf 9887652990688889487364) (lf 1144040758250029158) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688749) (lf 1022424878693253158) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415255) (lf 1044926379994693664) (lf 135804250415255) (lf 135804250415255)) (lf 2105599)) (node (node (lf 12282159251) (lf 138553096306740) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 1152999579327774732) (lf 135801968320663) (lf 135801968320663)) (node (lf 108203214782563847118798886) (lf 1153030367264423972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522863)) (node (node (lf 11476967587) (lf 1035953273251348580) (lf 11476967587) (lf 11476967587)) (node (lf 12819341489) (lf 1153024868229808142) (lf 12819341489) (lf 12819341489)) (node (lf 16175177901) (lf 140751984590904) (lf 16175177901) (lf 16175177901)) (lf 3375473))) (node (node (node (lf 581639) (lf 1144014369366392839) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651620) (lf 1130525562327777302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523139599) (lf 1044917583901818902) (lf 44535523139599) (lf 44535523139599)) (lf 7986798647)) (node (node (lf 11745222795) (lf 9371756731943835041836) (lf 11745222795) (lf 11745222795)) (node (lf 132503030833297) (lf 1044959919931719728) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126021967331803290) (lf 17180327968) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3293449)) (node (node (lf 14563877013) (lf 138553096323126) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 999876089398689804) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 62129454243913) (lf 1153024869840420902) (lf 62129454243913) (lf 62129454243913)) (lf 3309881)) (node (node (lf 6641602578041397330052) (lf 1022395190134030348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 1153003977911222292) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523735087) (lf 8191246185913173721150) (lf 8523735087) (lf 8523735087)) (lf 3383707))) (node (node (node (lf 1106053) (lf 131955086631024) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486540) (lf 124807320944672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131955422757064) (lf 8560289131788860375062) (lf 131955422757064) (lf 131955422757064)) (lf 17248985305)) (node (node (lf 11879456909) (lf 9372026947921477763116) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 1022431477239513148) (lf 12550824083) (lf 12550824083)) (node (lf 6376071201) (lf 936857579513495584) (lf 6376071201) (lf 6376071201)) (lf 3162391)) (node (node (lf 12550627475) (lf 1135032462905999418) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 8191246158425383026700) (lf 12685107381) (lf 12685107381)) (node (lf 15638241449) (lf 999895880608186416) (lf 15638241449) (lf 15638241449)) (lf 3162439)) (node (node (lf 127005338427555) (lf 1022439170599796748) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 8191102047635353419796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507192074417) (lf 8191327260602071187536) (lf 132507192074417) (lf 132507192074417)) (lf 112161729847340)))) (node (node (node (node (lf 1138821) (lf 95666571952174) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 1022407285298987028) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 7674539171474529533974) (lf 14027399367) (lf 14027399367)) (lf 2007267)) (node (node (lf 5033271307) (lf 16913219589) (lf 5033271307) (lf 5033271307)) (node (lf 131404458762415) (lf 1022421580024102948) (lf 131404458762415) (lf 131404458762415)) (node (lf 48934106488855) (lf 8191327230915257237530) (lf 48934106488855) (lf 48934106488855)) (lf 2089087)) (node (node (lf 10182836929063844724740) (lf 9372026949020989390894) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1499191) (lf 1044959921408114758) (lf 1499191) (lf 1499191)) (node (lf 130307766132901) (lf 6936768495413189017636) (lf 130307766132901) (lf 130307766132901)) (lf 3211559)) (node (node (lf 14966513807) (lf 1144039658134208590) (lf 14966513807) (lf 14966513807)) (node (lf 12819292335) (lf 999877188910317582) (lf 12819292335) (lf 12819292335)) (node (lf 1859755) (lf 140750105313336) (lf 1859755) (lf 1859755)) (lf 3408231))) (node (node (node (lf 106501) (lf 138550545801268) (lf 106501) (lf 106501)) (node (lf 12550791339) (lf 1022407285433204758) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 7674593214670058078230) (lf 112713566560397) (lf 112713566560397)) (lf 7852564533)) (node (node (lf 11610988683) (lf 1144046255673950320) (lf 11610988683) (lf 11610988683)) (node (lf 11215841098488869093392) (lf 1044959919260631078) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571222) (lf 855780690384781344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105585)) (node (node (lf 1253401) (lf 1135033562014990388) (lf 1253401) (lf 1253401)) (node (lf 1107986125593821334) (lf 8191020978444014092300) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135805324288167) (lf 1153043561404153892) (lf 135805324288167) (lf 135805324288167)) (lf 3260721)) (node (node (lf 8338730055520019054755) (lf 138554573013104) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12752224432) (lf 7969930266636251168782) (lf 12752224432) (lf 12752224432)) (node (lf 16980484301) (lf 1153025970828460092) (lf 16980484301) (lf 16980484301)) (lf 3482023))) (node (node (node (lf 1630343) (lf 102263641718842) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 1022408385213284378) (lf 97318390292645) (lf 97318390292645)) (node (lf 43435743043599) (lf 7674701301061115166742) (lf 43435743043599) (lf 43435743043599)) (lf 2023639)) (node (node (lf 2214731791) (lf 1135009372221947948) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 124807186710584) (lf 1466419) (lf 1466419)) (node (lf 6376054863) (lf 972880879511109664) (lf 6376054863) (lf 6376054863)) (lf 3326221)) (node (node (lf 155032951603210) (lf 1135033562149208118) (lf 155032951603210) (lf 155032951603210)) (node (lf 9224227824150620029098) (lf 8191093036038052151308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282128667113555558440) (lf 8191237165519779430438) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440955)) (node (node (lf 8412526040113757855876) (lf 124803965255692) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840344261) (lf 81367618813972) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175194287) (lf 1153035866567475262) (lf 16175194287) (lf 16175194287)) (lf 3506559))) (node (node (node (lf 1646727) (lf 16913104903) (lf 1646727) (lf 1646727)) (node (lf 26941189349391) (lf 124808529051680) (lf 26941189349391) (lf 26941189349391)) (node (lf 131955422724240) (lf 936833390257373210) (lf 131955422724240) (lf 131955422724240)) (lf 140753999134952)) (node (node (lf 1204243) (lf 9371756733043346669614) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 1044959920737026108) (lf 33538930286613) (lf 33538930286613)) (node (lf 663585) (lf 972891874627551264) (lf 663585) (lf 663585)) (lf 3293463)) (node (node (lf 10403094669) (lf 9372026955618059157562) (lf 10403094669) (lf 10403094669)) (node (lf 16980091061) (lf 1153040261258608652) (lf 16980091061) (lf 16980091061)) (node (lf 909421) (lf 7674701315354766327856) (lf 909421) (lf 909421)) (lf 3342663)) (node (node (lf 8486285992611741450374) (lf 1022399588314824718) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 7010555462912068419604) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141303419314385) (lf 1153043564356943952) (lf 141303419314385) (lf 141303419314385)) (lf 1026915279751708679)))) (node (node (node (node (lf 1138823) (lf 138550143148078) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 124804502323220) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 747680004065984534) (lf 14564270277) (lf 14564270277)) (lf 2023651)) (node (node (lf 10403029131) (lf 1035953267547095140) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 1130517866685792292) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038389123694614) (lf 1044925280483049504) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 14093884496544365527102)) (node (node (lf 810731505810817156) (lf 9371765743541136310324) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307581975) (lf 1044959922079203408) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003074085041039229124) (lf 855774093315080228) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326247)) (node (node (lf 122056126677134) (lf 139654889193550) (lf 122056126677134) (lf 122056126677134)) (node (lf 17114325167) (lf 8560027918612425900046) (lf 17114325167) (lf 17114325167)) (node (lf 9224444023323630321834) (lf 140750642249784) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3228009))) (node (node (node (lf 1155205) (lf 837769590141796359) (lf 1155205) (lf 1155205)) (node (lf 6862972516324592599178) (lf 124804636540950) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 7305703369191469744150) (lf 130305886822541) (lf 130305886822541)) (lf 2007221)) (node (node (lf 13758734477) (lf 139654889250942) (lf 13758734477) (lf 13758734477)) (node (lf 97318524526737) (lf 846773493613166640) (lf 97318524526737) (lf 97318524526737)) (node (lf 729175) (lf 999895880608120864) (lf 729175) (lf 729175)) (lf 3482023)) (node (node (lf 5972893719) (lf 1144052855897833524) (lf 5972893719) (lf 5972893719)) (node (lf 31339772813337) (lf 8191029985643268849676) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076870068535266394310) (lf 8191147093527231856678) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424565)) (node (node (lf 88255274378863047984037892) (lf 1135039062794436708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17181409456) (lf 1153043559927758862) (lf 17181409456) (lf 17181409456)) (node (lf 7584211047) (lf 1153030368875036732) (lf 7584211047) (lf 7584211047)) (lf 3424627))) (node (node (node (lf 335879) (lf 138550948454458) (lf 335879) (lf 335879)) (node (lf 103915728511117) (lf 1044959918455324698) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 7674737329858134196246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114783927)) (node (node (lf 3288473613) (lf 138552156717100) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 138002668585016) (lf 12282405043) (lf 12282405043)) (node (lf 14967070935) (lf 936853181466918944) (lf 14967070935) (lf 14967070935)) (lf 3260687)) (node (node (lf 1269899) (lf 1144052856032051254) (lf 1269899) (lf 1269899)) (node (lf 9224227823600260169882) (lf 1153012773467504652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257893) (lf 8191291208715307974694) (lf 15638257893) (lf 15638257893)) (lf 3162431)) (node (node (lf 88858040197222780681601030) (lf 124803965452300) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878448541828) (lf 140747420729364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1144046262788341934) (lf 7674737355146901635140) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 126452897726469))) (node (node (node (lf 1646725) (lf 126452897726542) (lf 1646725) (lf 1646725)) (node (lf 34637770711055) (lf 138003608223776) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698602707) (lf 8191093043734633545754) (lf 14698602707) (lf 14698602707)) (lf 140753864818904)) (node (node (lf 3422740499) (lf 9371783754641110941742) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025196665124454420) (lf 1022425979815510078) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 843875) (lf 999917870841004064) (lf 843875) (lf 843875)) (lf 3244315)) (node (node (lf 103364428988556) (lf 138552828067926) (lf 103364428988556) (lf 103364428988556)) (node (lf 16980091061) (lf 8559955861018387841038) (lf 16980091061) (lf 16980091061)) (node (lf 614443) (lf 1153029268558086192) (lf 614443) (lf 614443)) (lf 3490127)) (node (node (lf 1384489) (lf 1022413881966198798) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1153018271562596372) (lf 1646665) (lf 1646665)) (lf 9445818464107210014928) (lf 1080958476085460999))))) (node (node (node (node (node (lf 155655) (lf 1144008871808172039) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 1022425976594284558) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 1153024868632461332) (lf 5436416069) (lf 5436416069)) (lf 9445818463007429755056)) (node (node (lf 1646745) (lf 16912523342) (lf 1646745) (lf 1646745)) (node (lf 97318524510375) (lf 17181925408) (lf 97318524510375) (lf 97318524510375)) (node (lf 981902380672499858) (lf 1153018271965249562) (lf 981902380672499858) (lf 981902380672499858)) (lf 2056411)) (node (node (lf 10403111059) (lf 138553096257582) (lf 10403111059) (lf 10403111059)) (node (lf 134702322458773) (lf 1022425980218163268) (lf 134702322458773) (lf 134702322458773)) (node (lf 1859779) (lf 140753058463776) (lf 1859779) (lf 1859779)) (lf 3277089)) (node (node (lf 10403111055) (lf 138554572898416) (lf 10403111055) (lf 10403111055)) (node (lf 69823216705583) (lf 693632410088325134) (lf 69823216705583) (lf 69823216705583)) (node (lf 1941707) (lf 8560226095687728234544) (lf 1941707) (lf 1941707)) (lf 3490145))) (node (node (node (lf 1335435) (lf 98964972617780) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 1022431474555158548) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 999881586956828694) (lf 1663051) (lf 1663051)) (lf 2056371)) (node (node (lf 13624270987) (lf 138553901228134) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 846767996055027750) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804653084887) (lf 936839987327189024) (lf 135804653084887) (lf 135804653084887)) (lf 9445881521099197104318)) (node (node (lf 10256777044238889312262) (lf 1144013269854961716) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 100617327796375) (lf 639588115048153100) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892455) (lf 8191210142822503530532) (lf 1892455) (lf 1892455)) (lf 3359023)) (node (node (lf 1335331) (lf 1135039061854912598) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 1153018271159943182) (lf 12819292335) (lf 12819292335)) (node (lf 16175177957) (lf 1044949469739221048) (lf 16175177957) (lf 16175177957)) (lf 3457387))) (node (node (node (lf 122887) (lf 138550680002614) (lf 122887) (lf 122887)) (node (lf 33538393350157) (lf 1022431474689376278) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062962225558880396) (lf 891795194289520662) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8523800663)) (node (node (lf 9961593089371192508422) (lf 1135002775152082988) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879686313) (lf 1022435874480783408) (lf 11879686313) (lf 11879686313)) (node (lf 122610245066955) (lf 118753161838624) (lf 122610245066955) (lf 122610245066955)) (lf 3211529)) (node (node (lf 5973155865) (lf 1144014369366589494) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 792710503452639244) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 1044926379994841126) (lf 1908841) (lf 1908841)) (lf 3211577)) (node (node (lf 99517413531813) (lf 1144052859253276774) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 7674521155976508391444) (lf 13624729795) (lf 13624729795)) (node (lf 7449927759) (lf 1153043563014766652) (lf 7449927759) (lf 7449927759)) (lf 3219847))) (node (node (node (lf 598041) (lf 125358016864356) (lf 598041) (lf 598041)) (node (lf 6936768500368374268044) (lf 15234170912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7583965201) (lf 8560226081394077073430) (lf 7583965201) (lf 7583965201)) (lf 17249001689)) (node (node (lf 9731956877) (lf 1135033561478119468) (lf 9731956877) (lf 9731956877)) (node (lf 12282388643) (lf 1022424880169648188) (lf 12282388643) (lf 12282388643)) (node (lf 778321) (lf 972885277557686304) (lf 778321) (lf 778321)) (lf 3227925)) (node (node (lf 12550627467) (lf 1135024766324490298) (lf 12550627467) (lf 12550627467)) (node (lf 12685107373) (lf 140746884055052) (lf 12685107373) (lf 12685107373)) (node (lf 15638257833) (lf 1153049059096592422) (lf 15638257833) (lf 15638257833)) (lf 3195205)) (node (node (lf 127005338443943) (lf 1022425976460066828) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687948871) (lf 7231862348601457147924) (lf 56630687948871) (lf 56630687948871)) (node (lf 13577312605488510795824) (lf 1153040265150922822) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 810742499852582956)))) (node (node (node (node (lf 286739) (lf 819750798753185838) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 140754333843470) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 8191246162823429537812) (lf 7047094345) (lf 7047094345)) (lf 111830139851395718072385586)) (node (node (lf 1006739467) (lf 119861129814102) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 124805576065060) (lf 97318524477583) (lf 97318524477583)) (node (lf 565269) (lf 8191210137324945391642) (lf 565269) (lf 565269)) (lf 1153060609606975676)) (node (node (lf 1220629) (lf 8855473078959908634670) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 1044959921273897028) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 107598678076773038304280612) (lf 8191102056431446442020) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260709)) (node (node (lf 14966546575) (lf 16913219662) (lf 14966546575) (lf 14966546575)) (node (lf 12819325111) (lf 846754799298019342) (lf 12819325111) (lf 12819325111)) (node (lf 1958091) (lf 8560289146082511536176) (lf 1958091) (lf 1958091)) (lf 3424613))) (node (node (node (lf 1597603) (lf 1035926879268028468) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 1130531059751780372) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 8191093041535610290198) (lf 14698504387) (lf 14698504387)) (lf 9224480056518695862450)) (node (node (lf 1206973497100812292) (lf 138554572144645) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62125695688745) (lf 1022425978204897318) (lf 62125695688745) (lf 62125695688745)) (node (lf 118211661586583) (lf 140748628738080) (lf 118211661586583) (lf 118211661586583)) (lf 17249050865)) (node (node (lf 14429642899) (lf 8486529193584326639668) (lf 14429642899) (lf 14429642899)) (node (lf 855784546461073558) (lf 666609712812425228) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 108203214782563297027211302) (lf 1153035864822644772) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178801)) (node (node (lf 12013838499) (lf 138553767706724) (lf 12013838499) (lf 12013838499)) (node (lf 17248542909) (lf 1153029266276384782) (lf 17248542909) (lf 17248542909)) (node (lf 16980484325) (lf 1044957166320730168) (lf 16980484325) (lf 16980484325)) (lf 3408241))) (node (node (node (lf 1171591) (lf 1144014369970962486) (lf 1171591) (lf 1171591)) (node (lf 90673421184014633310388236) (lf 1044959918186889238) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232238784583) (lf 140747555143702) (lf 52232238784583) (lf 52232238784583)) (lf 7986667575)) (node (node (lf 783705509597364358) (lf 6863008545114027376684) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686377) (lf 140752723509296) (lf 16174686377) (lf 16174686377)) (node (lf 1126020317460381850) (lf 882808885621522464) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326217)) (node (node (lf 118757524684948) (lf 8486529194683838267446) (lf 118757524684948) (lf 118757524684948)) (node (lf 94905178115550791936065562) (lf 1044912086343483404) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 62129454243881) (lf 7674701309857208188966) (lf 62129454243881) (lf 62129454243881)) (lf 3326265)) (node (node (lf 8412490009117514285188) (lf 1022398488668962828) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 7674539170375017906196) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 1153030369009254462) (lf 7449731119) (lf 7449731119)) (lf 3408255))) (node (node (node (lf 1187975) (lf 131955086458887) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 124807723647008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912656949392) (lf 1153043560464629782) (lf 114912656949392) (lf 114912656949392)) (lf 16443580633)) (node (node (lf 14026940557) (lf 1144052855360962604) (lf 14026940557) (lf 14026940557)) (node (lf 6863008549520194945170) (lf 972880880249536572) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6376005665) (lf 999907975236206624) (lf 6376005665) (lf 6376005665)) (lf 3211543)) (node (node (lf 14698111123) (lf 9371972912422530613306) (lf 14698111123) (lf 14698111123)) (node (lf 12685107373) (lf 1153030365653811212) (lf 12685107373) (lf 12685107373)) (node (lf 16175145161) (lf 1044931877552980016) (lf 16175145161) (lf 16175145161)) (lf 3211591)) (node (node (lf 127005875298467) (lf 1130525561656688652) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023060679) (lf 8560036929110215540756) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507191877809) (lf 8560262142076933308496) (lf 132507191877809) (lf 132507191877809)) (lf 112161729118215)))) (node (node (node (node (lf 1204357) (lf 1080959575597105159) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 1022408384810631188) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 8191048005539336503318) (lf 14564270279) (lf 14564270279)) (lf 2007251)) (node (node (lf 1812062219) (lf 16913219717) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221903) (lf 1022424878559035428) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232641372183) (lf 792723697592205344) (lf 52232641372183) (lf 52232641372183)) (lf 14093884496544902529118)) (node (node (lf 10268876947) (lf 1144052855495180334) (lf 10268876947) (lf 10268876947)) (node (lf 34638441930791) (lf 1022435876628267088) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705812644005) (lf 7010555471708161441828) (lf 134705812644005) (lf 134705812644005)) (lf 3227943)) (node (node (lf 14966841495) (lf 1144040757645852750) (lf 14966841495) (lf 14966841495)) (node (lf 1564855) (lf 1044913185855111182) (lf 1564855) (lf 1564855)) (node (lf 2056395) (lf 936853181466918968) (lf 2056395) (lf 2056395)) (lf 3424615))) (node (node (node (lf 172037) (lf 1144013269854748677) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 1022408384944848918) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 8191102048734865047574) (lf 130306155323589) (lf 130306155323589)) (lf 958517)) (node (node (lf 13758472331) (lf 1144046255204073479) (lf 13758472331) (lf 13758472331)) (node (lf 91882494582086001678942224) (lf 140752723427366) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076770979996205891734) (lf 891809487940616224) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162371)) (node (node (lf 1677910037) (lf 9371981916323250487348) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974220062870) (lf 1153002877862707212) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 128108608413863) (lf 1153049058962374692) (lf 128108608413863) (lf 128108608413863)) (lf 3309873)) (node (node (lf 1351717) (lf 139654889947262) (lf 1351717) (lf 1351717)) (node (lf 17181425852) (lf 8191291195521168441358) (lf 17181425852) (lf 17181425852)) (node (lf 16980484269) (lf 1153029269363392572) (lf 16980484269) (lf 16980484269)) (lf 3539313))) (node (node (node (lf 57349) (lf 1080966172666970119) (lf 57349) (lf 57349)) (node (lf 103915728511141) (lf 846761398985261082) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232104501263) (lf 8191210135125922136086) (lf 52232104501263) (lf 52232104501263)) (lf 2023607)) (node (node (lf 3288473615) (lf 9371783753541599313964) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 124807320944696) (lf 3691421747) (lf 3691421747)) (node (lf 8523604055) (lf 999902477677985824) (lf 8523604055) (lf 8523604055)) (lf 3162383)) (node (node (lf 155035032051730) (lf 9371981917422762115126) (lf 155035032051730) (lf 155035032051730)) (node (lf 9224227824150620029082) (lf 1153011673955860492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282160193960348811304) (lf 8191246172719034187814) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3473723)) (node (node (lf 1368103) (lf 1022407284762116108) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 936830091722489876) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114718439) (lf 1153040264614051902) (lf 17114718439) (lf 17114718439)) (lf 3539327))) (node (node (node (lf 1187973) (lf 139651668025470) (lf 1187973) (lf 1187973)) (node (lf 34637904994343) (lf 138002668584992) (lf 34637904994343) (lf 34637904994343)) (node (lf 1080978823225868432) (lf 999883785980084250) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 140753999134936)) (node (node (lf 1543675923) (lf 1135007173332877358) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 140750105632828) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973352481) (lf 999913472794427424) (lf 5973352481) (lf 5973352481)) (lf 3326231)) (node (node (lf 12684845205) (lf 1144052856300486714) (lf 12684845205) (lf 12684845205)) (node (lf 1548461) (lf 1153043559793541132) (lf 1548461) (lf 1548461)) (node (lf 893003) (lf 8191210149419573297200) (lf 893003) (lf 893003)) (lf 3408207)) (node (node (lf 8486322021408760414342) (lf 124804099473422) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 7305703368091958116372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141303419314353) (lf 1153049061915164752) (lf 141303419314353) (lf 141303419314353)) (lf 1035922481221517356)))) (node (node (node (node (lf 1204359) (lf 1144009971790233646) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957412) (lf 846758100450377748) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15638012101) (lf 792716001010778134) (lf 15638012101) (lf 15638012101)) (lf 2023635)) (node (node (lf 11476770955) (lf 1080989263820882020) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 1044959919126413348) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122610110882003) (lf 140748494503968) (lf 122610110882003) (lf 122610110882003)) (lf 115457101795695841518534718)) (node (node (lf 1237015) (lf 1135009372758818868) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 1022439175700070488) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003074085041039229092) (lf 1044925280483213348) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375405)) (node (node (lf 122058542629014) (lf 138553096585302) (lf 122058542629014) (lf 122058542629014)) (node (lf 2089151) (lf 1153011674090078222) (lf 2089151) (lf 2089151)) (node (lf 1941613) (lf 999907975236206648) (lf 1941613) (lf 1941613)) (lf 3309929))) (node (node (node (lf 1220741) (lf 837769595309211702) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 846759199962005526) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697860) (lf 7674638250666331865110) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16980549861)) (node (node (lf 7527046280383705464964) (lf 139654889193479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030849709) (lf 1022420481317765168) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973401673) (lf 1044931877552914464) (lf 5973401673) (lf 5973401673)) (lf 3514795)) (node (node (lf 2214797333) (lf 1135009372893036598) (lf 2214797333) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 1153003977374351372) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076870068535266394278) (lf 8560081975002093977638) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473717)) (node (node (lf 88255274414891845003001860) (lf 9372026978707803340900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 1153049057485979662) (lf 4765294659) (lf 4765294659)) (node (lf 8523751535) (lf 7969930291925018607676) (lf 8523751535) (lf 8523751535)) (lf 3473779))) (node (node (node (lf 598023) (lf 1144016568389681159) (lf 598023) (lf 598023)) (node (lf 130304812916909) (lf 124805575901216) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644899552838074382) (lf 8191246163922941165590) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16577781975)) (node (node (lf 5435957261) (lf 138550008463404) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 127558583386168) (lf 12550840499) (lf 12550840499)) (node (lf 17114587355) (lf 999903577189629984) (lf 17114587355) (lf 17114587355)) (lf 3293455)) (node (node (lf 1532059) (lf 112162668920890) (lf 1532059) (lf 1532059)) (node (lf 1548349) (lf 7010555458514021908492) (lf 1548349) (lf 1548349)) (node (lf 128108608659657) (lf 1153035864956862502) (lf 128108608659657) (lf 128108608659657)) (lf 3309887)) (node (node (lf 88859811084653856798556166) (lf 846753702403866636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878649892996) (lf 6125057704176870785044) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1974385) (lf 8191327254005001420868) (lf 1974385) (lf 1974385)) (lf 131950321729543))) (node (node (node (lf 1253521) (lf 131950321729614) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 127558583386144) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134467) (lf 1153011674895384602) (lf 14430134467) (lf 14430134467)) (lf 1040507)) (node (node (lf 10134659219) (lf 138552156733486) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995749) (lf 1022431477373730878) (lf 103915996995749) (lf 103915996995749)) (node (lf 811075) (lf 1044953867785797664) (lf 811075) (lf 811075)) (lf 3277083)) (node (node (lf 10335977612) (lf 16913219788) (lf 10335977612) (lf 10335977612)) (node (lf 16980091053) (lf 1153002877996924942) (lf 16980091053) (lf 16980091053)) (node (lf 109412288176133264657432618) (lf 8191246178216592326704) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408215)) (node (node (lf 2751782949) (lf 124804099670030) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 855765297222058004) (lf 4899528773) (lf 4899528773)) (lf 9445818464107210014896) (lf 138550008184837))))))
set_option maxRecDepth 524288 in
private def p24142 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76c22a86bd037215e4419836510b5115632285cb0cfe0e240ed8b9b1a1a115435d47778cae19d228ec5030a3915fe01e804104e20d7c1b8883304d619fc110822f10b60e1c34f82d90f9e38441a6445d910e172c230803d0082010c213859b0b1e164c28e88a109f61df42a385610bf2229c13586451002169422e85cb0cfe2064111857f0f4a1f243bb87cf160a116222ec39b05420a940eb80c10a5a11743bcc7970f861de23bec0430b26147445084fb0b1e109c2e5867f0bfe0b2c162880110321694111857f0f4e1ea43da87890fa61df422c83e1160a194c29e4b059032172c33f806d003201ec45381f50c8a0f9c34f889107020e1c1c4865510b6211c17283308a3b18ec2b4851c912f1ed43c846138c261a1c44b46c98f821b240354ad1851a07d2565c4a50956068a376c7c50dd928ae3e487bb0c1d27be77886f08dcb1f1c37249a19dd21b1a4c8c0f70245262e33989a109aa2642339c4d709b2262a309cedf0ac215c4339858d1646180c582839b0c25186e15c83430e921cca309c61b0c2619dc343889b120e2b44075808b026a130c0a68eef01d61a1c34280cf09c6023404d8acb14fa28ac4f780e1006e02bc731c1a50da3398c3684ad1960a1a1c44d8efd1572283c13c8ad09dfb0e5c0fc4b05960a3bee1c083ba9df30e2447d4ee1927e3b844ae4ef78c8a19344ae4ef585b20b6c48d47418f861d02779c6350f7b1f0c3de860e8daf1f1436b4ef18f821c12777c6870d0a3b9e77389b69647186c3098b230ced3bae3cc875696472c8c7754eed8706257224cc64b09321e0c2954eeb8d0a1a1c4db4ee98f8e1b42773c99f09b6263a591c68711362c8c772c4d9131d2c8e3398b230d0e1a1427184c31da53b8e1c28ee1870e23da339c61b0b1a184c2b785fd084219ca76fc61b0c2619d276ec6d10f8e1bba76dc04f05511c363e0870c9db315a433a4ed781d6022a76ac2c507753b4e16882cf01153b4623e83c907e53b3e76284cf0b3a121424182311d9b08b40184e2782be389a765c6850cb2175c35147818f861e02764c0f101151d663b187588f331ed43cc45798d020e142bc46998cfe1a64305834c9cfb13f473e4ec78c8a171434b4ec58b2618a42674ec387ce14aa760c5490bc93a6e2d486b30d19381620f808a9c071a24701835b1c0a0bac1768e9a8df31f1437c4ebf8e0e1b2e365806a9c071a242cd82390476380a75ec7050e931f043a44eb386d23aca75dc36902be3ad23a6c7850e991b0e361871e9d7316fc34b4eb78f4e15fa350c5d30d413a66344862d05d60bb474c84d09d6b1a2411a839106b13ace0af83a29d4b3a943c04eb18b7202f4136469d8cfe1a72757c5cb0d391e1e324869a8d7f1afc3c34e6780d6399c1a24ead8b7e192434b4eab897a126a1d1c68905ca0e8c1ab4ea98d1205cc7464ea78b9a19fc32483890d313a963e187d09d4719fc32285c50d3114be27e852e9d430ea43514e9f842e084c28f4e9d8a0a14240fa47a38d861e8c2bf4e9b88623a6621780309d2f10b421480309d2b118c2f34e9388c6178a748ce830fa13a3e283850900613a3623e84dd09a13a2e32384db0d2d3a263e587ac9d0f16fc742c67f0d311d4e2d8859c8e5b06cc17281fa8e53198c09883328d7713f42bf87a50d761ca43ca87cf050a14bc22b869e8d7b13f43a987570d761af439487950f4e0a1429784550afd1b06360872c9d071f0c3cb4e81844e09fa73fc223055a09fa73ec3e70a5d1e0e3cc87b50f0539ee34f8e7304fd39e61bb82688afb02f4137457985b60d3213ac5790afa179c13a845c9cef11ec24c46978cfe1a5a395c7b50e5539d633f8227070e0a1434f8e738e561ed43e94e7183e617640fb4e6f81fe0472736c05303e6176471e4e6b8cae19e2734c34300d6399e3a586cb8f561b2a299c3c107e90a460298533052207d2189c041042606ac0e84309861218641894e6580a6085414681f29cc71f1c381415988fa132a0abc1590016055a730c0db0349040e08281030c5d397e002800702a5397616f83549cb70b741994e018cc2380272cc41508e1395e24f84a70c5d395672a8cb1042232fa72ac20d041e332a729c5370832390a728c5050a721672727c1ab039e0734321830c9c9b06ac0e74e4b80aa0f1c1f94e498d1208bc2ce4e4380a6390a723c20d067d39160068001041206ea721c1f7005e0fda720c41508e938fe02a841901151c2e3e3870a9c7b084c02981ab03ed38ee1468053042a07e23b6c7c50ed938e634286511c6f176c1ce86a29c6b108c0454e33869a38c63de87c30ea938be0b983931c5138b603f84c482e311ec25e849882df05bc0b880309c571f343a844738cfe0b6c32483511c261a62236c46d010611ca714c6891c4f08bc1b383589c1b13ec31a85a51c19389616f83109c470dfc2db8e218d061ac43464e1f8a06147270ec6f10f821b6a70dc3790d1d3866343842b099d260e4c189c2936304c40cf498386f226c40b089830d271a0c2da842b0d26185c267468f8c721a0c358868e9c2f0f4c0184e15838e022a709c7cf1c231f243a94e0f85b20d32706c1b90a21382e33f85cd04461a642bf87cf0f921e92704c2db069d381e1e084130c760f6a3e5c7cd0f953816267862d06b5380e2678483090a00c2700c5050bb207c42a24dff878e0fea6fec65d0d51) (q (ReplayFast.packedGroup 6 0x124093412180920482062c0470189031e02380c68193011c06441df8096077a0f0c04b03c1077602581dc8f3b1a0470443eb809a0faa1f6c04d07d90fa602683e88d3719fc34d478d8f921e32366c7cd0d99004e3d580128e331eac38c470f8f561c3a39ac7ab0e691b763d586dc8ee31f043ce47698f821da238bc7c10e2d1bc63e086f08dcf1f0437347638f821dc23a1c7630e851c963b187248f3f1ed475b478f8f6a1eca39ec7c30e791e163e1878e8ec31d843d047758ec21dd23b3c7850f3d1d7e3c2875e8e6f1e1439b471b8f0a1c6a388c7850e211d763e387668df71f1c37d46b78f8a1ada389c7c50eb91b3e3e287128c1f1efc30746cd8f72183a035c6cf00d51b1e366806a8d8b1b1c03546b98d8a01aa009c6b900253abe33f8eae869b1a041a643518d020d421a7c681069d1a7e33f869e8a1f13ec287451189f61442775c0551dd5115634284548c271a0c3094ed180aa3b42713c6891c4d3a6e3418e9a8e5b014c3964291842a0a42736c2131cd939c60298e709d3f140c74f4e6f807e39ba299c0550a653a2e2e58e8a9d1b1a1c74641598d0e056272ec6891cb939361098e4c9ca7085c7294e378d0a38da0f9c05303e507d602981f483ef014c0fb41fb80a607ea1fbc05507ed0fee02a83fa87eb01541fa43f380aa0fca1fcc05507f137fe02a8dfe8d4b1a1435246a38d0a1a8a353c6850d4d1aa634286a89bfb1a146fe41f980a607e20e7c041039d133634384cc89971a1c265435d8d120d72268c68709a1132634384c8899f1a1c26741b58a1206d21e6c5070799033e02780ce8a8b14142a2413380a204ca05fc03d017d047601f811c8a3f140c28f45238a06148a2a1c5050a85150628285408a7f141429f453d8a0a14f20e6c0410399075602081d483a301040e841d38082074a1ecc04307b10f5e02183d687bb010c1ee43db80860f6a1efc04307bd0d56344835486af1a241ab43598d120d621adc68906b5148628185208a4b140c29246918d061a42346c6830d191a2e341868a9a1b0104686451d8b4e1472762c6871d893a760298e9c9c731ab471c4e078086381a781c24704862d5a35bc6b700253c061b983bc9dff029c2ce448187ee141c1e4862e88ff11fc24080309dfb16542c980a91d1d3bc6198819706693bbe0c28181013a02fa296c5c50a593bae1e383f49dbf16940dc824c934b191432389a49c67136426b898c8cfb195425a86170ced19ee33d86110cf938c60a586769c4b130c25b4e0f99362f6417b8cc89a1b01cc01081d09a17014402983389a13195c094833297d71f2c3c54b9b89fa17243268b9a97bf195c3504b9b83b614b25acc2cb04e11d460a08e688d871b0c3a84b2389f61e2c2878b058a8e19d235dc5050d75115632884548e471ed43914a8b9a4a301c17b8d948f770db401f80410c7a38923d3c2271c1d1aee2b086530d751e963c981d7055609fa3c9c5610ba217fa3bdc7b50ef51df6177862e8e4f18f4393431f8d02089c1c1834c80db0c7c2a380430a3a228427d806d0efa20042d282c51c7222f43c888330c6a06e4287878b0f9a1d441dd83950722211c42d822506c215e23c8c03f00821e4a39fc7910f6a1cfa3bec03d00820afc115826a80db0c7c2b0803f00da0064020807b103207d43d3877d10661e4e1b983088efb0c7c2b088a70b92151c021851d114213ec01f80410c6a1df4423864d03b60b5c5458d0b17be14b43ca87c90f761224307477d808614744508635063e151c27d8b050f4a0ef41dd880106be0e041cc838f0b4a088c45e885b0a1e19fc16c877d0f252c1631a84fb05560b2c40085a50446143c3c787c30e4209341af8361076e0e3c42d49a1849a1ea63c787c30e411e9e18f8561114e20642e485470086147445084fb007e01043d488330c7a1c9c184830f108e0d7c1b8836505aa19340ed880110b614b4111868107061e9a3d4c0430a3a22840dc880105961e923d3ceeb06991e96020803d06ee09c23cbc72b0ead1e26718860e8e4f00fc02082dd061d1af63e687268ba706e4549431f863e0104550831f008614744508b110a1a2c9222ec28b05260d72058c06b134202c222ac5d30d450c7e22e8455063e211c30c86110d430e5c1984631872e0eea22ec45d00da006403d857f03e9117618f884708aa184435d81f10ba217f42ff853d0c3200540368019003601f4309888707e618c445e84d908ba0b2c33d859d095608f41c783328c631a84252867a863f0c5422a863d106618c430880430a3a2284036801900f6184c2bf81f30d76229c18f88bd0ba60e7c351431f8afe20640ed806d00f6006418a81f305ae19fc32485cd07121af418f87430ec61f5c34b84d9110d1af601f804100861af468582f717d51af627d803f00821af46848bdf07260bd4244885b0c1e089c719477d8eb20d3235ec50d05ee2fba35dc5d10a7d115622a88bd0ca219d222ac88709b211542bfc5d5058a17fa22ac5cb103211543bb88470c920b2c2bf445580861474450880108aa229c329867488ab169400a806d00ee033c40c801900f6149c0fa86bb08aa1ddc423445580fa006c036852707ea191411185cb0cfe00f4020838903b6115473d8243048a2d6235dc07b00da006429381f500fa006c1fa86450b4a2064111801500ee033c2e5867f00820d7c3bb88470712) (ReplayFast.packedGroup 6 0x2c5a80cc5030a12086c0e842cd859a180a80bc5030a0e0f6a80ac5050a0e12941fb42b784f20ada809c31b146140462788a74a00b00fc802500f8c3a18ac282850906660cd41d381f4a01b2a7c51682f715bd402e077846ea01315bc2fe42bf857e17fa803c21503e94016080809d1d1d400e28185052003021c04285729fff108c2fc8ffd81e211d279cc6431e7120b6024882d17093fee363874d1c8d381e2c0858905492efe1898ff5175f16cc70f4a0d829612ac099482d941a18f40258ba1175628340268bb31cde2dfc7fd8bbb1c0e18ec3378baf062620b45df4ffb9cde2dfc2468baf141a01347038bb29fef0f041ed451b8a360f6a416cb9f05ee14344164a0d80962e840268bb3141e28347fb814b0956105c7fd8133005a3edc29d83f69ff7014419683270cea14dc2404ff79fee2e627fcc39b07753fde5dd804b174201345d98a0f141a13dc2768bb9177a10547bf84b11c960fe4016802f079214dc29c853b0c5e0c9c099808500fe07cc720846f0b5617fc14385ee9cdf05247374ff5835607327f9c2eb04720d52761c5451d8614f27f8c5250436387a7f7c5b107a614927a5c5b904dd17ce3298f4b0c5d17be2f985ef0b393a663168e989fdb19247424feb8ba215842fe4fe98dba1bfa303c6570665181630385810c091f0627e87c09fcf18e474d4fe58d5a1a8a74cc4d108623a62754cea902e6166c1ae4fe38eb21f5c7424fe18c86072c7efc37106151cc606e82b5015a3ba43984fdd8cbe14f27edc21b03a93f662ae86789d170f9c74584db0fa61dec22c4fd785ba18ba7eac22506993f4e0d581f29fa318841854fcf839616cc13447af8f1a1eba7e6c42308e93f2e171811906193f26138826d038208c40184fc78c3e19e27e2c6571cb53f0e74486969f8305ac7dfc47d1c313ce62d98f388e872e6c0ed879b0e860c8a084c109021619a633786690c5d3ef606a81a49f770bdc0dd4fb982663ede08581090c5d0046008800b08a2031c1f486e18eea1b827dac23303da17641504f2f8b02163c22144499e5e15ca220c4490b0e11027d9c2eb04720d6a7d8c115067e1d343754faf8dda04827d6c03501be1ae2289c513086e0f627d5c53107e9317e32185248def1dd437b4821809a012462f48118bae1aa215bc6c70e6e0ada406c82110220e144064fa981e211da7d3c0ef08e93e96090800f03b93e8e2c0858f08893d0e2dc8f429f43022404084749f3f15241e84f9d880a1b227cdc11b09893e6633085d903e214fa320c6411c410cde219843b0b390cbe19b8621065d3e5e03080631f2b1d341a04f9387fa1312307c7990c1d3e460738f689f1f14641ed4f8d8c5e06bc0e84307843600ac08183071f17145c0e84f898b623e1e31d851e9f0b12ac7834f83892213127c0c70d0da602b27bfc4b107e53df600580ae9ef71b3c38447118e221baa7bcc31b035207827bac08f1ee93dde77486d89eaf04547ab81229eeb031c7b986d88dfb03ec0aa81230de21bf27b9cee9015d1a663e58e2b0d313dc6315861d0669182634086090f3e1d5c3e986988c1318243068f6f9d0a384c1a64f6d843207427b5c657066138160218e049ed3026c05f4f6781f604827b2c0d701aa32e27b1c097018d3d8607180d917152f9e01b803b00722f9a7afc47f09690a0611382809ebb06a40dd4f5b84b2073a7acc1151eaf1b943774f558b9a1a7a799c2d71e653d4e10586ca867307c419c47c58b9a1f127a8c2e5071e0d527a7c1b90c6a143a7a6c38f06d20eda7a5c66b0a793c661b38f188d0b19742ed86849e9319041ba868c9e8f0b9c0fa4f4585ba0c2a7a1c22b0b393d060dc82fa86db0db47984f3f8c86387a72ec63b1cb93cf635686510d493cee04d80309e5f194c2a24f0b8c763c2a487c5cd121d0e461c88f2e9e73072c28f4f379d222e6a79ac65f0a7d3cce27e864d0f793cc616f83569e5f08d41b24f2d817a16e411582bb04d93cae0718ebf9d7e0692755c47b1d553ca631e830c9e4f166c1364f2580fe11da791c2df061939fe1d982a086df0dbc73f439d873a1aa2790c5b30a493c7e2158f129e3b089416c834e9e370de47104f19845e0d52784c1c104d139763298f0886cb0d9472e4f178c5e0f141eb4f158722393a789c5b9017a1112752cea509353c262ae8f089e230de43484f098a7a150c2c085d91d3e3c240f94f0f8bb214f2786c1af0399380e0b583691c053c2e329855d0ce93c260d5851e9e0f0f041f94f0599f63b3e679845117313b0e10b81f29d6f3404679849518550f562d883d51c3d3a8651587ce8d1718e43454e7f845e0d6a73dc2a5054e08cc0fb4e758e6e1b1a727c23506a9389636387370571382616182c101151a9e1ce85db0d4d2d662da86908d1716d43454b23843a15ca568c2c9058e022a4c8c47d09911f3611383508f93050c73447c78c6a2c8a058c0350161173e3438ece84eb173c13a47c58cfe39ea24cc4fd09311f0e0208e4e8f83192c76147bf8b9a39d2239c38508e514b627e852c8d0b1a14750445d8d1211723d3c6810f4d1ee602489908f6b16b45ac47b380a62b423d5c6551c491e862e18e7e8afb16e42be47878cfe1e1a08ac037022914ae27e852a837b00e40de41bf807206fa0ddc03903750f4601d83d0815b00d405640af806a02ba092c0490249048e0248122824f))) (q (ReplayFast.packedGroup 6 0x1df2894c237046600c27a2c63d1e890ce61d38338a24f0464184512588fa18ba891c02f07a63fc2174c2e9006144860eb8542a23f19842a1511d87b6110288dc1f106611ebe3d785e2a233192c3de5117823e12e288ac0b50305444e2c3859b04dd37f6020803d04cd0ea62ed83a91bf944461e2841f07ad443e2d089809c2f03b405f46438c86385a69dc1db1a7510d621a843d0b391b36366878aa21b16042c7843ea21710741ed51098b861792883c55d220b194c29f4e4f830a03b47774e178b62387c70b851e87430e8472751038c76157472e91018a3e148c20983c10b620f5a87fc14d02390fc602a83f1006143f61f38de4a1f715244e343398cc20ce27edc5d903da06d47ed853e890f014402781a287970f2c24350f99d3e07d287bc15f06ad385e0e28e169fe314947f881cca1eb08d41d2835c9fa318447e84f09845a3c22879c5470bc943c605e8182899b3e6470084191da2392c26744c9899205bc26584cd090a10c401844c9890610bc26450ef885602f42dc8446a1db10bc218816f006204640c050eb84463b7a3d2c7a50d7543a611585ad0b39439e70090911f3143962c086110d451e362d085490f1a434e2a48b9a9fab0b641b08fd4a16304ec85845f38a0a17ca815c58320553ec60a08fb089030154240436f8c920dba188c37b06213ef60a38342802303640084e8b82863ef23a1c5cb1d15193632687428f87084c3e142e385b60b8a7f6c5bf1fd9433610e90d2a0db0104866505582824152833c0d920cd418606c906ca0b3102c830413d827a416286ec0d920bd40ce0ff9032a09303a48244f7581a63dd27ddc2091f75433e0a590dca13b086c86745138846144a7c5c21b1f153da60738f68a0df107c837504b842e42727aec1ff1eb940fe2c1903e9f5710647d547c18b8e1f027bfc4151efd3d6e10c8f5a9ecb03647b24f6181ca3d82796c3771e5914b6322852c8f7304dc3dc47b3842a1eca7e9c2131fa53fde074904a905b011c4164fef88263fda58cc0e716313f8e20e9016902319644084ecd882a3baa309c5850c2539b60d58e6c8a67104c2994e4d808239321b7c3851fc615e2171c225070a0d320b4c2e306dd059605e85030856173c223859d02ca05a41e98ecc8d230dfc34843118c86072c2be8fef046208b401882e302320c42871c42b099943861bc8e9a9fc30b747f050df8432073286ec4ad0265436e1eb90ad07b5436620a83f8a1af022404182591eb6009c05f50d5809204f43644f3f839a3cfc0e74eff81d2033c8258efea1a717c412d82d2a1a308dc14e8efea19f14640e850cd9c9a3fd432183d4a1970e6c14f50c98e6a1c1a863c655097138d610e8e349c9303c410e85f905a50dbe170803082cf0dbc724816382ce058c7474fdf85ba3f7a862c6170c3e19da861c41507e9430636b86ed018e0a9e0058120853f0a9c2c8829ea17f15747cc50bd8fae1a7285dc6b50ac219ea85cc2e5071e3c62727c2e51c9d42de30c8332a16b089c239449987ce152424c50b389ba2642858c34121060482857c08f01a602ba856c5b10a3d0fa622783e8a15706a40ee4017803e005c0a68421011542a620b808aa0cf025c8335073827241ca035c77500d5429e2058ebea14b177c23650a1805a42827dbc66d0cce3eda851c2f7068909c6375874d0689099e133858904e1428625583f2a13f1bdc1f6509d8a6e07da84dc537213310641fa5097887e25fa84ac41f07b5424e20a83f2a12310641f95023a046069283dd07b0229423e21c846ea11b1074262508b81be02ba844c091015d0fa620083e8a10f04ec108908582420d0c841c74d0de94206047907f81a6031a83ec5690b4e17fa75ec1a51d7a0d0a83dc6e50d571c0c0d244558d56115283cc21b1c7d41de32e86a49f3b01347ce5075835e0bba839c0491d7d0f0e1e183d88143108425283f2813f027c050859ca0e310840a584a9098941be28c83d8a0db114c0634f8f883e3e3a835c27d01893fd61098ff4a0d31c140d2506788a2031a832c3291cc9418e0408089017e00a41eb5061877e14a41f5505f811e02b2166c5ad05993da621d8f68a0bb108423b505b85160a5c2ce438b86920e2a82cc4950245415e0778433014202fa82ac0f905ee045281ac2032069414e20c85371dd5145e28b8312a0a33e5436343fb87f20fec0418029019d38b60418e2ca09f07fc0d481bea09b16ac223504b814a0a2c0674f0788263c1a71ac0f11c69412614781f5004e033a823c03b08121b2a822c09701891e36287878d0f29410e0518e8ea07f165481f504180a2014c7b84a2182ba3a3a50eca21151e2b5417c8a1c94130354504503f84de3db4136503d86fe16dc81dc6151c4140e617a8141022940de09b80f7024140d618b833ea02b40545878407163940ce17c8f5ca063010401e826ea057165431585030a1218541368269200a40aa817c0db205b02440564f6d8a0614247b6502b861a0742510d02b14420bcc50a502b85ea0bdc549502995520bd450b5027807600e454b5015881e102c58449e981b6038c4f44b198136033a15bc5e1056d2c5e20b901494f32c5c53c8a7b09d629d258bd027162e13b458c502789ee13bc58f502584f2282a811cfaf0e011cee715873aa0431434537501f8272048a80ec04d00922912808d01b202229e280dc4f509e6) (q (ReplayFast.packedGroup 6 0x1654315923924763a741ca83330296022c70480cb054948ee30e862b0c2a0cc41d78674a4730e5c30e862b066208541dd92378d62272291ac61d0a06141430a82170cee10942b9473b8a8e140c4df850911da0bac2d28f45127618d450e82d906c2043c39d523394162c0413d8acca04b409455a5231884211d28bfc22322fd48be2c485910bfd48b606d922b827e069225ac4b5096e134c1f0852e9daf108476b452f9d8e3a442975229993e2d441228cc0a44f00bc0f783f4a44b16cc2ae8f869be313d42798df0a43b487465552238ade15c404551c1809e01448e052219772115c6f14de99bea37a42288bbca18f0154028847d218d487e03880750989196635786748baf175c32c8718a43b340c2948ceea437158429e5079808241e2850c4172142283290cc6b50eed485e0288055097121fe441887f00610c8e32281db1d4e0e243e987d10f321d04191852ea1530c6c0f0461b80aa42a2288c20d0c350bee3e78e110fa21cf43e98723112e169411282d906c218d40dc8f4f0af2093417d825305fa1444205820f0ea109fe2e4827ea42b075c1974ea39d463a442965141882a0fda73ec64b1cf944fe31e86870b2610c489f44d18d0e450426852138c8a1a7a908cfd5241f384c8d4520d82723afa905c0b7088d482605c82669fe30e147f647978a8a14fc1e3909084ff0e0c18f81db0f2e09fa761d0df07690bae10d81ce84773ecc1ab83590c32188417685890b2208ec7f88ec3078200c211cc2eb04720d72903c3d3088d48160dc8a949cfb171c73e4e278726389a901c09d00614496343912488bf14bc3bc845e936313744d852018c7a010401f830ea3ff0b748be470d840e0ad4399870d0d9200240dd514b8b72452a8fec245056947ee0d6823ca3f30e4c1db51f78b3610fa8fac3151fa5094e12980dd04993e567ca86f4a3e70e1c11387c4a3e324147cc894aa3df0e6c1da479d844a1e728f6c3870d3947ae324869e9eb303dc09b8f58a3d30d1488bc70f0e950c8e19183e1222d1e2633f82db0f1215e28f3c5bf0d39479607c907b827e41ea8f1c2d30775396e1cb8e5aa3c31864308911aa3bf17c42ce51dd867e476e3a49068a3b310847fe49038b82170c48151d78ad218128b3c41707ed41de32a867898d30ddc1658eb092e30b2c8b3496988a231a24b0c4d70c8e3ae2349c96112e21a4c4b44455873e11521d5c3ab20ed475616b863714550a1e10a81b1050e07ca8e9c6510d513e9637887171f49474604780c4a2b718ac8ad513b881644ea891c5b122453ef61088fbc80231004008422b86e208aa8d4c647235114be322852ea1ef0e4c87b4f4f8b4a3d3a8e2c5a92389473e8aa80e903451a46210846e8b6f16dc34851cd86ee23ba8e5c1e70cbd47261b088eea38f058470c45af8b5e45120b2cdfd0d0e05928e2c6b31e913a4e2e08e92a3870e0c47a46a5812e1bf232dc65b073e1a9218fc2db063d47060b0819c9eaf03dc7ab51bf844e0d321ecc3c107b146f66d484f519990afe2d685d5057d46ee8cc83f0a37316fc2f151b781b63afa8dac46312f1432686481a4a3670ab448551b18b1e111a757c4d91d5d46be0708ebea35b1bd409151ab87360a828d2c225234946a62e584db0d3d467e2e6919ea34f0e6c0cf51a58b7e0dba8d1c5870b1e17fa32fc65f2343176429f425584aa096c2ce46c38d8609428cfc5cb120146761de8e65076d466e08090fea16b173485a519982b604bc0cf5197816e05740c15195816e10b4222518f8b623a5c8c78030849f1c8c127519382c206028c8c1490265463e1e9843ea31b088c156824e9fbb17647ee5189803e4622754c5d11d51462e16583770779459608e808503a105968b28164a31301c408e51878b6a38828c2c07f05a5460e028804f033508ae15d822aa30308941b75177844a0d841b74fcf86f23f9a754c5a722ed08ae1158fce9d3305cc26e8e991d5145fe2d082ad1e9e1ea63d48ede8e7f0aac1dd473b83723d3c39f82fc869f0b6411281b9069e1cec17e4f6f870e17341138f6ea2fb0e5c394469386f20584349464186fa19028bdce2b0f1545e616e8330a2ef156c2ff51758baa1a1c2d59128a2e70b1414f49ef93de049a8b8c59104d945be0f58330a2db2c640d0516b87a60f328b4c4dd02c226c28b3c5ad04d945962c88eb08a5f171429750f786d243da742c3871d0905ae0b583690745458e16c9161844e0d3a7fdc20d1ff5457e737817ca0930854824515d842a0b4a8adc6150a06393418542e985ce0ba28acc16102b1455e2cd842f086240c4018415989ba05622bdc6811c2215ea742c5cd1d0903060608284a2ab068c0cf80a3019d454e04780d3015943a62ea90e8a2a32c640ce46a589c21a922bdc57b1455438e0b090e2a25310ac70c8ec509061214894859ca29f004c37f514d89ea360a895c0f7026e44aa8a5d113088d452616e811b0619451e20e83de873b196c2ed84e10739451602180410a49450e2158444a283164c317513f82d218ba306c47b223115ee2bd860d069944f632b863d0cf144ee28683d0a27318ec7f84fc78c2e3f1a89bc40f0d9144d60b983588a7b194c29e42838096011c14151338c32188433c471980a601542a241dd83ba1c643795131811207d2897c1ab03e944b62d88e1ea2573d64090511989fa44623bec02d005e) (ReplayFast.packedGroup 6 0x16542c18505207617dc48b82bb04d238f43ca45f78b2a18ac3268f150bee0d6a326c977239224f2151c1670c56185418582a30c991b0651b8a4f0a522912326c64d0c2a18ac185881f0d811e562c5859523551b068f789170d620ef2326c5950b061934136862b24021854476464da07a0aec48b42a38166141471e858b0b2a140c2848073009e208c0e782bb054515c68098a6086a3141481d89c6850b06e454741678a0a1424059827303f6059c55b828503b60da428288ab016609cc52e89be850b059c14285050a1202cc13981fb122a2ada0b3c2850a0a1424059827303f61ac41a881db15560ec41d7897715522a8c2ca862b06b6059c32689d9048e15c2326caa9154a18ac28185090c2a19340ba830d03a623341218a8882cf18ac2ca835b154a160c11f903104da1934315859506b618540b381751e4519360ba902886a30a1428288ad11561a4c1a8864c8d43290418d8aa88c9b141428189bb0b2a18ac28483651e3224dc47481d3240917262ca862b07620ecc1aa4351875e26fa142c805050a1ac48124285900a1a8411382db0a0a1424059827303f617240ed864d17362ad45528aab0f2a1e6c1d88e110d822a8c5308351050a038407d8e8b012e1c0436b86ed018e407c1f389a9155d409628289c6900b1a8416d8505100a0d7c8df87570f322e6c4e38583207a3d248124805877a18542c1868d0c3a19d433b84250d42141428480b304e607ec315850316460b2c40f830b204a076c4028a88a04b140c28289bb11d220ec49b46a18c3a18542a386750d621ad43505021a3b60d12801c383122b1a4c0ed88fc871f2adc1c78b028d431a844e449118a06141448889150a9224327e4ca7f14e1385612280b094ff29842948a7e964b141428383f4959f058c87a4a5d909e22b40ed88228d43140c28286a08e771cec53f49bf8b2a18ac4df48b5a38624821c7c277159d02ce1c780b30c2a438241dcf4f22f63f5240fc5030a1222d2404ca63048629aa402d2371279059e2c585930c56160c490883b02ce23322fbc81f1046058a2b8c809100a058a166c21703e902ce059838f059a17dc70a8b250a0627047a7878b1c560da44bb8fd5070215c22fbc61d0c560eb452e83308167385416680b3164a17da7a8c209041a2a3252ec5050a1229722fbc39706e60e3c7a885f711e93d46315861d06620e3c1398e9d059e085c5668a9f2466091458c89f09c2b47341664a5d859e0b140fa45f7858a15c635a83ba859b02cc1c7862b0c2a0c2c175899b05960b3480188cc859b0e3c17582cb0b2a3d4405982cd0c2a02cc315830b12790bae1cb83b4859b140c4bb923714b902ce30e85030a121854166867920320bac059837b0c2a4522059c38f0c3a185416686770cf217dc281850905d615bc80c8041208218ac1bd830d023202ca166ce15071e185490c8041208218742c585030b06142430a856f0ae20bac33882cd0c06022c718899a9ee3187430a86790bea19da70ac38f0a06142430a92190d6a40642fc82eb06e20ef2592c38f0c2a151c90c4a7983ca087a4e2c5050a0e12ac1fb40b39d1e160c2838fc9016638524dfc16306b5266e30e862b0a0a142419987b31ee11cee8108a5e871f140c28286150e760e3c2a387770d621a8687d89c0871f140c28486a105e2266c56f838f207a074c54f82f306f22bd21c7c99b15be1a84178861d0c56140c1c7833106262a7c91b82f306ee2bd21c7c99b071e25dc4df83af164926fe45e899b15be1a8417890410c3a18ac28185090a0e2bd417a82f306c228b454f88ef062640fc19a80b5137d266e35082f10e7618743158a792032266c1988395138a400e7378a1c94bb0d8454949c58a060d7c1bb837911de27048bf89169337271480185050a0641042c98583246a085c35885731c0a108c21f89888d43187431585030a0a18543508a5d204a087459184250cee0ec41d983311336456a812d0410c5648042ca85030b06142430a837306163f2c1758e8f016a09b252ec5830c2a3c6c49e46a18d420de4350837312791a8630e862b0a0a142430a903b127a0c341859239038e297415d81f50d4129762ca8f5112ee22f457a90410c3a18ac2c185050a122b34136902b14ba0d24580839503ea245c19a902501fe026c74752398c2a18ac185873b0c3a140c28488ef22b6073c1988219072a2b341568916a077160c81d5237938206e4477500f8a061414807520b85ee3ec284cc5930b06482a4bac5090a0e25d2807c9330a9224da803c5bd0b82265a53cc61d0c560ccc7b88395042e3a724e2c5030a0a020c0408572937f03fc01849a98a0a141c84c497582de3b1212bc5030a12095c45ac219039d1cee45a873b246e0ef2476cfcb016a3a3a39dc73b0c3a185447689a9076219d2476c595116a3d444ba8503137e18ac284861505820aec0e788ed061624ec1b085d29353141430e862b0a12401c198499b85763a7239dc8b50b2a3d444ba873b207a272245cc677084a2c8a45ac3970a0a140c45a861d0b1616543158333066248d410b8671076615cc74e8423054a065453c48b5a47648e40448417083a140c4df88b9116a14144e2861d0b161654315839722fa403c19889a9025a3a7474780cd054a0aec4cd8e4d07ce2a6458a850d160d48ee30e86150cf1410e0839042a47322e445a861d0b16)))) (q (q (ReplayFast.packedGroup 6 0x428a311c2f9022909762c9858304ba10fc7c845f79612174e0718a6e8a970fd4583449381a647421d2c4910a0a141c24984971616459c583438f80960814362438d938a2c1a186c62b0c2a095c1868f6c86cb1d1419f42a5940a0d941528aac86cb036c282850903f60aa4139872f0dae4742152ca05011e011c15286f10286036c01a85050a0e080c36483fd06ca1c0436b907f20d60e9457d8b0d07ea065c5838a4307c6407a1b2c1431cc10aa6282850903ee07ec71e879503fa09cc15442a5940a034c05580470a0a142400782a5071a06240c88a43161a29bc09c83a50db61c5c1c78aad03f609cc1b243a5811e1414283906120fe2c2422b90c3160d0e3e01a8ad90de2187431586230a0a1854101831b03c21b2409383fd09220f942408b06871b03d452d80f901f6288c521803f00a23bf21b2ca0501a6474436f87370a0a14240fb8e3d0f2a07f4154ca9723fa2b0a152c58b0b2a0d94154879505490d965028afb06aa03d4282850903f62ab41b28a4301f60c7452d880f101628821b2ca0515f6023c06983650dae1c0407a80ab00a20e3452d8efd01f200fc511438d80a229bc1c6803f245a288a1c6c0f514410d56282850904e609f41aa43658a0a1424062906b04e60d560fd8aac867b050c151c0e1050b432415a416781aa03844fe40b38a06141428480b302ce0a8c1b285d303a60d54139838f071a1c4c38086590bee152c0fb879500f60e94490896f11ae0a1419e81b9151a297c350c0e1034917de1aa82730ba60d94425835f0bed19661c783550ba60d9415181670702162c2ca862b03ae0c7418b82a9050a28f40c3835c871f0d542e9836510960a8c0b383810166162c2ca83470c9a0e3c0eb831705422b541d986590d4217221c7c5d306ca212c1a3864d02ce0e041aa88e90166162c2ca85050a12141c2a581f706a21e54044807b054a033401883f511ea0d9442585d3068e059c151864d0166152c3ca858b06aa16541c082a50a0a14240fb80890a0e0fd4474807b019a00c40fe850303a622ac547838f151a2a6452f8319067a013420280e1146a3afc07f8037142922d61c083b49157140c2e9884b246d152e1aa8167070202cc2c5859505422aa41d986590d422ad21aac50906ca140c2e981d30546059c059850503f622ac5448355068e0e0c2a588b4915714241b285030ba6074c1518167062e2a3c476850501662974151816707021654315900303b60d74455816286ab0d542828509016607ec1b285030ba6074c151816715120da445a88f90372235a1aac5050a1202cc0fd85d306ca212c15181670702165431583550c9a245455445d382ce0e043158f190ba6243446688fc921b059c15185d310960e0c48b48f992de0e0c48645d382ce0e041b280b30ba523d61b282a302ce141449b892711ea2b7c58a831907ce293c097892a91eb0d9480786a10d6a24ea2e9c5d30b2a160c15d8e7891db152c47a46598b1616541a88e7f0cb123a62c58595009e014c15445d38b1616542828e3d1eda0a821b2c5d31096059c1c0859506ca245c466c84b0546059c1c189768bff1ad42ff45d382ce0e04059858b0b2a18ac28286150ba60a8471e8373061522e612287308ba7059c1c082c5057622e42e9484b8c2a160c78d46598b1616541a882a1058a208a142c8d70a0625bc28481d3050a24822e9c58b0b2a18ac30a915b0616207c15045c995be0c5c55a438f951e2a7c18b835115110a8e059862b0c2a0a8c466903d11a6207c1c783b30b920c2c2e9894106c224721c7c0b30a06254c466903d11a616941c782a30556160c30a868d1e920d7c1b5884b123a25047a782251341174e059850312a618ac30a830b0ba50e3e059850512ae140c4a9861d0c2a151c2a4865912b50a8e15180b30d622572151c0b302ce0e042828509054607ec1c788f88547059c1c080b30c3a162c2ca861505420d4433a41678166059c151895c8ba7174c48e42a38d6202cc281816712a6187430a82a30cea151c1de88e9207a0dd41b588d3123a20ec4a048e982ce2336059895c909702cc2818953207a0dd446981b912390a8e0b382a3075a2c0a151c0b31096213c30e862b0a06142430a86750cee208c10e856f05960b4404581cf029a0c2c50e891c82cf0a8c0b383ad07662c0a45cc3b31047187428185050c2a22e433a47958a0a142410a81f6874b1e5402983a48ae315c453343a58b1616541d28edb0f2b18ac567416782ce02cc28285090a0e0e6c3ca8ad71582208c0fb8e3d1ea2022454a83f500722bf4536804d080a050c8d748ad807e142428380a3020200c2411c58b0b2a0a841a88b008d43187430a8b0482cf0a8c1bb86a102ce2324281890d0546162c2c1836906e623f447a854b10762a542a38911075e17fa350c503054614241b981d28a9724340dc88c886a31414284821703ed0a8e0b3835105462b8c56a86a10c5618542a58a411046480418680ff03263a3c5358a03011a050c41bc0d5100a0312411c823073623d22a5c82315aa02cc31585030a0a142430a8049063604ec55481f703f60a6c71d8e3d03fa085c5018abf06162bd406b88371266403c2a58e24904702cc282850910462aa41cd81fa90472b5419e831b148206240c98a5914d6280c06a9045100b1b5c3cdc70103491a8602880530d410a8e15181670166) (q (ReplayFast.packedGroup 6 0x344315850502ae033c149845d022a13441c682b71512294c54c8a950a521a4c550834907662a4a1c6c5930c5228d436084cf07191346282850721850ade05881150a1a026c0b3804f007a3a3c350861d0c5218ac28185050c2a0e3c0ca812f09a20adc2e48a17144a14a44d645c9891e02c208ac16701360344067829304e6055c027803d1d1e03d4350838b0a12140c7ad806100c6293c55a8a9f16020e3c516875f022a1b8c36785c921551d7e28485031eb640321c6c0b10a06141428689ac8717108c1c6415781360344067850902ce140c7ad809b009e00f474786290c56047c08686a100c609cc149838b0dea055c38d8a5514a61d7c855438b81ea059c350806102421d7c55583191549055e0b3829304e605ec35085090a063d6c03186f50dde1bec1c5875f15562aa41a481568ebf0c7418d8ad687171d7c38d884b07162a548558aaa90972aa48558a9283bb0774090416781c2038c56280b109162b1c210848f143205344258167009e034447a803d01363a3c07a84e91592066423a8ac124462b341aa8aba91eb28e40ca84e9159123b620086ca91d3101436548cd85262c62456cb1905763e42455c5030a0a3dc42b9438f80a20e3a425c0e101b6276a405c0e314111e6e2fa8474816302c42818507212a1e6a3eec2f11cdd1e6e30e86151fc619e2364c3850165190609b8f568bef056c51043a58e361b7a1c6c5030a0a17e459143558632421a154c38701650a967bb80ac81630e941528491071a141458b84a9160e407452180b1009e014c5028aad14de04e406a82a9161e101429482050fba1ae41aa86ed14b603ec09142a98ce22c42058c2a5071a12a452182a90162288c0a684910c8203d453785f7027246b22fbc0b114460a941c684a914860aa453785f70b26160c3a6884b12fe10fc2238ad902f61b245734641807e160c747811d213219044bf45f7854a0e342548a43055202c4511814d007e164c28185830a12141c30a85f715ce38844bf843f2132111c210803101de02f407a81190116074c0fe8a9715b20bcc85845f7854a12440588a2302ee05ec5378a5b13ca04e404886fc855302c4511803f12e90a961c680b1144600fc2c986290b2a160c30a82a500a203fc0c581951d1e02a405b817b099e0aa2152c0b11446290c1aa8a5b054a05341d2ca6f09e62c2a1aac38d0162288c01f861d0c5604041a8815d03223a3c5028afb00a6342c4748aad06aa0c7440742a99c4225fa152c151074a0e340588a230b26165431585830c2a29bc152817b15ce0d6c71082a90bee425a389c04f1e7517de2fb85d28d930c5409c850506361c4c55683451c7a0bcc54b45f78a0a43645838315027201242798b0b162219c45878ad9080a084418d8aad1d7e38f481345d3827203ec811454b8dda1e6a154c0b1144600fc28280e301c203545848ac3140a43640278199160e38d457d9049161e0d2455685290d250a96537813901f60e344f2809101b60a940908f730ddd0a9606d831515b20c6c1528aad0e660aa2152c31506320a940cc8afa874b0584762438f81fe3a3a1c6cb0d09d229ba1a8c04f11590ade2828507228102c60588ad9021e08341048ac3061a2a5a058c3a515b2050415b8a4301ee02c44f2838d022a17dc1a8438d95b2140c28482f105ee0bd454b8ae704c6074a058c2b7148603dc02483a516122b640a085030a12037c1a8811505e20bdc54b901903a6405411f80b086a303dc0248b0915b2050401b85050a0e1b8c37486ed0d960ff480a8401160e0fdc2488125062a0c6c1a88aac856f0e945848ad9028200dc028838d0a961ba42e9838f140a011c3628ee9056e2a5c17b9055022a296c07a86c90a12141c01e9202856f0e9458485d3006e0e3456c8141071e281402386c51dd2152c37480510a12141c02082b705e2045407a80f90062296c04e86c9a15e279215bc10f061a2b0c0238ad9028200dc2818509062640640e98aad161e08fc15b438f874a2c242e9854b0dd20e340288ad9028200dc281850910162b0c4558a970082410c52d80f9022a0bc417a83132032074c5738aad161e08fc131838f13ca3ba436448ab8a961ba44058ac3074a2c242e9838d00a22b640a0803705ee415408a8a5b000e003c82186c5007a1c2c4f282450375202e56c810f061a2a5c82a818714b5152e1d285f70a951a8610a828f1d39152e1d28b09071a2b640a080370c3a1854365804d160e152c20b84190cf1152e01b83a516120e3456c81410d9601345928b06871b0ff42068401071a2c2a1d2ca6f074a296c07c8ad90a960bc4087862b0c2a0c3c0a081150dca1c0c18686a11585152e1d28a5b01f22b640a0854b022a1bac3a6871306891cde18a833e8d93024406e80ac8a970e9452d8ad90e26050408780370a061414284850705ee0bd454b8ae7061a074480c81d304c62b0c0448b0f047e279406e902d0a961b4a1d2ca6f15b2050408786c901c2036c06a8ac313ca2814186803d02f2013c0c79043143a2c3452183a51ead1b2656c81410d920692389c5030a0a07f4108820d161e2b0c2fc84230ae51b2656c87050cb22a5c38982f10d911c4e56c810f061a2b0c1068141006e140c28285090a0e40640e88b0f0112152e7ce854a8d932b640878659152e0c34561820d0e0a1d240a083448cb31c143a481410412) (ReplayFast.packedGroup 6 0x31040f680a5008e2e0c0258c37047e090c1238c2f167a39342d88f9083db011c5c1804b186e0a3c620827300b2016c02e828480af011c5c1804b186e0a6c62b828f188209cc02b8007000a016402d805f00ba07b471e8c2f04ba08fc1308c5104ce0ad4386872f05f21be45e48175182e0d240a9426186ee09760258c3703da38f4617804717060a3c62080a504ba091459e825f9ed2319427a8c2684bb07b40238b83009630dc14d80a50b021fe412e91d3100d0976025804d0a5d07b60258c37008e2e0c1478c41014a161c4108a4d149614dc63681ed21d216ac2d38e4d1f2230bc59e82450fea143412dcc5b08260f620f6c821009630dc29b8c6d008e2e0c293828f188209cc05285890b02001402e8a4d149607b42f08c6501d6105423883370b7216c459e8e4d117230ba0f6c27300b2017c02e80a785721ccc3b88556814b011c5c180a50196011c5c180a501d631940738b3d01d23104040804b186e208405381f303f23f4c0d885390a6e30bc1358c6d0c02091400487fc814f0e5c62b8047170602940758c6501d20204041804b186e208491381f50a7214dc4088c6d0c02002440b88b7070e3acc42b40a5808e2e0c0258c37104229340f680a4801300242f08c40814b033c0148027014a029c728913107e907b60238b83009630dc4108a4d14960a64147829b053a43446208c570b3a109c82983c718da096c12e860108c2105476683f30a76079c0f68f991022097c3f191ba84bf208412f88410fb60e141f8826110a5097e0238045009a116c2e5877b0fa61a5c32487d90116130c7af425d90420f1c21380450fbe220412e825f1bfe439c0f68811108a00c445b838510ae09860b682ed21e9097e023804b009a0fbc1ce88a3116e171c22f425d8fbe0f1c8298eeb07e607b47cc881107e2211445b8385033e05b442b425b9042177c2f08e4118c900260258c37008e2e0c5258a4d104209742ef804b186e011c5c1828f042a03a41698c4b04c22cf40238b83047e001402c805d1f02012c61b882100122934525825d047e097c12d8c51185e0bcc0dd425d851e412429c8efe82cf3eec08bc71120a9045629991cb1e0d0186030801301620f3c2c985950c56160c30a811702ea05ec5288e2114d60d6c08a816714ea10fc06c89f712c60d244668a6c82cf004c03081170a12140c08a8f5b02ea05ec2c186151c4202c41e7838b0e76059c26885030a0a14244dc819b0f663f220b3c5090a063d6c05883cf07161cec0bd85830c2a388428286a109a23f244dc411580c2045c0ba80130c5605ec3148593099e160c30a8e210c3a140c2828a6301ae03944fb8a75022a134408c8a7102ce0c4c80c83350ae229fc4aa41678b061854710859504d2297c40488e2822f004c2e48a10822b00f428485070e250186009806101ba298c08b838b247601840b3811484af162c2c192230bfd059e210806101ba004c0688a6308ea17ec542411780c2045606f801314e901864ea801380ca02c406d80d502ce01844f489cd07161a844f889d909a2279c1df85290026274408a89d301f6045c12b83ed0dee407a12bc4d113ce124424a89eb02af10840a684c4822f018406d801313a227a406a89cd02ce1a844ec838b13e213444f385290c56141430a89cf061a2774187899b13ae0bdc18d8918822b02c426889e7077e0d440c789cf13da125c84f87b88027036c030816713d20e2c4f880d5139a1a844ec84d113ce14a408a804f2086004a08ac0b10a06141402081151139004e03080db02ce03544e686a113b227a41c589f109a2279c29485950c5614144e9801313c20d6c34983490326278a08ac50d13ad004e009803f071e018406d816701aa273435089d913d20e2c4f884d113ce14a4058825713ae14341d6861d0b16165431585030a0a278c1ae8693032a033435482a91211004e06d806113a6059c06a89cd0d4227644f4838b13e213444f38529009e02c430e858b0b2a18ac281850502fa095c4eb850d002622740c98e8f13c60d743498195025a1aa4364894e8027018406d816701aa273435089d913ae06a405889e9139e03e426889e7077e016401d808d00261bfc0aa406182ce038c03080d101620f3c2818509007a3d6c08a880b04ba2a6c027809b0d422bb47478ab101ea11740ab8117071e064c1c68a2715fe1bac17c874d206a2b6a0abc5090a063d6c54d80b1079e164c2c19005144e40cc11f843f017d045e071811502ce02c428485031eb62a6c0ab850d163a0874405804f007a026c74780d10c5218ac08681170116109480d445d81c60454058850902ce140c7ad8a9b10161a84558804f007a026c74780f5079e097403087090e1e1ba41c68a471f5e0c6c56d438d95da00f41c78623144d055e08a80e302ce202c3508ab101620f3c12e8aed0a12140c7ad8a9b00c2018c31585050c2a2b6c18582f3125e413c3858747067e40d40ed8aff052623c208ac11502ce0e2c91d411581aa04542688a070162059c1c58a0b0a12140c7ad89f90a1a14141c689f502ae27ec294899b13fe0c6c4a7438d884202c406a811509a2281c1df81670716282c28485031eb627e4286803d01a201440a5808b042a27ec29482b70ed644ea15bc06500c61d9c2aa415793361e5208ac115009e00f404d815b1d1d045604d81670d420e2c28485031eb6))) (q (ReplayFast.packedGroup 6 0xfc020806d0f76216c11382a506d501b6419830d0066015c03b803d008201ec03682d3044201dc019805700f601b41698497061e211c324837f10b608bc439430f892e01dc019805700f601b4169830f11620a6c45085a1061a173485c885b044e1e9c30486990eb21eb43eb85e723ce112c443430f8712110a110c35f066901b61868221092e00fc0208d1b17c201b468a82f51a2501b602083af1a2e0e1c036430d806622c41868496844300cc458849704420c36155845c8443125c2e6803f0082088441987270f76211c42d8309044e0d7c1b74221806622c424b8057003201ec1ad8801053622842d0830d0442089c42d8367217240c40f988470b023a9c3e987990f1e434c1a888a70a8e4412186c03311620d6c400829b114216841ec803f00860c3c3d683510a1a0c32187c3d9092e17343e58ea7108e42e442d83870d320bcc187435b8372228431d835a86d70dac24b43d98066015c03b803d008201ec1ec82ab05a60ecc19ad1130669110e42383872172216a19ac0331162125c2e6803d00860a6c45083350b421eb42f3846110e616e422143d9806622c424b83d908bb0ab422f880087b300cc45884970b9a0cd43d683d9114218ec0208043228a148c2cf90f2866b00cc45884970b9a1f2c35e8ea712c2211c448833502620e5c1c392151d010f662d085e708c6221a036c36910b500ce1ec803300da00f4359845d0a7609141bc8b688a7701b401986b30a5f117402083791a49117601e80411e050c3e01f80411a420be4601403380660d7c7f3803306be00fc020830f061220ca187c03306be01b41b0845d10b500ce2ef8fcf00660c3a1bfc2d91edd00ce7e7837f10661f8424b806d044600fc01e8033008206e476f87210f0a38347a7840b0d6a2fa45ab8d21193e050410891b686ff471424b806d04460dae2e687270f76211c1b7885a80db01b401e80411fce1ed4400406d86d620042d6806c86d70dfc1be85a906be125c2e687e70d660dac3f48387044e0b643d38f6f0eae191439587a50fed149631c8e22892f015c238c8190d621a2c409445f86ee37f222ec03f007a057c0be422f807a010411783671e95116e1bb82d2871b191c1c644378ba2486a1c6c4d70d2d0c3660682f71b390a961af830880db1ad4036428585ae0aa20f6c4571ee901e631d852280af3aec02b885b0d621a2c4284057861a386c423872710661f841528033050a20040f6838d00ae0bec1ad88a080af1ad4458839500f601e403b807d00ae0a947638961114e22440f883f182620cba1c6c28510021c9c419839500f601e403b807d00ae1f8415280330c76478445088a705f63b1a0f6c28510020894393883305b218dc0f68395054a19fc1c686190c76478445088a722fa22441dd847b22320aac3908ede871b0a1440083951daa01f403c86570cee13141c6835b86b621ca1f7c7d30f1e46e21c6c6570cee1ddc393883300f601e403b807d00ae01044508573037238042528d3486eb12ac262430d850a0c341f7837510023f9c3fd437587e218cc27d838d054a192401f8041044a10dc419836103721e241ba848917c510de31c86b10d1a3a6c2da886c87e30c3c05286391d36227a1f7c30d06f222c41ecc6b5075301b42d58872873b18f433a430d861a0a141ce88010c721ac41d0c68d0b6a1fb21cec38d054a16fc347917710650e3601f804106110c36142835f054a0e341ce8801061a1fc21ced1a505490e362df91810fd90dd6400883305c645ec706435b8082010c2d8852486a316fc2f243359d66216a14dc04100860a6a182c03f00820c120f6c72710660d7c1d0885b06c207b4400430f8086228428e88b0861b16d401e80430856111a182c37506110aa627d8ef2854b38e470d88bc853718ec790428586ee07b2135c4d521f9096e1f38e768487023c06982a523a1015e02b808b048604c41d3801b04ca0fd412d426583e20cba12dc66302620e9c26984b90c5a1ca2121c0570116096c26983a9048621dc26d88608487015c045825b09a60ea412184d309b6438c43d425b84b6219212fcf4f06c21ea212dc4d321c6223a121c4d5111507b615d8dfc814b18fc2d74057809e014426983a7034500260258047104230dc5c180a500ae090c59e825f04b616ac2d88e4d03da30bc636825d188209143fe87f500121434632843718b50976074915c84b70294410825d0b4e096c0258c3704be029412e85a71c9a30bc1218b3d0fde21a4122850d188217c4636425d808e2e0c410825d18ca09860758e5884bb0974130825f04862cf402b80a5008e2e0c0258c37042e145461787ef048a310407482d284c3012c61b882103da097612e8c6c84bf02940258c37104216e42d685b303da31b412f841504ba319212fc0a50b5a16e40238b8304be3194075847084bf20840258c37014a16b42d981ed18da16e412ec00910dd090e02b804716322e0a0f6c217083214dc2b9405780ae097459e4057848608fc0f68057062a011c5c1804b186e0a3c620800700ba09146178ff505e20c146258fb117910976121823f008e2e0c12f80a4848707b405280471706097459e80e70136099412180be84bb011c5c1804b186e0a3c6208273000a017439841ed98a207b46134243809630dc02b81f10752029402685b9100e14bc3fc41ed809630dc0238b83051e) (q (ReplayFast.packedGroup 6 0x3ad4714823a84bf1cfc12f400d84f20032227cde908a6113c5d9422184423c0c2d7414f8256053a452c7b11d25228e0278f91013617fc1e68030914318f428286611fad227e27384f119f9227679b8ea68ed3013c38443eb877e1d8c3b48f9f07d522460d681cc911f084401b81411f391e6e077841b211d1dd6211879a8dab0ffc1df845121ba0fac3ba86d4878706ac1488053083e146472682550bfe0f0a445cfd3042e1fba443c5d9220d20be04291848d9b13ec16c86810c961b34176477f89fa192c25e847b07ce28ac3bf8e76905720ac4174881836607da43dcb91194e09e465c48778c9219143238948905f20bc46b487381d2022a437cc0317ba2f445f8876b179921b659a8b6505ee2d52435c0e9077521a60288053065d219e1f08e5c90cb014c10b808a90c304c414d485b835e074a429c6330a1d2146041808905a5212e231895e908f36ec1a48c92905f23141c488ce905720ac4174845807600e401a8b5290833fd40ea82c1054120e6016802f05dd20ce0ce91a7019d20c60448085098920be4698383119120ae1c38385118520a66918d9305ee3012413cb1903351ac647283790d62236a410c2e1039d20661cf8f3c8dd310bc37442ed8a923d3a0b6c2ed02da0d5a358c6b116b1205e0f982170ce9204e1bb817c9017021c79242a985b20aa2400c13903491ff62e285bf121d1fee122902e8ff3107c3fbc3c507b50416267810502391fd606d85d28fe703e490547f18a6e085c074828f0b6a04a40fc47ef9e8a0c2c17081f284ef09dc83447ed81ee40e23f4c43907ad1f9e06f90888fc703ec0aa44c980a606ac26447e18a0618ec31747df8d6a48ba3edc5b31f0d077601b813f01c21ae2006c2011f4a1b6c062800b001a07723ecc14d21191f5e1c38f548f8f18ec33a437f83e204c41bf47bb8b8a484a3d9c14720a11ea6109912e8f4b027c05f4797855a44223cac0f11ffe0f5423a4791817a444c7894789887202dc371477988520f323b5c31b0ba51d7e33387308e27168c389473b8ca219da39cc0ed05a51cc608190fe8e5f1d8439c45a9871216a2393ce1b11490b7e16f90f68e2700d401c918c8a4709ec2914711863644aa387c2f51f61095e0fc81fb011200bc1fa4015802a095a2fbc0150bed0e3e00a838e8e13005476b4163802a058a37fc01512e908ee00a823a8dd7005491146e9802a44fa30dc0150c351b8e00a918e85d3005417446c9802a3a62361c01522e91b0600a91288c87005432146bd802a393a264c01509911aa600a90ec862300541884169802a05a2350c0151c0505be00a816e8d33005471a447f802a11fa347c0151c1118fe00a8eee8c47005477e4609802a2b422e7c0150b9d180600a8ed28bff005474b45c9802a3a3a2dac0151c7d00c600a80308117005404545a983b616a22d7cb69048a34922d4ce7d1d2246a22b8c01508423b222b1c13b024114ee044843920c607241ef4443809a110a1b7c36f1fa509de18e827683a301340e8452f884622aa12fc22504bd14ae2c78796869f0d841a7452581f240e212ec28f04b9148e06a90448a4316fc48145178c7a3f7a24bc63d1f950c2e31e830a8013012400444818c7a3e2a0b2c5b102c908ce1198fda869f18d41a744718b0e455a22fc3c12125117629b8480889718f428b444381c623b21ecc2bb23dd0ea631c8e208743210c85a881486ff0e54197437589e233da1b7ce3d0ca6158415f8ff51c9a18f476c436b882e0dd20d4c1a902cd09de13b82011f490d9e31e8e6e803716ac21b86bb0a0a184c3c98feb00360a1c72585ee83a310140e8435b883a3e1219ac14105ee0cfa187c0db01c62dc2182c52b0ef2116214dc32f1e8e0cca13fc0db211109be01b8035165d08be101831b0686420c09341f58b46088c156824c83a300e47a940c984ce09b40d681d080fb05d4638407b802a022c10e867480ef005471a867480af05dc0cd40438b4e15a47c3404181b21144064403f863240da01ec2250d860c7a00dc5ab0ba211a42b185fc803316042c8826e802b1e441178057066a0d6c01f80190036005423840198082010c29190e50a41005601f801900f6015c19a822f06b63b2c0fa803d002900fe19a822f06b63b2c13f8019008601ec03e857305360c142c09138807b376c13e8d6680370cd4117835b1d960c3c00d835b045e09fc01e401b90d61524433401580ae005403b80cf003600fc0208b9d16fa0bdc5d4435b873e08ba01ec077007a010c03e830508ea3cba187c27f00ee01f423a830e866b1ab4117430f808600f413f844110d90c3615690ea860b19447f2403385ee325a00dc03310721ab413f8831006620e403b801b00fa0c14414839f1d9611d441383f3105e118c1f38de2860b00cc32d8838854b3f540dc8e2b0f8d09fe35a8e1b075108be70d8033117908866b98b630492346a052c22704fd01b631a8f40806701b4292806d00661ac431c822f074100ce24b803304420a94182806d014a06e4358852e860b20c415687e6854b00cc036822100ee015c03d82d3007a010418287e70d62346c5b1824905490c1603b803300ae01ec169806d007e01043588d1b17fa0bdc6b8422f86f201b2052c07700ae01ec16980a50082227c3f9882b055a1ac468d822f054b0de46b9422f807e00f412482f916650886182806d892e) (ReplayFast.packedGroup 6 0x2b2c098890903da29361bb8a4b9c36291e47182ad120d07b633881ed0fc700dc09f84e90fc5242614f8f0f1cf639c47368909005e436a522cb5f215e2e8a3f1cd7f1ada363c0268211080a3afa377c70124551b7637786f31dd21b748a982ad09250d5667c8c2506aa3372358c0970fc50ad610689e084871ac412182b50aa239d2521cbdd091e33aa2dbc5b7017a25fa520cb991eea2d423d7cbbd1eea2dda287c7af0a1d28de7438e8906a128be7fa8f0d066128a66818cbd0bc233da49bc9371989286e50d8a290bc228ba4e8c0e301aa2eda4a0c2191fea3c345ef475191da23e472a89410ea233146128cdd063228da3a8c0371caa23b447c89a9126e03dc51989d10bc20c6467884010ea128ce65a8355197d284e5198a7314260dac5404a3994ee29942f08a808fb707243ed4a3799da33144a08cf9080a28d601b8750945b3f0c2f348e58b42168c35842ef865e41d4177821f11c928ae0db81f48f8f1f1c33783730e611f1e1ce87c721fe289e01683da944b0ff475f444f889e48846f445eb8412080c68840bf817e17aa40cc13f0286300a26fc4df1031288e210844089bf137c2ef8e2d2461204e06a80db1659137e32888130d5a064435184df1f4617a60bc83b689bf1944356881303221a8c2c084df0bd128861bb81849433123c6bd4a158f8e285250bcccd18560c6c6574a1588820f6c1ce802d21fd28463f090da9027177c71692311025282e5a38f751715257e368827e9027257c35685df10260e7c3288e371c5a20c405e91e2902719443568e371c5a20c44af85df073e1a8c79787d91026478a05fc0e1017d09b62dc826c941304e40a18c4e921316048d848f9921223e2503c31d0636366a4e9cc5918720c5c627465d87321972342c9d30a891976342865c86fb18e41be8730940b123c6be495f89be0e7c35686510d4616042f4cf1112fd159e2b3808a85ff0bfc786400d82760032216cfe3140500ce72a895f128226a449b80330bd232d2054c42d0151280e2c18593087d27fe2c18593088d208679488210611043631586290219254e07f9190801b0c6c00648ed809223b246bc41d078a436a105c14b11ad081e4a982071a26082c6b749fd843a21ca4fdc1431ccd27e62c1859504d927de2c38f26924f16048b849119222249a121cb4f04862e5a4eac41707f11b560588fc913ee29d453886d513a927c61978ff513e127d62df900693e321a453c808a922b374c6d3831918cd216e48a8c3e8fc3216c83a87e093df00dc09f8ebe93db102c2028ddc8f931f2475f813f180127ae09f8143180127a61bb86090769279e098877c80672f4c0198cb093cb168c46e49e3a3661ac24f0c1431d79256e1bb83691fea216c197850312b5276e1bb83b4923b24744ed48ed809a23b2493c927178204ec5ea49dd809a012462e4953840e254a48ec0e11239276e48e80e501ba2d2a4ecc037007200d459849d789ea13a46f949d383660c9417749d199c2178466e49cf97ae123c67249cd939a365c62a831b1a9d27364e68c49062e30d24e6c319063a350a4e2c319063a32824dfc3190ba526ee2c491f68cbb197414d49b9812e031a086c10d0b911df6283877c935b10847d349a9983e178461449a181c2038c6c3490981c224224a0c94117ad266e18b8c1c91f323e44844911827e24424bac13913de06924b7c31917e5257e15585e1128224dc6148c9d18f2338418c87f292b741d431748f981ca23e24abc3771f21081e1078207041a255468f495392aa254a42dc85b03a61424317495583fa2efc45849538412084468c494980763afa4a0cbd30bc22f6a49bccb10bc2332a1b5c40506d516f649b8ccb0416326224cc5bd093124ee38581be926f08241088c9c9267014c10a808a925f13bc27b8d8a91a7084446940df81be038c5a8492b811e4182486c0e31219249e0a0813f026e3082439c04f10e524864908df7080a378a490c40f080237aa48ec91d01b6038c5b0491d968e037c65c45eb8bd62e2c0698b469233246448e80df01b22c9a48ecb4b01a62e4248cc0db01c6035459549159ad60c646ba4911828604e45e2490f809e039c045490d81aa2ee2484cf651ec22e92481cbf909ea2f4a47ec4f3229917ae06d80d5165107b65fd8b3316f607b45fb45e9863244aa2bac5eb0aea17a22cbc4f51b1116162c285970889236623188d891f3035c5c848f5887241ba2ddc5bb0f49104e02a8413011523c627a84f31bdd09de6088bdb17962fbc60480e504ed23b60238b80817f035c06e8b26804b009405f48e981ee0492402c03b214d031e40280c691cb008404548db809a23a246bc1070265234e2088e66919f177c23a48c982864082462c5b3113f18ec70f46d9827e398a1b5c049006e1ae437684c509221ee2194c32909d2139c53b432994fa13d458d4011913e139c1b58189032633bc63b8b9508a2025c83386db0db21d8c37d8329092200440aa432986d633bc07f814902661f641948ce91956416426284251a050dae0a4836a918718f4181862e917b096470b48b9809a012c65248b1916222e410782011a8d22e64588d39040a35ba458c2030422083469f48ab8356399217cc2f505f23472453c337017d186e0a5861a8e7f084489b4719851e16be10a81f288a735b46d285e11b5d08ee1ab8359047618842c887188477))))) (q (q (q (ReplayFast.packedGroup 6 0x456414ac5ab06d20ddc1b9827f0f26386c7728295062e386c33a863b1df626bc49689b31132225447182fb0f750c5e70d896a852b226c375427f9c3626da137d1590066068e70d89b4828325cc1c3891281e725cc4de8939107623aa019c3790065028e051844481cf118c4bd40a388524472019c033014613744bf40a38886039a046c16112fd015e06a85d2806700cc1d983ad00ae21ac22185df06ee09740468089082e109420e845b0cbe00cc1d99159088205ec05184f51485039e01983b301bd023601984430766015c046818f01bf037c67d84e91be9037e27384f51a090236019844307660eb402b837306ee023425484a70066013c06f8b1909861a3a051cde31abe028c6fb40df86ee00cc1d980df029a27f450a40df8bbe0974248891101ce037c437836b24561c0438186ed1dd20df2073ccfb04fe0c3c0d2408d8bbe0974435804f2332067c256814b095604c434789fd10e62c640678219011a07f42a1892121fe09bc4ec81a301ce2064666814117b9039e23389d901ce22e46668ce3195e341c18b80f281cf069427780e71b61068e6f18cfb13d601341878ebe80af068c25284a900660eb41d984430922015c0cd891102f224641d781a519f63b3c52041a3852a00cc1d681a2852b110c01983ad076612ac0d08179089e290427487ae85130a2414a859c894310842ef8ffc8887177c8ec8032887b014409781930c4510b670e849287b30efc1ff83ec875f1c0438186ed1dd20ebc857812317090ebe59b87b9167d0df63dc8c190fce2cfa1b5cbdd16a231ec1b58c2a82471c0438186ed1dd23df4091436b8f723b74844427f8e021c0c3768ee906d609fc60a87b9179d0dae5a08b3b06ab03ec80f433392be3982174c2e906650d4e37f897e866b168c3cb407d82f601f2194c37707b10c16104833483ff07fc7bc4137826e23a2177c41b0fd10a86214916a84ef15b43ed424380721c32117c5c70609056e34386c082b31a4c2a4896c81e739a42a8854d129d039e38187051dd21d24057886d0689028e29489b2806700cc07980e7014608bc0e8839b0066386c0ac80f30b6e056c523859683c7177c7d3415b948e3302073cff9163100ce079817b01e6056c4ab822f01e6056c073804f0986130404586710cda00cc05183af033e04c425184ab025e0ebc32a8b1906e60ddc1b48243040e26ec45181e30541081e19482068487163414e87e1043d08be07985df135900ce1bc80f3014605642ef8491093e129c25284a90cda244426084c30ce20ebc7d381d101ce2c644878fdd03fa0dcc1bb8f9113e208bc896910d137621045f382430066273a121c67109ea277412180e11d7e27b448a894c845f10f4117858d0b32286c51c82a1042613d45248add153a0bdc320422f86d20dcc0fe89110efa442c86d8e9f12b603d41178277136508be49b8355135208bc51985e1195909de13b89a101c2038c42d8c3f210e35aa13bc911034a1c0438287070dda407c1778277188630f42948c3284ef178413b8c61006e110a177cbc718ba31244478c66840f1df450840f381e6028c0ac837912fd07ce1b98e6e82b7028c17740f381e6081c2208585083a405c32a87c7083a405c33683730ebd03ce2ef846d040e1244051815906a60dcc87f802b01e60eec1cd8e6f0c620ddc2ef8fa103e607340ad88e3141248a2079c0a30bbe03cc17743538d0619541be8fe313fd0bbe1d781d084df18ec2b68674848728645fc4207814605fa0e8c19b09520682051c16101460eec0c8839b1c3607441bb8a4683a336440d7c4e9198106b66bc8c45063235c20adca471a8231141178d7081e703ac91840a381e6063470d8667098619c4260866d030e05dc051818f009e12440ad817902c227a41b981af040e128423f81ad11ae07420d6cff5035a22c448e897f1f460a8452383530fc61a245fa896f1785081e1b984b90652256c8808fef03a311044bf41af8bbe03cc0278fa10e1103ce0bb8161075e03ca0b1c955040d03ce07984a7095a068a079c66d098619c4260816302b605e40af80f303a2014409884a30bee022c1218373035e1a0c4bf41af82be279c0d7424382be05e42c2862f035e0dcc41c41d1898619c42608acb0922068c24f81d103db386c4bf41d186e603cc21684410b0a18bc1778053011607f448888f90ea2256c86d8839062a27840e841af80e6056c0ae85f7006218bc0d981af043d058e21084610bbe12447d092311f4e11b4037807f01a219b4338866703da134c83884e1093e12940c8891102c6090c1a9815b06e60ddc13743539222395465f8c1f17a60dac65b426f86a614840d287031dd2291436e8315145e09ba36ec82b0b46179c3d687cb1c361b7413789751476256a36ecead136d1a264ba89e118750d4e14f89091fea0c54137c97503a2310c10889e0848719b425289110322199c33884910bee0dcc1bb83531caa09bc5098e571e1a292c72a88ed04e6381c484851f062a090c34481271672091460d46898dea1d341a18b490dba2e321a9ca4f053e24247fa8315056a07460d289750e0e311c62681d11859058e344835302c6395a0f6c5df08da10847d38fa103da0ebc33386710cda068c5658131121229345054a4f86f2291a505cb8b197a32dc22b8a0a83db177c91886670ce219b423680d108423e9c7d083af0346) (q (ReplayFast.packedGroup 6 0xcc05f84c706ea08cc2248180846702fc019818105d6254a079c0d505ea479205fc0330306131c1ba80ef017e026c41940bf8066131c0ce409581e608cc27a84f1172609e46544033898e0dd422d8033012a0a840c284311316238c05f824707a63ffc2a644318542131c1ba845b088a00cc04a898b017e0024471824707a617ec7ff8ffd07fa106c30284f3091633a21e9cd8b09e632f2150c4c706ea129c21c8175012a262c1508bd9091e33a2150c4e909e618a205fcb4d09e62dca019c095086200cc04a82a1017a061405f84c707a611264a981491cde1a6489e43d3888a0ec40788f2d22a902fe05e8185020216e47968eb113ee249c1338231045a111c1da8031083606440c6839707a60f0405f8fd322ca262c7d08449116215041788469136613cc90e44699b56232467e42a188da00ce04a8431059616b4253846b08d202f463481850f6a27dc118822d0202111c0188f07078a0a8401944c7812a138a253c09512fd12661c387cc8863138c1ba44279cc21b4481743ef8836111a079c8fd01e632e2144c79508d908ce43d88fd09e6356c13c8bb481e713c465d409f87de479a04ace1b051214a42c98161030606041ba8687012a47bc1cd82c306520b0404f866b0cca040c079842b1c3202dc2418031046616c42b5905b0d1e05240cd42339c3218b423c842b0a8e0aac26982330ff2162c32f843f0aca167c21389f50bca1eb43e5849910ee1a5a213c9831392131c76340f39f22385c0cd84310292041404585c70ad6435a04fcfc70a9a38647c8819a812b05841448593030606041ba84d3094e1a8458c809f07020e5c0cb80951e3e386405d8fc70a8e03cc2b5855d0ada022c08d864d0bea1f4c3cc878f084e16342d183351d262402079c5471c32187c23c8f1f08561fe421f910d0b3e03cc2e3811b111606dc83c85450a56272424cc99d138226ac3018499138d14ae2fa87d3112e1e3c2638e9310a6264a263c7d30f32109e4c189990f82269a079c1050c9a021c76888ed01e6479c3e9878f06a23a4c4f1892511be259444282fa813f2c640cd83b501fe0524076854d043a0b4c12c85c7023902560b082890a52164c0c1818106ea134c25386a1070202542db86650aba169404f8427098e1ba42cd864c813f17742a386870a56171c28a809e8a57177434381050c9a01fc2fa87a50fa6167c3c7852b130d16962ee85b30b4a173a2dbc593012a18ec0b08fc70cf2133c32985a59312109c2cdc987236a16da04ac2890b2602547e38547070226241ba84d30b36443c4c3459b930e479c3e9878f0a573a4c4bc4095851214a40b081830b2606043508687099e163c04a85bb01060204725852b0cd619942b981030dd2188a295c4cf0b1e14a434391330d0617cc342409582c2133c2cd8587051214a41d885930d0e169413483130a561a1404a86828a57194c2954685930e26142a489808467041411990008c471a142f9429b8cae0a6a04ac6650c45024e04a80930f3d1a2631e8fd68d0723c467c84f119fd188e335821b1f190a262c9862302c238642428183016e120c018843b0176060421590f10d0e1a0c1de83b705122144417865f02391a0e0c180bb1c32187c30b87750cf1197e170811b0616086404546299826123c6ef4033a2ca046c01946238b2611b2063c0d5018d18166d58cfd1bf2377c5b98211028600ec8db4603897a26aa0a3c14711a517d63fe869c8b27164c35a85288b271ad42c945c786163f4431686e9099d027e2ce809f23f516de4be89850e8625e22d2cf090d51164e33d85f50bf20ef22c6c8c711a22274473458b9e8a393477842a98d020aa2272c161099d12e6899830a86eb13941ba445b8972116a253c4a709e613d46df4585845a00c22a6ce6f0c7a39ac4a945299be234042788cfa86eb15341ba8cfc888b111429444e589ca13a42738cf48a9b13cc27a8dec8a8703544dc45299a0a13cc6fd44b989ca13a466a44a799aa13c4669445b99ae13cc6e1444589ca13a468044298ade10a221ec9171dda25da1d7c0b1079e02f44ff42a5883a288a14ac0b108160ffc58a426f8262079419740159c360052019c1c701150056019859321660a9422a84c10caa130c01982a5002a12a44bf86b5202e27fc84c844502f605e40868295075a460a00ac6b5098200cc80b858b0c52160c2618655242e09bc2fb80150c060ebc80584d1077610f425c4445817627fa221c759217909be1d684870c0100ce1b4826f00660ecc32d40339c3600cc13784c309820eb430084870283137444d40339c3609bc1d9826f0886137486384c3098200cc1d6868f139205044cc84d91bb1110e01989b4888319fc3228ea11d8d10a62d585690dd611ac05d80a2875f16ac23580bb1e5e180a137c26f06d71ab432d42ff9c261f5a137ce1b04de1ad4152c03322b226d2137c2ff04de386c1b9837706d2475c302866f098219541b583bb070219544b188dd1302248c2d282a486d7475c309860506d20dcc2d586030b1e10fc3fc83db0c621df217fc36b0d220ebc1b5846d0c260ddc1b98e1b0caa130404080ef05fe075446e81ed228e21141b483731c36258c4918e1b1302386c43a897905f6136477d85a50caa0a943dd866f130a468c21b84a513210ebe1b5837d9c36262217fc0430c76147417f8f1686d7130c32a826f08d6) (ReplayFast.packedGroup 6 0x183c5d38cc1033217ea307ccc10c1e321c1dd81910bf5187637d86aa8c1f33040d78c45027203540d287010df21ac22f7c30104d10fde18d81ad82723d9a0bcc419059a14dc1fb41238776048c6c685ef190e064466084ed1b21048e2f78c8702462d8c0bc83bc824706b46b888310956311409d81ad106212ac62284911982036c0918e608bdf33046b881430bde0ccc5b145ef8c2a35c430e8c450bde2ff44188491002a183c320461d8c2a06b425588308c2b36342798cc08b2f1d34178833e835b06b40d7ccc109d213cc2cb8d9120e236320d6cd81198217ec6b88c45027606b464381af174e06641dd41af988a1a946228491092a20c46c641ad998235c40fe81af1b22063c0c88ba7035a03544f0460f85ea35ca2fec42310c917ee2748d908bef433c25182688bdf05ec1de45db89ee36aa2e7c4ef09da368a2e4cb7716a213b45ba45c5823a06022cec01520ed16562ed86a28b0b38f40d58e710a79160e13d88368a5f2e8418d8b848a0f0854283452b92d6238c1b0892c871f19541c7447d88fa1ba474645099c3625f2253c4fd0c96129c3e041c185c20702283cfd30fdd0e961d284928a0b08c42c245038f06096a0e0c1c1061513464a98f2888870da48fc443586ee249a117c64b045d004e00985ce83ab004c0ea43eb802617f21e7c01311850f0e0098688877f004c45343af80260f0a1d4c0130e610e9e009843484ab004c12a438f802644921c5c0131dfd0d4e009905a867b004c7db4337802617ba183c0131e8504260098108860b004c33442b580260c1a14ac013066d040e009810284df004c2ce4269802618ba10fc3bf07d9074e2df85c51385073e88b830482df186429541638b9a110a0abc3a704dd043631a86cc8167083419e40b181c20ad2030c6ad0cb9011620583ea802f08243f940138a5e005c059816300de055c00b862b021a0184185881f047e140c2848f5b0a5e02cc338816300a605bc02a8295008a014402780130da9018600b852f016619c40b1805302de0154028860f1eda018414a816f0c1e299c3118a5e80c3015414a80b10076011402880611d7d058e29780b3002e058c37f810d0b060ea405883cf140625fa0b7c16f04220814552416f95be080c55a416381e2055e2fd92308167043400b85030a1218ac059830b1eb616544118971103d02ce059852f003e43fc00b8f6d0c3a185433a838b0166043405883cf143a280c41240b3802e187430a86750716043405883cf1406160c30a868d06a5005e086862b02de005c794830b01620f3c2818509075e426408c81cf00e6172200bc16f0a0614240e980b1079e05bc4ff850702ea3b1408685830752165413488e30cca141c0b780b1079e280c4ff80ef0a5e160c0869099071e055c33881751d8a18540b183a90a0a43fc4d98017043e075c1da86ad070202cc751840b09a1141e0b785030a12141c0e9c3af03a5141e0868583075228740c088350bed134600984d1203905be0868583075214bc0ab867101620f3c315850902de141c185863f1e7e01cc1a9463f93f205d4762897e8a0f05bc2c1810d075246241a9416f8b0604341d4862b0a063ca40b78d0d06a505be086858307521654284850704d218fc0c0806f02de25fa332c80914bd055e1de810d82ae0432009c0130c1e1992086c6830a5e19ac2108015243e13140a586850d5e04341a946858a5e00543358421098a052c90f8e2d021a4172341c68302af14bc00a81570cd51a0e297866b0842005490f84c502961a0c086c0b1079e27fc0bc909902191a0e2978015243e160c78883528cd714bc05883cf1406005470d921f06a514be91d852f202119964a480b08a5f3dc47d0852e8a9b3b842a68ef88cbf01d4037847684870914121462988224352311ca6114620184058803b203a1b1c38d8fc903fd183e3078a67027628c2307c139028628f2302cdd509ee375a2e7c5ed23bd0c664e983190b9d180e09d8143185517f631e862105ba3ee22faccc30636328a2f9cd53140e31620eac8910ea607522eec12b0335175610482111a6d173e18e8d4881a7204c0698b50859b14dc16645bb81d639022dbc4eb1975169612281bc8b3710342038ce683f707ec0fc80270102033a2c9c0370076302a261c4c30982022a2b3c55d113d15962b285668b1f266c610458d9326118c4de42f985f22f941798bfe88ff086c0e6422d845a11fa298c5310bb903262dc80c884b7192c12d458b9d0615dc452425184a220ea221c387088646fa1eac63b0ad60f522c3c63b0ad6231420e86788a1f168428743f7805e0fda12fc64f050909461c0825e8447168c156822304a1110627e84408a9b3b8c21e454583964892154c47b055115061c48a368a57188433b422f87ce08ba278c5d5058a131e35a907c894f11ec30744998ca618ec7ec446d8c9e0b6c3de42ff870e0bfc3d3446b8fae06ce709849881af06cc40b400d81ae0032234c5870b1e17f222dc63d1e52112631086748863185c30f867485d321a417440d39026034c5cc407f810e01fa11bc091012e2cb2054c23701510f4e026804717610dd616e8f2885431ac47f48f62806700cc15086150b06388477384e314f613cc58f42a18dfe00ca0cec1a1033a0e5c4a9424784b20ed2119c16109c500ce70d803280ff01fc23a40bf81aa03dc17a907a8067))) (q (ReplayFast.packedGroup 6 0x134201836515d603941a08ae5078a3e3c7a28a911cde00e450f82f71ff50d9615e8aef080601342828a6901c20d045729111078a3e3c21c8a911c2a277a0eec10b157a098c56982bd15de0c5428284ff09fa12442578ae9009a100c1f687730eda1d3472382f11cde287c0ee8a68821704c41318ad3065a0c9c18a89cb0a0213ec08581cf84d20f0c2258e6f1522287c17b81cf037d042e19683271396185c08583af06ca0f2e574841908b90ebe1d78aeb01c629a21d7c0d1025217f21b2c2bd15de100c026826315a614144e5850109f60d0457283af1e8a2a447378039143e1b1417b893a86830af4577804d062a1414823874b091a0d043ee8a1e84c72b4c19382bd15de272c1318209041a042c5488abd03560a4409882290f8605241b2422984aa08a41e5436581160c4e57584f714d10af64e5814b06ca13ac2b88aa715a60dd413182110412083430b810b15e62a4455e842510ca0c4c7fa81ab075e0af428a856721f115c6275820315a513ae1b28a1f006e052c18a85050a0213f42b88aa7009607843678a69026213ac50080d51f261ae2275c13114d2052c0ca8af109de13aa2b8c57114d101ae2558ae9009a14142a0840500d515c60a5856515a60c544f0456581c603845758abd042a09f2131c9cb040608441048aa715e62a44193832d04c5150627f84fd092212ac574840507d90d962a0836514d11506569814b139607f4101821104122a9c5798a91065a39bc21283cf00aa128c71643659cde2b4c0a583150a0a272c28084fd05e20d9436781e1154e0cb41e184a3067e1d2438281a501c613ae27584c486cb0bc4569831506ca1416534814315a513ae2108aea8793191400f433991423e64700833907924242270ce1b117d1376156854089873ccc34944378caa10da243ce1b11f506ce0d9846a88fb184485b44779ba213d466f40238046331c66284eb1991040e081811c886f058421b433982620ce223ac2d1046d11c60a5827c88d717348f6444f86c20bfa183c2db069908b60308306803b00741164437803a11f2214c01d0a090eae00e8564874300742614033803a00ca1bcc01d0b8d0c7600e8428862300744f442a7803a1e2213ec01d0ae101ee00e807a80ef007403b4237803a1baa0b2c01d02c908c600e86e2845300742384169803a1b220adc01d0d85050600e815a826f007432140fd803a0c42063c01d02d1025600e86a08117007434c4075803a3812039c01d0d1d01c600e860880df00743004061803a17fa018c01d0061015600e808a80a724bc6c1405180a227142fa40518b1e308a027c92f1b09008e2e785db1b49008665e82311971007e2df8a2c803b013c70d801d003e008c037805500ea11d435a921f004212f46f3404f9c36224c011c023218e226c00e806f00ea013a011c01d00de01d426e847511361acc011404f8c720de474d918708ed008e00e868b0c720de474d865e803f01bc02a8075003d00863118888803f10dc23a401d812a014400f801d0042008c027887e80a30144027c0710cba18fc030807309a6013c09b80550c5e3c144868139034a1c0436b86ed00a619041cb839b018e0c6c31540c78272069438086ed0ba625d4090884f107e203c32380fd08d5014e18e82a720d50146038806100e6134c027813700a222342df862f10aa014c8c18151018e21a442140c7870a11cc62c8ce3045204e406340538c5e2154027813700a601441cb839b1086205411b8a171412150a039c06f00aa00740278051089e22343178855090e20cc1cb839b02a20e82030c09500e2014c2eb806100e6050435383ab10fa205442181db073e354a0a0c88300c2138426f805500a221e41cf86051d6d01ce038806100aa013c09b839f0c81018631780611c362172030c1410bae01440398e1b103a0e0c030884882830e043288594812b025470d8888812b01c431f804f026e01540a0864104fa025470d881c8cbb013c09b805500a225a463146419baa11446e7414188aa0504446839b00e218fc02a8437072e297231fc04f026e01540298d5908a2357a315cda908a236820a0c07100aa013c0a0844f11121a2c43141418d2a3f3c0a0409580a6013c8b940719c3618ac44d807100a6013c03a84dd02c213148c183b10736025440e41419182015421b88a909a618fc0a088928c7f3b1c3e88781097a096c444462f8726057c8c1462b9c36470444d462387ce22a230ac5b1228517062e08e948c1f16c444f460d8306466c0c245b786e63d12118c4ef0b6d026604c8154845b16e41378231045917ee4b9893906c223aa1b3c6370c19098e2258268846f0b6c324846a815302dc05441cd8a321fe41e741379756014c0288b850a5e0d9c0e68237026e2dfa11bc1cd06ce014c028852f1742080c5c2813b0bf605d45cc8b891f2a0d520e6c02100e60bc411b8b9f039a17ec1318259077917ee5cc836700a601442978b85102625d211bc36700a22e1409d82f705e62dfc5d6817b02ee2e2411b86fc86cf01545d98051170a12545dd807500e23e0a09bcf59026d09c600a8e2c82fb0d9c0be41af85ea09c43f64045808a1b6a091c6150c1e2e9c66081231b1213bc6c881991af2063c64380e3035e31144df8d70824733040d78c450c1e2e9c0918769029a2ff46b885fb1af200fc3768701245a2d8c3cd8a048bf7) (q (ReplayFast.packedGroup 6 0x2a2c0238db5007e1bb438088011cc2034407180e101aa2da46e08d73175a096404e829705160efa023c2730286011c6a6831b04063e94382880101aa06345d6404784e63fd4146823f0166048a020c0490a0213fc3588097229d00de1a980ce801b00340c2806915ca1e6c048400d80d22b94048841b0a0213ec03a814d021600344ef843901de041c17783df00aa2a44016906321fe08fc79c81bd1ef60392006c06915ca01d40a680910836010451f850509f603740068abd01e2022c13e89330432011c5698af3154e2a4438a871b080a0c6c38586f515d2413c22f82f10922047407a8124801b03740348ae500ea02440068af3080a2ba41e080a100d62bc2006c10b00ea05340348ae50122106c28084fb006e1b7c006805501ca086c38a8a910e16169201bc0dd00ca010451f8a69006e1c04400400d80ea042c048800d15d203ac500806915ca053420d89cb2102124c22b827304f609e45788ae1154e1f6407c8671093e0c14337832501ad00de048806915ca106c08580750e3603940758a01011e00dc0208a3f0092272c28084ff0dae1adc24980f504e609e487f8aa704c6222a06ec10b00ea00dc0348ae50122010451f80490a0a13fc27e81170eda1b3c0238abd01ba1b1c3b381b115e6003457483ed09221f620d8c10b09fa13ec2aa404780ea05340348ae50122106c0208a3f09fa03c413e89330432011a08bc10b006e010451f80490a0a1ae406d8a68821701d40a6809103fa09f40e78abc80eb01d457741098202060a01bc06915ca024401b8a1f00722a4401a89df020e10e427e8727083612641ef410781de106c0a6853b00a9024653484f515d501a627f84fb012201a4577840907a1031609e86f7018901a6034848f143d01a627f84fb012201a4579840b07a103e632a84c480d313ec27f809107a201a420383ff15d62ba4006c00d140203ac3ba8af6801b05340458abd084a010451f80f910ca2b4c0068aa681f3140427e80ef13be03e45538279074a077a07cc0ef13be010451f85050a6e426c4ea802f0922412c166831504e610b409340e5808228fc28084fd029a219456990a9154d024653487650dda010451f807515de123c50f814d01ca15940488aa714ae0fdc56940e594d21d743818041100228fa062c49507b1024606d817513bd01d62798a68808f2a9c56981ff152101060208ae50076140427f8a6900ea287c0488af1032a062c5008a57008e035404b80f90d6e1bba048c09114d2042c4e584ed15de2bdc0a5833d02650246534804115ca042c27f84fd09f61244097809115e213b45778a0d15d20ffc10f876f0eba0f42048c075143e010457284a903b901d6534804115ca042c27e8953092201ac57884a9032a065c0c584b115de28045708a5715d2102406a8097043e1d8c36d90450a4641ac1398abd154e141c737406b89d229a2020c04115de01d4189404180ea2bac0858a690082295c0488a1f12a612a4084404180ea2bac0358abd021613fc0c581070312082c0c38af1141a2b842488a0115d209ec1f486e10081024601b8a69083a052c0358abd00ea2bac0728505018a001404b80911402277c48781fd1d7e10041ad8ae8818b29a403a8aeb018a28040ca810989de2bc2062c07515d601ac55e850509de160c578819715c101d653480c515de052c08589cb021201d40994109818a2bbc25484e915e1031620d8117018a00dc01a8a1f13be05240778054818b0314579841100d62af41078a6904020422062ca6900d62af408589cb037e031455381b115d2073410081cf841a2b4a0e6c9cb09fa00dc01c8727039e287c5488535005e073484e4201809a0384085850509fe13f436586b90e0e1db41f6849112a648ac50f41cf807200d454888f513bd06c61e08fab0a2606c2062c201018906fe0df8a688363412c29b81b11d9a09ba08bc06b157a29a4040808503fa045c57985fd154e03140dfc40302132ba41e08f7f0211045e070850515a6073c3b89068818b038428280c514020654084c4ed15e10316025850109fa09e40ef86cf0e2e1ae436d8001018901ae0358a6880eb0cf457b406b80d62b4c085807512a6287c2798aef08e2082c0fe821914ae045c548407580d601d42798aee80eb052c238808b03fa086457982b7152101ae5348aeb00d613dc577406b94d22b4c575810b1396052c20e806b15e608744fe8075140203b44ef81bf021204ca0dfc4ff092212a42558af115d224ac37083e880d7052c071810b0a0a140427f8211081e06fc548821900aa21cc0768a0113be011c01a8fad011e01ac35b80f5026506fe108810b007201ac105895314ae287c08bc117037d0ade01c84fd09f6150403582b70ee507762468aee82170af457781dd143e042c2468ae482172b4c0858aa704060c5428084fd03c21c5438581dd143e06fc5488375057a2bbc38e8761039e2bcc20f8519213a00bc1ed41bf8a0213ec17b81be83bb0af45778ad3062a140427e810b154e080c0f0871d0ec2073c57989cb03ba2b941318e6e864f087403a42639e8a195c0e641dd857a122c57741cf89fa13ec10884110aa9042e56982bd15de0c5428284fd09f6042c5798211082215543b0874f0685042e569832d064e0c544e5850109f6098c0e7832d064e272c30b81dd0796042c55e826315a60af457783150a0a) (ReplayFast.packedGroup 6 0x9c600983b30cb60ddc1d68ecb1c7220bc428854d043a15cc169863b04e21cea1d3c3a71c2d1536262867a828f333468081471a0d067e095819e81bf0ecc222801323b2037a1b0c45505de0d841b8454b8cfe191c7508960813f136404f452b844a14aa2a0c16f084a03720ffc16121e2060c1bc81ff1179109e07181a50e063ba4857440b8492109a0c7c40b031d14ee2db8e4d0a6b0b745ef4321a0e60c8211dc4fb047514be2b38f071cb914ae1c2920f0af1148e1c9816d02be0b7c2e241258726057c8b6812484df18ec137451b8026131a28cc6b50f2514568ca82308053254c7948029029644ca172c2e506ad05de3ec817684fb053413e4513809e0f3c17782c50b520b8a083ce1b020d028670d80a08a1b386c2fd45059c3614aa0e9ce1b03a5140e70d858c81af386c06b41599c360562280ce1b13c913fe70d89e289d7386c32644e99c3647c2273ce1b233d139670d910e89a3386c4d244cf9c363b92258ce1b1c65129670d8ef4893f386c77b449d9c3622ba24cce1b1381125670d88ba8927386c40d448b9c3621d223ece1b127d11de70d894c88eb386c4a544719c36241a236ce1b11e511a670d890488bf386c4b2445d9c36263222dce1b1249115670d89668897386c48f44499c36216221fce1b133d10f670d89b28877386c49c44399c3623da219ce1b128910b670d895c8847386c480441f9c36245a20cce1b1355100e70d897687ff386c4e343ef9c36269a1f6ce1b12b10fae70d89bc87d3386c4cc43db9c36244a1ecce1b13390f4670d89c8879f386c47743cd9c36200a1e5ce1b0ffd0f1670d89728787386c4c743bf9c3622ca1d7ce1b12350e9670d893c86e3386c49443659c3624b21adce1b11950d5670d893486a7386c4bc43419c3623fa19ece1b12850ce670d8922863b386c4b143199c362612189ce1b10e10c1670d88dc85f3386c46342f79c36238a177ce1b11c10b8e70d88de859b386c46a42c59c36239a15ece1b11d50ade70d89ae856b386c485429b9c36260213dce1b126109e670d89a280a7386c71989aa809f386c46840218042013c276805284df126487c4267809a012424e426386ce1ec2123c657011202142b686790b3a131211ec5031cf908ee23d8633016508de26a877e813f118c04f42338c8a0bb45f58eb884430e141718e130f0d057616c857a8153057406680a8843f0b7433083952235086e12c8738841b0e5c30342018302060c737915083ff057488a4137892e04da0fec14d00e1077e8f481ba83bb10ec21980bd06a60b4a0e7c5f91f9906fe4e88cf701b22e5207fc0ff037d073631e85ee837f17dc4a9413f827e152c81b417782ee00ca027c04f197900a601484d0837b386c4a841b1829a00ca03fc5df00fd063e2868558829f0b9c8b7412582be060a091c6531c79045e23b84e709d23372028c05109ea2732087c0730769042e0968030820f14244bc8989128623fc2d4898481f30b641b340f58d6a004c31840ef89060f32009c4550025039607b870e81bb186422440d78a9a10f2048c0bd012100fe1b8803e81671a04236408d9e6208ea03ac2dd06710076312801c80df084c2c240298c4e0faa012c52f1755004e35a82cb1c3600a405983b7002618340128393232614ac016402585a20b2c0a690ff00ea0092009c6b501660b3c01480130596386c31e80d7029a1f64037847500ea147433a8fd121ae02340c140d7904215a422d40b38052004c05982cb05a2035c06e814b00ea009409940dd8d6a0b1406b83ad0bd2209a03ac5ab059e1ad40378075083a443480440d78052004c05980d702fe082c1d682c50466473a06bc0290d6a0b3c0098e1b029a1f6423a8075086211a40bb817b209a133c4bf40298d6a19ec2fc852880270b3c16883a10d6a19ec11b8013076e00a40bb814e80531ad400982d1059e0e84162867b0be208dc2f6861307161772009c2d1059e0e8435a867b046e004c095867c80270b4416783a10d6a19ec11b90c50026065c3d54013859e0b441d086b50cf6184c16290bb0ade05bc16583f51dd600a4017801321ee08f2059c397059e0b1416880b3046e1584094829a8167386c35a83b7059e486433d843108fa052c00a827d098a11a420e84e512fe16ac21f40a191a224fc1b0891a81370e8483b40918b7201841f78f1280eb022c13e867a80d70c642f9406985f220a2023c0bd04ce1e448a5841b00e100fe1238f44806f195400a8676805b00dc0168180806f336c01b8d9500d2314c0168c0701ee41ec4008a8b007e1c043769037062a0c6c7e98d4c805b336c01684f31b8900b60a68cdb09ea370421080f900ea131424f80371b2a00b46928039041201ac5b481830c1a063c31e8077008d01ae03a814d084213142528dbd092201a46298cdb027205d40778c8d06aa1bcc46d86911f4e0c746e4402d9b2a2be4210814d00d2314c66d813900920f3c87f83a90c1a00b415a851b01de37246db806b100901d603a8cda80d3336c034807589d2371a01bc0db006e2da2035c1fd042201542118dc880d3065c1db4047975a336c6ca808f0156048c106814301c2069441b87030e0a09cc13c8ee90e923534056823f04423fd47e982f10e6d00de07080d51ae62eb445680d5175a026c0708d7301c637040688af9086610ec01b403f821e36540a18af905e2)))) (q (q (ReplayFast.packedGroup 6 0x1d66668b6701b61c0c7748075047e092441788511a42086443990af175501d681680ad1916023c0c68baa80bb086410d405b876246f407680132462016607683b1039e19ea026cebf16320c3a011c3bb002a0eda010c463045e162c3e04009876e09c43184007885209b2002c075001201640268187032600140038021014e008c178805b12a6017485084af09662c840e6808280bb00140048007009a01640c3802100ea064c053802305e2016c31e8b131bca03fc180808280b7016c8508c9323ca303a02dcc9523ca304a011c0a7004601d40048005000e0084139805900b601740d282a3047e3fd405880cd214234c460986591b5503360268c0f1a5619646cf40b19cde0022053c4f30041020e14783b4804701d40048005051e001c010804d1afe42842798d8a80430024003804d19de01d4002828f197a09cc0c9818700b2017c02e8021010e02140cf8e431ca6149c68180a7000e00240108085009a33bc03a80870326061c0cf8e43000a0a6453e83f3078e39447298149051e0a7413985df1452098414a85b90b6239340734021800e01346778075000a0a3c65e80cb04e6016402f805d004217f420a8d0300aa084c08a8c9b19d2008c2ef85ba8047016402e8022804332f4139802103ce085c10985331a0628a464d8ce900470ae4397818e804332f42da84131a0628a467482b90e661dc42ab818f0a4e38f464d4007800a032c03a828f04e6002402c805b009a0c54094813103ca07c40038cef197a33242da90d914521442003c00900ea001414781f103ca04c409480cb04e6001c2da90d9062a016402d805d034a1c1c39a802113c235b2010c05900ba0ae40588452800f001c004819300ea001414781eb025a0c54066829d053209cc0c3804d1626324c6e68d7f044208b414a82311c9a05bc0dc817b108d001e0048187000e32240de8b64800f0c5402c805d13c100160048021030e064c58c80cf00ea07ec4088fd3000a016402d81a50e063ba40038b43191e31f40568163048a08e438c8c84800f016402d81a50e063ba438086f9000e00140a9834702c62dac693840b0ff636cc06f8d768043033c58c8009030e01d402d804d026200841fd87a92092324c5b68d2b1afe398436887fa8043002418a80cf0326016402e802113c23662010c07503d200241968315019e064c0c3804d0042324c0b7884706ee0dcc5178e6f03710086067802101d6020c00481310252131418a805900ba27840114021801201d40bc81e90252033c30d8055082a008c01080b1862a02c20bcc13102f207a458c818701d2186c06f817d1cd5033e58c8009030e01d402c804d19de31dc5a681ef042a03a43f880cf0c36340c664802719fa1c6418a8fbd0e8e3ba484441ef801201d40268cef0326337c58c8b4d030e32f40f782571fa6204464d8163048a38a43f288070712013a0f7c00900ea0134677819319be2c645a68131076a3c1c0bc83fb06ee14e40f4881103de0da42498cbd03e6201c12282ad193622dc72685a71e7d07ce65e83870fd609141568c9b10ae131c7264075809632ac025807516322d6c004805900b6061c640895f034901d6026804b1aae2acc0048059030e3204655826503e60bc48f28bed12a601d44ea90d9048635820f9c04d0096355c1328f070012064c6a88cab030e32040b783491a96037c69e827903e6428433089d483e7012c6aa80091ac207cc2468bec84f3012c1398009030e32040c98d51195605bc1a48d4b00b2016c0d287070e6a351413283770e061b940268d5700ba0a8c15c8279212200bc145847f1a1d0a2e122905516b605ec5f642799aca17846ae91a121b109960258009009a355c2558d6109e632aa121c4f71ab9088602d805d1f2208fc15141bd80b60cca0dccc931b3e303c00b8d2a82df016402d861d1cbd058e4068163107a0e1c4264163901a0e241c1885e81cf016402d805f169a32f47078243193502de1c986b500260ee203dcdb109de3332035c499079e06e41d240158026005201bc66310c1005606f84d307660eb4155806b01ce16fc1bb836906e601ec00a80370cf605bc31d85470e5223941a887ad0f961a5c32481bd009e11f412883ae80f70eb41d980df04e201ac073837706e60da41af84d30556138c03d8501016e151c0b1801f03ab118c1a941638c16192432384d108aa058c27440b78b7e0d443d887ad0f0a1f2c34b864709a20dc41778f0b1e9e09e203dc1610d0e471c21586170c5a187c2428483218a10c44188e2d07521094169807b02fe38c405b819b00620974145829703aa06d2073c06b01be134c11083b31e9a0f1424e83bf0cfe0eb41af837706e60af421d82d902c60f6c16180e713063b1c3e882fb07d618ec01b836707dd088606f84d307da0d7c1bb8369057a08841e240e78cae3e6413291e11c620eaa035c3b300d63c2c1b980e706ee09c4155835f09320f3c1d282250c6a0b640dc8edf0e421e1439e8e0d091e0bf2073c27106d2100a035c27107a209c403585a306ee0f3a035c27105560bb42e0806b132a27d4760899680d70aac17685c104e20ecc1d6863b006e27d42f385e501ce151c1ea8f890cf61ddc2628e3d128e052c03542ed84e21ec43c2878107fe15341ff849906ee0f3c17683730749153613880df09a60ecc31d80370832192c0b883e707b1) (q (ReplayFast.packedGroup 6 0x341c01d8401080e33cc67583c11f1d00ee01a86c51dd2422a01cc3b119f62d44069803500b6103c734402b80220864078801305a500761cd80110026017200cc2110406341c657855b0f51005e18a88ab142d004602d83ad076200b400b8019150e327c179820900220194033801d16a200ac5ee8397007230ac07b8fb1142e085414685af050e07e402c8739004e174467d83a7080e33aa01cc3ad005606240c0402b872e00641d883ad00b6005c008806500ce00745a880ed07fa2a1c0158039142e085414685af050e07e402c89330e72009c2e88cfb029a0e9c2cd403987620eb400b802d00720e4c050403980320ec41d6805b00220194033801d16a203b41fe803b0236087402a402b80320ec41d6805b00220194033801d16a203b402f83fd005a327c179803912a6052402a821d1a0e051c20284ab19e5007664f8209005a0bcc00e87470689004601583b1075a3f4400c83091e8a0c2c170919d009a285c0cb839d0292022c0088cfa80af177c39c404d80320ec41d6802b1e8a0c2c170919d195e012c3168309224e016c64f8209005a0bcc01c8017009e046c1248b5101da00ec10e808b0b6a0c9c02a8cfb114610945cc8d0101b21eca015c39700b60eb41d8802d0032327c179801706b6016c1d683b1005a006464f82f3073e0e941d7864904962a0c00b838105560e4c1cd844b08da3a142e68e0b0fa6004c395878f0a1a0a042f3844d08b500661d683b10056016c00c8209005a0bcc464402b809a0a4c0c680d1072e064c0cc802b0b5e009c419402b809a064c0c680db00b600641d683b1005a0bcc02b8b3f16ba2d1418d802a80af2334026c0d5072e016c1d683b1005a0064179801701a62434507839b00b22e840268b85004a1c447cb8b7f0dea05d40d68b88809b0eb40c480570099016682b8215050e0cdc39c405782920602026c3b10312005c1cd8e490726415c1d6802d00760604082850480770eb41d88fd1073900ae1fb8f970de900763858ee905e6092472280ac80330e5c1cd83b1003a344402d85eb0286005c1d6802d07260064618831b01420bc4184803b067e05d40c68749102641a200cc017003221441d881971a6a13bc7fe8d2e8033016c1d683b1005a0b44167802b0312064c0cb801880570e4c1d8801d1a22005c02d83ad005a0e7c618831b01420bc4184803b031a0644053401d87260eb41468507003a016c0a18017076200b41cf838109d602843248013042a075c155825d0e720b4c5cf8b5701e2023c1208d2f106e13bc3e2401d8762005c1d6801d042a0a343f783970b5e00ac009804d04ba1ce45f488130db2016200ec3970762344402d8143002e0eb4016804f063630c40c48193032e31fc5cf8d351d16025c06a84ef003a34bc0768019059e3e82026c013105e047200ec703003a3ba40568b56803b082401682f30e061c14774870b0e9200747228f5d067e069c0568b5d062a467200ec2f3041206ea00cc143173e31fc03b8d350a860524277845700aa34bc20a8d2c802f08fc02d83ad076200b402b80171856327c09d82f30412006419f87450e8e1bb438581bb001e158a00cc31500e9005e02b801705960b241d683b1073e020c080804d0a2e05d408e90ff22260064043801c80b32e7c82f8b56803b14a40198fa91c82198c00e84b6809b020c02d814300ae0ec400b818d105a0b2415d82c7047e0eb4016839f0322029c01c82f3041201643f7804d004a046c06a8a2500a9016602d83ad076200b402c807a814f050c6188b9f1a6a03544008701014e344418d89752182136c21640a782021fbc87f84448107015c00b818d047e016c1d683b1005a020c02c8c31173e02fc5f440838286020c1798209067e1d143a386ed0e1606ec0078fb10ac62f32041cc31173e2fa406a813e80af062400bc3b1002e0b1c1d682c906120c2c08d854100a9013619f87450e8e1bb438581bb1eba003c2b18c388077050c2f58c3118fe344418d8f9507ed005e16582c905760b1c11f805b075a0ec40168397002e015c03a814300b230c463f804901f60c6c6888287233a07e4017802b0a4e013417a833b17d2047487f857d010e34cc1eb8d29007610240628f2b1a5a3964697404d875a0e5c1d8919d005600bc16382bb03f20a1c07d82cb0592016c016857d22060f74694803b009a018c2ea91e5100214dc1d58be90e0234b40a686ed027a34ca026c0fb0092050c1a281af0e8a1d245f486ed0e0a047487f901f1d16202c69984bf009a2e7a02cc05b02860e5c16582c9058e08fc1d683b1005a0bcc10483450e8e1d24385870503763d7473081a5034e0354071919d1abe2d740128ab900b2077482e4075805a30ac64f8a1702760bcc104919d034e077a02bc39700b60eb41d881931cde015c63d8c9f17ba059c0d481a720ca32ba02bc02d028601dc1798209068a1d1c372870b00ea06ec0d3919c802f0e5c02d83ad076200b402b81931cde005c03d807798fe2e7c0798be880af0e5c1d683b1005a0aec02d807700f630c463f80570fea2c645ab407b85e60eba03bcc2b18f6327c09d80fb0412421203ac1bb1eba003c81c8bf0802f2f7463d8017193d015e64f8c31173e015c63f405b876233341cb839b075a00b4009805b16ce036c03a81a5026a051440c8a091b5a254c0c484ad032e05f403d80771b51) (ReplayFast.packedGroup 6 0x3bc05d8fed0fa61e3c07882cd0b46170422f40f18702002c1cd839701de02ec0788fed0fa61cac2df8e8103b21f3c708831f05020b6c85a82830fa21e043a0878f0e4619241b982f101ea10dc079836305de1d6c26b86f90d623aaa079c2f10b461c4c19a85e70b82151c2328467054200a40798c1e81eb3fb43e9878f05ee168c2e083c281e30be421c85a31fda1f4c3c785c1084502ee07785bf072e0e4c1cd839f070203c424382f9087208947f684730fa2054405d40f393f60c8205dc373092e11c40c18341086e0de405d803308d2037c11d804b056903c61c982ad059a0e040778397055a013c7f687d10f0219241cd839f05ee10dc17784d7047605c427f83e11cba144a077c39b073e03ac1cf8393072e100c1e780ef086e09fa077c42d0b461064077849904761ec42e083d881df0dcc1be827f22b20f548c98f9b006503ae1e782ad083d02de081817e80bb177c02e4009816e0022009c0130011016e02d800881d303d400440e789e20022072c5df0a05038e28d800881bf177c91840d98bbe20ba06ac5df10a1034e2ef828881a3475c004405980b20022067c36f0011006e00d8008819b468c004404380860022062c5df04b902fe15f80088163462c00440ad82b60022053cea90011025e28e8008811f1aec004408d8afe0022045c5690011020e35a800880f716b400440778b56002203ac5a70011019e1c9847100cb05a400c40638c76091a020c0fb0081011e1bb804680bf0b94046405b8026146202cc0130fbd013621780ee800b00141e9404b8b62071428a404986d2049201cc377005900d61cb9168805b0ef400583b6805718ec2ae8f872202160429e40258c8e0aa2004c1a322b200ac21d801d07a20fbc26b86470012075c01683db004a0fb401a83c5089e47cc15e82ab072e276a01ac0251d660fb2015c02507da0e5c01683db003a0f442e683ef0c8e00d2004c02507da00ac1e883990d5a0022015c3ef005600941f68535087600e401683db004a0fb41f780491d660f12024c6470cfe1f5c16c83670fa100e61f78647005a0f6c01283ed130619841cb917908763acc1e287d705fe1f4428680390c3200ec02482a907d501262af911f1e0e2eba01dc397065e04a41884039804a2f7c1f6402d87de00941f6802d043e260c32583951c720f440e98035804a0fb47e2811f07de0e3423d84bd09ae3a92016c43b0c6e068c1f4802507da10ec75983c505b21a041f78161046e13344c140258346009400cc39306d200641da402b89b60fa2012c01d07a20fbc32784d7078a0e1434d87d10f0200944c184bd04b60fa2012c7d10f02135c1e2864f062a08ec0b8886707d50076356839f00450066005816d002638bc89a81731fee08d41d1819b105e04ca00bc4e70d3d00463238474801f05848ac919303620412005c00f00160eb40c4801104b2060a007c3ad0016062400882190736004c39c818280170074008801904b20b2c15d823f0762016c3018219075a00b41cf802b01a6002c543801716a22e6401a808f015a1b4c37386f10fda049c5ee8491001e341c0128eb70a6242441e38254804b10940fe400f8092084439f862919f609f4680400b8092096411f802d10021c0438186ed0d9e3ba437287ed007200ec00589f3166e040401289750ac61244001800f00962d740d58fd3064a0cac4f0821116f21204148822904d1012e248820303c23afc29383e507fa0fe45b74025862a0c6c7e98b5c80171c0c77487010dda02b4005808f0ac60c547e9802480772d1482f8b8880731dac2e9902d007100ae00e80110032096415d821900b60eb41d8802d0056018c01d80db061e0e5c0cc8fd316ba0c6c0728b3704fa172201dc3b1002200ac031818d003a016c301801718f603ec842402b831a0074008801904b20aec11f805b076200ac00b8b5118f603ec8168edd0ac500ae0158b450ed6174c01cd1f516b900ae40087031dd21c0437680ad205e002c2b1839706363f4c641401d8022006412c823f0762016c3018c2b167e036c0d287031dd202b4817808f183206345c2401980b60ec400c802b1872080c0258c2b003a2cfc06d80350c06004410c83ad005a06948db870307fa3ba43728039215e2e1201ccc2b031a21cc0cc8c1918de14945e6814d09da31aa015c39b0056004200cc39b00220064015c3971fa5006602d802b0406018c00c801d07622d7401c8ba11002023c7b9870280730ec402d802b04060e6c1088d671572004410c80e905a643342f6838a805700641cd801d0762016c301801104320eb4016802b105e2144169887301a203c401d88010e0a1d2401c833e8077180c18a831b1fa62d746af8427174100ae00c8049073600741d8805b0c06004410c83ad005a0b44015831506363f4c5ae803501b620048db870307fa1b9402a87ed17e205346b1840d0822357c7248d668057006400e83b100b6180c01580d323ba0eb41d8802d00730bc41c980388057004402d83ad076200b40c6802b067e0bc486f8fb300730e5c050402b8e8a1d243768705035a39845a24019873600741d8805b0c06004410c83ad005a005c01580e9031a0b4c63d80fb00320e4c1cb85630142165c37a4019840600647268cae80570ec4008805b0056080c65787a91e163932015c3b116a2034c0158cfb1732023c02480110072))) (q (q (ReplayFast.packedGroup 6 0x1c17b404b88c60f0c002846308c245640208095238e12c4171845d08be18b4242864712c21f443e787811c223aac08f820d08660e1411d8fd501ca116c2d88615009601bc1538c5e80231924008406580b20352030c4a500ca0d32014c63d013600a2023c10b05d100fe2678161136212c2003c0bd000e0214044804d058e011c0e4803f023a288201fc5b9017a0ddc4fb8a27088d001e05e8377000e04240c24007817a0ddc00381850026013408e808700fe16e405e80a30f22465401f40078b7202f402689f7000e481c064404d809a07b405e8a2106f6070424b809100ce16e405e8061088e1fdc31e811b008e01c41818eb10b3209a40c1865501ad01361bd80dd22b20584019811902360dec3ec84c50306105c0e080b5009a00c206ec37b2325007600e80ea801f0074007406b803a01aa06bc01d02ed014e00e805281ab007406b4033803a00ca068c01d09d5033600e849e818b007427040bf803a126205dc01d092902e600e84e2816f007421640ab803a107a053c01d0831028600e8402813f00741ff409d803a0f6204bc01d079d020600e827e80fb00741d2407b86be0ed201dc01d065216cc32b858704ee0ddc1cb803b05d60c441648d0902520b9c13783a109c6473a03cc6550ce901be1b981c505c20c2a033c37303963ce413b83090ad6046c02a80712411017e1b4839302be017a01ac4b1006a133a032c225044e0be202bd15905dd010678f90ef083602f43438161238e185c30f87f700fe03f405b4005800a009600e837c800b001401280e8800b00140f6400986d20022002c695000a004c04180490672010407380e3012e18ec053804301a21e6c20d8107086a11bc1c780811e19012604180131e010106020808300261a54066804900f602fc02d90b3020d0126182833d06a6015c284804906be0da4295831c8093142400983b507024844024831c80af004c04180cd2165010614d83530b961364041833d0a8e00e41828f4f04a21e2c18e87cb00ae47aa002d159000a0ce4284804100ca0c62020c65300ce18ec2ae80410cf1019e4b087d1000a0ce419e867f053611ec12f4025800a0ce40f6806f00ce14243238961097a01943e883190f0239dc75583e1004901be26b80350a11010625d8005067219fc03c831900de142426b864712c211ec3e887811cee126c1f08025067a397412f829a804b25843e881ed08f6191c26b86530c6e0c4c0b58e01063a0d0416c80250366152c14d80410aba44843df4079800a0ce4032850900df45640f64067806a07b2032c64509fa18dc33f84d712c211ec0f687cf0882475416c833d02d60c72002c067067a18f403285471cd61ddc32b8373000a396a033c0650a8e0dcc31e82f10b7e019c1a08ea70fa61e3c0378f3909ca0a6c2a885530a920c64329839d0cf212ec75387d50d7e1f4c3c7848b06260d4c85281d509b2170427c82b113f600148398c4880df0c1428082ad03aa179a033c37307220c747f887d30f1e0ca428091ef055617041a9406580ce0194272807d067a01e419e8341071201ba03ec06700ca0a6c31985bf0a2e06dc0ea850e80cf1404033833d1d66195c18e807d06820e1c037407d85ba087c1ca83190662075c2968e830fa245f44b0850880cf14041828067068201e61c8831d070a01be04f835280cf192426e40659fc208ac2a2833d0682227418c402189aa008202ec05d0756085c71e88810615017633c812309710166759805786d20e0402b801301060ee202bc3811fe6057c714836d1d86015c1c08ff3003a3aec0af8e2906da0d5c032806706b216442c486210c32147c45a85af0a7e016421683ff074a126403586350f1901661c4847680af3aec0af83811c520db41da80d901aa27f410e819b00ae457a024c08300b205cc1c980dd06b901161b883e706a900fe0e18230800b052c05d86710092131420e8421082e0014737895305be3d1429a8397036e06ac1da82ab007e134c0ca818b09c6060c0ff8f5b00ba41b428090bf04e60df4037804509ea134400f4045815601e403e8ccf19b233446698b8f08ce4114228804480f3140403c83490696479c66e87d3049e236203ccc75170e31cc228835280df1a4c42583c8807f254c1cb83b51cde3d14264806f0306067401f80c480df052c2628175054a07b2002c14b098a105c210841d07fa06048c9818b0312082c0c3898b076a06fc2c9800506ea0c548c9818503da02f488689410a7a10f40378bd9199216f451a406f89ea275c2a787c8809302ec33386710cda01bc02481890305012605d814b098201e41da84a1026212a402480d7022d01e61cd810e80df04c425584c1029603c403c806f013a0e6c039829e813b12a402e83b50312080402781c701720e8203cc14b098203c40f1812f0262128c2548079013a0ed40c4839b0402013c79c804707bd0276038800b0a4606840ba8309040d01e60a584c101e2078c055812f0262128c25484ab00f203bc0a8818902ea02741da8309055601c407686bd126601cc29191590ef244344dd8f350a4200c40da82d511ca11c417b843d0142088c38f87251c561edc8b081590bc902862758323014103be26580ee81e3064c0878b1881df07441cd81ed008e013c10040bb86d6137a027c381072e03bc05d80f1009e168c2198eaf1d121702078c3810726) (ReplayFast.packedGroup 6 0x1c074816105e2000c33f800522b2471c21580ad0036003c258801108f2019400b863706be1f443e7815d098611f2003c0010011000e0008007001a022c31d80790002001c045800d013a010c00180cf011e027c03a80b7014e12f426a823d03b60234055400d8002020a003c0010106000405880070017000402440078002001c053807d012e02fc00180b70102009403b8fc11f7e016c05080d102a2027c340879d069e03343ab8755112e0a142448e0c800f02fc040807d012e11ec0038681012a0282003c0010106004c00180b70c9e18d416b84fb0f7a1d541dd802d07020da47ea80a0800703a4000c00b0a16000c000804d0a750006000800500060dcc00c80b7005a003471688310ce200a40408041238e465c027848301be001c028400d80060dcc00c8032800700040408095000202840018097044a0344005850b00d60014040807d0032029c2d0847b021a027c00687210eaa0c341268fd51e3a02ac155838102a23ed470c8485090602a4018400d800201f400180970032029c00580a108f6043404f822501a2142c03582d90d0218d42d084fb018a1e1439e80b31e9e0bf403680b70a8e15442a98111022628d47cc834304a602ac3a2871f0b861be471587a30132458a001c00100060202005c00d000202fc00285b107aa18ec00e80190016027c2ae852f1cd6128426280d91e3e00ea005c001017e009c00283d50032149c1fc809d014e0f9c006800b014218ec00a80d309aa118c6dc8dcb1bc20d2405c8161192100760068001017e00142d8863b1e5a0b0c160801d013e42fc443855d0a5e007c7fa90ac803b00040028f2d017e0f540068073013a0064053801d00fa008c2a38020803b000401380a10032029c34082d90002027431b82368033000400c400d8002009c0508681017e00142d8801d1f0e00ac2a3809f001a01f416c8637013a129c0538019a2b20202006c01900190076000800d003a006403e401d800200140068f2d05e2007478680bf1fea221c04f863b22460f541cd90cb17be02741fa80cb016e01544678463139a04ac0a58195014e12f4135401d801a000405f8027000a3cb41788ff5110e027c05082d90d0218ec2b6863723de167404e8237014d003600080ab017e00341af837306ee01f404b801d005e195c01a8381006e018c51740378002009c05080ab06be0dcc03e8377012e007401780350702168c16c85c30d0202fc00285b11f0e00ac0318547013e00dc2f28263014d00d62d18001004e02842e180bf000a16c43d387570e461e3c0fa81b721e63e1a017c00106ee007404b837306be02ac01380a1017e02dc0328061014a1d5c04f8723145600aa006c001017e00140068165010100361da83810002009c05080ab044e170c34080c50176025c00e85a305d6013c05b80d1060e00f40068cb31ad21d5c04980db015e050c3c786d3066a1cfc2f34027800202fc16f836900b23aec000807d004e002c7f98e2702da0364761811d00d1009e0008ebb004e389c00e402780023aec0558eb3016e01641c990f700be1cb469d809e80470b041b9811b10421af41b980a9026d007e00f863d074241dc1b9805d03ee046c2ae8820803f00bc013800680330dcc8f7400786e6125c063803103560c2a000c0070002000e02080048003001c02585bf0002000c00c9159012a014c22a801f000e00148e384830c3e18b40009159012a11540298019072e3dac0eb802308d2053c0548046804711ac1c38e730f41007e0088475003e46041558361009e01ea00cc00100ae001a001c5a300ad000600381610096008c000859f0aee168c28082f902820b8c2ec8743058900062df804b000e124400c89610fa21e043ea86bf0fa61e3c2f184d70c8e007c10780350566135c32384bd08f63aac27c82670272200401f87010002000c22486ed0df205541128473024100d62df89610fa61e3c02585e309ae191c00f820f0faa1afc3e88781079a0f2c25e803f01c213e2011c9610faa1afc3e887810fa61e3c26b8647009616fc01182ad05620abc1e683cb006a178c01fc4bd1d5605c427c8405241900d601182ad07960f3415782b112c21f5435f87d10f021f4c3bd84d70c8e012c2df857705c6116425e8eab07c6483427c402384e625843ea86bf0fa21e043e9878f0e56001c248801909ae191c02585bf0bce15d400285a311ca151c8e383cd059a18ec1ea860f05c6187c25e8171070e0a048f98679098a1f6427c84050186081406c807f13de240a003c03f006a008c33983c3000e001201fc3291d760c5c1cd803508ee008c21f86470ce6012c2df8066806b008c21f89610fa61e3c3e886470ce6012c2df867f1d660c5c01a82f70b46178c00f854705560ab4175847106e63e641b280f9087900d61cb8023087e25843e9878f009616fc01d89db056e0aac2d085e6804716fc0378eb3072e04c48be83f1062e0b540eb802308e200d4113838708d606cc3e981510e5603040cd402380de0e5c1f881d722fa18b48ff8365004604c432a803f02ae0dfc1948a2f087a0bdc11984b5056e19c47c481ec80df012c2df84770c92133c1e18005000e3aec1cd8f2d062e019e17b85a32302007c155807a800f11c400384770c923ae43e9878f0ef6012c238827500ca16fc2e087c50aee16840ed8459056e219c21e4007855a)) (q (ReplayFast.packedGroup 1 0x1f3c7088fd500720bda002c005000645642588001000603a4005801106e2116c1d785cb000e112c1c291eb0fa21e0411d817104f63c2c02240058002) (ReplayFast.packedGroup 0 0x4041800100060014267844307860c5c2e5800b06ca03a423b838523d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24142 : (runProg 6 (evenMask 217) (s24142,get4 s24142 0) p24142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h48 h64 h78 h79 h92 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u48 (R u46 (R u42 Z2349 42) 46) 48)
  have u38 := (R u48 (R u46 (R u42 Z2359 42) 46) 48)
  have u62 := (R u48 (R u46 (R u42 Z2360 42) 46) 48)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24142 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4182 u62 62),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),Z6061,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),(R Z7122 u92 92),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2908⟩,⟨⟨(R u68 Z169 68),(R Z4539 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1153,(R Z6344 u80 80),Z1153,Z1153⟩,⟨(R u121 Z2125 121),Z7329,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5266 u62 62) u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1320,Z6594,Z1320,Z1320⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7482 u64 64) u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3469⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z5696 u38 38) u62 62),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1553,Z6910,Z1553,Z1553⟩,⟨(R u117 Z2737 117),(R Z7672 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4251,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z6130,Z1023,Z1023⟩,⟨(R u68 Z1862 68),(R (R Z7191 u80 80) u92 92),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z208 65),(R Z4686 u62 62),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,(R Z6398 u64 64),Z1177,Z1177⟩,⟨Z2217,(R (R Z7412 u80 80) u92 92),Z2217,Z2217⟩,Z3258⟩,⟨⟨(R Z514 u15 15),Z5339,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1364,Z6680,Z1364,Z1364⟩,⟨Z2609,(R (R Z7521 u64 64) u92 92),Z2609,Z2609⟩,Z3530⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R Z5795 u45 45),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1590,(R Z6970 u64 64),Z1590,Z1590⟩,⟨(R u53 Z2754 53),(R (R Z7717 u64 64) u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4327 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1084,Z6194,Z1084,Z1084⟩,⟨(R Z1972 u110 110),Z7235,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2979 121)⟩,⟨⟨Z281,(R Z4732 u62 62),Z281,Z281⟩,⟨(R u96 Z1213 96),Z6458,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u124 Z2276 124),(R (R Z7433 u64 64) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3339⟩,⟨⟨(R u4 Z560 4),Z5430,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1418 u60 60),Z6773,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2662,(R Z7577 u64 64),Z2662,Z2662⟩,Z3575⟩,⟨⟨Z895,(R Z5862 u62 62),Z895,Z895⟩,⟨(R u65 Z1689 65),(R Z7038 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2809 53),(R Z7758 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4470 u38 38) u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1118,(R Z6298 u80 80),Z1118,Z1118⟩,⟨Z2030,Z7276,Z2030,Z2030⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z351 4),(R Z5163 u62 62),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),Z6533,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u79 Z2446 79),(R Z7459 u80 80),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3390⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z5527 u38 38),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1505,Z6823,Z1505,Z1505⟩,⟨(R u124 Z2697 124),Z7624,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3613⟩,⟨⟨Z941,Z5990,Z941,Z941⟩,⟨Z1765,Z7083,Z1765,Z1765⟩,⟨Z2878,Z7820,Z2878,Z2878⟩,(R Z3967 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4188,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z984 4),Z6078,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z7143,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z173 68),(R (R Z4548 u62 62) u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1157,Z6350,Z1157,Z1157⟩,⟨(R u42 Z2145 42),(R Z7350 u92 92),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z427 65),Z5298,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1335 u92 92),Z6606,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7492,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3488⟩,⟨⟨(R u79 Z743 79),(R (R Z5707 u38 38) u62 62),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1571,(R Z6931 u64 64),Z1571,Z1571⟩,⟨(R u117 Z2741 117),(R Z7677 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4278,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),Z6148,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),(R Z7200 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2942 121)⟩,⟨⟨Z225,(R Z4704 u62 62),Z225,Z225⟩,⟨Z1181,Z6410,Z1181,Z1181⟩,⟨Z2222,(R Z7418 u80 80),Z2222,Z2222⟩,Z3263⟩,⟨⟨(R u79 Z525 79),(R Z5388 u62 62),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1384,Z6719,Z1384,Z1384⟩,⟨Z2623,(R Z7545 u64 64),Z2623,Z2623⟩,Z3538⟩,⟨⟨(R u1 Z814 1),Z5813,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1597,(R Z6990 u92 92),Z1597,Z1597⟩,⟨(R u117 Z2781 117),(R (R Z7722 u64 64) u92 92),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4364 u62 62),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,Z6212,Z1093,Z1093⟩,⟨(R Z1976 u110 110),(R Z7242 u92 92),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z306 u15 15),Z5072,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u96 Z1222 96),Z6482,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2342 u110 110),(R (R Z7441 u80 80) u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3353⟩,⟨⟨(R u68 Z574 68),Z5476,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1450,(R (R Z6782 u80 80) u92 92),Z1450,Z1450⟩,⟨Z2667,(R (R Z7587 u64 64) u92 92),Z2667,Z2667⟩,Z3583⟩,⟨⟨Z903,(R Z5871 u62 62),Z903,Z903⟩,⟨(R u65 Z1700 65),Z7050,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2819 53),(R Z7768 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4491 u38 38),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1124,(R Z6309 u80 80),Z1124,Z1124⟩,⟨Z2068,(R Z7282 u64 64),Z2068,Z2068⟩,(R u124 Z3086 124)⟩,⟨⟨(R u68 Z366 68),Z5186,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1277 121),Z6541,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 (R u46 Z2458 46) 48),(R Z7465 u80 80),(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,Z3417⟩,⟨⟨(R u78 Z634 78),(R Z5561 u45 45),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z6847 u64 64),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u124 Z2703 124),(R Z7633 u92 92),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3635⟩,⟨⟨Z952,Z6006,Z952,Z952⟩,⟨Z1787,(R Z7094 u64 64),Z1787,Z1787⟩,⟨(R Z2884 u64 64),(R Z7831 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4199,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R Z6110 u80 80),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z7161,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z180 1),(R Z4614 u62 62),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1162,Z6361,Z1162,Z1162⟩,⟨Z2189,Z7377,Z2189,Z2189⟩,(R Z3208 u110 110)⟩,⟨⟨(R u42 Z450 42),Z5306,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1339,(R Z6626 u64 64),Z1339,Z1339⟩,⟨Z2585,(R Z7500 u64 64),Z2585,Z2585⟩,Z3495⟩,⟨⟨(R u79 Z747 79),(R (R Z5731 u45 45) u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 Z1581 96),(R Z6940 u80 80),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u117 Z2745 117),(R Z7686 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4298,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),(R Z6174 u80 80),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),(R Z7214 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2946⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4714 u62 62),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1192,Z6426,Z1192,Z1192⟩,⟨Z2233,(R (R Z7423 u80 80) u92 92),Z2233,Z2233⟩,(R u124 (R u96 Z3303 96) 124)⟩,⟨⟨(R u79 Z538 79),(R Z5406 u62 62),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1389 u92 92),Z6734,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2645,Z7558,Z2645,Z2645⟩,Z3546⟩,⟨⟨(R u65 Z849 65),(R Z5828 u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1641 96),Z7019,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u117 Z2785 117),(R (R Z7731 u64 64) u92 92),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4374 u38 38),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R Z6234 u80 80),Z1100,Z1100⟩,⟨Z1984,Z7254,Z1984,Z1984⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z334,(R Z5100 u62 62),Z334,Z334⟩,⟨(R u96 Z1228 96),(R Z6492 u64 64),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2347,(R Z7446 u80 80),Z2347,Z2347⟩,Z3373⟩,⟨⟨Z599,(R Z5497 u62 62),Z599,Z599⟩,⟨Z1473,(R (R Z6792 u64 64) u80 80),Z1473,Z1473⟩,⟨Z2678,Z7602,Z2678,Z2678⟩,Z3589⟩,⟨⟨Z914,Z5962,Z914,Z914⟩,⟨(R Z1735 u38 38),(R Z7067 u64 64),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u117 Z2833 117),Z7784,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4505 u38 38) u62 62),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1128,(R Z6322 u80 80),Z1128,Z1128⟩,⟨(R Z2079 u103 103),(R Z7297 u80 80),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u68 Z379 68),Z5202,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,Z6557,Z1288,Z1288⟩,⟨(R u48 (R u46 Z2465 46) 48),(R Z7472 u80 80),(R u48 (R u46 Z2465 46) 48),(R u48 (R u46 Z2465 46) 48)⟩,Z3425⟩,⟨⟨(R u79 Z640 79),(R Z5579 u62 62),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1537 96),(R Z6873 u64 64),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u124 Z2710 124),(R (R Z7642 u64 64) u92 92),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3645⟩,⟨⟨Z961,Z6022,Z961,Z961⟩,⟨Z1805,(R Z7106 u64 64),Z1805,Z1805⟩,⟨Z2898,(R Z7836 u64 64),Z2898,Z2898⟩,(R Z4158 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4246 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),Z6122,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),(R Z7187 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u1 Z193 1),(R (R Z4643 u45 45) u62 62),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1167,Z6374,Z1167,Z1167⟩,⟨Z2210,(R (R Z7400 u80 80) u92 92),Z2210,Z2210⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z472 78),Z5322,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1347,Z6662,Z1347,Z1347⟩,⟨Z2602,Z7510,Z2602,Z2602⟩,Z3503⟩,⟨⟨(R u79 Z751 79),(R (R Z5748 u62 62) u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 Z1586 96),(R (R Z6945 u64 64) u80 80),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u117 Z2750 117),(R Z7702 u92 92),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4310,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),Z6186,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,(R Z7226 u64 64),Z1963,Z1963⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u78 Z268 78),Z4720,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1207 u32 32),(R Z6448 u64 64),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2241,(R Z7428 u80 80),Z2241,Z2241⟩,Z3323⟩,⟨⟨(R u4 Z551 4),(R Z5413 u62 62),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1393,(R Z6749 u80 80),Z1393,Z1393⟩,⟨Z2658,(R Z7567 u92 92),Z2658,Z2658⟩,Z3551⟩,⟨⟨Z882,(R Z5855 u62 62),Z882,Z882⟩,⟨(R u96 (R Z1656 u80 80) 96),(R Z7026 u64 64),(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u117 Z2789 117),Z7748,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4413 u62 62),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1114,Z6254,Z1114,Z1114⟩,⟨Z1998,(R Z7264 u64 64),Z1998,Z1998⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z341 4),(R (R Z5127 u38 38) u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R Z6502 u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2409 48),(R Z7451 u80 80),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3384⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u45 45),(R Z5504 u62 62),(R (R (R Z623 u14 14) u15 15) u45 45),(R (R (R Z623 u14 14) u15 15) u45 45)⟩,⟨Z1497,Z6808,Z1497,Z1497⟩,⟨(R Z2692 u60 60),(R Z7617 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3596⟩,⟨⟨Z922,Z5978,Z922,Z922⟩,⟨Z1761,(R Z7079 u80 80),Z1761,Z1761⟩,⟨(R u117 Z2845 117),(R Z7795 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3915⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4520 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1135,(R Z6330 u80 80),Z1135,Z1135⟩,⟨Z2083,(R Z7305 u80 80),Z2083,Z2083⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨(R u1 Z392 1),Z5221,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1305,(R Z6568 u64 64),Z1305,Z1305⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z7477 u80 80),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3441⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5661 u38 38) u62 62) u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z6883 u64 64),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u53 Z2725 53),(R Z7659 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3683⟩,⟨⟨Z968,Z6046,Z968,Z968⟩,⟨(R Z1816 u103 103),Z7112,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2904,Z7846,Z2904,Z2904⟩,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4183 u62 62),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z978 4),Z6062,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),(R (R Z7127 u64 64) u92 92),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2909⟩,⟨⟨(R u68 Z170 68),(R Z4540 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1154,(R (R Z6345 u64 64) u80 80),Z1154,Z1154⟩,⟨(R u121 Z2126 121),(R Z7331 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z421 65),(R Z5267 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R Z6598 u64 64),Z1322,Z1322⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7486 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3470⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z5698 u38 38),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1564,Z6914,Z1564,Z1564⟩,⟨(R u117 Z2738 117),Z7673,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4252,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),Z6138,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1863 68),(R Z7193 u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z212 65),Z4695,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,Z6402,Z1178,Z1178⟩,⟨Z2219,(R Z7414 u80 80),Z2219,Z2219⟩,Z3259⟩,⟨⟨(R Z515 u15 15),(R (R Z5361 u38 38) u62 62),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1367,(R Z6708 u64 64),Z1367,Z1367⟩,⟨Z2610,Z7522,Z2610,Z2610⟩,Z3531⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z5805 u62 62),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u79 Z1591 79),Z6973,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u53 Z2757 53),(R Z7718 u92 92),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4328 u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,Z6202,Z1087,Z1087⟩,⟨Z1973,Z7236,Z1973,Z1973⟩,(R u121 Z2981 121)⟩,⟨⟨Z291,Z5058,Z291,Z291⟩,⟨(R u96 Z1216 96),Z6462,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u124 Z2278 124),(R (R Z7435 u80 80) u92 92),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3341⟩,⟨⟨(R u4 Z563 4),(R (R Z5452 u38 38) u62 62),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6776,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2663,(R Z7582 u92 92),Z2663,Z2663⟩,Z3579⟩,⟨⟨Z897,(R Z5864 u62 62),Z897,Z897⟩,⟨(R u65 Z1692 65),Z7041,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2810 53),Z7760,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4472 u38 38) u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1119,(R Z6302 u80 80),Z1119,Z1119⟩,⟨(R u48 Z2038 48),(R Z7277 u64 64),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z352 4),(R (R Z5170 u45 45) u62 62),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),Z6534,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2448 u103 103) u112 112),(R (R Z7460 u64 64) u80 80),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3412⟩,⟨⟨(R u78 Z631 78),(R (R Z5530 u38 38) u62 62),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z6828 u64 64),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2698,(R Z7626 u64 64),Z2698,Z2698⟩,Z3620⟩,⟨⟨Z944,Z5994,Z944,Z944⟩,⟨Z1770,Z7085,Z1770,Z1770⟩,⟨(R Z2880 u64 64),(R Z7822 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4194,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),Z6094,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z7149,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z174 68),(R Z4550 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1158,Z6351,Z1158,Z1158⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z7352 u64 64) u92 92),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u65 Z428 65),(R Z5301 u62 62),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u92 92),Z6610,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2560,Z7493,Z2560,Z2560⟩,Z3489⟩,⟨⟨(R u79 Z744 79),(R (R Z5717 u45 45) u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z6934 u80 80),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u117 Z2742 117),Z7679,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4290,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),Z6160,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),(R (R Z7201 u64 64) u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2943 121)⟩,⟨⟨Z228,Z4706,Z228,Z228⟩,⟨Z1182,Z6414,Z1182,Z1182⟩,⟨Z2224,(R Z7420 u80 80),Z2224,Z2224⟩,(R u124 Z3295 124)⟩,⟨⟨(R u79 Z526 79),Z5389,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1385,Z6725,Z1385,Z1385⟩,⟨Z2634,Z7549,Z2634,Z2634⟩,Z3540⟩,⟨⟨(R u65 Z840 65),(R Z5816 u62 62),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u79 Z1598 79),(R (R Z6991 u64 64) u92 92),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u117 Z2782 117),(R Z7724 u92 92),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4366,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1094,Z6222,Z1094,Z1094⟩,⟨Z1979,(R Z7245 u92 92),Z1979,Z1979⟩,(R u57 Z3013 57)⟩,⟨⟨(R u79 Z315 79),(R Z5086 u62 62),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 Z1223 96),Z6484,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2344 u110 110),(R (R Z7442 u80 80) u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3355⟩,⟨⟨(R u68 Z581 68),(R Z5479 u62 62),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1455,(R Z6787 u80 80),Z1455,Z1455⟩,⟨Z2669,Z7594,Z2669,Z2669⟩,Z3585⟩,⟨⟨Z908,Z5914,Z908,Z908⟩,⟨(R u65 Z1703 65),Z7051,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2820 53),Z7776,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4494 u38 38),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1125,(R Z6310 u80 80),Z1125,Z1125⟩,⟨Z2072,(R Z7286 u64 64),Z2072,Z2072⟩,(R u124 Z3089 124)⟩,⟨⟨(R u68 Z367 68),(R Z5188 u62 62),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),Z6545,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2459 48),(R (R Z7467 u64 64) u80 80),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3418⟩,⟨⟨(R u78 Z635 78),(R (R Z5564 u45 45) u62 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1530 96),Z6853,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u124 Z2706 124),(R Z7637 u92 92),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3639⟩,⟨⟨Z954,Z6010,Z954,Z954⟩,⟨Z1788,Z7099,Z1788,Z1788⟩,⟨(R Z2885 u64 64),(R Z7832 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4206 u38 38),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z6112 u80 80),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z7164,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u1 Z181 1),(R Z4616 u62 62),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1163,Z6362,Z1163,Z1163⟩,⟨Z2196,Z7380,Z2196,Z2196⟩,(R Z3209 u110 110)⟩,⟨⟨(R u42 Z456 42),(R Z5308 u62 62),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R Z1340 u92 92),Z6644,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2598,(R Z7501 u92 92),Z2598,Z2598⟩,Z3498⟩,⟨⟨(R u79 Z748 79),(R (R Z5741 u62 62) u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z6941 u80 80),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u117 Z2747 117),(R Z7688 u92 92),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3783⟩⟩,⟨⟨⟨Z35,(R Z4306 u62 62),Z35,Z35⟩,⟨(R u117 Z1062 117),(R Z6176 u80 80),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,Z7215,Z1954,Z1954⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z257,(R Z4715 u62 62),Z257,Z257⟩,⟨Z1198,Z6440,Z1198,Z1198⟩,⟨Z2235,(R Z7424 u80 80),Z2235,Z2235⟩,(R u96 Z3305 96)⟩,⟨⟨Z543,Z5407,Z543,Z543⟩,⟨(R Z1390 u92 92),Z6736,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2646,(R Z7560 u64 64),Z2646,Z2646⟩,Z3547⟩,⟨⟨(R u65 Z851 65),(R (R Z5830 u45 45) u62 62),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1647 96),(R Z7021 u64 64),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u117 Z2786 117),Z7738,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4379 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,Z6238,Z1101,Z1101⟩,⟨Z1986,(R Z7256 u64 64),Z1986,Z1986⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u4 Z335 4),Z5101,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1231,(R Z6493 u92 92),Z1231,Z1231⟩,⟨Z2401,(R Z7447 u80 80),Z2401,Z2401⟩,Z3375⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5498,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1479,Z6798,Z1479,Z1479⟩,⟨Z2679,(R Z7604 u64 64),Z2679,Z2679⟩,Z3591⟩,⟨⟨Z915,Z5966,Z915,Z915⟩,⟨Z1744,(R Z7070 u80 80),Z1744,Z1744⟩,⟨(R u117 Z2834 117),Z7785,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4506 u38 38) u62 62),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,(R Z6324 u80 80),Z1129,Z1129⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z7300 u80 80),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,(R u124 Z3099 124)⟩,⟨⟨(R Z384 u80 80),(R Z5206 u62 62),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1299,Z6561,Z1299,Z1299⟩,⟨(R u48 (R u46 Z2467 46) 48),(R (R Z7473 u64 64) u80 80),(R u48 (R u46 Z2467 46) 48),(R u48 (R u46 Z2467 46) 48)⟩,Z3427⟩,⟨⟨(R u79 Z641 79),(R Z5582 u62 62),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z6875,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2715,(R Z7651 u64 64),Z2715,Z2715⟩,Z3649⟩,⟨⟨Z964,(R Z6028 u64 64),Z964,Z964⟩,⟨(R Z1813 u103 103),(R Z7107 u92 92),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2901,Z7840,Z2901,Z2901⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4247 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),Z6124,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),(R Z7188 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z202 65),(R (R Z4644 u45 45) u62 62),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1172,Z6378,Z1172,Z1172⟩,⟨Z2212,(R Z7408 u80 80),Z2212,Z2212⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z478 78),(R Z5325 u62 62),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1349,Z6664,Z1349,Z1349⟩,⟨Z2606,(R Z7511 u64 64),Z2606,Z2606⟩,Z3505⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z5749 u103 103),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z6946,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u117 Z2751 117),(R (R Z7704 u64 64) u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4312,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),Z6188,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,(R Z7227 u92 92),Z1966,Z1966⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u78 Z269 78),(R Z4729 u62 62),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 Z1210 96),(R Z6450 u92 92),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2242,(R Z7429 u80 80),Z2242,Z2242⟩,Z3331⟩,⟨⟨(R u4 Z554 4),Z5414,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1396,Z6758,Z1396,Z1396⟩,⟨Z2659,Z7569,Z2659,Z2659⟩,Z3563⟩,⟨⟨Z885,Z5856,Z885,Z885⟩,⟨(R u96 (R (R Z1657 u80 80) u92 92) 96),(R Z7030 u64 64),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u96 (R (R Z1657 u80 80) u92 92) 96)⟩,⟨Z2805,Z7751,Z2805,Z2805⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4414 u62 62),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1115,Z6262,Z1115,Z1115⟩,⟨Z1999,Z7269,Z1999,Z1999⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z345 4),(R Z5132 u38 38),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),(R Z6510 u92 92),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2418,(R (R Z7452 u64 64) u80 80),Z2418,Z2418⟩,Z3385⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5505,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1498,Z6815,Z1498,Z1498⟩,⟨Z2693,Z7618,Z2693,Z2693⟩,Z3598⟩,⟨⟨Z935,Z5982,Z935,Z935⟩,⟨(R Z1762 u106 106),(R Z7080 u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2847 117),(R Z7796 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z3931 u103 103)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4522 u45 45) u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1137,(R Z6338 u80 80),Z1137,Z1137⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7306 u64 64) u80 80),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u124 (R Z3103 u92 92) 124)⟩,⟨⟨(R u1 Z398 1),(R Z5233 u62 62),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1310,Z6570,Z1310,Z1310⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7478 u64 64) u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3443⟩,⟨⟨(R u78 Z695 78),(R (R Z5662 u38 38) u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1543 78),Z6889,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u53 Z2732 53),Z7661,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3684⟩,⟨⟨Z969,Z6050,Z969,Z969⟩,⟨(R Z1817 u103 103),Z7115,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2905,(R Z7847 u64 64),Z2905,Z2905⟩,Z4174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4186,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),Z6070,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z7128,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2910⟩,⟨⟨(R u68 Z171 68),(R (R Z4545 u62 62) u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1155,(R (R Z6346 u64 64) u80 80),Z1155,Z1155⟩,⟨(R u121 Z2128 121),Z7340,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z422 65),(R Z5283 u62 62),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,(R Z6600 u64 64),Z1331,Z1331⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7487 u64 64) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3471⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z5700 u38 38) u62 62),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1566,(R Z6916 u64 64),Z1566,Z1566⟩,⟨(R u117 Z2739 117),Z7675,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4268 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),Z6142,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),(R Z7196 u80 80),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z213 65),(R Z4701 u62 62),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,(R Z6406 u92 92),Z1179,Z1179⟩,⟨Z2220,(R Z7416 u80 80),Z2220,Z2220⟩,Z3260⟩,⟨⟨Z517,(R (R Z5371 u62 62) u103 103),Z517,Z517⟩,⟨Z1378,(R Z6710 u64 64),Z1378,Z1378⟩,⟨Z2611,(R Z7530 u64 64),Z2611,Z2611⟩,Z3534⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5809 u62 62),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u79 Z1593 79),Z6976,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u53 Z2760 53),(R Z7720 u92 92),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3803⟩⟩,⟨⟨⟨Z88,Z4355,Z88,Z88⟩,⟨Z1088,Z6206,Z1088,Z1088⟩,⟨(R Z1974 u110 110),(R Z7237 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z302 u15 15),Z5059,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1217 96),Z6470,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z7438 u80 80) u92 92),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3351⟩,⟨⟨(R u4 Z564 4),(R (R Z5462 u62 62) u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z6778 u64 64),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2665,(R Z7585 u92 92),Z2665,Z2665⟩,Z3581⟩,⟨⟨Z899,Z5865,Z899,Z899⟩,⟨(R u65 Z1694 65),(R Z7042 u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2817 53),(R Z7762 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4478 u38 38),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1122,(R Z6304 u80 80),Z1122,Z1122⟩,⟨(R u48 Z2047 48),Z7280,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u4 Z353 4),(R Z5181 u62 62),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1274 121),Z6537,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 (R u46 Z2455 46) 48),(R Z7462 u80 80),(R u48 (R u46 Z2455 46) 48),(R u48 (R u46 Z2455 46) 48)⟩,Z3413⟩,⟨⟨(R u78 Z632 78),(R (R Z5540 u62 62) u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1527 96),(R Z6836 u92 92),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u124 Z2700 124),Z7630,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3632⟩,⟨⟨Z948,Z5998,Z948,Z948⟩,⟨Z1773,Z7086,Z1773,Z1773⟩,⟨(R Z2881 u64 64),Z7824,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4195,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z6098 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R Z7151 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2927 57)⟩,⟨⟨Z175,(R Z4552 u103 103),Z175,Z175⟩,⟨Z1160,Z6354,Z1160,Z1160⟩,⟨(R u42 Z2151 42),(R Z7361 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3206⟩,⟨⟨Z436,Z5302,Z436,Z436⟩,⟨(R Z1337 u92 92),Z6618,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2576,Z7494,Z2576,Z2576⟩,Z3491⟩,⟨⟨(R u79 Z745 79),(R (R Z5723 u62 62) u103 103),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z6935 u80 80) u92 92),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u117 Z2743 117),(R Z7681 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4291,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),Z6162,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),(R Z7204 u92 92),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z249 u14 14),Z4708,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1186,Z6418,Z1186,Z1186⟩,⟨Z2225,(R Z7421 u80 80),Z2225,Z2225⟩,(R u124 (R u96 Z3297 96) 124)⟩,⟨⟨(R u79 Z531 79),(R (R Z5395 u45 45) u62 62),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1387,(R Z6730 u64 64),Z1387,Z1387⟩,⟨Z2635,(R Z7551 u64 64),Z2635,Z2635⟩,Z3543⟩,⟨⟨(R u65 Z843 65),(R Z5823 u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1634 96),(R Z7000 u64 64),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u117 Z2783 117),(R (R Z7726 u64 64) u92 92),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4367,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,Z6224,Z1098,Z1098⟩,⟨Z1981,(R Z7246 u92 92),Z1981,Z1981⟩,(R u57 Z3014 57)⟩,⟨⟨(R u79 Z321 79),Z5087,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1224,Z6486,Z1224,Z1224⟩,⟨(R Z2345 u110 110),(R (R (R Z7443 u64 64) u80 80) u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3357⟩,⟨⟨(R u68 Z587 68),(R (R Z5486 u45 45) u62 62),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1469,(R Z6790 u80 80),Z1469,Z1469⟩,⟨Z2672,(R Z7596 u64 64),Z2672,Z2672⟩,Z3586⟩,⟨⟨Z911,Z5954,Z911,Z911⟩,⟨Z1706,(R Z7052 u64 64),Z1706,Z1706⟩,⟨(R u53 Z2821 53),Z7779,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4498 u38 38),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1126,(R Z6314 u80 80),Z1126,Z1126⟩,⟨(R (R Z2077 u103 103) u112 112),Z7290,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u68 Z372 68),Z5189,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z6546,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2461 48),(R Z7468 u80 80),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3422⟩,⟨⟨(R u79 Z637 79),(R Z5575 u62 62),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u78 Z1532 78),Z6866,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u124 Z2707 124),(R Z7640 u92 92),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3642⟩,⟨⟨Z956,Z6018,Z956,Z956⟩,⟨Z1789,Z7104,Z1789,Z1789⟩,⟨Z2892,Z7834,Z2892,Z2892⟩,(R Z4142 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4212 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z6114,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),Z7182,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u1 Z182 1),(R (R Z4641 u45 45) u62 62),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1164,Z6366,Z1164,Z1164⟩,⟨Z2198,Z7389,Z2198,Z2198⟩,Z3211⟩,⟨⟨(R Z461 u14 14),Z5309,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1341,Z6646,Z1341,Z1341⟩,⟨Z2599,Z7502,Z2599,Z2599⟩,Z3500⟩,⟨⟨(R u79 Z749 79),(R Z5742 u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u96 Z1584 96),(R Z6943 u80 80),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u117 Z2748 117),(R (R Z7696 u64 64) u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4308 u62 62),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),Z6178,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,Z7221,Z1957,Z1957⟩,(R u57 Z2955 57)⟩,⟨⟨(R u78 Z262 78),Z4718,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1203 u32 32),Z6442,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2238,(R Z7425 u80 80),Z2238,Z2238⟩,(R u124 (R u96 Z3308 96) 124)⟩,⟨⟨Z546,(R Z5410 u62 62),Z546,Z546⟩,⟨(R Z1391 u92 92),Z6745,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2648,(R Z7565 u64 64),Z2648,Z2648⟩,Z3548⟩,⟨⟨Z859,(R (R Z5833 u45 45) u62 62),Z859,Z859⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),Z7022,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,⟨(R u117 Z2787 117),(R Z7740 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4380 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,Z6242,Z1103,Z1103⟩,⟨Z1990,Z7259,Z1990,Z1990⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u4 Z339 4),(R Z5113 u62 62),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,(R Z6494 u92 92),Z1235,Z1235⟩,⟨(R u48 Z2406 48),(R Z7448 u80 80),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3380⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R Z5501 u62 62),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨Z1495,Z6803,Z1495,Z1495⟩,⟨(R Z2690 u60 60),Z7609,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3593⟩,⟨⟨Z916,(R Z5970 u80 80),Z916,Z916⟩,⟨Z1750,(R (R Z7071 u80 80) u92 92),Z1750,Z1750⟩,⟨(R u117 Z2836 117),(R Z7786 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4507 u38 38) u62 62),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1132,(R Z6326 u80 80),Z1132,Z1132⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z7301 u80 80),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨Z387,Z5207,Z387,Z387⟩,⟨Z1300,Z6562,Z1300,Z1300⟩,⟨(R u48 (R u46 Z2469 46) 48),(R Z7474 u80 80),(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,Z3428⟩,⟨⟨(R u78 Z683 78),Z5583,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1539 96),(R Z6877 u64 64),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u53 Z2721 53),Z7654,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3651⟩,⟨⟨Z966,Z6034,Z966,Z966⟩,⟨(R Z1814 u103 103),Z7109,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2902,(R Z7841 u64 64),Z2902,Z2902⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4248 u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R Z6126 u92 92),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),(R Z7189 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z206 65),Z4674,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1174,Z6380,Z1174,Z1174⟩,⟨Z2215,(R Z7409 u80 80),Z2215,Z2215⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z490 u106 106),Z5326,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1358,Z6666,Z1358,Z1358⟩,⟨Z2607,(R Z7513 u92 92),Z2607,Z2607⟩,Z3506⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R Z5752 u62 62) u103 103),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 Z1588 96),Z6957,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u117 Z2752 117),(R (R Z7711 u64 64) u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4315,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,(R Z6190 u92 92),Z1070,Z1070⟩,⟨Z1969,Z7231,Z1969,Z1969⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u78 Z274 78),(R Z4730 u62 62),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1211,Z6453,Z1211,Z1211⟩,⟨(R u48 (R u42 Z2243 42) 48),(R Z7431 u80 80),(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,Z3335⟩,⟨⟨(R u4 Z555 4),(R Z5417 u62 62),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1397,Z6761,Z1397,Z1397⟩,⟨Z2660,Z7575,Z2660,Z2660⟩,Z3566⟩,⟨⟨Z887,(R Z5858 u62 62),Z887,Z887⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),(R Z7035 u64 64),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩,⟨(R u53 Z2807 53),(R Z7753 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4416 u62 62),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1116,Z6286,Z1116,Z1116⟩,⟨Z2001,Z7272,Z2001,Z2001⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z346 4),(R (R Z5136 u38 38) u62 62),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1265 121),(R Z6512 u92 92),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u79 Z2440 79),(R Z7455 u80 80),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3386⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z5508 u62 62),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1499,(R Z6817 u64 64),Z1499,Z1499⟩,⟨(R u124 Z2694 124),Z7620,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3606⟩,⟨⟨Z938,(R Z5986 u92 92),Z938,Z938⟩,⟨(R Z1763 u106 106),(R (R Z7081 u64 64) u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2857 u103 103),Z7797,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3954⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4536 u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1146,(R Z6340 u80 80),Z1146,Z1146⟩,⟨(R u121 Z2121 121),Z7317,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u124 (R Z3104 u92 92) 124)⟩,⟨⟨(R u1 Z401 1),Z5234,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1313,Z6574,Z1313,Z1313⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7480 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3445⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z5678 u38 38) u62 62),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u78 Z1545 78),Z6899,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u53 Z2735 53),(R Z7666 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3686⟩,⟨⟨Z970,Z6054,Z970,Z970⟩,⟨Z1818,(R Z7117 u64 64),Z1818,Z1818⟩,Z2906,Z4175⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4187,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),Z6074,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),(R Z7136 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2911⟩,⟨⟨(R u68 Z172 68),(R (R Z4546 u62 62) u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1156,(R (R Z6348 u64 64) u80 80),Z1156,Z1156⟩,⟨(R Z2131 u106 106),(R Z7342 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z5290 u45 45) u62 62),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1334,Z6602,Z1334,Z1334⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7488 u64 64) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3472⟩,⟨⟨(R u79 Z742 79),(R (R Z5703 u38 38) u62 62),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1568,(R Z6917 u80 80),Z1568,Z1568⟩,⟨(R u117 Z2740 117),Z7676,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4270 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),Z6146,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R Z7199 u80 80),Z1871,Z1871⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z214 65),(R Z4702 u62 62),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,Z6409,Z1180,Z1180⟩,⟨Z2221,(R Z7417 u80 80),Z2221,Z2221⟩,Z3261⟩,⟨⟨(R Z518 u15 15),(R Z5372 u103 103),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1381,(R Z6716 u80 80),Z1381,Z1381⟩,⟨Z2613,Z7536,Z2613,Z2613⟩,Z3536⟩,⟨⟨Z811,(R Z5812 u62 62),Z811,Z811⟩,⟨(R u79 Z1596 79),(R Z6981 u64 64),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u117 Z2780 117),(R Z7721 u92 92),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4362 u62 62),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,Z6210,Z1090,Z1090⟩,⟨(R Z1975 u110 110),(R Z7241 u92 92),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z303 u15 15),(R Z5071 u62 62),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1219 96),Z6474,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2332,(R (R Z7439 u80 80) u92 92),Z2332,Z2332⟩,Z3352⟩,⟨⟨(R u4 Z566 4),(R Z5463 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,(R Z6781 u80 80),Z1447,Z1447⟩,⟨Z2666,(R Z7586 u92 92),Z2666,Z2666⟩,Z3582⟩,⟨⟨Z901,(R Z5868 u62 62),Z901,Z901⟩,⟨(R u65 Z1698 65),Z7047,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2818 53),(R Z7767 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4490 u38 38),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1123,(R (R Z6306 u80 80) u92 92),Z1123,Z1123⟩,⟨(R u48 Z2050 48),Z7281,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u124 Z3084 124)⟩,⟨⟨(R u68 Z361 68),(R Z5185 u62 62),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1276 121),Z6538,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 (R u46 Z2456 46) 48),(R Z7463 u80 80),(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,Z3415⟩,⟨⟨(R u78 Z633 78),(R Z5557 u62 62),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1528 96),(R (R Z6838 u64 64) u92 92),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u124 Z2701 124),(R Z7632 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3633⟩,⟨⟨Z950,Z6002,Z950,Z950⟩,⟨Z1782,Z7087,Z1782,Z1782⟩,⟨(R Z2883 u64 64),(R Z7826 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4196,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R Z6100 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),Z7155,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z176 1),(R Z4590 u45 45),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,(R Z6358 u92 92),Z1161,Z1161⟩,⟨(R u46 (R u42 Z2154 42) 46),Z7367,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R Z3207 u110 110)⟩,⟨⟨Z440,Z5303,Z440,Z440⟩,⟨(R Z1338 u92 92),Z6622,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2582,Z7498,Z2582,Z2582⟩,Z3493⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5730 u45 45) u62 62) u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 Z1580 96),(R Z6936 u80 80),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u117 Z2744 117),Z7685,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4294,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),Z6164,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z7212,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4713 u62 62),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1189,Z6422,Z1189,Z1189⟩,⟨Z2230,(R (R Z7422 u64 64) u80 80),Z2230,Z2230⟩,(R u124 Z3301 124)⟩,⟨⟨(R u79 Z532 79),Z5403,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1388 u92 92),(R Z6733 u80 80),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2639,(R Z7556 u64 64),Z2639,Z2639⟩,Z3545⟩,⟨⟨(R u65 Z845 65),(R (R Z5826 u45 45) u62 62),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1636 96),(R Z7015 u64 64),(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R u117 Z2784 117),(R Z7730 u92 92),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4368,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1099,Z6226,Z1099,Z1099⟩,⟨Z1982,(R (R Z7247 u64 64) u92 92),Z1982,Z1982⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z330 u103 103),Z5088,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u96 Z1226 96),(R Z6490 u64 64),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2346 u110 110),(R Z7445 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3359⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5494,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1472,(R Z6791 u80 80),Z1472,Z1472⟩,⟨Z2673,Z7599,Z2673,Z2673⟩,Z3587⟩,⟨⟨Z913,Z5958,Z913,Z913⟩,⟨Z1712,Z7062,Z1712,Z1712⟩,⟨(R u53 Z2822 53),(R Z7781 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4499 u38 38),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1127,(R Z6318 u80 80),Z1127,Z1127⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z7291 u64 64),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u68 Z373 68),(R Z5192 u62 62),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1282,Z6549,Z1282,Z1282⟩,⟨(R u48 Z2463 48),(R Z7471 u80 80),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3424⟩,⟨⟨(R u79 Z638 79),Z5576,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u78 Z1534 78),(R Z6868 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u124 Z2709 124),(R Z7641 u92 92),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3644⟩,⟨⟨Z958,Z6020,Z958,Z958⟩,⟨Z1799,Z7105,Z1799,Z1799⟩,⟨Z2895,Z7835,Z2895,Z2895⟩,(R Z4143 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4239,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),Z6118,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),Z7185,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z186 1),(R (R Z4642 u45 45) u62 62),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1165,Z6370,Z1165,Z1165⟩,⟨Z2207,(R Z7399 u80 80),Z2207,Z2207⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z467 78),(R Z5312 u62 62),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1346,Z6654,Z1346,Z1346⟩,⟨Z2601,Z7503,Z2601,Z2601⟩,Z3501⟩,⟨⟨(R u79 Z750 79),(R Z5746 u103 103),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z6944 u80 80),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u117 Z2749 117),(R Z7699 u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4309,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z6182,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1962,Z7224,Z1962,Z1962⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u78 Z263 78),Z4719,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1205,(R Z6446 u64 64),Z1205,Z1205⟩,⟨Z2239,(R Z7427 u80 80),Z2239,Z2239⟩,Z3317⟩,⟨⟨(R u4 Z548 4),Z5411,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1392 u92 92),(R Z6747 u64 64),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2649,(R Z7566 u64 64),Z2649,Z2649⟩,Z3550⟩,⟨⟨Z864,(R (R Z5837 u45 45) u62 62),Z864,Z864⟩,⟨(R u96 (R (R Z1655 u80 80) u92 92) 96),Z7024,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u96 (R (R Z1655 u80 80) u92 92) 96)⟩,⟨(R u117 Z2788 117),(R Z7747 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4407,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1113,Z6253,Z1113,Z1113⟩,⟨Z1995,Z7262,Z1995,Z1995⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u4 Z340 4),Z5114,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R Z6498 u92 92),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2407 48),(R Z7450 u80 80),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3382⟩,⟨⟨(R (R (R Z622 u14 14) u15 15) u45 45),Z5502,(R (R (R Z622 u14 14) u15 15) u45 45),(R (R (R Z622 u14 14) u15 15) u45 45)⟩,⟨Z1496,(R Z6805 u64 64),Z1496,Z1496⟩,⟨(R Z2691 u60 60),Z7615,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3594⟩,⟨⟨Z917,Z5974,Z917,Z917⟩,⟨(R Z1760 u106 106),(R Z7076 u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2843 117),(R Z7790 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4510 u38 38),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1134,(R Z6328 u80 80),Z1134,Z1134⟩,⟨(R Z2082 u112 112),(R Z7304 u80 80),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u124 (R Z3101 u92 92) 124)⟩,⟨⟨(R u1 Z389 1),(R Z5220 u62 62),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,(R Z6565 u64 64),Z1302,Z1302⟩,⟨(R u48 Z2472 48),(R Z7476 u80 80),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3430⟩,⟨⟨(R u78 Z684 78),(R Z5586 u62 62),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z6882 u64 64),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u53 Z2724 53),Z7657,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3682⟩,⟨⟨Z967,(R Z6042 u80 80),Z967,Z967⟩,⟨Z1815,Z7111,Z1815,Z1815⟩,⟨Z2903,(R Z7842 u64 64),Z2903,Z2903⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4250,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1018 u92 92),Z6129,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u68 Z1860 68),(R Z7190 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z207 65),Z4678,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,Z6394,Z1176,Z1176⟩,⟨Z2216,(R (R Z7410 u64 64) u80 80),Z2216,Z2216⟩,Z3237⟩,⟨⟨Z493,(R Z5338 u62 62),Z493,Z493⟩,⟨Z1363,Z6678,Z1363,Z1363⟩,⟨Z2608,(R Z7520 u92 92),Z2608,Z2608⟩,Z3527⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R Z5794 u45 45) u62 62),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z6958 u64 64),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2753,(R Z7715 u92 92),Z2753,Z2753⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4316,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,Z6193,Z1076,Z1076⟩,⟨(R Z1971 u110 110),Z7232,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2977 121)⟩,⟨⟨Z277,(R Z4731 u62 62),Z277,Z277⟩,⟨Z1212,Z6454,Z1212,Z1212⟩,⟨(R u48 Z2247 48),(R Z7432 u80 80),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3337⟩,⟨⟨(R u4 Z557 4),(R Z5429 u62 62),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1415 u32 32),(R Z6763 u64 64),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2661,Z7576,Z2661,Z2661⟩,Z3568⟩,⟨⟨Z888,Z5859,Z888,Z888⟩,⟨(R u1 Z1663 1),(R Z7036 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2808 53),Z7754,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4419,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1117,(R Z6294 u80 80),Z1117,Z1117⟩,⟨Z2003,Z7275,Z2003,Z2003⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z347 4),(R (R Z5146 u62 62) u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R Z6526 u92 92),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u79 Z2443 79),(R Z7458 u80 80),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3388⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z5521 u38 38) u103 103),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1500,Z6820,Z1500,Z1500⟩,⟨Z2695,(R Z7622 u64 64),Z2695,Z2695⟩,Z3611⟩,⟨⟨Z940,Z5989,Z940,Z940⟩,⟨(R Z1764 u106 106),Z7082,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2859,Z7809,Z2859,Z2859⟩,Z3959⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4538 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1151,(R Z6342 u80 80),Z1151,Z1151⟩,⟨(R u121 Z2123 121),(R Z7319 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z5256 u38 38) u62 62),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1319,Z6578,Z1319,Z1319⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7481 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3446⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R Z5685 u38 38) u45 45) u62 62),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u78 Z1546 78),(R Z6900 u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u53 Z2736 53),Z7670,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3718⟩,⟨⟨(R u4 Z973 4),(R Z6058 u92 92),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),(R Z7119 u92 92),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2907,(R Z4181 u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24142 ok24142)
