import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s23925 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 12550758563) (lf 1035940076561678412) (lf 12550758563) (lf 12550758563)) (node (lf 14832787653) (lf 1022435873809694758) (lf 14832787653) (lf 14832787653)) (node (lf 111830139851395718072385586) (lf 17180524576) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1646745) (lf 12080685156) (lf 1646745) (lf 1646745)) (node (lf 16174686381) (lf 9371909871923351961676) (lf 16174686381) (lf 16174686381)) (node (lf 9224371956933029609626) (lf 1044959923018727518) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854496202495295672) (lf 1153043563014766652) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1237015) (lf 119855827943514) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 9298276032309361573990) (lf 16980091067) (lf 16980091067)) (node (lf 843875) (lf 1044919782924828692) (lf 843875) (lf 843875)) (lf 3326221)) (node (node (lf 1335331) (lf 9297996777246626889772) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1022424877619511318) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 1153040261929697302) (lf 2056363) (lf 2056363)) (lf 3342673))) (node (node (node (lf 1335431) (lf 1008900883457245228) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 1080983769416859738) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038939215151126) (lf 124806918438968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 8191237164420267802660) (lf 2007157) (lf 2007157))) (node (node (lf 9887652990688889487364) (lf 963872583764852794) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9002857885867424759972) (lf 9371927891819419615318) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101305037) (lf 882782497342226444) (lf 15101305037) (lf 15101305037)) (node (lf 141304224522429) (lf 8191345269503022563398) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3825410069) (lf 1080987064931844192) (lf 3825410069) (lf 3825410069)) (node (lf 17181409464) (lf 1022420478901846028) (lf 17181409464) (lf 17181409464)) (node (lf 135805189808295) (lf 990895278289027092) (lf 135805189808295) (lf 135805189808295)) (lf 3293463)) (node (node (lf 810742502000967812) (lf 1035926882019491886) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 51132727140365) (lf 1022425977399590938) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177901) (lf 990876586591518746) (lf 16175177901) (lf 16175177901)) (lf 3539291))) (node (node (node (lf 122887) (lf 963865986695086126) (lf 122887) (lf 122887)) (node (lf 61026049777679) (lf 1117019163505655910) (lf 61026049777679) (lf 61026049777679)) (node (lf 1777753) (lf 1044959920737026108) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 1153040263003439142) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187983) (lf 981896877879017548) (lf 1187983) (lf 1187983)) (node (lf 171527639466008) (lf 8855446081551400173658) (lf 171527639466008) (lf 171527639466008)) (node (lf 15101321435) (lf 1153049057351761932) (lf 15101321435) (lf 15101321435)) (node (lf 1153061709118619886) (lf 1153049062854688862) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12550627475) (lf 1117019160351539302) (lf 12550627475) (lf 12550627475)) (node (lf 918844288368394372) (lf 124804099866638) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205487591464) (lf 846759197344530454) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375405)) (node (node (lf 2751782949) (lf 9371909855430677545006) (lf 2751782949) (lf 2751782949)) (node (lf 16040845511) (lf 124807186710560) (lf 16040845511) (lf 16040845511)) (node (lf 17114718439) (lf 96761184387104) (lf 17114718439) (lf 17114718439)) (lf 3391851))) (node (node (node (lf 335897) (lf 1135002772669693998) (lf 335897) (lf 335897)) (node (lf 62125695688721) (lf 8265123232001670463546) (lf 62125695688721) (lf 62125695688721)) (node (lf 16711885001) (lf 140752723689542) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543862660726840) (lf 8191246182614638837816) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5436219409) (lf 981902375437156438) (lf 5436219409) (lf 5436219409)) (node (lf 34638710399003) (lf 1135030259721994336) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690018337) (lf 1153024868229808142) (lf 53332690018337) (lf 53332690018337)) (lf 17248952545)) (node (node (lf 14765490316) (lf 1144052852877934716) (lf 14765490316) (lf 14765490316)) (node (lf 4899528773) (lf 15234367508) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 8117396137233185439766) (lf 909355) (lf 909355)) (lf 3522875)) (node (node (lf 15637749925) (lf 9372026949020989390894) (lf 15637749925) (lf 15637749925)) (node (lf 12396644407632368042000) (lf 1022418281489170468) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303419314353) (lf 140750105313312) (lf 141303419314353) (lf 141303419314353)) (lf 3473785)))) (node (node (node (node (lf 155655) (lf 9060515845) (lf 155655) (lf 155655)) (node (lf 33538393350181) (lf 1144026467618766924) (lf 33538393350181) (lf 33538393350181)) (node (lf 1098999269854691524) (lf 846773493613166640) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007251) (lf 140751984590880) (lf 2007251) (lf 2007251))) (node (node (lf 1812045835) (lf 131953476034672) (lf 1812045835) (lf 1812045835)) (node (lf 8855234388183685070992) (lf 9371927886321861476428) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332555817037) (lf 140753059471464) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007675) (lf 122052099571774) (lf 1007675) (lf 1007675))) (node (node (lf 10268893331) (lf 1117012563281772634) (lf 10268893331) (lf 10268893331)) (node (lf 16980091053) (lf 9372081032898448162936) (lf 16980091053) (lf 16980091053)) (node (lf 1859779) (lf 122052099178516) (lf 1859779) (lf 1859779)) (lf 3260687)) (node (node (lf 12013838499) (lf 8855401020266358947884) (lf 12013838499) (lf 12013838499)) (node (lf 14698520779) (lf 1022435872735952918) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 1153043560464629782) (lf 7584194661) (lf 7584194661)) (lf 3473751))) (node (node (node (lf 1597587) (lf 1080958477495304236) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 123157382725728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122610110881991) (lf 1130525564609478712) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980582645) (lf 8191327236412815376420) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887797121270329483268) (lf 981886982408585274) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1098981675520925860) (lf 1035945568885309526) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 15101305037) (lf 999876089398689804) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513899808129212) (lf 140751984590928) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5973155865) (lf 1144037459715145824) (lf 5973155865) (lf 5973155865)) (node (lf 4765294659) (lf 137998105182220) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 972885277557686292) (lf 1908841) (lf 1908841)) (lf 3244321)) (node (node (lf 10846892702916925472774) (lf 1144013273076580398) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 121509793849485) (lf 1022438072027676698) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399170220) (lf 1153040262198132762) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3490145))) (node (node (node (lf 1171591) (lf 981880382318559239) (lf 1171591) (lf 1171591)) (node (lf 91277957943849737030778894) (lf 1135039059573309552) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526963769369) (lf 122052435230782) (lf 66526963769369) (lf 66526963769369)) (node (lf 2040055) (lf 1153024870511509552) (lf 2040055) (lf 2040055))) (node (node (lf 11745222795) (lf 112156897542149) (lf 11745222795) (lf 11745222795)) (node (lf 1405189058262794264) (lf 1135026961187111002) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 17114603743) (lf 8191029986742780477454) (lf 17114603743) (lf 17114603743)) (lf 141304359002353)) (node (node (lf 14698373275) (lf 1144040758250029158) (lf 14698373275) (lf 14698373275)) (node (lf 12027736542807803314182) (lf 124804904730644) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835915945) (lf 990874387567869974) (lf 136904835915945) (lf 136904835915945)) (lf 3211569)) (node (node (lf 3288670245) (lf 9298140893534214635566) (lf 3288670245) (lf 3288670245)) (node (lf 130856783528134) (lf 15234367520) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114718383) (lf 999895880608120864) (lf 17114718383) (lf 17114718383)) (lf 3375473))) (node (node (node (lf 1187975) (lf 112162266251269) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795126824) (lf 8486511182484352008250) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9150593986187843141784) (lf 124809468690512) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905775325369) (lf 8191327247407931654200) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 96766755192972) (lf 117656670470230) (lf 96766755192972) (lf 96766755192972)) (node (lf 94905178124558541550665754) (lf 9372026976508780085344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555735073) (lf 972855590743834638) (lf 53332555735073) (lf 53332555735073)) (lf 3514795)) (node (node (lf 14966513807) (lf 8043564137036567134252) (lf 14966513807) (lf 14966513807)) (node (lf 5436416069) (lf 124809468690452) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 8191201127926667378710) (lf 1958125) (lf 1958125)) (lf 3227973)) (node (node (lf 8560118009301034123428) (lf 963872586918969402) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 101553901350691461164236816) (lf 1022425978070679588) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1153054011731837104) (lf 122052099424288) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3391869)))) (node (node (node (node (lf 286731) (lf 139646903238663) (lf 286731) (lf 286731)) (node (lf 90673421238059478307651620) (lf 1035945574119817302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 134155184259268) (lf 124806381568048) (lf 134155184259268) (lf 134155184259268)) (node (lf 2023635) (lf 1044957166320730144) (lf 2023635) (lf 2023635))) (node (node (lf 11476770955) (lf 138550545784956) (lf 11476770955) (lf 11476770955)) (node (lf 12148170915) (lf 9298167931624653324364) (lf 12148170915) (lf 12148170915)) (node (lf 15101305051) (lf 1152999579327774732) (lf 15101305051) (lf 15101305051)) (node (lf 2056379) (lf 140751984590910) (lf 2056379) (lf 2056379))) (node (node (lf 14429642899) (lf 1135026961925505114) (lf 14429642899) (lf 14429642899)) (node (lf 16980091061) (lf 1022401787203895308) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280612) (lf 1044925280483049492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227925)) (node (node (lf 55528357437477) (lf 9372026947921477763116) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663115) (lf 1044959918186889238) (lf 1663115) (lf 1663115)) (node (lf 8389501029) (lf 1044919782924877850) (lf 8389501029) (lf 8389501029)) (lf 3227993))) (node (node (node (lf 106501) (lf 1135001673158066220) (lf 106501) (lf 106501)) (node (lf 8707709976289488437388) (lf 1135030263480287328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609976533143) (lf 882808887701962812) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 6789194543922755797030) (lf 16980549813) (lf 16980549813))) (node (node (lf 13758505101) (lf 1035930177937129530) (lf 13758505101) (lf 13758505101)) (node (lf 12013854871) (lf 8855473100950141190230) (lf 12013854871) (lf 12013854871)) (node (lf 16980353229) (lf 8191147079233580695564) (lf 16980353229) (lf 16980353229)) (node (lf 69826438225983) (lf 140752387293264) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118759605084310) (lf 131948912345095) (lf 118759605084310) (lf 118759605084310)) (node (lf 8338874188302428700867) (lf 1044959917515800588) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500754985) (lf 17180524564) (lf 66527500754985) (lf 66527500754985)) (lf 3227941)) (node (node (lf 11745435815) (lf 9150422825756193669166) (lf 11745435815) (lf 11745435815)) (node (lf 1062970472097464516) (lf 124805575901216) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584210991) (lf 90165322481696) (lf 7584210991) (lf 7584210991)) (lf 3457381))) (node (node (node (lf 57349) (lf 95666437914670) (lf 57349) (lf 57349)) (node (lf 96218744414351) (lf 1144052855897833596) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101272279) (lf 1022435875822960708) (lf 15101272279) (lf 15101272279)) (node (lf 16577781975) (lf 999895880608383024) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731791) (lf 1080976069681348684) (lf 2214731791) (lf 2214731791)) (node (lf 1515689) (lf 9371981937213971415130) (lf 1515689) (lf 1515689)) (node (lf 17114587351) (lf 972855590743441422) (lf 17114587351) (lf 17114587351)) (lf 17249067233)) (node (node (lf 14832328845) (lf 1144046255204073479) (lf 14832328845) (lf 14832328845)) (node (lf 14430052551) (lf 124805710135316) (lf 14430052551) (lf 14430052551)) (node (lf 1080992019110232232) (lf 8191093041535610290198) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3211577)) (node (node (lf 7046832169) (lf 1116988373153382446) (lf 7046832169) (lf 7046832169)) (node (lf 130856783495310) (lf 138003473989664) (lf 130856783495310) (lf 130856783495310)) (node (lf 13577312605488510992464) (lf 972878680487821344) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3482023))) (node (node (node (lf 1187973) (lf 117659824857174) (lf 1187973) (lf 1187973)) (node (lf 11216124826914660876304) (lf 1135009369001066554) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 104576584825608357357961290) (lf 17181728848) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956185273) (lf 972880879511273532) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812127763) (lf 1117010364258517078) (lf 1812127763) (lf 1812127763)) (node (lf 1126003273486450842) (lf 1144040757645852772) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12986944728738600452128) (lf 1153040261392826382) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227913)) (node (node (lf 14899396750) (lf 1008905284121002028) (lf 14899396750) (lf 14899396750)) (node (lf 7047094345) (lf 17181925396) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 140747555192854) (lf 1941675) (lf 1941675)) (lf 3162439)) (node (node (lf 3959808043) (lf 1080966177230815290) (lf 3959808043) (lf 3959808043)) (node (lf 1794259) (lf 1044959919126413348) (lf 1794259) (lf 1794259)) (node (lf 958547) (lf 990899676335603744) (lf 958547) (lf 958547)) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828890909671468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 1144031965176905814) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 140754334122032) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 8560081973902582349860) (lf 1859795) (lf 1859795))) (node (node (lf 11476885643) (lf 139650057355271) (lf 11476885643) (lf 11476885643)) (node (lf 1466515) (lf 9372062994310682837068) (lf 1466515) (lf 1466515)) (node (lf 16980353243) (lf 7969669056758351577100) (lf 16980353243) (lf 16980353243)) (node (lf 14020088513050675347516) (lf 8560181070686570725444) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214797335) (lf 123154228609120) (lf 2214797335) (lf 2214797335)) (node (lf 17248526521) (lf 1022408384273760268) (lf 17248526521) (lf 17248526521)) (node (lf 108203214782563297027211302) (lf 999900278654697492) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162391)) (node (node (lf 99517413499043) (lf 963869287981432878) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921925) (lf 1022413882771505178) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389500973) (lf 1153024869035114522) (lf 8389500973) (lf 8389500973)) (lf 3391835))) (node (node (node (lf 1155205) (lf 98967724548142) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 136351522422884) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061571222) (lf 138001326407740) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 999890383050096678) (lf 8121147495) (lf 8121147495))) (node (node (lf 1215980696489771014) (lf 1116994970222804999) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 135252279705750) (lf 9372026971011221946454) (lf 135252279705750) (lf 135252279705750)) (node (lf 69825498701911) (lf 1044912086343876620) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544365527102) (lf 1153042465382170712) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269907) (lf 139646903238756) (lf 1269907) (lf 1269907)) (node (lf 11953940559313576148996) (lf 1022407284896333838) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 1044957166320730132) (lf 66528037642313) (lf 66528037642313)) (lf 3211559)) (node (node (lf 15503515811) (lf 8486466139891008454702) (lf 15503515811) (lf 15503515811)) (node (lf 1062970472097415308) (lf 138000520839200) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194343) (lf 1044925280483049504) (lf 16175194343) (lf 16175194343)) (lf 3211625))) (node (node (node (lf 598023) (lf 1080959577141149742) (lf 598023) (lf 598023)) (node (lf 1071953480082833550) (lf 8855401027962940342330) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 136904298930391) (lf 124807857963078) (lf 136904298930391) (lf 136904298930391)) (node (lf 66527500640313) (lf 8191345257408394657840) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3288473613) (lf 1135019265209892940) (lf 3288473613) (lf 3288473613)) (node (lf 12416622745) (lf 9372063002007264231514) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051161) (lf 1153012773601722382) (lf 53332690051161) (lf 53332690051161)) (lf 17249050865)) (node (node (lf 14765211788) (lf 1144050653720461432) (lf 14765211788) (lf 14765211788)) (node (lf 15503777987) (lf 124807186710548) (lf 15503777987) (lf 15503777987)) (node (lf 893003) (lf 1153018271696814102) (lf 893003) (lf 893003)) (lf 3359035)) (node (node (lf 12416524455) (lf 9150620984139798331438) (lf 12416524455) (lf 12416524455)) (node (lf 62127843418129) (lf 17181728800) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074417) (lf 103359462211616) (lf 132507192074417) (lf 132507192074417)) (lf 3375481))) (node (node (node (lf 1253521) (lf 123157382692869) (lf 1253521) (lf 1253521)) (node (lf 11879702673) (lf 9371981919621785370682) (lf 11879702673) (lf 11879702673)) (node (lf 104576584825607806998102042) (lf 1044959922616074328) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445854497302812360888) (lf 8117540273311982485564) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 945853788618670227) (lf 1144031962157006934) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 68723570860077) (lf 1144052852273938532) (lf 68723570860077) (lf 68723570860077)) (node (lf 140752589668572) (lf 846759197344448532) (lf 140752589668572) (lf 140752589668572)) (lf 3195149)) (node (node (lf 158336117121048) (lf 1135006073687605292) (lf 158336117121048) (lf 158336117121048)) (node (lf 15638012103) (lf 1022408384944848918) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 999881586957221910) (lf 1958059) (lf 1958059)) (lf 3375437)) (node (node (lf 11611234443) (lf 963882482523619404) (lf 11611234443) (lf 11611234443)) (node (lf 14430134467) (lf 846767996055027750) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 118753162035232) (lf 974899) (lf 974899)) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 95666437472263) (lf 155653) (lf 155653)) (node (lf 12550758539) (lf 1080976072835465292) (lf 12550758539) (lf 12550758539)) (node (lf 14832836805) (lf 1044959919260631078) (lf 14832836805) (lf 14832836805)) (node (lf 2023669) (lf 990910671452045344) (lf 2023669) (lf 2023669))) (node (node (lf 1646761) (lf 12080414727) (lf 1646761) (lf 1646761)) (node (lf 132503030833297) (lf 8265123241897275113548) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224362949183415074970) (lf 1130531064717836382) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1024123) (lf 140750776483902) (lf 1024123) (lf 1024123))) (node (node (lf 1252013892092182534) (lf 1035947769988956250) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1548469) (lf 9372081023002843512934) (lf 1548469) (lf 1548469)) (node (lf 811075) (lf 101158828113940) (lf 811075) (lf 811075)) (lf 3162383)) (node (node (lf 2617548835) (lf 8043699245025388494892) (lf 2617548835) (lf 2617548835)) (node (lf 6107537483) (lf 1022425977131155478) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 8191345243114743496726) (lf 1663147) (lf 1663147)) (lf 3359063))) (node (node (node (lf 1597575) (lf 94566926286892) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 1117012566435889242) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511405016791359471638) (lf 138001057972280) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389599349) (lf 8191246171619522560036) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887797105876965343236) (lf 963872580610506759) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1098981675520925874) (lf 8855446079352376918102) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16980386013) (lf 76971182915596) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 990910671452045392) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5972893717) (lf 1135030260326170720) (lf 5972893717) (lf 5972893717)) (node (lf 17181409456) (lf 1022424876948422668) (lf 17181409456) (lf 17181409456)) (node (lf 9076870068535266394310) (lf 999902477677985812) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195163)) (node (node (lf 810742502202318980) (lf 1080962878293278766) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 51132458639373) (lf 124804905173018) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484301) (lf 1044919782925271066) (lf 16980484301) (lf 16980484301)) (lf 3318163))) (node (node (node (lf 188423) (lf 963865983540641799) (lf 188423) (lf 188423)) (node (lf 91277957943850287122169894) (lf 1135033562015170662) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332287348809) (lf 140750105632828) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114800375) (lf 8117396151526836600880) (lf 17114800375) (lf 17114800375))) (node (node (lf 11745239183) (lf 981896878013235276) (lf 11745239183) (lf 11745239183)) (node (lf 171531867463720) (lf 9298167939321234718810) (lf 171531867463720) (lf 171531867463720)) (node (lf 15101321431) (lf 846754799297921038) (lf 15101321431) (lf 15101321431)) (lf 1153061709118554334)) (node (node (lf 14698111123) (lf 1135033558861054054) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 140752723230734) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 882787994900365334) (lf 136905372803303) (lf 136905372803303)) (lf 3457325)) (node (node (lf 3288670247) (lf 8265123225404600696878) (lf 3288670247) (lf 3288670247)) (node (lf 14966907023) (lf 124807723647008) (lf 14966907023) (lf 14966907023)) (node (lf 1958119) (lf 96762392346656) (lf 1958119) (lf 1958119)) (lf 3457387))) (node (node (node (lf 598041) (lf 1144009971924451374) (lf 598041) (lf 598041)) (node (lf 62125695672361) (lf 981886980059775034) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711884953) (lf 124809065988176) (lf 16711884953) (lf 16711884953)) (node (lf 141303956300009) (lf 972878680488017976) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 9731956877) (lf 981902375571374166) (lf 9731956877) (lf 9731956877)) (node (lf 34638576050203) (lf 8855473106447699329120) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689952801) (lf 140747018321934) (lf 53332689952801) (lf 53332689952801)) (lf 9482770506747171700960)) (node (node (lf 10403111055) (lf 810743601981407276) (lf 10403111055) (lf 10403111055)) (node (lf 5436416071) (lf 16844980244) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 8191183113528157863958) (lf 811083) (lf 811083)) (lf 3350935)) (node (node (lf 12416589993) (lf 9298276001523035996206) (lf 12416589993) (lf 12416589993)) (node (lf 12396716465226405969936) (lf 846766896543399972) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1153054011731837160) (lf 5369217056) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3187075)))) (node (node (node (node (lf 286727) (lf 126452897726469) (lf 286727) (lf 286727)) (node (lf 26941055082509) (lf 981902378591273046) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960776290500) (lf 1022420481317765168) (lf 120960776290500) (lf 120960776290500)) (node (lf 2007219) (lf 999920069864292384) (lf 2007219) (lf 2007219))) (node (node (lf 1812062219) (lf 136351522529400) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 1008918473428697164) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 639588115048153100) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072827) (lf 17180524606) (lf 2072827) (lf 2072827))) (node (node (lf 1253527) (lf 1117012563415990362) (lf 1253527) (lf 1253527)) (node (lf 2072765) (lf 138001326563388) (lf 2072765) (lf 2072765)) (node (lf 1859747) (lf 17180131348) (lf 1859747) (lf 1859747)) (lf 3293455)) (node (node (lf 11476983971) (lf 8855473077860397006892) (lf 11476983971) (lf 11476983971)) (node (lf 13758980235) (lf 1022438071759241238) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 1153049058022850582) (lf 8389533805) (lf 8389533805)) (lf 3490135))) (node (node (node (lf 1597603) (lf 1080958476085460999) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 1035951071677956192) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610110881943) (lf 1044959920468590648) (lf 122610110881943) (lf 122610110881943)) (node (lf 2040053) (lf 8560280132286187012132) (lf 2040053) (lf 2040053))) (node (node (lf 11610988683) (lf 1008908577555300357) (lf 11610988683) (lf 11610988683)) (node (lf 12416606359) (lf 1080981565830103126) (lf 12416606359) (lf 12416606359)) (node (lf 16980353229) (lf 140746883858444) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 999920069864292432) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416393367) (lf 126452763508836) (lf 12416393367) (lf 12416393367)) (node (lf 13356277955) (lf 1022435872064864268) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 999906875724562452) (lf 62129454243941) (lf 62129454243941)) (lf 3277089)) (node (node (lf 10847144904496058220550) (lf 7896044228741662457902) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121509793800333) (lf 1044959918455324698) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1153049058291286042) (lf 1957999) (lf 1957999)) (lf 3514795))) (node (node (node (lf 1237127) (lf 981880385338818606) (lf 1237127) (lf 1237127)) (node (lf 97318524510375) (lf 1144046258828066928) (lf 97318524510375) (lf 97318524510375)) (node (lf 12691792317210438467608) (lf 17180680254) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783975) (lf 990888681219276848) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433743) (lf 112159112331340) (lf 1433743) (lf 1433743)) (node (lf 1405189058262794264) (lf 1144034160576069722) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14967070935) (lf 1153003977508569102) (lf 14967070935) (lf 14967070935)) (lf 17249067261)) (node (node (lf 12550627475) (lf 1135039056419192944) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 15233974292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803273) (lf 999881586956828694) (lf 136905372803273) (lf 136905372803273)) (lf 3244337)) (node (node (lf 3825541157) (lf 9298167915131978907694) (lf 3825541157) (lf 3825541157)) (node (lf 122059348295822) (lf 16844980256) (lf 122059348295822) (lf 122059348295822)) (node (lf 1958063) (lf 140749299908640) (lf 1958063) (lf 1958063)) (lf 3408241))) (node (node (node (lf 1253511) (lf 112162266718284) (lf 1253511) (lf 1253511)) (node (lf 91882494582086001678942224) (lf 9298167921729048674362) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1794139) (lf 138003608223824) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 8191345261806441168952) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1204243) (lf 1035945570965700694) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 9372081019704308629600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287299617) (lf 990869989521752078) (lf 53332287299617) (lf 53332287299617)) (lf 3383707)) (node (node (lf 10335993998) (lf 918833291573428268) (lf 10335993998) (lf 10335993998)) (node (lf 5973286981) (lf 138003608223764) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 8560136009401529499670) (lf 1941731) (lf 1941731)) (lf 3260741)) (node (node (lf 1400875) (lf 981886985428484154) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 124805576261668) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804336) (lf 17180377120) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3416479)))) (node (node (node (node (lf 548875) (lf 98967589584901) (lf 548875) (lf 548875)) (node (lf 90673421238059478307651596) (lf 1080981570393604182) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134155184308420) (lf 1022435874480783408) (lf 134155184308420) (lf 134155184308420)) (node (lf 2023603) (lf 140752387293216) (lf 2023603) (lf 2023603))) (node (node (lf 13624254603) (lf 138550545711111) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 9371954907919625748556) (lf 12148170899) (lf 12148170899)) (node (lf 123709890977997) (lf 738667307118788620) (lf 123709890977997) (lf 123709890977997)) (node (lf 2072701) (lf 999920069864292414) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 1144034161046044762) (lf 14429642899) (lf 14429642899)) (node (lf 16980091053) (lf 124803965255692) (lf 16980091053) (lf 16980091053)) (node (lf 57731273252903) (lf 1044926379994693652) (lf 57731273252903) (lf 57731273252903)) (lf 3277077)) (node (node (lf 10773096719422698307588) (lf 9372080991117006307372) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14698504387) (lf 140754333909014) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 140747823382554) (lf 7315693645) (lf 7315693645)) (lf 3277145))) (node (node (node (lf 172037) (lf 1144008872278605868) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 1144037462735044704) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 1022424880169648188) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007221) (lf 8560081975002093977638) (lf 2007221) (lf 2007221))) (node (node (lf 13758734477) (lf 1080966172666970119) (lf 13758734477) (lf 13758734477)) (node (lf 16577257623) (lf 9298194958719975735382) (lf 16577257623) (lf 16577257623)) (node (lf 1826911) (lf 1153018271025725452) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 140753058463824) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 136348368306276) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 140752723214348) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 999917870841004052) (lf 66528037642341) (lf 66528037642341)) (lf 3260709)) (node (node (lf 15503532199) (lf 8043699246124900122670) (lf 15503532199) (lf 15503532199)) (node (lf 990904631520952460) (lf 124805710135328) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523735143) (lf 972867685371379744) (lf 8523735143) (lf 8523735143)) (lf 3359079))) (node (node (node (lf 139271) (lf 1035923578652311559) (lf 139271) (lf 139271)) (node (lf 792729753094504590) (lf 8265060181606887161914) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14564384969) (lf 1022438074846249028) (lf 14564384969) (lf 14564384969)) (node (lf 2023655) (lf 140749300170800) (lf 2023655) (lf 2023655))) (node (node (lf 3288473615) (lf 1080976068271767559) (lf 3288473615) (lf 3288473615)) (node (lf 1515673) (lf 9298239996915272777818) (lf 1515673) (lf 1515673)) (node (lf 1827031) (lf 990869989521358862) (lf 1827031) (lf 1827031)) (lf 141304224751857)) (node (node (lf 14832607387) (lf 1144046255808168048) (lf 14832607387) (lf 14832607387)) (node (lf 15503794375) (lf 124806381305876) (lf 15503794375) (lf 15503794375)) (node (lf 1117020816129196200) (lf 8191102048734865047574) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3227961)) (node (node (lf 7046897705) (lf 1135002771931299886) (lf 7046897705) (lf 7046897705)) (node (lf 1071978770662473870) (lf 138003608223776) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510992432) (lf 990893079265738784) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3359091))) (node (node (node (lf 1253509) (lf 119858847760389) (lf 1253509) (lf 1253509)) (node (lf 11879702701) (lf 8855473085556978401338) (lf 11879702701) (lf 11879702701)) (node (lf 104576584825608357357961242) (lf 17181925456) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956054201) (lf 990895278289190972) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3422740499) (lf 1135024762768031830) (lf 3422740499) (lf 3422740499)) (node (lf 9224218816401005428890) (lf 1135039055815114852) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025212121) (lf 1153049057485979662) (lf 123710025212121) (lf 123710025212121)) (lf 3260681)) (node (node (lf 122056126677134) (lf 98967590043692) (lf 122056126677134) (lf 122056126677134)) (node (lf 7047159881) (lf 124804636344342) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 8191237156723686408214) (lf 1958115) (lf 1958115)) (lf 3227975)) (node (node (lf 11745468587) (lf 1116994974249844794) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 140752723410980) (lf 1728707) (lf 1728707)) (node (lf 958515) (lf 1044942872669356064) (lf 958515) (lf 958515)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 918828887084204039) (lf 1138821) (lf 1138821)) (node (lf 103915728511141) (lf 1008926175378800730) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106488855) (lf 846777891659677752) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 1153018272636338212) (lf 1859763) (lf 1859763))) (node (node (lf 13624369291) (lf 139650057429118) (lf 13624369291) (lf 13624369291)) (node (lf 12550824099) (lf 9372081008709192351820) (lf 12550824099) (lf 12550824099)) (node (lf 1810651) (lf 8191029985643268849676) (lf 1810651) (lf 1810651)) (node (lf 14020088513050675216444) (lf 140750642348100) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3825410071) (lf 123154362826848) (lf 3825410071) (lf 3825410071)) (node (lf 17248526513) (lf 1022413881831981068) (lf 17248526513) (lf 17248526513)) (node (lf 131407277777063) (lf 1044936275599491092) (lf 131407277777063) (lf 131407277777063)) (lf 3211543)) (node (node (lf 6641602578041397330052) (lf 981883686490947630) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 42336231399437) (lf 1022418280818081818) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 140747823628314) (lf 7315497005) (lf 7315497005)) (lf 3440987))) (node (node (node (lf 1351813) (lf 837765197262700590) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 138550545711204) (lf 34637904994319) (lf 34637904994319)) (node (lf 9076770979996205891734) (lf 972880880249536572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 140748628934694) (lf 8121147479) (lf 8121147479))) (node (node (lf 9961448974183116652550) (lf 1135009369739460666) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135252279607446) (lf 9298276023513268551766) (lf 135252279607446) (lf 135252279607446)) (node (lf 69825364451415) (lf 140746884251660) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457101795695841518534718) (lf 1153043564893814872) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269899) (lf 139647037456484) (lf 1269899) (lf 1269899)) (node (lf 13490495683) (lf 846754801915494414) (lf 13490495683) (lf 13490495683)) (node (lf 66528037642281) (lf 140753058463764) (lf 66528037642281) (lf 66528037642281)) (lf 3227943)) (node (node (lf 15503581351) (lf 8855401021365870575662) (lf 15503581351) (lf 15503581351)) (node (lf 14966939847) (lf 124806918242336) (lf 14966939847) (lf 14966939847)) (node (lf 17114734831) (lf 91264834125856) (lf 17114734831) (lf 17114734831)) (lf 3309929))) (node (node (node (lf 204817) (lf 1116988373152940039) (lf 204817) (lf 204817)) (node (lf 1071952929991475342) (lf 9150548933142830039098) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101272265) (lf 1022435875957178438) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164312) (lf 1153042462697816112) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5435957261) (lf 1135019265344110668) (lf 5435957261) (lf 5435957261)) (node (lf 16711622837) (lf 9372081016405773746266) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051153) (lf 792711605111881742) (lf 53332690051153) (lf 53332690051153)) (lf 17249050849)) (node (node (lf 14765490330) (lf 1144050653250650119) (lf 14765490330) (lf 14765490330)) (node (lf 15503909063) (lf 15234220052) (lf 15503909063) (lf 15503909063)) (node (lf 909411) (lf 6936804516513626652694) (lf 909411) (lf 909411)) (lf 3391803)) (node (node (lf 15637749927) (lf 9298194936729743179822) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192777) (lf 17181925408) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363505) (lf 972880879511109664) (lf 141303419363505) (lf 141303419363505)) (lf 3408249))) (node (node (node (lf 1384593) (lf 123157382996064) (lf 1384593) (lf 1384593)) (node (lf 16174686383) (lf 9372026955618059157562) (lf 16174686383) (lf 16174686383)) (node (lf 122610379350171) (lf 140752723837016) (lf 122610379350171) (lf 122610379350171)) (node (lf 9445854497302812229816) (lf 8191327249606954909756) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1243006692703223812) (lf 1008926172224684122) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12685107381) (lf 9150666050922397696102) (lf 12685107381) (lf 12685107381)) (node (lf 140752589668568) (lf 972859988789870612) (lf 140752589668568) (lf 140752589668568)) (lf 3244301)) (node (node (lf 158336117121040) (lf 1144013272942362668) (lf 158336117121040) (lf 158336117121040)) (node (lf 14564270277) (lf 1022413882503069718) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 140747555340310) (lf 1859787) (lf 1859787)) (lf 3457357)) (node (node (lf 11745452195) (lf 981896881033134156) (lf 11745452195) (lf 11745452195)) (node (lf 14430134419) (lf 1022424878693253158) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 120952453726240) (lf 811091) (lf 811091)) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 12080685063) (lf 548869) (lf 548869)) (node (lf 6862972516324592599178) (lf 1117004869854494796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16443482329) (lf 140752723427366) (lf 16443482329) (lf 16443482329)) (node (lf 2056437) (lf 999917870841004064) (lf 2056437) (lf 2056437))) (node (node (lf 7379454317793767374980) (lf 126455917879398) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686377) (lf 981896875664425036) (lf 16174686377) (lf 16174686377)) (node (lf 9224371956382669815962) (lf 140752723886174) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1040507) (lf 118753162035262) (lf 1040507) (lf 1040507))) (node (node (lf 10256777027746147745798) (lf 1080983766262743130) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980091061) (lf 9298276037806919712880) (lf 16980091061) (lf 16980091061)) (node (lf 811043) (lf 103358119804948) (lf 811043) (lf 811043)) (lf 3211535)) (node (node (lf 11208532131) (lf 8265060173910305767468) (lf 11208532131) (lf 11208532131)) (node (lf 1679563) (lf 124804636737558) (lf 1679563) (lf 1679563)) (node (lf 9224444023323630321834) (lf 1153042460952985622) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408215))) (node (node (node (lf 1204363) (lf 1035922481221517356) (lf 1204363) (lf 1204363)) (node (lf 130304812884109) (lf 1135026964945403994) (lf 130304812884109) (lf 130304812884109)) (node (lf 103367511432038939215052822) (lf 1022435875017654328) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121131109) (lf 999889283538616356) (lf 8121131109) (lf 8121131109))) (node (node (lf 81000834017446539126980612) (lf 963872583899070522) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098979476296319140) (lf 9298167937122211463254) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1843421) (lf 972854491231813644) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345131196) (lf 999917870841004112) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3825475609) (lf 1135030260460388448) (lf 3825475609) (lf 3825475609)) (node (lf 17181376688) (lf 1022425976460066828) (lf 17181376688) (lf 17181376688)) (node (lf 9076870068535266394278) (lf 140750105313300) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178785)) (node (node (lf 1368103) (lf 1116991675312308270) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 137999044706330) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484269) (lf 140747823775770) (lf 16980484269) (lf 16980484269)) (lf 3375457))) (node (node (node (lf 319495) (lf 963865986829303854) (lf 319495) (lf 319495)) (node (lf 91277957880799342247591950) (lf 1144040761269928038) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 66526963769431) (lf 124807723647038) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 8191183127821809025072) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 1008918475643289676) (lf 11745222795) (lf 11745222795)) (node (lf 171531867463704) (lf 9371954915616207143002) (lf 171531867463704) (lf 171531867463704)) (node (lf 15101321431) (lf 140747017977870) (lf 15101321431) (lf 15101321431)) (lf 1148555360443678942)) (node (node (lf 12550627467) (lf 1135033558995271782) (lf 12550627467) (lf 12550627467)) (node (lf 56630687899719) (lf 140754333843470) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404873) (lf 82468741054486) (lf 132506789404873) (lf 132506789404873)) (lf 3522861)) (node (node (lf 3825541159) (lf 981880382990008366) (lf 3825541159) (lf 3825541159)) (node (lf 16040648847) (lf 138001863180320) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 972874282441244704) (lf 16040911023) (lf 16040911023)) (lf 3506539))) (node (node (node (lf 598057) (lf 102266661453829) (lf 598057) (lf 598057)) (node (lf 62125695672337) (lf 8486484160886587736122) (lf 62125695672337) (lf 62125695672337)) (node (lf 136904298930377) (lf 138003205521488) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956299993) (lf 999900278654894136) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11879456911) (lf 1008923973201428566) (lf 11879456911) (lf 11879456911)) (node (lf 32439015923739) (lf 9298194964217533874272) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555800657) (lf 1153029266276384782) (lf 53332555800657) (lf 53332555800657)) (lf 3227907)) (node (node (lf 14966546583) (lf 7527055302971760164908) (lf 14966546583) (lf 14966546583)) (node (lf 5973286983) (lf 124809065988116) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 7305757412386998288406) (lf 811051) (lf 811051)) (lf 3547567)) (node (node (lf 15637815465) (lf 9372062977818008420398) (lf 15637815465) (lf 15637815465)) (node (lf 12396716473473078755344) (lf 1022420480512458788) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 9445818464107210014896) (lf 118753161887776) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3219847)))) (node (node (node (node (lf 548871) (lf 131950321729543) (lf 548871) (lf 548871)) (node (lf 33538393350157) (lf 1008923976355545174) (lf 33538393350157) (lf 33538393350157)) (node (lf 134155184308434) (lf 1022424879364341808) (lf 134155184308434) (lf 134155184308434)) (node (lf 2056439) (lf 1044956066809085984) (lf 2056439) (lf 2056439))) (node (node (lf 9597722763) (lf 136351522422791) (lf 9597722763) (lf 9597722763)) (node (lf 1482931) (lf 8486511192379956658252) (lf 1482931) (lf 1482931)) (node (lf 68725718605901) (lf 639588118269378572) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089211) (lf 990910671452045374) (lf 2089211) (lf 2089211))) (node (node (lf 14429659287) (lf 1135026961187028997) (lf 14429659287) (lf 14429659287)) (node (lf 12685058221) (lf 124803965157388) (lf 12685058221) (lf 12685058221)) (node (lf 57731139018789) (lf 828752495148040212) (lf 57731139018789) (lf 57731139018789)) (lf 3178773)) (node (node (lf 8338730055520019054755) (lf 9150620983040286703660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663171) (lf 1022439171270885398) (lf 1663171) (lf 1663171)) (node (lf 7584194637) (lf 990876586591125530) (lf 7584194637) (lf 7584194637)) (lf 3178841))) (node (node (node (lf 7158066364012550996100) (lf 1116987274514333740) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 1080987067951743072) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311441649815) (lf 140752723574840) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114357) (lf 8560289139485441769508) (lf 16712114357) (lf 16712114357))) (node (node (lf 13758472331) (lf 1008908580038639674) (lf 13758472331) (lf 13758472331)) (node (lf 12416508055) (lf 1135024762163855446) (lf 12416508055) (lf 12416508055)) (node (lf 1810637) (lf 1153012773467504652) (lf 1810637) (lf 1810637)) (node (lf 2089087) (lf 1044956066809086032) (lf 2089087) (lf 2089087))) (node (node (lf 14563877015) (lf 126452897726564) (lf 14563877015) (lf 14563877015)) (node (lf 13624713411) (lf 1022438071088152588) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 999907975236206612) (lf 66527500755045) (lf 66527500755045)) (lf 3326241)) (node (node (lf 10847144907794593103878) (lf 8486340039101441851438) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886822541) (lf 140752723329050) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211047) (lf 828752495148040224) (lf 7584211047) (lf 7584211047)) (lf 3391845))) (node (node (node (lf 1368199) (lf 1008901982968873006) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 1135043457619820664) (lf 97318524477583) (lf 97318524477583)) (node (lf 12691900403601495359512) (lf 1022425980218163268) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114783959) (lf 972874282441506864) (lf 17114783959) (lf 17114783959))) (node (node (lf 1187857) (lf 112156897542151) (lf 1187857) (lf 1187857)) (node (lf 1515701) (lf 8855473103149164445786) (lf 1515701) (lf 1515701)) (node (lf 14967070935) (lf 792711602964267022) (lf 14967070935) (lf 14967070935)) (lf 17249067257)) (node (node (lf 12550627467) (lf 1135039056553410672) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504451858438) (lf 16844587028) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1117024664621465800) (lf 1044917583901622294) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260721)) (node (node (lf 7046766629) (lf 1035923578652753966) (lf 7046766629) (lf 7046766629)) (node (lf 130855441318030) (lf 124809065988128) (lf 130855441318030) (lf 130855441318030)) (node (lf 1974385) (lf 101159230963744) (lf 1974385) (lf 1974385)) (lf 3441009))) (node (node (node (lf 1384583) (lf 112162266251271) (lf 1384583) (lf 1384583)) (node (lf 11216124826914795126800) (lf 1035930175722520634) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52233044189211) (lf 127558583386192) (lf 52233044189211) (lf 52233044189211)) (node (lf 141303956283577) (lf 8560280143281303289912) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1543675923) (lf 1080981567239487574) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124557991190806554) (lf 1080990361923141732) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944728738600517712) (lf 140747018469390) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761)) (node (node (lf 14899429526) (lf 963869287847215148) (lf 14899429526) (lf 14899429526)) (node (lf 7047028805) (lf 127558583386132) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 1153024868766679062) (lf 2056429) (lf 2056429)) (lf 3293509)) (node (node (lf 3154485291) (lf 1008908583192756282) (lf 3154485291) (lf 3154485291)) (node (lf 6107619411) (lf 1022435873675477028) (lf 6107619411) (lf 6107619411)) (node (lf 1153054011597586608) (lf 891820483057057824) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3441021)))) (node (node (node (node (lf 286739) (lf 98967590314028) (lf 286739) (lf 286739)) (node (lf 90673421238057828838834188) (lf 1117010367412633686) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1761367) (lf 1044959919931719728) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 140753058463776) (lf 2056403) (lf 2056403))) (node (node (lf 10403045515) (lf 138550545801340) (lf 10403045515) (lf 10403045515)) (node (lf 1532083) (lf 8855473095452583051340) (lf 1532083) (lf 1532083)) (node (lf 15101305051) (lf 675616912067182604) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366109) (lf 140752253059134) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1761431) (lf 1144034161180262490) (lf 1761431) (lf 1761431)) (node (lf 69823216705583) (lf 137998104789004) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 140749299908628) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293461)) (node (node (lf 88255274378863047984037892) (lf 837768498414829614) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698504331) (lf 124804904779802) (lf 14698504331) (lf 14698504331)) (node (lf 7315693613) (lf 8191102050933888303130) (lf 7315693613) (lf 7315693613)) (lf 3342681))) (node (node (node (lf 303109) (lf 1144008871808172039) (lf 303109) (lf 303109)) (node (lf 34637904994347) (lf 126455917625444) (lf 34637904994347) (lf 34637904994347)) (node (lf 9076798002144061571270) (lf 891816086956720188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 8560118003799113007142) (lf 2023543) (lf 2023543))) (node (node (lf 7527046280383705464964) (lf 1080966174210916410) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101167016493206) (lf 9371981935014948159574) (lf 101167016493206) (lf 101167016493206)) (node (lf 53332690034775) (lf 140746884104204) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544902529086) (lf 8191345279398627213400) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738707979) (lf 136347495727111) (lf 50031738707979) (lf 50031738707979)) (node (lf 55530505183301) (lf 140754333827084) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 140751984590868) (lf 66527500738633) (lf 66527500738633)) (lf 3309861)) (node (node (lf 11745419427) (lf 8265060175009817395246) (lf 11745419427) (lf 11745419427)) (node (lf 1062962225558880396) (lf 137999849668640) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927727) (lf 990882084149297184) (lf 7449927727) (lf 7449927727)) (lf 3424615))) (node (node (node (lf 204807) (lf 1080959577006932014) (lf 204807) (lf 204807)) (node (lf 1071953480082866342) (lf 8486421110491804434490) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16711885015) (lf 1044959921273897028) (lf 16711885015) (lf 16711885015)) (node (lf 2023639) (lf 8117540266714912718896) (lf 2023639) (lf 2023639))) (node (node (lf 5435957263) (lf 1117004866700378188) (lf 5435957263) (lf 5435957263)) (node (lf 2039993) (lf 9372026973210245202010) (lf 2039993) (lf 2039993)) (node (lf 2089183) (lf 140747018076174) (lf 2089183) (lf 2089183)) (lf 17249050873)) (node (node (lf 14832607373) (lf 1135043454465704056) (lf 14832607373) (lf 14832607373)) (node (lf 127008023060679) (lf 124806918242324) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621220008) (lf 1153012774138593302) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3277113)) (node (node (lf 11342766245) (lf 1144009971320258606) (lf 11342766245) (lf 11342766245)) (node (lf 62127843418185) (lf 127558583386144) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 999900278654697504) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3424627))) (node (node (node (lf 1384581) (lf 119858848112730) (lf 1384581) (lf 1384581)) (node (lf 132503030849709) (lf 9150620990736868098106) (lf 132503030849709) (lf 132503030849709)) (node (lf 104576584825608357357895706) (lf 1022439175700070488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136904835801273) (lf 999902477678149692) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403111059) (lf 1135024762902249558) (lf 10403111059) (lf 10403111059)) (node (lf 1126002723126591642) (lf 1144046255204073572) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709958095064) (lf 82465519747092) (lf 123709958095064) (lf 123709958095064)) (lf 3293449)) (node (node (lf 158331889188880) (lf 1080962878159061036) (lf 158331889188880) (lf 158331889188880)) (node (lf 13490512069) (lf 137998775877654) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 8191246163922941165590) (lf 2056431) (lf 2056431)) (lf 3260743)) (node (node (lf 11611234467) (lf 1135009372759359546) (lf 11611234467) (lf 11611234467)) (node (lf 1728659) (lf 1022413883576811558) (lf 1728659) (lf 1728659)) (node (lf 974947) (lf 140750642249760) (lf 974947) (lf 974947)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 963864887183458348) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 119858847842394) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 1022424879901212728) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 8117396144929766834212) (lf 1728691) (lf 1728691))) (node (node (lf 7453250302387237781643) (lf 918836587491065914) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 8855419057754612645974) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853197) (lf 792710503452639244) (lf 14832853197) (lf 14832853197)) (node (lf 14020088513050138345532) (lf 8191345268403510935620) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5972893719) (lf 1035951068523839584) (lf 5972893719) (lf 5972893719)) (node (lf 17248493745) (lf 1022418279878557708) (lf 17248493745) (lf 17248493745)) (node (lf 128108608413863) (lf 103359462211604) (lf 128108608413863) (lf 128108608413863)) (lf 3227927)) (node (node (lf 774711505958748292) (lf 1008905284255219758) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 51132727140421) (lf 846761398985261082) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980517101) (lf 8191246166121964421146) (lf 16980517101) (lf 16980517101)) (lf 3473755))) (node (node (node (lf 1613957) (lf 918829990421299246) (lf 1613957) (lf 1613957)) (node (lf 25841409253391) (lf 139650057355364) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061472918) (lf 990895278759051324) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 8191246172719034187814) (lf 8523800679) (lf 8523800679))) (node (node (lf 1215997189231337478) (lf 1144016568994218042) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 135251876954262) (lf 9372062999808240975958) (lf 135251876954262) (lf 135251876954262)) (node (lf 123710025195735) (lf 8117540246923703418892) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358953183) (lf 1153043565162250332) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1532059) (lf 1080990363332509798) (lf 1532059) (lf 1532059)) (node (lf 13758931139) (lf 1022424877082640398) (lf 13758931139) (lf 13758931139)) (node (lf 108807456308923179341512744) (lf 738672804677025814) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309863)) (node (node (lf 8486285992611741450374) (lf 9150548926545760272430) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624729743) (lf 138001057775648) (lf 13624729743) (lf 13624729743)) (node (lf 1974511) (lf 990883183660941344) (lf 1974511) (lf 1974511)) (lf 3342697))) (node (node (node (lf 335889) (lf 1116988374160179246) (lf 335889) (lf 335889)) (node (lf 1450033) (lf 9298122885732774887482) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 1022438074980466758) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164280) (lf 1153043562209460272) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3288604689) (lf 1144026464464650316) (lf 3288604689) (lf 3288604689)) (node (lf 16711622809) (lf 1035951066443448416) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051105) (lf 1153018271159943182) (lf 53332690051105) (lf 53332690051105)) (lf 17249018097)) (node (node (lf 120958896783500) (lf 1144050653854679160) (lf 120958896783500) (lf 120958896783500)) (node (lf 8486466154191170060422) (lf 124807723646996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007727) (lf 828744800177422358) (lf 1007727) (lf 1007727)) (lf 3473723)) (node (node (lf 11879653541) (lf 9371981913024715604014) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192721) (lf 1022408385884373028) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856689) (lf 990895278289027104) (lf 132507057856689) (lf 132507057856689)) (lf 3424633))) (node (node (node (lf 1646737) (lf 123157382692871) (lf 1646737) (lf 1646737)) (node (lf 11879686313) (lf 9150548943038434689100) (lf 11879686313) (lf 11879686313)) (node (lf 122610245066907) (lf 1022439175968505948) (lf 122610245066907) (lf 122610245066907)) (node (lf 9187586568371679461560) (lf 1153040264479834172) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1243006692703223812) (lf 1008926172358901850) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1548475) (lf 9298240003512342544486) (lf 1548475) (lf 1548475)) (node (lf 140752589652184) (lf 999881586956746772) (lf 140752589652184) (lf 140752589652184)) (lf 3260685)) (node (node (lf 1297089471455625232) (lf 7896044227642150830124) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638012101) (lf 1022418280549646358) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 8117540252421261557782) (lf 1859755) (lf 1859755)) (lf 3244369)) (node (node (lf 12550791339) (lf 1008918478797406284) (lf 12550791339) (lf 12550791339)) (node (lf 14832836819) (lf 1022425978204897318) (lf 14832836819) (lf 14832836819)) (node (lf 811059) (lf 122052099571744) (lf 811059) (lf 811059)) (lf 3473791))))) (node (node (node (node (node (lf 90119) (lf 102263507337223) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 1135019268364009548) (lf 1417261) (lf 1417261)) (node (lf 16443449541) (lf 1022418282294476848) (lf 16443449541) (lf 16443449541)) (node (lf 2007267) (lf 1044953867785797664) (lf 2007267) (lf 2007267))) (node (node (lf 1006739467) (lf 131953476018288) (lf 1006739467) (lf 1006739467)) (node (lf 16174686353) (lf 8486484170782192386124) (lf 16174686353) (lf 16174686353)) (node (lf 1810525) (lf 140754334498910) (lf 1810525) (lf 1810525)) (node (lf 1007707) (lf 120952453726270) (lf 1007707) (lf 1007707))) (node (node (lf 1252047977019793414) (lf 1080983766396960858) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1548461) (lf 9372081028500401651824) (lf 1548461) (lf 1548461)) (node (lf 1892579) (lf 118753161642004) (lf 1892579) (lf 1892579)) (lf 3244303)) (node (node (lf 11476967587) (lf 9298077842039919706156) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 137998776270870) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 8560289131788860375062) (lf 1941613) (lf 1941613)) (lf 3424599))) (node (node (node (lf 1335435) (lf 1035922479140667399) (lf 1335435) (lf 1335435)) (node (lf 6936768500368374268044) (lf 1144034164200161370) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103367511432038389123694614) (lf 1022438074040942648) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566565) (lf 140748494864420) (lf 8389566565) (lf 8389566565))) (node (node (lf 9887797121270128132100) (lf 981886982274367546) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1098981675319574692) (lf 9371954913417183887446) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139103322218701) (lf 990868890009731084) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445872513900345000124) (lf 1044953867785797712) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5972959257) (lf 1144037459580928096) (lf 5972959257) (lf 5972959257)) (node (lf 140750106329264) (lf 124803965648908) (lf 140750106329264) (lf 140750106329264)) (node (lf 9076870067985174806694) (lf 17180377108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211553)) (node (node (lf 56628003282983) (lf 1135006073821823022) (lf 56628003282983) (lf 56628003282983)) (node (lf 100344827939109294114947084) (lf 1022435873004388378) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 8117540254620284813338) (lf 15906480301) (lf 15906480301)) (lf 3408225))) (node (node (node (lf 581639) (lf 981880385204600878) (lf 581639) (lf 581639)) (node (lf 91277957943850287122169870) (lf 1117024661063794800) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332287348761) (lf 120952923586622) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130775) (lf 8560118009296671146032) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171595) (lf 1008918475777507404) (lf 1171595) (lf 1171595)) (node (lf 1405189058262794264) (lf 1035947767908565082) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1843423) (lf 675618011578810382) (lf 1843423) (lf 1843423)) (lf 141304359002361)) (node (node (lf 14698111115) (lf 1144040758115811430) (lf 14698111115) (lf 14698111115)) (node (lf 12027664485213765386246) (lf 124804636262420) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835915977) (lf 972859988789952534) (lf 136904835915977) (lf 136904835915977)) (lf 3457327)) (node (node (lf 7046766631) (lf 8855419035764380090414) (lf 7046766631) (lf 7046766631)) (node (lf 16040845455) (lf 124807857881120) (lf 16040845455) (lf 16040845455)) (node (lf 2089199) (lf 990888681219162144) (lf 2089199) (lf 2089199)) (lf 3285391))) (node (node (node (lf 79791760605869320014184452) (lf 102266662068282) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11215841098488869093392) (lf 9298140900131284402234) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136904298930329) (lf 138003473989712) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303956299961) (lf 8117540271112959230008) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11879456909) (lf 1008923973335646294) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550665770) (lf 9298240000213807661152) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555800609) (lf 1153030365788028942) (lf 53332555800609) (lf 53332555800609)) (lf 3416479)) (node (node (lf 14966546575) (lf 7895990184446622285868) (lf 14966546575) (lf 14966546575)) (node (lf 7047028807) (lf 124809334456340) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 8117414151631694954518) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3195205)) (node (node (lf 15637881001) (lf 918836590645182522) (lf 15637881001) (lf 15637881001)) (node (lf 12396716473473078722576) (lf 1022424878559035428) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1085498367919587504) (lf 120952453578784) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3375485)))) (node (node (node (node (lf 155659) (lf 136348368306183) (lf 155659) (lf 155659)) (node (lf 33538124849165) (lf 117659824586838) (lf 33538124849165) (lf 33538124849165)) (node (lf 134154915823812) (lf 1022425978875985968) (lf 134154915823812) (lf 134154915823812)) (node (lf 2023651) (lf 140752253059104) (lf 2023651) (lf 2023651))) (node (node (lf 10403029131) (lf 138550545711109) (lf 10403029131) (lf 10403029131)) (node (lf 12550840499) (lf 8855446073854818779212) (lf 12550840499) (lf 12550840499)) (node (lf 68725987057741) (lf 7969633027961332547596) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056411) (lf 999917870841004094) (lf 2056411) (lf 2056411))) (node (node (lf 1237139) (lf 1135026961187028999) (lf 1237139) (lf 1237139)) (node (lf 139100905971885) (lf 1022399588180606988) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280644) (lf 999889283538255892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195157)) (node (node (lf 1351717) (lf 9298194935630231552044) (lf 1351717) (lf 1351717)) (node (lf 1794251) (lf 1130525562327777302) (lf 1794251) (lf 1794251)) (node (lf 7584194605) (lf 999883785980084250) (lf 7584194605) (lf 7584194605)) (lf 3211609))) (node (node (node (lf 1089541) (lf 1135001673023848492) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 1117015864970772576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 118211661586583) (lf 103360737296444) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072821) (lf 1153049058962374692) (lf 2072821) (lf 2072821))) (node (node (lf 11611021453) (lf 1035930177802911802) (lf 11611021453) (lf 11611021453)) (node (lf 16577405079) (lf 1144031961552814166) (lf 16577405079) (lf 16577405079)) (node (lf 2072797) (lf 792710505600253964) (lf 2072797) (lf 2072797)) (node (lf 69826975096895) (lf 140752253059152) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14564139161) (lf 131950321729636) (lf 14564139161) (lf 14564139161)) (node (lf 14161600707) (lf 1022439170599796748) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 122052099571732) (lf 66528037642343) (lf 66528037642343)) (lf 3195173)) (node (node (lf 11342766243) (lf 8855274920576303972398) (lf 11342766243) (lf 11342766243)) (node (lf 130306960629901) (lf 140754333941786) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523751535) (lf 882795691481792544) (lf 8523751535) (lf 8523751535)) (lf 3424613))) (node (node (node (lf 1630343) (lf 1008901983103090734) (lf 1630343) (lf 1630343)) (node (lf 131403519221927) (lf 1144050656874578040) (lf 131403519221927) (lf 131403519221927)) (node (lf 12691900407449987383320) (lf 124807723745348) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2089207) (lf 990888681219424304) (lf 2089207) (lf 2089207))) (node (node (lf 1140973581) (lf 1035940073407561804) (lf 1140973581) (lf 1140973581)) (node (lf 16711622837) (lf 9298194960918998990938) (lf 16711622837) (lf 16711622837)) (node (lf 1827035) (lf 78070694543374) (lf 1827035) (lf 1827035)) (lf 17249067249)) (node (node (lf 12684845197) (lf 1144046255673950320) (lf 12684845197) (lf 12684845197)) (node (lf 13490512067) (lf 124805575901204) (lf 13490512067) (lf 13490512067)) (node (lf 1117024664621465768) (lf 140747554947094) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3309873)) (node (node (lf 3825606697) (lf 1080959575597547566) (lf 3825606697) (lf 3825606697)) (node (lf 130856783528078) (lf 138003205521440) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129454063665) (lf 101160438923296) (lf 62129454063665) (lf 62129454063665)) (lf 3457393))) (node (node (node (lf 1646727) (lf 112162266734668) (lf 1646727) (lf 1646727)) (node (lf 11216124826914795094032) (lf 1080966172667314234) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133398212635) (lf 17180680272) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956185305) (lf 8560289150480558047288) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1812111379) (lf 1080981565829988359) (lf 1812111379) (lf 1812111379)) (node (lf 1126003273486450858) (lf 1135033558256894052) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 12986944728738600517664) (lf 8117540248023215046670) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211529)) (node (node (lf 14899429518) (lf 981883686356729900) (lf 14899429518) (lf 14899429518)) (node (lf 5973352521) (lf 17181728788) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 999881586957074454) (lf 1941707) (lf 1941707)) (lf 3342661)) (node (node (lf 3959791659) (lf 102266661797946) (lf 3959791659) (lf 3959791659)) (node (lf 1761491) (lf 1022438072698765348) (lf 1761491) (lf 1761491)) (node (lf 974965) (lf 107757508788256) (lf 974965) (lf 974965)) (lf 3473789)))) (node (node (node (node (lf 548883) (lf 837764097616855084) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 1135024765922148438) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106587207) (lf 140752723509296) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056371) (lf 6789194542823244169252) (lf 2056371) (lf 2056371))) (node (node (lf 11476787339) (lf 139650057412734) (lf 11476787339) (lf 11476787339)) (node (lf 1466531) (lf 9372026965513663807564) (lf 1466531) (lf 1466531)) (node (lf 14832853197) (lf 6936651388628737638412) (lf 14832853197) (lf 14832853197)) (node (lf 14020088513050675347548) (lf 140752387293246) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1677910037) (lf 123152013983749) (lf 1677910037) (lf 1677910037)) (node (lf 12685090993) (lf 1022407284762116108) (lf 12685090993) (lf 12685090993)) (node (lf 108203214782563847118798886) (lf 972878680487821332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326229)) (node (node (lf 10773348921001831055364) (lf 918833291707645998) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1679437) (lf 137999044313114) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 1153018271965249562) (lf 8389501005) (lf 8389501005)) (lf 3359067))) (node (node (node (lf 565253) (lf 98967724531758) (lf 565253) (lf 565253)) (node (lf 34637904994343) (lf 131953475846244) (lf 34637904994343) (lf 34637904994343)) (node (lf 8191327264458147414166) (lf 103360737443900) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523817079) (lf 8191201136722760400934) (lf 8523817079) (lf 8523817079))) (node (node (lf 1171471) (lf 1116994971095728186) (lf 1171471) (lf 1171471)) (node (lf 135252279705766) (lf 9298239994716249522262) (lf 135252279705766) (lf 135252279705766)) (node (lf 69825498701915) (lf 972854491232206860) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902398014) (lf 8560280160873489334360) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1270046982567772170) (lf 138547391594596) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 11953832472922519257092) (lf 124804099473422) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500738601) (lf 140752253059092) (lf 66527500738601) (lf 66527500738601)) (lf 3162407)) (node (node (lf 127005338427555) (lf 963865984480493614) (lf 127005338427555) (lf 127005338427555)) (node (lf 1062970472097464460) (lf 124806381305888) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523735087) (lf 999889283538255904) (lf 8523735087) (lf 8523735087)) (lf 3457383))) (node (node (node (lf 335879) (lf 1080959575597105159) (lf 335879) (lf 335879)) (node (lf 1071953480082866318) (lf 8486466146488078221370) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14564384921) (lf 140752723673156) (lf 14564384921) (lf 14564384921)) (node (lf 2039929) (lf 8191327243009885143088) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 1117004866834595916) (lf 2214731789) (lf 2214731789)) (node (lf 12416622761) (lf 9298276025712291807322) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 1153011674090078222) (lf 1843297) (lf 1843297)) (lf 141304224686305)) (node (node (lf 12617728140) (lf 1135043454599921784) (lf 12617728140) (lf 12617728140)) (node (lf 14430036163) (lf 103360737280020) (lf 14430036163) (lf 14430036163)) (node (lf 909421) (lf 8191147084731138834454) (lf 909421) (lf 909421)) (lf 3309881)) (node (node (lf 11879653543) (lf 8855473078959908634670) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192781) (lf 138004279394336) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312604388730732592) (lf 1044936275599491104) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3252619))) (node (node (node (lf 1646725) (lf 119858848129114) (lf 1646725) (lf 1646725)) (node (lf 11879702697) (lf 9298194943326812946490) (lf 11879702697) (lf 11879702697)) (node (lf 104576584816600607743361050) (lf 1130525566756962392) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445854497302812360920) (lf 140750105477180) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14161207443) (lf 1144031962022789206) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 1135043453861691492) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 828744798566531092) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326217)) (node (node (lf 1297089471455625232) (lf 1116991675178090540) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270279) (lf 1022407285433204758) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 990874387568263190) (lf 1958091) (lf 1958091)) (lf 3342663)) (node (node (lf 12550774955) (lf 1144016572014116922) (lf 12550774955) (lf 12550774955)) (node (lf 14698602707) (lf 1022418281623388198) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 1044943972181000224) (lf 974931) (lf 974931)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 981879285692973100) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 1035947773143072858) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151174) (lf 1022425979412856888) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056518695862450) (lf 8560118002699601379364) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1155085) (lf 918836587625283642) (lf 1155085) (lf 1155085)) (node (lf 846777897163571364) (lf 9298140915524447191126) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16980353243) (lf 76969974956044) (lf 16980353243) (lf 16980353243)) (node (lf 114852565098911132447113276) (lf 1153049061109858372) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214797333) (lf 1080987064797626464) (lf 2214797333) (lf 2214797333)) (node (lf 12617973936) (lf 846753702403866636) (lf 12617973936) (lf 12617973936)) (node (lf 131407143297191) (lf 972880879511109652) (lf 131407143297191) (lf 131407143297191)) (lf 3277079)) (node (node (lf 810740302977712260) (lf 98967724261422) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535388872717) (lf 1022424877887946778) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 8560181047596826542106) (lf 16175177933) (lf 16175177933)) (lf 3490139))) (node (node (node (lf 1105927) (lf 918829990555516974) (lf 1105927) (lf 1105927)) (node (lf 34637770711055) (lf 1080990366486626406) (lf 34637770711055) (lf 34637770711055)) (node (lf 9076798001593970114710) (lf 1044938474623098940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 1153030367398641702) (lf 8523800663) (lf 8523800663))) (node (node (lf 11745239183) (lf 963882479369502796) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 9372081014206750490710) (lf 1515577) (lf 1515577)) (node (lf 15101321435) (lf 8560262104693537964044) (lf 15101321435) (lf 15101321435)) (node (lf 9445881521099734106334) (lf 1153049062720471132) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1794203) (lf 1080990361923141639) (lf 1794203) (lf 1794203)) (node (lf 13758963909) (lf 1022425976594284558) (lf 13758963909) (lf 13758963909)) (node (lf 108807751456828358694338600) (lf 828744798566613014) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326247)) (node (node (lf 1384489) (lf 9298122879135705120814) (lf 1384489) (lf 1384489)) (node (lf 14966939791) (lf 103360737280032) (lf 14966939791) (lf 14966939791)) (node (lf 16175194287) (lf 999890383049900064) (lf 16175194287) (lf 16175194287)) (lf 3359083))) (node (node (node (lf 598033) (lf 1135002772535476270) (lf 598033) (lf 598033)) (node (lf 62125695688749) (lf 9371909862027747311674) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101272217) (lf 1044959921408114758) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466033208) (lf 990893079265787960) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5436088337) (lf 1144026464598868044) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 1080987063388242016) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 1153022669206519822) (lf 53332690018385) (lf 53332690018385)) (lf 17249018081)) (node (node (lf 120958896783500) (lf 1144052852743716988) (lf 120958896783500) (lf 120958896783500)) (node (lf 1646665) (lf 124807857881108) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 7969822184643240591382) (lf 909387) (lf 909387)) (lf 3506491)) (node (node (lf 12416524453) (lf 9298239972726016966702) (lf 12416524453) (lf 12416524453)) (node (lf 12396716473473078755400) (lf 1022413883442593828) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419347121) (lf 999902477677985824) (lf 141303419347121) (lf 141303419347121)) (lf 3449251))) (node (node (node (lf 1384601) (lf 123157383012448) (lf 1384601) (lf 1384601)) (node (lf 11879686289) (lf 9298122895628379537484) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956933029675210) (lf 1044959922884509788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302006923448) (lf 8191345264005464424508) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 151734215417860) (lf 119855693725786) (lf 151734215417860) (lf 151734215417860)) (node (lf 12685107381) (lf 9372026979807314968678) (lf 12685107381) (lf 12685107381)) (node (lf 827491) (lf 999883785980035092) (lf 827491) (lf 827491)) (lf 3293453)) (node (node (lf 1297089471455625232) (lf 8486340038001930223660) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638143177) (lf 846759199962005526) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 8191327228716233981974) (lf 2056395) (lf 2056395)) (lf 3260753)) (node (node (lf 11745452171) (lf 112162266447948) (lf 11745452171) (lf 11745452171)) (node (lf 14564352197) (lf 124805710479398) (lf 14564352197) (lf 14564352197)) (node (lf 679987) (lf 127550328799264) (lf 679987) (lf 679987)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p23925 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ac2d98f7584b606ec5204f73870a0ec27b8c37d01093dbe1c483f1092e120a7b6c72b1ed7146c0334f698e521d4e3eb87528eaf1e8c3ab4f6787da10827b2c45109ed3d8e2cf85e28dd716bc3754f618b5e1aca7afc5bf0bd11fa63e185668dcf1b9c3f44f278d0e0e0c2cb8f268dd71a1c3cc86eb1eb13d76305861d08191bae3cb86b30dd617bc3f386969eb71fdc3cb4f598d0e11d4239855f1e6d3d5e34286b89eab2854779c35b1d851ea63178ef28f331a0c3fa87f90dd61b9c3f387991ea91ba637487a89eab11d423985590be21a5a7a9c62f08193d4609e8f4f85fa0bc27a6c2bf04ba0c7a178c69105e13d0e2cc8f430d653d2e1f983f5005910f632a8115057910de21e8611086d3d261c8838d00593d1e342863d0b661ad228cc5010a313d1628385c306b619442934f439e3e1a727a0c5070a1606f279fcecf0d653cf637587bf0acd1e7e374879e9e771fac3cc438787160e1c0164aed95da1e6279cc52b0a2d1ed63da87fa9e6f17dc3594f358a12142c0164f338b4629347998a388ef71f443bd44a7894e168c3544f338c4e1a62798c5d31e5f1fa43f587ca9e5b3b2c3e44f2b8fee1f22794c3830d0a3c9e3fc86e70f321fd437587e7091a1a5c2f884709e4b16bc791c6850d693c8632a811505713c7e78987f49e3b187421f47b58fbe1ed23e0c7c10acd3c6e3db87d10f113c6617e89f29e231aec78882428d671a143594f17894618bc351477988e20e9c3cb87f70ef13c563cb8f138fee1f9a3a3c7d10e8d092634281f1062a092435d8f118e8e1f443fe4f0f8c920b5433e47558592019c3aa851b8f8e1bca07bc2990c3e03dc15c424f809a146c12781bc855300ec0ea8185033d0a7e14f860b055103ee08f80ef01f605e4786c70f0fca1c9a785c0d702e904de0038009026d3c2614782ee9e0f0a3415c4ec38ca63b0a782c18503393c0631982a283eb01340f981f5037937de0eb81d5045137ce7808df306d237fa6f6cded1bee0d846f94ded86ce0db46f64f0383160812780c37106da37ba77ec3bb1dfa0d7419583b09dfb0dd41d84ef98d2207dc2c24ef78b860e142c24ef5809a07640424eef839e0b02776c0110002072c0c94edb809e0de40424e159c2a173c7004dc1863a3702397c7e50e5d1dc63f187709da71a343218ed18b921b02764c3f109221a3c25f8eec9cff172c1e94aff8fee1d6257dcef109d92bb637387f8959b0d5c0164ab18196095a3adc5a5061208b2175c685062a16dc0f886b91dce0baa314c1150871157657f86850eb62bec57e86290fce1bac3ac87970fea2a54566855d0bee2ac254ac68f09362a52558cef915611276347849d152918a63148afb15fa2bfc3428a3f1d922bb42c88697090e123c7778e7e9d93189c5764e7f8c520c340b04afb8c5e18a418985a51dc118a64c58ec915fa18a424f8acc8eb712cc768449f893e04fc345875a952b04fc3adc4cf071e1202314c98b1d922bf4257898b0c5229cc09e8ec915fa0c2c34582f1852a0bc23a0c71d0fae1c1a314caff131639fc37587411d922bf476986290ff21b9c3cc875b096e2bec54a828d147d2bee7648afd061628fc76d813302b52a560f7830b0d0a2a5457d8a3e9dbf195430f4afb8d1618c41668edf0d552a5634582e1147e11d431883830d56168c54a4629896e0c2c3458685127a18a457d86370d6616ac2db89d7019628fc318828d059a1aac150831f0ae2077412d81b503393b7e2c382a11dab0c7c0c7825d04213b4e7648afd1da62b342448ed515293b4e243868b027e3b7c243868b0ade18bc7694ec99cfe1bac3f38aff0d0a3b24243848b091e2b3454a868f027e133c1c484809d9328fc2cc869d05ee0be4764828f14e539fe57f87590f2e1fd473f8afd1dea3b4477b4ed78d220a5409e82f095633bd476886851dfa2ac431f8ed69dff032c1e74efd9dea3bee08a816c9da312dc25c8acd15621a3c09f8ed09def2bfc57e8ef50d0a3bdc2fb863f156204540b68ef9826604fc566848b08e53bde77a86851daf1acc2db89d701961574566813f02dd157634286b30abe122c2388ed707da29cc2ae8ab09deb1a1425984cf159a122c2698ab10c7e0fb477a4edd819605ba73fc30b095e1a2c73f8acd027e3bdc76e86aa9def1a2c2b78ede9cff1a2c57f8e7f152a168c7624ef58d66157c2384e7f896e1fd43cb868509120e0c23884750bee0fb455886b71dae29cc26982e11cfd3bce25786a69de33b2c3d246298c521a2c36a86a69ddf02cc54a44cb8d1e0fdc2658eed871e11fa775c68f07ee132c1c784849dd312b40ae4ee78ff23b963f5875a9dc712bc3514ee18d1612bc3554edf87e2120a76ec68b0c120e3c2414edb8c621a2c57f86850d5616944c581ef05da0a2c16682a29db31a143cb87990dd61b9c3f387f90d2e155c3594ed78d221a1435982950abe16dc23a89d7026607f417a4ed5890e122c57e868b0c5e168c769c30b0d553b461c783f709093b3e2b387f90f831fac3e04ecd8c46165c34c46b18d1a1b44361455d8bfe134c2db89d7019615842ae86b105da04cc0b746b187d6134c2db89d70196157c2ae86b1022a195421c817308a204cc571848b08e93b2e3fb87f49d93166434b86210c4628fc57d8ec785b60a8a762c62f0d553b0e28385c50376149a2a7c64f0d8915362a680830a9d) (q (ReplayFast.packedGroup 6 0x3f263418fda9edf1a3c7b74fb580763f227a0c5a11f693b4e0268f408d9b1b347694fe58c5619e27f1c35d0a120cbc30f43fb87f20fec0164e7d9bc239dc2758e7c9fc315f47f04f83824600dc7c14fe18af6027479a4fdf82c2056c04780b49fbb16cc28b4fbb8a0e06ec7dd4fdb8d0e1a1456d4f8f8c8e16f428385431f1d1efe31587be9fb318f431f8ab2898b13143144fd799c608e471d4fd58c8e18ac22a867a9fa716dc2d989da9f430fbc20746818c563e8233fc67f0c061a027e8c391018e02727e7c12d025619ea7e6c5bd070a0f3a7e5c62b07e2187a7e4c06d0042067a7e3c1f11f853ebe3248fae9f870c547e14fc5850208c27e1c5b71e271a0c7894fbf807a3efa7e0c6270b221a6634186988e871f443a14fbf88ba102a7dec039007a0ee234dc6830d353eee2a186451f553ee62de85e89f1b0fb425d84729e271a647898f8c9f6f12ec359428f80760a3c17f82a69f6b00e401d827503e608aa7d9c8911f4718b401d828d1f453ec60e08c028b7716ec3604faf85aa0ada7d6c2d506493eae2dc85249f530fc424d84108bcb16fc13d85e49f4f0b5432486789f4b115421a47b18fa21ec27d1c2d505493e8622e840e8e0701043f1870301713e7e2d985149f3b3e5c1f34f9b8efe1f1c39546f18fae1bc40334f978f0205dc3b1872c8f0f019c3c381929f271ebc3ef87ec9f2304ac0424f89885210b40b84f858f1a1c663f187188de71bcc0334f179e2e1c727c1cf8101fa1e3c387c7e50e1d2a4e2468a929f030dac22747918f221f5c7bdc72902fd3dde3a787a30e153d56246848b118d3ce607681048ea71d4c3a547d58fbe1f543004f338fae1e42795c7251e371f8c3814f178fae1ca2771c2d50cf5246e320841f1e36145237cc7e50df1240602487f5809e0f323e1c2f910291efe231867a8f6f240447f80848f2f246448d80848f0f1cbc37746f38de603f43e387128a37019c28d87928ec31e443eb877c85070a0c04247318fae1cc23acc9391276021235cc12f01091ad614382850109192e08d81290841104e34584af1d89102e205860908251706346864b0b821b02357c68b1e2d12fe345862f1dc50b8e1718f5113e512f63ef8786890b159c2e88f2b0f7d0b8e1718a4d1f1215b418587a885d316bc25d863f1e7d0b963b2876085c70b8c17284d5149d0b9617184b3090a25dc2d38a050b42291c2d782e50d661fd43fb87e7097e3e02172c48512ee168452385af05c612cc2d38a050d12161c31f8a1505ca1ae43fa8f290fee288c3f384bd1f02123c51742e58c7a29042b885690f2d0b8e24289770b4e281434485710ad21d6452786af1f021fbc3f387d10fee1edc3fa82e305ca288c35a85f90c7a3d5452082e90f2f0c544d281bb04e6095235ac5a1148e16bc51c84ff0d1215c42b486b5062a26941398f3904a90b962d08a470b5e3dec25d8a151f063e5c35a42e3890a25dc2d08a470eb2293c2d38a050d5e3e043f387f70f2e1fbc3e887c30b5e28e427f86890b0e0fac1f88a230706159c23b847105ca0b8c25d8f328d5f123435783f114453d567c4848512ee1d6452782f71eee3d54799ca151e663e0e31e8a410ade15a47cc4f33890a25dc2d08a470eb2293c2d786891e661ad27bbc315134a3dd613983229eab12144bb85a1148e1d6452785af0d1215c42b4863f1e661ad418a89a5019609cc12b4f33890a25dc51c862709fe169c50286890fea1fec3fb87df0fce1f547c0860107d61aba3accf890ada15a436146b18fa21eda357c56f0ada121c246847f1445132626486b0890b12143fb87e705f21a242c38f811e662814247848d145e288c2608f84890b1abc51184cf0d5e288c09f856f0ada0fc424246af8d5e3e0c52746af83de1a242b88759062a269435780cb1eed1abe3df87f50f6615c42b48f55140a167c51c8a4709fe032c7bd825b0d5e3ce60d281bb1e7229027aac5870ae215a41c185670a02032c7ba475983de0be43ac868905ce17e43fa8f471f1a1adc52085b709763d544d24f898b0e15c42b48f83149e1a147a889f31f12288c7c88a470b3e177c2d0859d140a25dc5268a39070607bc24684ff1f021fbc3e887c30ace16dc55889a49f233e0c5278f5113e61a142c38f910fea1fdc3f38f931f221fd43fb87e7147213fc3fe87d10f863e0c52785af1f12288c7a889f30d0a161c1c1856703de25dc2d28a4d091a3e027c8cf83149e3e442598f89144612ec50a8f970ade15a47a38a411f330d6c1e44f979ea227cc18a89a5022a3e5606581709f233e0c52785af1ea227cc34285710ad23e4435986b91ef218d431f8315148228544d281bb022a095418e82ba9f233e0c5278f5113e61a142c387f50fee1f9c7c88f93940a169c2d18f3312ee0be45264f918ffa1f443e18f83149e16bc7c48a231ea227cc342858707063ca452685a5147225dc27f81ef0acd3dee7a889f30d0a1acc35c8f79062a29047bd89a49f1f0d6c2914f8d8fea1d647c5c6850d6a17e41734f8987e215bc2b684cf093611fa174c6890ade15b423f8485090e04cc7c082e915fe1f9a7c3c5d304ba09527c2c56f0ada121c09f84809f0713542b685690a9d3e0634485870d2e3dfe3138a389efb0fb425a84709ef718fc7aa44bf891e123451784bf14453de631e85b30d653d663cc8f588d4b167436c86a49eef) (ReplayFast.packedGroup 6 0x3c050401180c6017c008801520f10abe15782ab0c3d42f6158861ea1771cc485cc6fb014141e6050907901f942de07780fca16b1c3c07e50b38e6a1c52858c18303551c160438704a10303f48408104a127021c05d470581721c1437c80a29f173b2c57f8f8a8bfb1a242fa87bb0eba1ff47c545f58bea17f47918ee79dce0b9a566c3fb212610d40888acca15f07740cf4f319e621a5a83fcf4920fd42b60ef819ca157192415b4f71807a3dc2854c08d016912a61c284a9203d429e3d1865ca14b12ec81250a38c76111425a841ea14339ec73884e31bb5427e2fc82e6a13b034c0688dc2a137022c05c4ccd81be035466643e58e3a040a1efc3df00be0f9284cc36f18d9425e2ab8696a12b371c72a84eb1c9d424e1fd8438a123187421c47f786ea1fda847c7a30ff542360c18192843b08740ce508b895a1032778cef109e142262cc869ca10f3c7c34e50858b8606e4293508381fa4206387871aa0ff170c2c2507d8b6e1aea83dc6230d3541e637e8712a0ef18dc35b462d8c9218b283ac63f0d6d41ce0dd82bca0e317dc2af8470a0df1ffc3f8906d9eae1adc2ab906b8bde1a5a826c63720991f8e2db87e2a0d30a5417750678b8619441ad8522a0cb0dfc2aa506385aa0bf41905061859a417e1468f00a0bb16dc7ab4ee38c923b8a82dc2d50641416614b81bca0af0b3414690558c66414e18182a2a0a307cc116504f83e6095a360c64f0d813b8e3158ee288eb2bb423a46c38b8e1b0a826c6971e3e1ada7ccc5c31f31158e2b1847085eb0bd40a982eea097023401650498b321a5a823c6450a4d41162db89d69ff7165c7fd462d8c5a0b6c33d4ed99db23d62821c633081d1a46294852483fb07f434850418f46197a81fc0b30b4e07cc139822ca07b17ec3dd4f6d9eda05d281dc30306411b062e386c0a073188c7f34ec78c5a3b1a81bc07d068140d6319840ca0670d04205503187de1032817cf1508e911fe1f8847ea05b171c362502b86b200b223fc38f08fd40a638786eca04f169418986aaa04b18dc311901ca0471644313869683ef07dc348420384063d2a810c65106b60fbc22884348d230bec348501f8b4e02cc1db501d9db211c42ac855f0d2e3c7c359501b8f4e1e943738ecb20331a5c2ab86b2a02f3b2c23890158abe1aca809c4410cb5404678f8698831306240cd500f87de1022806cf3b08e1402e19b876300cd4026312850e8f071e0c3ec50078c56118433d50058dce1f6a801c1e70aa14006312852d0cb93ffe0fe82ee9ffb1bbc137c73d04dd3fee78a869e9ff312a427e4ff7871e0fc424d847e9feb074c0e287d08f530c2c3d44ff3870a0f22253c30b094d3fc613c827701093fbe24483830f593fb624b83f108fd3fae2448f429fd317243614fe7891e3f762cb86968d47168c31786a29fb7188c7e5c597091a3df47e2cf150d2d3e7e21484689f1b168c351c4b10d453df61f6848d1e870e0c2384f3983ba068a794c1e50aa13c4613f827d01093bf6377873d04e1246e222865a879715dc1e547f786560d7235fc5c70d7d1fae3cf84708fd308f43dd47e58a5a196a174c68505d11f8e3428f108ef31a1c3bc47df8d063d0a3eec50112351f5e2c58f28849316dc12447d3809e3bf23e8c5011fb9131632a84c48f9f1a3c7e547c780863ce23e2c5011f3d1ef62d08fc48f671a147c647ad8d0e3df2287c4ff0a1d14562808514832b00d40ca4197806a065a0c9c03503250cde01b8336867300dc19c40a580620292053c031014d028601880a0814700c405140a9806202a2082c0430209041e02181068207010c08140bb808202ea05cc041017102f602080bc835701140d541a9808a06a20d6c045035903fe01980fe81fb00cc07e4349808e0d221a5c04706950d1e0238346869b011c1a646b78d0a1ada28bc5010a2d1eae3f587ac8c031fdc30047838fee1eca3bfc7f70f051dae3e3876a8e671f1c39946fd8f8e1bf23a6c7c70e991c263e387088eeb1f1c3bf47738f8e1dd200cc7d700311da63eb87688e771f5c39d471d8fae1c72388c7d70e211d963eb87728e8b1d943a2478b8f561e2a3ddc7d10fd11ebe3e887ce8f471f7c3ee476f8fbe1eba3b1c7630edd1e563b187bc8f031d8c3ca47778ec61e023b3c7630eed1d3e3d187ba8e7b1e8c3a747378f461cf239ac7a30e691c8e3f287668def1f9439146f58fc61cda300c7d30c01159e3e2856680cf1bdc03346ef8dea019a376c6ef00cd1b96376806680331b9400c42e78d120b9a176c68905d91a5e34186968d3f1a0c34f469d8d061a72766c6831d991aee34286ba88eb1a1c23a44798d0e11e2238c68708e111ce343847288ef1a1c23b451189fe14422ddc68d0b753eae2838faa9f7b167c7dc4f098b3e3ef2352c68b0d49093e0eb824e9d8b1a2c76247a98d161ea2253c68b094d1a463488f089e0b07547824ed18d1a3b420dec04d03790d76027835c8d831a3436046c38d1a1b0a35fc68d0d7d1b1634686c48a9f1a342a7419d80760672240c68f09010bd634882f488ff1a3c23f44838d1e120a353c68b0d4d0636285818c8663142419845278a0e149a05ac0390169149628385248a47141c291419b8076066a0d1c03b0345067e01d819e834300ec0d04341807a0d02177c69105dd0bce34882f28d571a2c35546a98d161aa2351c68b0d45))) (q (ReplayFast.packedGroup 6 0x33c3824f69810e033c05c42c982ea3da4164515d81fa456e38791598e4e05d28abc0ed21b703f486d870ca2ab1c9c0bf50c781da44c2381c7030e49007e02390c68037006c00f8084a0f31be483c4eef82423bbc86ed0dd01fd454e1968340a2a3003c07e514f83ce154a292c5c30a49453608f90b6812302440498584a29700cc0bf87270e521c3c8a4c6f1001203f205dc23f017519b60ea866ca28f1ca40ba46f380661bca8a2c087073e0292353c4a30c5e1a9a318c3ef087d0c3e1878630a2870ef41e28584a28300ac1ac81bca27f0714160513d8dde44ee3ab82c0a273072c16051378382060c0cb513587de1154315840e8dff045c37f51338ee63dac0028346a26305dc78680fca25f106c5c8512d8b9e220a895c0371ed544a604a8f34a24f2e9c2758ba2a24b0b3c2e04b4181a22d02891c5cf179144860918bcc9dc3169430383131dc102a61cf80db0151447e0a88b94a23b045c0768102a237141c86aca35147214bc51b4fb1a1aa31541b48c6c97bb2f747d88bf0a23317842a65117824e047c5b250e3807600e4117408981120282857c50b215d2d0e5a18a4097bb07340e38bdca1ab0dc41b68c4e8f0f060c3c350bda1aa1bb285ac0d701be2c9a851c6f10dda1bec83cc70f20f13f8e378870701713e1663684eb18f108e62e782389f072fd460a81c318052fd60e881c717e909ae1bb826a98eb31d463184e118d131d627584e318e931ee5b284eb16c1041638f8104970703bc7c14b45820a3e142254b438a56291a56fd0db0e49170628585c092b7256c56e853315c5256e296852f15bd24d62868bc291730464082488d808e010c5c1488381ba3bf242dc0c1079d203e285878f83c2067a3a7c4b507da11ca214c74f0ddd09ae283850908520d7211cc23904d51e0663d8c7109d62f622e0c1df033d147e0eb81bc8a37171c26a854e885f16bc31b8f2281ef010c07b8cca865f146c22542c78dde1d5c777414d8ad215c412b40f7808e01146738cd9065e147428f8521058e03dc33b90e30cf103de07b804519b20ab466f804719ce0cbc28e8cf3085e0534678442f808a336407b82a919ae2d0c5a2804719ce0cbc290851d19e60ac421742c7808e339c0228cd9065e1474679852101ee2d145a1860b055a0aa466f8cd7058e33c4217d0c10f023392197c0f7008a33640238ce700962d145a182b305620ab466f85c1085a10bc7ea8cf1065e0b1c67945c1808a33640238ce70fee33942e0862b0552335c1978cf30f031434441432f83b60cba2e0c04719ce1fdc66f804519b22d147f1837706f2401c67882a919e6339449a8cd6865f0de42a942c78c56053632c888c81ef011466c804719ce2d145a1863301ee0ac421740f78c66011466c804719ce2d145a1814d01ee04ac096832f19be33c428e865919e503de0a68781058e18cc0228cd9008e339c0258b4516860acc15882ad01ee3f8c66f851d0a3e06e4679865919e211a415284c700763d241e742fba16a1e3a0a6c781101e0b1c319804519b2011c673804b168a2d0c15982b1055a03dc6718fe30c3e06ec0dc85c107e6216c016895b062a22e40a682fb05e11e061638633008a33640238ce7001201545a28657198a03f438b87812146011c673805500b21054216844d19e10b1e0238ce706f233cc1bb8cf1008a3364004805500ae331407e87150eae0ab41638cde926b19642868934a147012c15982b1055a19e428e8fe2885f10bc219861e865f02041ae832f056642f24cfc4eb19d919b60c2819a8ccf0fb4851450f852a194c15c429b8c4e267a100c29b04020bba249c6250a1d1206333866d0c3d0e261c48493090143b687687d8a22b103c1d5840ca227192415c51118c7e0fb42f64ffb9efa12347fd5011a0221aca2f6c48b203917ae2f685690bd5443e78a8476a00b18ec24584450d2e401432d510d8a2a196c1a184410869442e3f787af0ba13ede31f8fb69ef71bc47bd51098a66196a883c4ab1d893e3631586d51f1944163fd87a30cb5440e3708324886f134c08a8436a203036413380a10df21d223d5c7ab0cb51e0e32d87830a29068e0f081a2a1ff0df41a050fd8f3e1fc434e50fb851a187a87cc5af0b1a0f5c2e850f784ba174a870c38305d1080e30e90e104060bca878d0f10ff9429e85387faa1eb0fbc234450f8a66143a3d5c7ab0fb543ce1f884108faf16bc25b87d70d6543c63d785d2a1df184433e50ed9d961aca875cf2d0d6543a61eb848f09d9439e79685d08abb157457150e5847e06a277bcef706b9438e33a8669055a14921dcc5c504a90ece86d86e4875f0ee42b783b287530ebc1d485849f2f037c7cb83e0a1c30a6c10082f2a1bf03f416090dd8eae1c5286dc7190205436606b8031008603b437950d78e4e435638780fe8f230194030805d0f22112a1e8c67506fe154a1e5c3cb07a135d602380431ae909ae377873d04d5434e2758ebaa1a301fc23450cf80f211a2866c103002a06a27f6c3891fd9432e3018611081943262b48577076d3b062e78ec09e63162c79850c786ce1bc2862c28d21553c7632a81151e3a10f2861c6530b8a06ec29246318b4a0aee31886aa856b0aec30982b4858f196416350c187fe101c30f50bf870a0eda854c0e321511cd607680fc8dff03b4840406380c6017c03281930e6a1c5437f907981fa) (q (ReplayFast.packedGroup 6 0xddc1e5527186a20f2a262c45107de1312937c3ef08aa10e2866c0cb07991e1e0e087868e3b1c7439d90cc9e2f3c5c88e526d86f600f402480e50d7145be091916ea4d718cc1534f638b7a3d8a8f8c79f23e13e4e8cf8f93204549a607686f2a4cf0e0c3dd5111896e4442810c4c32041146631e8518a3cb167c8f252659db6021402483ca876701141d952638a5214b42918b02a4c301ec2aa43a7870612241d3525f895e4976189925b8b4a3b1292cc11f0de53dd61838f748993171c26452578a5e14b451b42bb8b460aea92acf3b0f59108e02380430845494e3d384eca4a316b42e8524f8166089a926c4c309e90b9e0f882e6a453194491440e9818203a2925c5bd07994926065816a8bf717ec7f54edd89a63b72923c3d70b1a1752901c13f240549162d785d0a487035c7b649878b1a261a920c4cb08d148fe099815c968b04745a2523d84be274a91dc34f066148e624d813f02b548de0c2878ea4471b8491152358d1207bc2c787ba8813124c884833308821022884c62522111a9e36d86a6a467131c27c4f65894a3d92288c6250b261442918c62f0d49413e06582730b96413a917c44509d948b618189a6a45712dc7f5522986b610fa913c59d0db217921dfc3bf0b09489610b821f0b09488e14085a11f714886056813b02b9487e32d844109e94876056838b076d486e2c082569e9b16b47a652198a66469a90bc58b0d2d485603c8288a3570d5c1984563809601240b5417b8fda1f9c3ea8f5b0ac505e60bc805b02f53bae09f8eea8f1346ac3c447ab8a661eac24952138a5e1452908c6371ec12bb63d98aed1f6d483e2d78fb6a41b141c2a68c88a3b3194c8ec4f5f862a10ba188c27b1ebd0aee18882ba930b163c2c68984a417032c2e58eff0b06095a904c4d302d9481e2ce86d90d51481614682cd056d40ee166903aa407133c76e4fff84f6094a14ac29505fa3ffa083cf17020d45d63299174a40316dc8bb51ff836a0ada28cc5b30a313f0e17c81ef0b323f0a7a7c3151f5505260a48f4ea3fb14cc56e42c7839e0b1a7a6c52f23963d342e943b983e609cc1dc51fb8b121eea8fcc0ef21bd47de0eb8288899b193c8b943f78caa0fdc08a84cd0871471e14b91c6a3eb0e3c24151f380760a9a767c5b31d9d47c63f88fdca3df032c12951ed8b7a179a8f5c3011dad47a678d80bc9f5716dc79145f58ca63eaa2b2c5650be9479e09c80f8a3cb0e141da51e3870a407a8f0c4e91c9940b626a902ca3bf040421043a58ef60e928eec653056d476e8548156a377131c8dd51d98b86148a877c60921dd475e1b886f0a3ab19142914527809a013c2934afd8b5a2bf28e9c7f7079147460c281bca39f16b429786390a2d4736220865e9e573cac0bb51cb8a5e18e432e418d852e06328e4c10b026102fe05880bf01d1471e14c802c898306ec15b4389898204fc1c446918e8e1ebc12185d3034a1a428e2c1a5057e0ada8e1c03b0072089a2e4c5c90a9d470607380b4960b02cc0b04afd8a5e174a579cb0515e614b457e51bf8a662c028dec7af0ba946ee1c28efea37315a42bb83b0a36f16c42e951b582c2039c7ef51b38a562c0a1dcc1bb077141ce3299072a363012c0248170a35f06d412951ad898e3b728d5c6b10a313bfe2e58efea01b3edc1f684bb201a1fe28d4c2810b4217a28d3c7b10f5e144410485d2a34b06ec32990c3056e14a415f865ca34714a42e951a181820f2a0c6c1fb036a06328cfc5910c4e1442817c383091a40bc811519d8b1214cc3d887af09260e742e8519b8a6643c6853842e9f0f16bc2c4842f0a6643c213ac5c5218606ec2948f8684ab16fc0f982750b4209541548228a3331d143f9514b823e452a83fc50720fd2b362698acc9d9f1a14767513b839644ea17dc12305f544ce0239132a263047c89850df8242437a3bcc3830ef11c160678704a2ef18dc8bb516389ba458a86cc11921b10f460f383d08beb156c2fa44a78db6129a07dc03301f5465e09080fea32b048485b514581aa45128c9c11f01f943160e58192a00318e4800508d83824232249c58909250b3e16790c4a10b194c842509d819e424a10ec1dd043940fe06a909c999b03846664ff58c7a3fd23e8c307207d1f1e31e87d08f8b045c3e346d78c7a1f12357c6d70d5d03de02080f6a20f168c8834f0580763c128c1c5cb0196096a767c5011d9e3d1a149c2932305414613a9050a323194c29346b983c61ae28c7c37d0aa506560c18194a31b15bc1e7518b8b960f328c4c5a10bcd1da601b87690de2003419b40638af2160c1e940118022018a382c3a30e09461e138809b8e9a1caa04cc09b013216128c2c32b0681460e148802c8e071c0c0bb41458b7a0e142cf8584828305140a08f34a3033cbc2ea46af8b3a1aba867cf1b0e3202e4007810284b301f4867425384b215e4129517f8b62091a8bec1f304e60534116480190023d5a8bdc2951ffd3c1e1668f06a2f3182c15c51778c4640428bac5b90a45436e07690da8e6b045c39a51738d9e16ea8b8c0eb01f945be7b58713216d45b604380cf014545861949160a2d713a47cb516986ee0212118c0471ef5089e11385710461113602386f285f70bec2264adf95be05d28b3c633055145960ed82b6a2c7047c86344d18c9a1344816516186c60d1a241c3f10905436e08b90daa2bf) (ReplayFast.packedGroup 6 0x183c28386071e5219e2982d281112d4c0e78d93018e4a05d297fc15108214ba69748a50a5fb4bec62c52f9a5f22f1a84cd09906e60dc46315099a13231e297dcc6d0a262ffa97ccbb30a262f52602cc0519114bde1b6837318a13186626850d17d13016602851318c14bd66448c570a1a2fca49ac93517a905062be861b028124062b9857b120113f625284fca5e70dfc978c1e51dcd4bbe28592cca5db2c8c1d08c4ea5d72edc1048bc0a5d325ec17c89f6a5cf141c0f3918ea22b44541a04a8995122baa972cb13176e082c5d852e3833a0a7411652e183b606f28b2d165056d4b7e6038be104162c728b2c5070a160a1413d81bc8ea7459477342c3839e0374138426997762edc161875304d10a0e285803b03ba0a0c0ce52dd8a0e1424216835c85e71864303840e8283050417952db8c1e186c15c4935926a2ec28d9d1b315f1414e86e82c0958b15cc2bd83cc9527186c303905295132a242458a9295132b142478a88964b3164626839f16494b660718084a5af049c7bd52d597e6305c1058b32a5a7076c76952d1860206ba967c5cf182d086e285821b259b07740ce512397aa448c5db52cb86f61032964c00f23253ca633d837f1e5144a607a9128a58f0c0c52552c586fe1542961d05714954b065278a3d0a5a291295fc0d70f6b047c0ba45199ef21ed428c52bd9c1e3abc2718ebca577383c75c84eb1d5d46362b4918ca57304f495a52b789d2139c75452b5822a482276fd1c71dbd4ace1858412a14b0fb4852510b8b2e188c297910b1fb9494e245925325633cec3738feb0be24a52957c5bd009e01241c283cc8fcb18e43f252ad8b7a15bc2f152ab86ee0f22954c54323a94a9e07e8015032d2a7654e84b909762b0254ecaa3096e2a72952c4df1bc51f3e32487ce8e07021c3815169809e45a2951c385067a46aa950c5a50d554a7e2568160a53b0c14353529b824a3dea523d057148d4a6617c81ef062a4a5e2db85f2a52b12347ee52938c2218744bf46bb8c7a1aea948c1b923210f4e1c880c707a547ee27f91fa9e470c0c0ad4f13890e0582773c5070aa517ce7898f230be63b9a791cf230bde3c4a947c6cb0f514a362c586988d3f164c313848d0d3d28be82b8a2ea51707840ce528987da4a1e25d863f20391fa612087e8a50b023c01652839d8606ec1e18252a50318cc01d82a4935b0a344d6527f89c63a1200cc7110032015407e527d8392099c3a587310de2002c0c9524f831e493a53bc7bb14ed246e31d891aa4f30bdc8bd50518b4241421dac3b50761443631c910c876b05541da52638a5a14cc5838b030b72498a914c343238b14b436b47838a5a1e0a8ced19d0581410615f9040a33f16f41e4519d8a6e072c8cf517fa2fe13c406e80d7042545fe07080db0425429e310860b2349405e7ad9016a13f46748064f9d824e037c7ce50858dc209ec2f5506f8c6e48448479108a057430c4df4fc582a20ec27c6c3151ead044e914835b1f3242140898f488ac33d5c35b8561213d3b4626383ca8f131e242134afb84c20f642ea4af78b5e3d5a53cc1ed04be45fa53bc7ef204529d60778a73823e4572534c5c303720f3c1e480c72055145e3f687a30fde1ac431c86210c16180c28b91c50cb929963688ed094af0de40f085548983182c30184c08b7f16fc13d85e6935b0b3479046d38c6e429c90845418a5e14ac57b442988521502364d21107ae2bea363c37706b9095618382548d7f165c24485f70bde3f147f546a38daa1ea21c4c4891e4e41bc35b879f0bee48aa0d7c389035e29a4321c6db0f5106be0d78a570d46190c2de86bf096613542678a7914ca18fc1f68fef07061224806879b0b6e12f44d680cb0d8e107c1a190cd0b0609ec12b46c7835e295c32183890b3a11143638a748d7f190c1c4859d0d7e1b1e36984be8d7f0e2435f81af14ae1b1c53c84b914ea18ec22286a31fde0e0c244879b201a12f42db8f67135a04047ca46c78c860e242ce86c9097d190e3518389035e295c32187a71e763fbc35f464394e60e2432186bf893e2992321c6a307ae0e240d78a57096a3fbc244879f09da1ffc5368a7909aa190c2228a748c87190c36386be94db12e452ac63f1ec11a8e1c48a5514da29e436586a294db29b4765838914aa168c0d78a57097218fc3598f610b6e29cc4d686d9062129b652a8389035e295c3ec86a31f1a1b2c36c8a7514f229cc31b8445221229b21c4ca7724f20e24534848f0916295424e8a64a4f329dc93c87e7204629b293cca77071229a428d8a79035e295c31f84b91eb63b2c359855f0b6e1eb44d6920314c90e261c484c914f1486616a86490cf525fe08582d305710e2693c8a5512fe0e24532497fa4fa131c4bf84f508ba29d24bfc1af14ae18fc5368627097649e452a927d0b22131c8dd84a9135a13e44bf85b71f6e40443fe92190dc229ca93cd27914da189c0d7927b14ad49f65368627035e295c24884a114ca295493dc4bb1f9549e67648a64a4ef0c2c8834f1d8916408a458c59d097d22be2ce86d9097d06be08a84d3115e22c40d78f1d087a0d5c14c829724f106be08a865509a622bc458927703b206bc790861d053210fc1ab9279805a05ce063813b02e549de93a81150caa134c0de82970c62195408a82b9116222bc269835102e203041698084a4eb04542698f94a4e7)))) (q (q (ReplayFast.packedGroup 6 0x20240334537807e141c496880b0a6e019a3b0c36f07c21d842254b43808e01145fe4b41824e0494612478781be2d0239ecf9716c110a60198035169d0ece63c912f18bd09a61ba8be6816f141c88d8b43260e14cc51f409597b202dc00a8b37012a0df41d982690ce24b9a1d9c507261d09a600a8bd9016e2cdc5a58bbb02422f240198509012a0df41a083970a0e2edc07081cf07663b9c2a886570cde17345e6873d06de2c4c60682691766011437686f90e1e4544052426997762edc0e792d3046609a21d9cbbb17922d2c090850906fa0d04024803d0af615ac28581db03c22ecc5d883b3179a100c1db808d005a03ac07e913b0e290ece0228bb701c22d2c019844106de1cf46068786812b2f545e483711696311458980db189a02540908123177649b45e6409588522ec45e18bb3008a2f540e68035007a1bb43878095216e2e5204acbc3176601242858509012a44a40168b7301d60eca626cbc9188a2c4c06d8b4b17aa0dc42148bb1039a00d4024803d0ae615f42b591230bce4b94115882b189a44a45c08b72989b20ac5898b4b172a022437d81590de2100c8904c4580921424285803d011a00b430c861b188a2e7c07c4c458ae615ec28381690222474a390c08d00921424285803d005a15cc2bd86190c360d0459e837502a20f240b480f888532f54024803d0ae615ec2b585070a1614245e483710e422eec0e98c4d16964c4459e803302422edc89185e7076e0384071808d005a03ac6278bcd0852195c379893f260e24c2214c37b17922edc070912317aa0dc401e8507188a115423187f7010a2f1c0ea804725f210a2627cbbb17aa183c30384410cb219f46224c4d97aa1c845dd860f0c0e100c5e6867d0cb24c44622c5730ad6448c2f38a468e432f545e483710a1614240ef85c1033a0a745a5803318662f340918c450e420eac10e8341176e0dd488f80e103a22f1c023916e8e4300cc10383710afa15ac589822d01b641e498b8721176531162bd901f167930ce024803d0af615ac284837b080604bc1a092d9076d307630c860708193036285820725164b925fdd2cf19112d0e2838b4322352f9e30c85090c0e422c1a04b9f82724c2205bc015016e15cc2bd83cd0ae615ec30c85090c0e0dd41e7834104d6422a5c0c11724d12d76284837d168b12b41a04b3d8c32142430392cb06812c8e01e85730af6186430d8507009e1fdc7f083cf086203e256fc41b1689203e02580f5101d256e337854c8e7b1864284860706fa445238dc57b0ae60f3a00ac01516b90d7e0ec8a2e85070b5423442398092412a078c11901e22b7a0ecc50712b5005600a81d9183a073c0e58c0d26222f9a00ac1d925b6313c0ec8c1d024200cc025828306be1c4c38d873d167a010437686f90e5e08e45f3919501fa2e7c07580150326203c591916d041e4bb45c08c32901f142c2848039250908e6627871b00660a0c0ec8c1d02421cf459e80410dda1be41af87130096186c28585090c0e00ec11c82a301fa03ac077802d173e023c5918c4d22d908e60ec9311181a010460e81210066142c154880f03422fec62a820704711cf61af871303b230748ca8163173d0d7e39e835e9787075c390c24d1da50d7e0198c4f0506076460e81211ed600240ec90df18390a0e1af836f06c64c4c62841f78e4e1c3c8cb41e3810e02820ecc033189e1c840ec8bfb0e7a078c6068bc3023e31140e18045046e3ff41418c5683c72f0c0f18b3d20062c8c04381f703b22fec39e80450e421be4019811f261a2f9c0e08fe2a007142c10e8be703b22fec0fb872f0e1e423410390e5011e400a872c57b0ad647041d8815120072e7c8a68bc283c707dc38780491786047c0f1803918a702348b88f3483c707645fd81f70e5e1cf40f18be716464c2c18b8c32989b4bb45c0c15318a5078e02481e303ee1be4285803b033a08741038b2320f2022408b8b9f22522e0239ecc4f0e37037c5e141d98e42313c0ec8ed30e36038406a8c0d049a2cf2390c35f18991c6e38d82ad1702045c98a92688e370764769823326361c8438f873d0e121c6c606824d017a2cf238dc1d91da608cc283850b039207445f38c55224a06742a682070b9a09b20fbc71b263607da626c507189e0dbc7d88c510cea453a141c5070b9a173c62a86710a9907de5fd8739263207dc1418c55038e31340d4818317ce0b342e04c4d988a315c11b831d1819144e06f8176850715cc62b857b0a0e19c48a78379079107de0fb811f178507de62287390066142c801828318aa4bdc98b8c4d03062f9c01d85c103be067414e81f71866144c59e80d3019e4462289c04b0a0e44a45cf82e10a2606ba626d0e503562cf4289c51307863132141c283188a04ac02580450e724c745f3818321ca05a459e531d83ce142c01d808506be313c37680db01c24466591821d1819400e0e181c7181a446462a42838256012c283807d263a07040e181c717ce303462a828320054c76066807d008a141c37692f718aa453c33a8c5106de313a98cc71b26314c6e1569319a23a2e0298bc045038e1bb298ac04500862fec1568b80a233141c62b867122314bde1af92f706ce4c4e96e8c4ca623186c303821b054642ba978c35f25e23ec2987c1e50bc21542986d2ef040e0282985c20f21194c2609d8f34a60f14b42958a469e53) (q (ReplayFast.packedGroup 6 0x76408f8017002a00142018b3d072e0a9c394877d07be304417dc0dd02fd0a9e2b58015000a100c59e857b076e02540ec811f007a15cc388823118a60f32118c7110ad600540028403167a15ec1db809503b2047c01e857304d6314c1e741d9802e00540028403167a0e5c1bd80950a0e2d9c5a980dd04621fdc13592dd08aa2da45a384dd023207642a685cd16c205f47cd83de83b30054002850704621fdc22a8451012a100c5b3826b16d2137451780170ae615ac5b685e703b108c600a800508062cf41cb8095002e2d4c06e8b5f16c20d8c5b384e904620fa43bb872d02f108c600b800516a6141c2e685cf16de256c5b64017802a00142018b3d0af615ac00b83b680bb32048b18b90803f0d8c7cb401781ce0054002837b007a15cc2bd801724da1fd435c4017812a005c08f8015000a142c10e8429080603fc38987150eae007c02e823109d2138c5f78c2718fa072c1358c5d008e09a61b18f6a8463025400b811f0a16087407f87150eae308489c8bea80c30d9c7b5405d812a017406f82c11841007e00b8095023e03fc387872702f1005e00a80050a16087421480e708060dec04a803d16ce2d8427480df002e012c09692dd0d7202145af8b55037e011c1b1929a802f2d1c96d8095023200540028b6108062d9c27480e7167a0e5c1bd803d0d72013c5af83630e79001660e801516ba141c2858231000a06fc00f8c79002e07440e385c1033a304c600829d043a2f0c8be81bc803f00141188015183a426404a850b0a12007c0e881cd00c20eac1a0837500ce0ab4134821d18222dec60784eb08361e42134cb4f17d62ddc5f484eb01da2b7a033c50b1f0608745ee4061800a007c0e3809500ce2ffc275806080cf001400f81cd046206fc0e8814100ba30741568067063a1e020a0c57d0ad6142c5ef92e30b81019e283850b037a08cc5e18067169e2c5c5bb8b3921261d0488e40678a16067410d912520a212941af406180c201740df850b16a22c645ee819d040e050200fc00500c201740df8231012a142c7c28b6d003e067410380671662050683c915480cf2db404a8c1d0462001400a8f85003e142c28483ab043a0d047c183750f220ab41d9401f80c2017404a8bdd055a431c5c8401798f207345f64005800a09a462d8017012a318c06f8c79222e2d94019801f0699005e0028015213202542838c75002e2cac03387f708622e2486c8c7a80cf08c400b800516564264153809518ea318c06f911718f643644048b8902ca449a00bc095002a30740028c6301be08c484c85090756445c63d834106ea0a9c4048151224d00161188095000a1e04275801701ba0c746084017812a00142758231183a426413482a7024e050401986ed00ce1c3c3b3832f1012449c00b8151164d005e62c919321b2005c5c2834b055a4bf2151d2c90145050604a8c7b000b08c484c8269054e02540938005072e0a8c0a082fb1ef5050660e8015213209a40028397054614241a0806f0462025401e815102aa12940a0914b16922d641f088ab05c22d6a1f0c2a725ad0a8e00a80950f0e1c8485a4005983a4264151826900090d36394817f01290bee019803116190a9e5a182ad1119001604a8127002a00f417d82a7065e0f843be87770e223ccc2278531000a2d7c019914d00ce2e84020888d22522cfa002c765003e00141a4852d122e1284464432f812a049c62c80470832106c6348b8502ca2e8c4048b60854f005404a861b0a16181c06f80dd216a30441d5821d02aa0a9c25289fc85f7049c225878d0ee20bec06f80dd0f0e3164608834d17864bea17dc44b0f261d848998c5884d309a400a42a3812a049c00a85070a1231b47c280df05460dd43fb8341082a0e5c3b042a3812a049c7c282a3166231b406f909918be011c0188f7a8547317c023809518da037c7c2812721322db401982fa8463005460e9099012a14245a0844d04620a8c63c8c6d16623e1406f83ab16da0d04019837518be011c17dc32f0dda0ecc387880f229a2eaa151c015183a113411880951682426428482a3184a308458e8b5509d6037c1d5803306820dd460f8047065e1bb420d870f16fa45344078b9a8547307400a844d0462183c303867d012a2d0484c86190a12126c84584a506820dd440582a318c62d9459580df02a21bcc0778ba68547121c30d86070cb228bc27084eb18f62c9c62c815102aa449c15180ef140a28e451182fb0b26105c3bc480b802a142430c8607183a422c1a083750c1e19f404a804718b631642758b22901303bc379444d889a07440e981cd180e4c445f0444d9856073c0e58c1526222fc2118c44d012a035c84c823122962db2118c015183a2024226809501ae00c45a09099101608c460f4809889a183c303867d183a20245918b649013113404a860f0c0e19f45a08015183a42644058809164719642528a2e9013202462d480b8a120dd45a2444d812a2d0400a90990a0e31d47c28c7b089a30940e9880918b61fdc21890d9171120260e9809501ae00c402390bc889b025400a8f8518f631d406b80311682426401e84eb1842074c226880918b2011c376870f0ae615ec39a8b85009644a41e64809812a005428387f7086243645c2444d812a005463a80d7013e449c2268c5907862c8a226c0ef089914de0f38f708a6300fc29b852d0a62) (ReplayFast.packedGroup 6 0x1140208d751aa6332400c8051011a326c0a580c30b3e3c140ec8d511b0e064c6ab820b105605fc6bc419381ca47da061cd75018635e40228d53029600640c98f051aa2023464d839f10362334105850d1aae17746c341939af2052c0468c9b008a354c6ba8f0503b235446c3817f1262234c2868193230a35ca0a5c08d193600640228d531aea169c2d081d91b0e052c0c98d7902fe234a0a5c0190b4e35d48c28d731af235d40228d53003216840ec8d870b4e023464d817f073e234a046c019008a354c6ba8d79011a169c11185a11aa207646c3817f029624c20ecc1db06f214742a8408d808233246bc80190ae215a45c78b8d21520e5c1d48d831a96015402c916a80a301440ec8c9a80a302341038051008233240228d53049a355c004805704163544336829d1ac6437c67e41d980a2014c02c805702aa35e46c18d4b19fa13a48a5408d80a200640208cc903ea326c071808d044a076405a41f5808233240228d53049a355c119800700ae44020c9c3751af20e7c6b94051808a354c0208cc9049a355c119800700ae35a40c980512202326a028c0451aa60104664824d1aae064c119801900a2014c02a805903b242a4111927d1aa107660228d530376172400c80470b4e20d428c8826832701146a9820704123c146a8414b8a1a030e6b9807b86ea461200cc04119920064061801900f601146a98d750326062c0a585210379064e0208cc91aea2e3c5c6914282970104664801901ca355c6b78d7901c6326c03d80451aa635d45c685790b06062c2a781bd0a3a361c2f3817f10ae254418a8f0711663be4415866d0416354200cc041199201146a98d75007e064c1de8d7903ea14741ad8d8702fe076400c8857101a23bc534863f049222cc0a5816c803307640228d531aea2e3c0208cc9171a064c8a181f506b214741e285e70bc635bc0228d531aea14840208cc9012e0c7401f82b90a1e471c4018315100d002e028800d001600240038053003242e20eccd75008233245c780451aa6064c0fa8b8d2286062c10b851b06b214840ec8097007e204404291c712fd05fe0bf85cf1aad085e0228d53036607d66ba80451aa6064c5c7804119922e348a1818b078a35e402381bd03ae076c28d8d570bce361c2e7893f0a3225420ecc08306a606f20c9c041199201146a98d75171e2e34128914282ff17340208cc9008a354c6ba8b8f171a03940eb824d051205fc8a181f5008a354c0eb8041199209345c68b8f1aea05fc8a18097007e148478391411b120c7415c8805238d05fe2e680451aa60104664824d03ae03941448221193601046648207000e014c02b90bb1aea002c5c78b8d040e064c8a1821702fd064e103821f02ff064c6a84141a18a42cc8ca4095853203e202dc05b000a0ccc30c860725fe016c00b86190c3603e404a8b3701aa2f2207dc005066618643038410812b00e428585090471016e02d80db002e2f2202dcb13002f42d419780df00b6033400285070a1600e410e878717d601240468bc31e6a2ffc075817f0a1a31b40a081d91746005c04a8b610e2a1d5c07d913f02d230841e88c7483b3142c10e8beb000a0ccc2bd856b211a081c7e280b4802f1e1c0248039011a005c79a414181be1e1c0248039011a3cd4075805b028105fe06f850b065e08745f5878717862ffc0248039011a3cd4075805b226e05063998713012b03f45b04067800a0ccc17940178c32186c07c4005868202540ec811f000a05d200ac1bf03a2074c0e68141180d00163938015000a076404a870f229a005c2018b3d072e017439a806702fe203c5c284e9171505fe00b8015000a100c04a8ba309d22ea2033c017002a00142018095165a2c4458784dd02ca2cba02ec6f90e1e0a8a00bc017002a00142018b3d0af615ac1db834102fe019c1188c6d182a01740e78c2a8463019c00b8231054e074c0e88c0684630dc41b3834b18b21ca40278230854f0d040ec914b0129019e2b5817f068200540028403167a15ec1db834d0756019c02ec05d008e0d8c15343ab802e001400a85730afa141c28581bf1f0630cc12b81bc854f02540ec811f10122e045d5880f1721019e1a682a706c6011c002812f0ad6005c0bf8341002a100c59e857b076e02540ec811f072e0dec01e80b11dea019c4048b8107562e644078b7a854f0d341538005025e15cc2b5801702fe179c1a0801508062cf42bd83b7012a076408f839706f600f4283805d01623bd41af8bf5075611443fb8c0e80bb076400a800508060dec04a8c7f18be09ac96e805c875700cc1b885cf07d21df43889148869b0a9c002812f0ae615ac00b817f0bce00542018b3d0af60edc1bd803d0a0e304463681d101623bd45ff8045069a0d9c62c87f708a20d7a1a6c095002a001420183410ad62cf42bd83b703b2047c4048b811746203c5c242a7800a19cc6388507002a001422a87f70ad6100c339845d025e15cc00b817f0bce2cf42bd83b706f600f45fd8ae301623bd4602417f800a00540bf867525cd05fe1a08015000a0dec28382a70a9a154422a81bf0fee0eac04a81d9023e05fc8a5872706c61c3c1a643ab83b230840fb834a854f005c00a800506f615cc2b585070b9a17a4337855300da0a9a1a6c1d9232e307a1a5c341012a076408f817e8683005c04a832f81be037460842a7812a))) (q (q (ReplayFast.packedGroup 6 0xf7c2968529076e430c24d8902886300e401e8cc11d3e0e7c75943df88620edc0bf82390c6e08cc039807100ea01dc00e83df0a4213cc7bc853107d2112c4a182490c662212298c903089706ec22544f38c4a1fec22687a3123614c447083ef09e514c622683f109e5148603a807300e201dc00e817f047218dc11986ad0aaa241486183e90aba252c2268f7888630edc21888fa889b189401e87fb0ff21e8c373865b20461104243840a876f01cc03b823304720edc2268469088218940bf86370a42196c3f087d90d623b2c2988ef3123914c60bf8f790dae1f1c25980638686069403145218a5214b4833891c889b18940bf807300e200f403a80770816121c2268fdd214a1f9c4728ecb1de6247400e8f78889b05fc01e840b090e0e0c31b89230c5e103c1f5861d07de239425d900d202e16cc3ec91a512390ede1db8489046608e4312817f0c6e00f403a8077089a14a42a985170cb6197422082bf0a421304207452182fe18dc30e91a48a2f05fc25b82390c6e01cc01e80770fb2405c1f58497081e14467798468889b05fc1198239096e0f7c1db851124561e7c3ff8f79218605fc356844c8a2305fc11c863704661ab41f583ed218614442798f79089b11342ae44f38ff61e8c2794511847208cc0bf86ad0a5a11341a544f38c4a00f432d8441081e125e319862f1121113603a80770aa6489c4a1444b81963ffa1efc5930b5e14cc1eb90e724210ede0bf84b725621f6c11c8489204a08cc817813307d605fc7938f79047218947e5863700e600f403b8edd08d223ac853840e847308cc052817f145e235411c8955091e189c81187e71d9610c448484b71f963de44788ef312810d9e2fb8f60846724cc1198918849318dc01e862320721fb43f387a31eb6196c48d8441081e0fac1f883ef24562382119c249014a05fc03a807711960d9c1198553076e22bc49b43b78c4640e43f687a312363bcc474436791961ab403a80770aaa24bc2d7858d07ae3acc2e886e30f920fa476588ff068312dc90842498a5208ce48c8933014a232c1198937047318bc1ef4233a0721f9c765807300e201d403b801d02fe3de41a040a582fe1ab401c803d047202948f286e2814b05fc11c80a50a5208cc12489370a660d9c4a5424982fe02941198529049224642998367123d09260bf824901490d9e2cf85e4849308cc29486ad007200f48f28249053a122c852834b11d224bc833852f12550d2e29485330a5a23b4833855c853b241429988fe8493125c21442338a5208e40398039007a01dc517893312aa189c8f293071282419c47884692222102c24b8908814b00e401e91e500ea01dc2aa823900e600f40528a2f12aa12b42058ebf08d2122c2658908814b01d403b8555014a221c31984ad07c1029601d8e2f0072330411c817f00e600f403b80a5126e12b4205844108d2092483740a582fe16bc31b83970466188c2c5829d0c660f8424392171e621fb410580d90392099c3d1874b0e92197439886f91dda029214ec17f0d5a0a748bb82f7041e08c440a429d89663fb414e417f80ea01dc1b383b7069605fc46e855509e6112c22644ab807200f424c444d92b208e449c8625007200f4226849989420eba226c94f12b2257c24c83e1090e485c3f687a308990f86039803d00ee0f8211cc039007a12ac1d7417f80ea0edc03b834b04721554279836712b224e4312894f0b1a126401c8897089a1f843d887af0a224a74182892702fe0f5c65c88330416175a279c367076e256431c90c3128d113644b8633007a196c32e8441057e103c30e930484730d9c1a5894f076e25644af8623093201d403b844d12260e0c24692950fda1f9c3d18f5b0472155486189470b5a145a24cc07300e201d403b85330eb108e61b383b712b2188c0398071007a01d403b801d08e20fac2fb8238889b0d9c1a583b712b2253c03a8077127215542998ec9124e1b8c1eb8eb286970d9c1a5844b8c66225a1a5c367069623742568f0887c3102c87a841086970d9c1a5895f0d5e0edc1efc073007a01dc1f083ef07bd0f8601e83e086970d9c49c844b12260e0c1db89590c4a01cc038803d00ea01dc2468897003a0d2c0fa82bf05ee1a7c7fd87ed0fce23dc3d18f5b07de11c420785f72399112e764844a87d30fc401e862f07d1112e1db8431893610a6039803d00ee490420543b786ce3e8c44b43678d9a0d9c8168073007a01dc30183b6882f111431d865e87d3126420843e1895e10421efc469095e102a1e2c03d1f510ef62c5869c86cf00f43688a651fd2180c308836709e6103a1dbc6110c9a11a420743b387ae494a1d5c03d0c664a041d4c61d08210d9e01e86030c2210421adc30704610d360928d168697225c146930480c7032c0314341a18624aa197c62320090c4e312878285e712947df408d91d212ec47f401d811a0214124801c854f22fc25d88c0803b032c00e84b3054e06ec1ae83ca854f12cc8c185831dfd0a8e46284b711810a7644b887b096e21d2124c11509663e5211cd013081d08c613991c2844b00f4228840a84470a341669280843f0c4c0bf42178c463b3434d928d1182121c784890483eb18cc14691f282ff07cc2d290e282970134025861d0c220af2061c04d0092160c2bb825a811b013c02680490966018e2e5806304b5014632a86308033) (ReplayFast.packedGroup 6 0x28ba112c48f07ae3aba0fec08d007a102c220802f029218ac89a841107e207f41128a5511ca0ecc47042258ffe3c9c37490e911f5023601781490b1600f404688c5044a18ac89a8411117e18741f88a6d11821fe424586e70d3a21ac17b91f2844b00bc04683e10c6621aa10fc5330f2d023601e8039075d00be01c803d094a0ebc01e84a508161104017821f076e112c0468fbf0292235483788ca843f00bc315821f0942101446a82331195087e764862b0c6600bc0a4803d08160894220808d111641bc151408d807200f41d782a6805f0524017808d0c424a3490b82f7090e0f7a046c02f0292162c2d78039076e02341d5821f251a485c17b8f12843f188c1798908811b0edc225803d11c2123494a869d0c460bdc4788871043e47ca017c1490fce3b2c01786210bde112c1db8f25011a0c5414788a104ea21c2017c24908960edc017828f10e23e8c478428f829216bc1d5822310e902360a485af003a21041d58846805f1f9c76587ed0f461fbc3d787b10292162c2d78685003a00bc31b9211085e023429984932212174c2e8865d066a0e6409483d923f608d440182c684931f9c76587ef0f5e1ec40a4858b0b5e1a1400e86330c5620dc440888b0a66124c21785d30ba20e6411a91fa82930524443801d029221542db828f0c66092422583b711da0eac482424982920d6c52386230c6e18cc00e88550b6e0a3c356891f1fce09243f38ecb0d6624bc25c834a86b718cc00e814910aa16dc147803d226a23b41d583c51209087e30e86808293088c00e88370956088c2488517051e10a4411821f02921fe4373929505d2207c1ad8820829316dc95c881d02923edc40f421f8b6e165c95c881d043e126440f8ec9104110a625582230922145c44081ed0b6e0a3c2cb868509fe10a43dd87ef252a1482214c38310ea3b241e2849b0c5610a2290c14910e9145e14785970a22148428b88168a431f0c7e345179f86219a288c01d106d13ce31b865e895700e401d83070f79126631f84b920210a3e111828f0931128e2dc92a88933088c443449783e24a5a24ac2f90be50a3e01c803d051d12463138880889b0bf4834435b85ee00e424a8160851f479443542758c660a3a11ccf6104633c7c90b41f39a1234bc2758d3282ff045415a40a58b5e174a00ec35b003a3ecc052401d814a3e8c4408239014a00f489a8fa30b2200747e082f722f608c43e18816803b01d4039807100ee00740bf87ef0fce1ebc7658f79089a12442d78a55103a07cc13a4491814a3eec1dc8828889b05fc41288eb1e82295449e4239814a00f489a8fa300ea01cc0388077003a05fc22682391ef2221211cc0a51f461fe437388810b3202947d186271f8249e411c444d8b3202947d1807500e601c403b801d02fe3eec8618529089a1ff43fc86e7110e22042d78627234e3f02226c88714aa21c21f4c04317010f7e01c816086b71a8c05242e98c4e3f9a0fec1fd11ca12dc470429d8dba19da0fec4b9097623ea0afc5af0b164042052c1fd092e029425281fd0c660294112815f1d9221d211cc69905f2219a0afc1fd02fe057c11c848d214a18cc43841fd85d207f410bc223112107f614e80a5076e0d6c0af82390c460f7c1f4821710ea0be40fe88a687d30a7405283b702fe057c31b803d0fda1e8c32d865d08820afc207861d250221d21efc17f0c4618dc01e92950fda1e8c1ef865a853b029422583b70472057c29483e9089a421414e444d8a5205fc24690a511d214cc84288ec87d314a405282e902be42141f4444b807a0fbc228840e87d324dc299894a86b702941ad8f4107d205fc0af82e906b63d04417827b014a1b8411c807500ee1234852881d0bd640842a943b7807a0fc4248841086b702941db835b07d33b2440f43b780ea01dc2aa83e9076e0d6c41143e9a09e20a21dbc0a5007a05fc11c815f05d20edc1efc441094a102a1dbc5330b5e164c3128637007241bc88487ab09761f843ed87af0dce174494a839f11e6114465f42e98c86029210fc4bb1ff5057e05284a51266029411288f1047205fc01c803d09fe164c1db89550c5e1abc1f48411148e24241f585af07060ba425d8fb70ff23cec23c821f026620b40af81ef060222da1dbc239014a0894478817f0c4e3b2493d890887570e0c246900c8473029401c803d0472126446a4239814a08e4151c4ab119508e60528039007a126431284ff02fe18dc119844108a208e43ec87e72212197c46882bf1e821abc40c88d90b2a1a5c24383ab10d508e645f817f0d0a3b2c3bf8ec911820a9c1f68f671ef2180408088cf051641ca119c625007a102c24384910946230446c90a50b221a5c45f87ef07de1ac420790210986180c46792290869029601e807500ee029411982390c4a0edc462844b0a5215542a98f4110320a8c46c844d0816121c82487ed0f4621ac48d863307bd113603980770a210a8e05283b700ea01dc119844b0aa614a446282390c4a05fc31b803d0d2618bc1f483e111820a8c243844d081e110428b865a889b18dc1f583ef202e22fc3ec891a889702941db88c5046608e4312817f0c6e01cc038803d00ea01dc00e90c3119e14b47bc87fb089a1e8c46c865b123618bc22083df9f4222fa1dbc3b707be14a411982390a5a112c039803d00ee102c214846920ce240a225c2390466)) (q (ReplayFast.packedGroup 6 0x18dc1fe840107d6121c08184b901e61acc3f3909683f706ec0fd4103894a126c82b8a1a81e71dfc3118637088a12e421184212036107c35984ef09da155c2ad811906c6037c34b86010fda03cc3d190db0206246c32f8d290e3e074c89545a78c4618dc1f783eb094a121c852802f141a187416690548b4b16cc2d790448b4309248a3459d8c6e12dc3594551870616bc7db909f0ff910fe25b82cf0d6e3d5c3cf907084b7033c795909c83f7170c8c883590196096c0ff81fb07f200b4087907286030c5483e42cf896e1ffc35b84b70ffe3d5c25b859d09ae1ffc21f8af70d5a1544180855d20ee291c31f82ce8b3b135c25b87ff087e2bdc3568551060215742db863f1376164e26981128aa31ffc3f884b7091641b2180c5930b3a154418087ff096e16842a19075205516862ce8301096e1ffc7ec86b68b3b154418084b70ffe10fc7c7859324ea276a2c9c4b70ffe41722a8c301096e1ffc83b8593087e2c042e88f570b6e15422c9c4b70ffe41dc3f8848b0b490c0636c859d0b2612dc3ff843f0ebe1aa417b856125a212dc3ff875f20ee164c7ab86b70c7e167435482f70ac22bdc18085a08b2712bc2c945a58d6e18fc2d24593896e1ffc83a84b70ffe41dc2c984870fe2169621f86b71eae17bc2ab85b70d2e16922c9c487096e1ffc57b87f10b8e174435b8f570bde155c2db86970b26169c7798ab68ba312dc3ff90748b9319142518543068619dc220841e8b8f12dc3ff9075096e1ffc7ab84870ffe1fc425b85570b8e41ac35b45c7896e1ffc21f8ab324ea3f4a2d3c5b70a863e3c81545a58aa22c02167c1bb1de60b3c50945a18b4a3eec2d045a58b6e26ac4d88f8f135d16867798a5a8b2726fc7c789de8aa32aec77989e2887f16cc35d4437825244f21c8c383252a123488743518966153c25b84b509660e4455a8949022a155421f82d105a602141a88453086d10fe08a865512923c8430e843f06ae15422aac0c102e1154e0ea91d08723194c25b84b50966044c1c8835306b2155432985c30a4e154c0dc81b3010a03040b8816f021e04ec0164577818202122aad2051431154e085897f0aa305cc1fc43d3812202d20fcc1f9015604ec7e843c592fe0e6a1c8c6530b86149c94883d307220f241c6838907f2043c8f343918b860f4c94886530a4e0dc2089c6530b86149c7a281b902260f141c88f988227194c2e185270225153e2e3854e8a631fdc1e6452184be46da28bc68724cd126617b82fd06060c1c28b8813006200d42cc849910c9145e181830b111d14462c5908714d912660f784990d3913ee1c1900c895716cc7db4499a332085224bc0e70511124636f84fa864f19d4193444b8dbe1174771401d803a2e7a21ec01d225110c600e91688853007476f4113803a044a20ec01d14d10fee00e926487f300748e343e1803a46d2149c01d05250f7e00e86b88407007410143d9803a41fa1e3c01d15990f1600e83fa877f00747f843b7803a3f7a1d9c01d1e210e6e00e86b4871300747a44387803a0e1a1b8c01d1e950d6e00e8f348697007476d402d803a00b2042c01d01090d1e0868170866b0dbc7ce4269808e09a202ec0d700b90c2625b838880ef122403b4305870a216a051c625014501c61c88070832709340c9400b841e002a150c3f9235509de1fc92a284a718cc1504019808600620d8c2770362094a0bdc68702f50bce31b90f0814718dc8cd402f896e17b2009c39f0ed21bec0518007002600ba134c0df04d1041608b80ed083a089408242c784e60c7a160c049009e0a8c95942a7809e012c3238455054b0fbc21d42a38ad215bc1e6428f994e37ec1cf8df0830713946fe41418306050213ac3c7077d092611b81c30e3908d631982a4846700748e3843c83ef04840fb8f0a844b1c243b980b900260d1a111c1210581087e1b4803701be049437642178c9219f20fec3ef0c8e3e920fac2b520b20ae20a4c62b081903261b483711d31023631d8445221101de1eb8fef096a3d6c3d2922e80eb047408d8e6680e307fc064809c8077007404286b903ca19e201cc01d00963e42017c037073e0da4805401d8446007444b902d003a193c44b401d805e497c03b808d04460074443825f10290076046802f04460524038801d00ea0a2401c803b1116205436a8e1b1966083c1858e48829305248f5802e829300bc111807703ea052412e825f102a0c248e141f5811a221a0a4c22300ee22047c3831510cd00be111802f1121023601788af042d01de288801d005e217c18281f50a2101ce1838288807b0c5424b402f8292007401e802f00ee02343f38ecb00e620f44628a6d117e44d446a842f062a4ae444e4073895a01ca046c07700e6121c81184ad119501de03b81fd011a1fbc81c82e91265023601781490b9a00e403b83d70d261ab40fe86e3197600f474d839b0076389c63785af00e6121c046858b0d0a00743d787bb0ba21754286893310a208d421741fd80ee05242d78073090e0234536803d226a3e8c438408d87ae162c00e87fd0ff21ebc37385d505d21a7412e82f72386214412f882280ef00bc0a485af007a01dc517862b226a23941d583c511f501de017801d109a01cc24381490c46485c3f38ecb085e0c547a888ac80e700bc0a485cd0d261ab4039807100ea01dc04681fd0dc615542188225043e) (ReplayFast.packedGroup 6 0x4c06d80e1162a2ee40a88155063a2e5c5a68f01177a4654386871907d2105421687c516e90fa6330864c879f0f3c5ba87590ce62ef40908b4c879f045c5a64013979616042bf85750ada1ccc1f48b75025a1d6433783cf095a100c0b180c1169a37cc5e28b970862004c0778b150de6055485480451bee2ed21f4c73317960fa41b4840317890fa61f48b4c8e670ddc346868b0e7a2d343ac8b750eb604bc5de81cf03a62ee43998bd68eb711a420a86fe8eb30ddc216874b825a11a23a0c4e309ba319a39ec66f0ce62f5c0e98bbc8e67178433786e28e6331cc5ed84e3190d1cb65e984df179d1c8606d86e51e363da238ec5750afe0f2238ac7150e3a07440e18e348e3b1c5471881c71c8d1c560e281d3039e38ca388cdbd038a374a384c1d323ad19464f48a19062a26622cece451cca173c737443b8ca210ea23ac4b708ea1672380c1210de510060f8840088cf0cf4016446588ca119a24ac1ef09291bee2cc92988bf71a1c1eb83830baa1f2c79d85fb0f81066e0c3819a8247048c09381291a051b5609092a68d9b00cc85140018086433c05c80010dc9093e1b08329228a0d243b38700830b0614127804d06fa3c14912838722a51aee07688b880ff01fc90a46b98b964332233c4670d6b0efc19243a39bde0e8c65146af89d636921fdd1a107f51aa61b7844e8d3f039404246959a62342c2758d348d030e142e183cc8cef012c02682b48ceb01340ed808483eb04540fa46618cc212dc25c8a0a8cc3286c25d8a0c8c9b28cc51384b51431191e8698eb0841f083c318c50d0b8d18b603e808305111886323926e8c03365c6d285cf1b5517ce065814c8bdb138c2708ea88bcb0d3c01645d78ab217c434a84708ba30f5c77845c9893647d21cac6df20b50e4e1c983950059171e82b89728b4f114492642918522067223cc38308f1156e2e58ab08a8716341eb85d688ef0cec230840e880316c479e439f813e09743ad4203a37a1ff2079ccab1bea0e7c700402f805e126c0799057144d03ce0798203005e12b4243840108463fbc3cf87f120ae408c51e44438b5a2912211d0571411100601784a505ff415c519429d81ba111c2218f6c81e7080c079802f0c22187425684a5095e126c54d8adb15d63fbc3cd84bd0f46294417f830316123c043338445057e0d0c14e866087d716341eb925086a3165c87e8fee853b498c57c4203805e0fbc50c83ef005e126c55084ad15020e0c2578abf0b2e23e42528aa71f920fd41f58487053a1f9c7ad8feb08ee12cc1a881330a02080c0a58a5f138216d40f88f3c878b0dac19c429d87de187481c82ff1579052e77f8583071206d48c140f3805e0fbc30e84a5095e126c0a5829d01e62a84513863b05fe2b6214eca33154e18ec211414b957e294431d82ff161103ce256861d07de00bc0798a09150218ec17f8a9881e700bc1f786bf096a28640798abd0c720d42079c61d05fd00be1f784ad0936052c82b8543005e18fc4fc83c5141500be0a5854320ae03cc1f783eb0c1212b424d8487053a00bc50584b9143a189c81182310fda1f9c51084bd1d963de42008a1e8a9725bc17c89ea805f0fac1f7814b20ae150c01786270ab6152c507455b895a27fa2a5c3eb090e052c2a184b7005e189c24d84ad0c120fbc0799057053a0eac3eb92b10b661e1451b840114690a765118f7f053908c61188a6c8a87415c0a5849b07de0fac2528487141a286c94384f18c4e28a2211c2ff145d0f1625b86be85ff0c0c763429d896e407488886bf14f9080e17f8202829712bc25683ef0936129430483eb01e6108c14e814b20ae281a14ec4b9096e2a7a0a5c49b095e1294256860907d60fbc1fe80f30846121c14e83c51fd61e743cf87af0ffe3de40a584f11575052e0a58fb714da16dc2ae81fb13bd13c655b858d07ae49142948f0e878b2a7c486890f15a618fc2c683d70b5e3d843fe87ff0f5e1ba42ea924509e213b406e81d106e6049c7b6429d81e6126c25784a5095a18241f583ef07fa108c14e879f24562b5c1e2862d14490f1624d84af094a12b430483eb07de03cc211829d0f3e48ac36e8ad6853b0ff41f786110c1212bc3ff829d0c7e40541e2429d8ffe3de455d829d15650f167bc83fd0c221824257849b078a2b5c567829d8a860a721e2c63f1ef20ff4308861d07d6182425784870f5a1e6c25e855b0dba19dc2e4854b128a0f147d6455b8c7e1acc2db8f7912ae2c040fd89e28847121c5178aa515862a4431f85d10706171c3cd879f097a1ffc8068f790b5e2b9457384018dba1722079c49b095e129407984ad07d60fbc21185d10c6e0ff420084870b4e1fec3fc87ff097a1e8c79d86e90b8e111427784ed0842037c2ad85e501e21eca2f2c5e5123614b456445e58c4a2b222e8c4b909762b0a2adc6370b8e111427784ed083e108406f855a8b8f2b0c7a18a908b4f169c4928ac31f6e12ac2db8ae503f6272a2d3c637090e12e47bc86b30b6e169c4888acf03f627222d3c63709721acc2af8f79088a405c23887a50f3613bc27684bd01be199c210855b86c604640ba87250e4e1dc438783490e6a0ca4694442391ea2a7c53f8aa5096e48ac3cf87ff0b3a3de42db8ab303f626fa079c49b095e3f241f785a701e6040e82b8a0a81e712b424d848701e6188c3fc86e720463f7454240f38c46))))) (q (q (q (ReplayFast.packedGroup 6 0x483201dc049007508ce416830700ba0c5c2e68193046609dc15a83072152058c0ac4277905a031c183805d063617340c98049046642a41f78153080610141c382a1085108ce13b8049018e08ca38fd2bd0e3e380426e8eb08e3f136c2748e128dd7162c37546018b1646041de42379fae08dc11d8cd88a9f06cc15a405d88aa1d6c02e4387966a2ebc5ed8b7101ae29d2186cf05061a0aa202ec05d02aa153c02e878302a618041c3873314e908963e282250e3d1d6e2e6854d20ca076c7a2470987f20ae22bbc11f0aed0c4e31c8312866b13ac19a46818c5e1a021a6c11f06991a36093868c8e0716f442d447787e611da290c58f0a410b1e18382c68447072c1114251838242c204bc09704a108be117871a8adb047c2b641958382065221ec04908790a861c682a08d2316c434842c5a33a0b122bbc0d70e05119e2d6910a83cf06bc2958a7080bb20b40248781025e114c02e81e70aed01763c0882d06321154229812f08ce0e1c38487d700ba13740a781791e1a208a384c7830eb612cc21587091ab101763c183870e661e3453a87b50c021c9c0b3816300ba0e84412482982e246c407a802c8e131e0c3eb875b08561c223c0c54f0649099e311928c81a7034c05e8f7704cd153e22a85cd0a9e20a20e6c781039920b67c4882b89a60f2a414c30b0dc5209e0e982c8904b3ac469891631af51dfe0e782c88e2b1c54336877e904718048a687828a2713a42894821870a46e41e4481f99a6457c65347d79d623b0472e44118b961f5a195c04f005a0dc4195841084a30944781481d9e4a3cb4052417d8c5e409c93b830b2152057204dc09b02f90a3e1ce828e874738446e485cf1bf90e761ce83a290370fe48ee48199032037c06e8e50903337240708dfc8e0b049408c8d608d03441c95090a88a631c146fd44838d0214c20c4c1dd0cda06247d743938726120a382cca31bde1c14667481794c212345354815a1d61752409c5890b1e171a298c385219214c41d7446d88da3842408c5c70a56263a1cec3a1073a3282384c7091b15203e6558e0f07423802406c9cb138612344da480b870a462a384c5cf1af51aa638486a89013201c46d84891221201e4638925091a23f23c6ccb31982173c65d47839a2a34ec2e78d3088cf3abc72d85cf1d7d00ee072803a8717152404243879c2a372a1a8c48b06a102d604780b4813b0e2c04e429185223c02198c38708ce0cc2148c291053d03e630d861901f106660cc802c839b1e0c3c68e17039a391a402c08321a11c066f68bbb0e022d2a34fc1e50d3d08be1358ac4844315ac2be822e8433086411085848e3b15ac2be822c8d7b1c7435e424f800a4be459b8bc9178e093c58943a985720fe419e83a890070e241e647f5940e27ec24589fc8faf095c2c183cc8f8f03ec8608410866300b41b883308f873c348a647c1860e0ecc18f47bd8b16163c4c347aba47a171a2a0c541237e2bba3c3c11f10110b2609282c88e830c1c18f47338e661eaa35ec7410f0e33d22a7c54f0d7a40b23d9c53313191e0e3c687828e67037439947ab8e66038406c8ca28f4b00cc01a803119251e5e49a92e50b8d089e00282271636302c60a820f17bd1e4e1bb8f9e81930d8c06447778eee072c0e98e2a8753182c1d44791823204946ae435b811615fa07cc0f906b51c2606e87088d531aa4384471d823e1c72083c119020e05d2354c0e10d511e360e881c9039e1e0470f47878236340a3c1c77f0f030aa438a477f8396074c70c477d806e3db23bcc07b06563bda3b9c7731bae07346d647779c3a073473647738396074c6dc40db8086036a3b4c04d03ae02123b2c7651a36073468647658396074c6884087810e15fa323c4e309d6395a2f6c5ed0c8d036e0208cc6819f036c0678cec8ec300cc85e434d82460d32379c6f3145d1d7e061918a8e33037c38c47418242047c08b8d3e8e7b306460b861e83c732ec0f18cec814302a4050808719c91a7e024869e8037006c05a47338e66035c06f8cae8e67327406d8dc28e630e2473f472d8e5a1cc406d80d519151cc665180cf199d1cb606b80df01a2323238ec125023233da12cc259076d1c660688cec8e1340fc6668cda8de714bc8fe46bb8d76478472a46bb89d6139c727463186060b5e16b8f00865b0cb41e6428d851a18c22e2c1cf0d75149e2e285268d77048486e82ca8d53034c667468f809e0dd4042468d89d61aa2326c64d09d213ac75b464d9d5a139c7534631860649aa2d0c1190b41082e10586308b0347a439242db85b61b8a2bfd303017115b608c812719f510c608f90d7257d01860238060800f1be400380a0879f047c8ad80fe843f1c3c10f40ef8242414a009c01301de0f3c2718b62879f2dac077c0130e3a1cc426b80ef079e31ac2758c7706ee19cc09787590eb62e3a1e7c4d709c2138c63283770ce604bc3ac875b170d03be00980ef1852138c61140ef8026135c1e784310e8215b40aa815301dd15b6347868d0c2e3c041f440ef89c62ca406b811f174a03bc8ae443180261c7439884d718d613ac63b80df023e00cc0ba915d0e5200240768709171e320c3378758879f004c38e8415079e31ac2758c77085a2e3c076811f21010f3e20a811f09c2138c632842d170e1aec076908280271c74398868f0d1a185c26b8bcb17a61cb426d8bd1079e) (q (ReplayFast.packedGroup 6 0x11841df4199836614920c6c6130cf1061e956924a830b19dc384414d806640a48ca40bd829a02f20aec6af1b2505362f6808a817b17b4704409d83fe027204dc2b503b2085a047c18b04960812045ce1309be3802001cc1d0006496c88383f31ea500c609e815a8007056c09e8003006240d430e840b02c23c0416b833f01620b62018c00300621f8a001c0bd07d2000c0188087011e377c0bc87291e6639ec045808f1bbe39ec04d86570d1a39d204dc6e31d01022e2e683351ce900c60cc8b05017a023c00183e90116382c75a812702f21ca47998031029a195c2278f8106ca3a7403d8ea0806305e4395874d0e523ccc09382070b9a0a0472c80dd013600c4136806503a228c42278623146616dc419414d8dc63af205ec47f011f056c0b380030966023c23e81650266496c09c813b017a0aec3f140bda4b602f451941498c4a14cc2d792110da61ff415f87af21ee0c7a05ed1070d4628bc90386371ea61874308837125260ae415e80bd057e06940dc85a50d661ff43fd87f90d621e8c79d81490de6473c4178adc82932a8c5608a8f07da11e2047c15b1ea20524047800302ca059c09c813b02c205340ae831f056a04c48e083bf036a1794405414d82ba01d415a831f2382039c0eb8385029a0a220aec2cd010e359c86d8d208293023c0ad816502ce057408e816104fa061416a8148830b1b8c69b90db1b0905768f1832c811f023c0ad414d863e0c8415a812904f6176c781858482530c7c2ef8320823b0c7c42d8322817b06c40cd818d071200b41b8814d077e0cec91d408f82c2023c09984b3027a04fc0b2816720c2000c05e90cb0816021c08e80b1067e21041d4411d95121e0c1f0807b08220bac40640bd81660664045ca31143612343fa4087946227b417c897080630bec06e91868007060c05e87c5063a0614903868b023a021c147804100620574045841301ce37ec7018d8d1ba615a42b785a3054603541b78129000601ec84d857f1b6a1c1c0e586f080631f1408e831d0d16059409c803103ba0eec1e09277030d077615186ab02fb180c8bc411d82ce05f2043c15b017a1f1418e81850d16059430b83bb078249dc03d81870e5a047427484e70f22021c674418781ce086405a411d8a620e74272885681a70474306400383ba48949668f050512061c8c14001a19e0004372870700060f92043c0870e2102f60c280bd02ca056a05ec7d704de0f3433586a9051e20f411d80bd0e0e3c6c392856d1c06352408e82491b7a034c154830f1e09034e6da88250392034a2b6c85f02e909be13783cd82ce1a040ae426f907a19ac3eb92070d461aa430b83cd0ada295c32681d104de13946678d45047602f4069811d0e0e081c1248f051b7509be0e88cd11bf208ec05e85cf04de1c2a2b6c6bb09ca333c2b68db08d7733446d9856d8476072410480d2879b1aa433584e90ada139c0ba83cd19d1185e15184128c1b04a469f457f806e00d46d7438d824a04646af408b81a20e3440b808b1b4d0e36068857f102e0494733428f8d7633ba0c2c38d02b5036e06f80f080eb183430b82b8806301d442a8bd11bf6329c40f8e0319a6036c6e9836f00620a3c39081d303091aee67584eb19a50e360c1838d0d7605820cdc66d0336460a388cc8f1932034486793008d77059409d80b10f8a102c865833f0b020c741d4458190820c7a1c6c183071a05820c2c1cb0e2219340c28db4871b1aec0b3813b238202d403e838c879b08ec2c0438d8f8a0c7c42d840b0b7a01ec1e6838d2065217e09381191af9215603a872d02ea1c9478d885509d635dc8678cea90ab21547b48cee90af32948af8cd085b30b6404246bb8d761f1442b885b85aa1b8a42bc18302ca1f14371831f04fa05840a4c8570292102c1be90ee8d772c140c18167065b0a042de9189081643fc03d832c8cd71aec84a8dc309ca3712331c66b0cc6187a423c07d24c111f623e8f52837706ec15a483d908e20f427284e71bc5215e0578131010918ce31990fa90ab32dc65284e9197919363268dff1c1a1394703485181a215fa426c11b1a8d053618f82d50646053476286e2820f106c08342338b3208ca423c83d1d0a13a46f2484185a60b44042483d9d1a3a1c2758de6906f188c826483585f225aa419c63721da1972417c6250cb920b6502852d1401060e0c1882c904716bc57647e3a06a0fce1f9840b206e0eda3ebc7d7105d1f163f192ba8e0b1f1441140758e0a01d46a4482f9cf237742758e72905b20bc41684e109c63a8a417ce031c16137c6fd48259b8e08246da4183904a060a3ebc7d709ce13a4738482d9d5613ac75a48239c1e3ae42708ebc8fc74adc70484e51c01060e41181831c091f163e287e2904b136426e84db1bf1208e27384e91d490d6e068835a902f049c2758da106b633aa400c62720211f8e70984e71d751f5e6ed84e51bb1066681a815b0c3a0fd41f9816124d6023c0cc47c589b21374704478d89c613a4749435f86be4832161c6370fc5026e16180dd01351e0e40b8a528f030dfc2f3475b9492122c51040d781ba035c658470386fe17aa34dc00506da0d8462f42e585ca20022ebc1b9005910a634e85d70d3510162cf91ec870f1c0c150c56f1f7108ce2c885c682832c745888b0d162e050458c405d80ba08cc18d85cd062e3ca41818277816e) (ReplayFast.packedGroup 6 0x3ea003c6e109f100164808007000a00740ab4005800a002c003831b0081002e18b8004800f005c0a88007095a42a40b74007800a0a0425280171dc203ac3078573029a016a002c005006e15f42b58125039a00e411680a901120504113820b0412171c005836d002a068428685cd162e2d3c138811f0e92001c441400b84122fc45b68b310392002c08f80110d9900e601c81cd063d00e60e680b7002e129430785730ad605440ea80890b82077c77080ab015e03e403380390f0207820eac1250ae615ac2f380b7039a15f42b58229002e183c25280eb0ae61b1437184b103a9078636282da839b049405b8017094a15cc2b586a10bce03ac3078573029b1b14371412581d6141c307861b00ce0dfc1e88752816f005c25285730ad617a402dc0eb06be321463884e317b101065ec8c2d16de07dc599401780b6073410681e1002e055c0b292da802f4c4454980eb000a0ccc978860f0c360544033826b0082005c8b280b6802f2f546158bf116da2eac00b812503960532106c1cd00b6078418e85730ad6178c10682cd215d083664480eb000a0ccc30d850725ea49ac86a41cd80b6086c07585730c3615ac0e6823503c20c6c10641e181d64bcc03341cd862e016a0d0c0eb0a0e171c98387b3131505062be856b0452001419984e680b712bc02d40898c36142c0e681a080b702242b5857300b6179a044c0eb094a076c044832280b7019c13584a501d6001401b850706fe1534773914f071a06fc402805b08fa223420a85310dca1d843b88b6122c22d7a044c089094a019c0a085730ad6179c07581db8a361b8a0a0c1550152054c135869b04560c347c18b430a4d022625280eb00ce09ac00280370a0e0dfc2a68ee7229e0e340df81e103b6016c23e84e502aa054c29886ed0df202247b692e4811302240a0420d8bc609da0ead0a90e35073628a8f00833f201c4048f55091e230a075c0eb033e186c10f822104a64bbc103850b043a019c0e6866f03aa0134106804f0d3600fc0258049049e001401b805b08fa3db2110c0eb033e019c0e6866f03aa0134106804f009611f485782210d36083423e825117610886027869b000a00dc01f804b00b63db2106c20d03a6071c5fb420d9856071460141d581f612b40338005066603ac10f85730af6141c284913508c2118c36383b3045e0f24854847f02ad0736480806708c603ac3078607033e19e4033837f07363ca20cfc0eb00ce04bc339860f0c0e118401d822e81d703ec2568067064e19bc00283331f62143c10f8673006e186c283850b0a123c040e691350d8e08340d0819f1f6a0754103871d168602ac01680eb0e0249640928b5316da44b45b0420d800a0ccc03383270cde19cc10f861b1e0207347d8856b0a1e195c2be8229045e42a40ab8221044e10f4092888d0ec20b2c5b685cf16c10826104820d162d0c9e193860f0c0e19e42b5821f0afa151411685150455151603383270c1e181c33c821f224a15ac2be8229215208ba193c21f064e019a298c00506c20da462c421f81f60b54298860f0c0e087c18d86788a630014199857b0ad60ed40aa850f043e141c284806705aa1154363850b15260c1c0e681a10f2e14c40238c5f164a31844664531824a00141998fb10ef9049608f812488ff059c1174125824a2d5210fc2d500ce19bc23f8153043d11fe2b9856b0a0e4c440f085e92589087e16a80670cde11fc283850908aa1b1c020800517b231c45f98b6f175a30b40e5821f232911fe16a80670cde195c30786190c36181c39e8b6f0b8a30b2115c57d0ad608ac002833308fd149e5ec8b6f0f0e2eb2020c04117862d0a273cbb1126a4bac2e342218442139c002420b800a2c845f2820b188102a600b8bb701b22c4a044c005011202a45d145158a1642b2287c017179203845db4041808e010459f42cb800a00dc37787570596301c96f8efc89cf2ec45e08b13041e2f52272c04500862de214fc2cd053d11fe97a92d50b8d0e362b9856b071909465d9805b000a00dc44686ef0e6e4be4128447d88fa2eec08d8b7288fb04640928b7c87530ea455c42a18542492a215ce8b09d63a421c6c42b071911e61b8840c871b1e043a541bd856a143c0de415d82ba36a2069c0d3071a21346e8445d838e0182123c5b7048d113e28e92e088331064818413188ae04c21f2c067081e1814048432fa1420f9419744198c06182421c4001808200021a6c11502e1048e26f8dc482430d34091812081a7049c06944118caa1042090cdd102420494683438b8a8e0e2a208c11521223c821f9c52f0a6627321f2c4e109be37621f0c4b90ba229b2197ce7509d6377a173c91b065e1f6c2ac925485cb0c5417282e6879b14a448d417b87da12d40bd43c18d0a16dc0f68f3e876307ec50843a9931226ec55b86fb14b10e76015835c866b194c8ec852506b2175a196c623242d0c3e22e84a109e90bee3118a4e85b307c418a85fc85af150457942bd8b860d4c2a391d4833319142a48198857712ec83742198a8a086215cc6370c7e296a0fdc65303f5018e31c85ad0a5e473c031851483f7149c0fd428f8c2619ea137c4cf04db09ec90542499f821a642cc85c68477162c31185af251a40443f787ed0d621e8c29786d70832196a10cc35323b1081695683b083bb1dac39541d98cca19a4192419b88c6))) (q (q (ReplayFast.packedGroup 6 0x170c8234269898e46c20cec13d0ac505262c4814880f7432c205807b086905ee31b9105085d048e271812281ef189482b8a3a81db122c0bd40afa2ce0532055c4ad23c502860558a4d01420b8c25f40ab81562a5451140ab81da3d444f980ab145e12dc24580af140a03dc4d286fb062a25dc21f830701661e64256923e81ef02bc5028f5113e602ac517848b096e1f444bb82f921121f9c7658f79033902be7a889f3015628bc25b80a105c60c240448315148e0c444d240ab815e269405082e3098a0c4450a8a470976022405540af9ea227cc05086fb0b6e25dc2548a05075628542618f64814302bc0508ed713e502be78c80a1952a288c0508a4d01ee02bc502848904d10a3e3ae87fd0ac103de0508a4d01ee09a636d8a2e81ef2a5451180af140a0e0c0508a4d0d961b645278a47043a03dc51c421d896e1e743fe836708e103de27f80a1149a1b2c52786d9148e16bc1eb858d152a288c1c186870ef61ebc8fd9235074e17540f5839f12ed02be05092771499028605082f912ee02bc54a8a230916123451784a9140902be05780ed8a36293a057c0a105f225dc17b8a95144603b482789a5062a07c405784b7097628bc50a84a9140a0e0c2cb8ecf20422902057ca95144602bc7ab81330f3103b62db904f134902be54a8a231eae3c9c50280b31dd1028628d8a9514460284517848b0d26293c37184b7015e28141c280ed134a00f418a80830ab20b3c2ff87ea81db28bc54a8a23149e12dc171827b0b7e47bc35c81a50a3a0d0c28c8a40815f2a5451180a1145e293c07683830b2e0d440578a151dba2692076c0a1026628bc0768a4701ee1b3c52740f7952a288c07b84b30266122c3cc82eb1ef226940cec1fb148103de0998a951446028451780ed148e1b3c52784b705d609b44d240ed952a288c517848b0d2617341de86e30fce3d6c3a784d11429028636886e1149e291c2c585af007a269405080aba3762812050ca9514460eac2628a14812310ac6f54071812201c204ecf4520ce211c33a4023815a0272010c02101563382010ccd50e32012c6658cc50e6a1c4c37e870f0066046417b804f19ce013466c8021004603dc22e8cf301da335c13486ed0386078c147804d19b2070c0f1802100da067410e820701423242147d0ff043a4a7a134c04f19ce0d8c67640ed8096332c66287350e2600cc08c804f19ce013466c81c104d233b2055ccd501da337c0268cd90096332c18b8ce30156078a076c04b1996013c673804d19b2071407b8ced06c6331466a80ed0e324962138d2ad233d078e6e581e31ab204648ab8d1483c7345413881e31b9509c613887b51b9509c66e5827119ba058c3e18d9684e30a3c6cb82711ab2059472e8dcb1a2a0c8c0a9814f1cb632cc26e857684e3372c068827085271bdc8ac428f9a2a372c13bc11f06b509d61bc844f0a3a0e72030c1d300c109c668a8f170f69078e06f8e52819f28ec50e848d13fd028606781e3019e0282135c6371db1094e2758e6884a3138c2708e62849f07b412f86908477117c22d839a846b0be44b1422f894a13da116c7bf200e0e6a115c54b144908462cc81812332084210acb930dfe2dc20f4d1d9009e0cd20d4c4a509e900c625280308343415c4fc418f89fe14cc24240db8f3e1ba43c5874f09de13b406d8f668303166434c41798ca61492003c00709420564018c2fd0061056682b8994803f181430a840c800f12842638007094e08ac76480b1003e415c4cd40b185f208b200fc4c902b2131c8d884a1070a007c41091b9015a02c41a184f5061e110422892ab08be02140bc8359003905e60bc818113a627444ea89cf139a26dc31c823a830306040c7831313ca26f41f684bb0fb9063e2d985ad13c105e60bc9307030327744eb89d9057626e20bcc9d107e6273a00fc159013e07bc10384c72362128426b8397067e0cf41d681b3243a02c427c84f5061e117c04281bf045e21041fc801d06ba256c7f983cb0aea068411a831b029e05b408782b3005a07a40c0818f003e05e416b8599053608548cc869882f3093c0bc87250e4e1bd438781a9229a344a127c46d1c19007e1278d911b4634046cf811f003d093e4d29257134108d618f815b0326058c15a422f852618c20d9c4a10b4d007642081b30039056626384a1070a42fc1d790c9231a0cf418283c909f213d422886c708be1a3c0ac816102c60c642a7422da0ae269a115c4a920ae258a114c37f255a4aaa113c15302dd0886324803b0326182c7d7421f8c160ada10dc315106d08362cc85971305052e263814a800b0014331420b800a18ca104c005090107de002877883c300141e941d5800a09d20e7c005055d073600287ce8133001404c4145800a0512048c005012107260029142834300148604151800a16120a6c0050c3d050612e881c826317bc90b41258ae215e42f1410d8b6614b488640fb8c4e27fa07cc3830b161a0c90b8391207a1fba075c6390b5a484a06ec60b051d02de0868130815f16dc16c40838b6e0b9201cc1cf0071005e0418016815703742d040a98c5611da044c48d1e4e3d842f783830bee47c4238407d8b1a17ea039c04d0839019e414816e80b71b7c23240418c821e2201cc2bf0e2900de06e877e803b19dc40d401780fa01ca00ac599092900460e586d48017072c8fc4005800a) (ReplayFast.packedGroup 6 0x13fc5f18195014e1cfc3ca873716ae00cc0328c31025601140a686ef019a089461f853d04ca0bba032cb5700be30ec1b58c2f00222fe40a685050a0201943b687630e6e1c5c0d6823f1676058c17340a780222fe402f8c3b0a0a140460d81c503561ce439180a701a230c2053cc1b00222fe40e285050a0206ac39c872f16ae065c5f1905f00be30ec39f8795017630fc38786f9029a068c3c78207005643fc1cb80b301fa2c7c00780a6832f141427f819681a3140c27f83c480230ab460d805f18762d5c82f80110ea21ee405d8c3f246e088c5f140bb8a0213fc32c81d306e614fa057c349186900465ab8c1b09fe1c3c397801105522f8a032c50309fe0ce202fcb571616017c20383ff039e02ba02fcc3100be30c40328b57015f306c0778b0b038a072c5fc8be305620acc0574065977e053428184ff07fa30f405d806506721c8c3938513186d02ee5df8b570066053428184ff01760ce439187630e2e45348c98b9d0012058c37680d1167502ee1b48c3680bf2efc5ab85050a06140427f82ad185e2fe418481ab0e721cec38787230e0e45348c98339173a003c02f816301762cea184c1c305df302418e8c4285cf42dc5ce414d977e047c5ab41318ca60a640a6405b85aa016c24841278fde1ff40988f6080430c5412f802082333dec09381191ecd0b9651983d714110b8e3ce87fd1e6e11ca16dc4b707ae00fa16cc48b08510b5e22c81a885973a243c68de880db01b46e88dcf09be3752105c6550415098626b8a9d15aa12d455c41a78c7a0c547d587fd0f5e1ac42c586230a5e03ac8e78afd02f60bcc0d3826106ca10da108c2f903de084206cc4b91236423c7bc40d781ae372406c8ca8858316dc7c642af8dc23fe2076c63b01d90a9e245862305cd08b627f859114ed006e00d822c8477006c11d401d803600720a5c01b02950a6e00d86b48507006c401426b803611e2134c01b0715066e00d819a8007006c001425380362102128c01b0b01093e00d83928483006c198423d80361f0211bc01b0e61016e00d805a844b006c29b421b80360fe2101c01b07bd076e00d8f708383006c1ec419f80360f1a0cec01b077d048e00d83b2822f006c1cd410780360e22082c01b06e100b600d802c810b006c04240c38c8e3932037c6471ca101b612882531cc901ae0358e8f09d63a22035c4e124fd01a6743878d1bcd013e6c08d4f09d635ea026c4450c76036a025c58f049d01266e481231b8500fe2d788148043080c217401b809e012476880c3003600840cf87a9236212cc4a6892112a6013c0ce856304d622d4099890709161e647bc843f0aba0c5476188588043067c0248021009a012c01f810500d635c411f8d54807f00fc0cf80c3236212cc0248021003601a4027804d00da218c0ce8ed1099e16c411b88bd125224540f181f100fa0a248af88df016632d411f8cac80d7006c036803f00d2067c024804d020a08dc0f18289060e0c84027882b1da20674035806f0506067c0248021009e0134083823f062a38fc720841b1149041e0cf804f009237ac7418e910e32041a082c03f033e46c4024806b009e01bc76884cf1056213c2b1884b108a04cc41184870f8a0a0c33b40c389aa46c201fc04f00921d7a00dc19f003600fc0e08117009e01249258583089a0124027924b01860e3c1658105117a20ec2db882b07562292082c049009e492c06191b10966076c082895d10563f6c47c41db862a40ec41c41c1807e07040278049255e492c46f80c3107e0c540ce889e8383067c08b403f833e00fc08bc64f0b7500fe00d8683033e013c0268049007e4abc92588df07020e3c0618597122a218c082895d0c464a540108c4b1c761fa43f741058092013c92580c310c60e3c48a92af11be165c2c18381236212cc34184a30536086c49d85b50c4e0a9c47c86411ff60fb47be82f70f3a1e6c3dd87d503e20a2c17788bc807f067c693819f1d16013c74183630092008406a804d1c76012c6b8801b0b9a01ac034803f00da01bc0198105022e1cd474b870d0e263c6c3ba845d1ed6426c1f383e30382366c24783091d2a3e4c23d87b68037067c4588049009e46c492580c310c2006c0ed84d512c1006e024804f24960e3c4888687018621841c092af11b616f48d884b3004201ac034804d009601b40378d711d16312c71d8e8301aa090411e8363235220c400d859b196a159c1d0879f08e20fb41128d2683b70c540ed421b89fe140449641db833a22ea0cfd1b109aa0abc13482c10d26076c37191b10436067c027804900da158c25682a70906202c0598497029e04720cfc4cf033d09ae09f8562833f12cc2d782a720ae067c3fc8a550d66239c0d086bf11c5067e349819f1e761b9c90b85f110fe21bc7f5887683b7076c1608269236212cc36786dd12ba28bc0278049255e492c46b838f12163c9c35f86b30b6e09ac42e421ba0ae22220edc2c104d2086c349865703b5086e160826923624abc13586cf0092012c0b5813d043509ae02680491ffd086e311869309660124025816b026604fc0cf82d7043622f413588a885af188c46f826b1185086e349804b009205ac09f819f0266188c25985971fba1f9c7ad82d704360aba16bc8631eb2212a165c91511520c5442542c18582415c44a42bba0ae0282157d05711350a6e027804d1292)) (q (ReplayFast.packedGroup 6 0x2e418d831705fa0c1c1818067003e037407ac0cb002d037614d80e080773ebc324921901ba00ea05cc0f5025a05fc0b88307017105fe14082fd059903d618b91c88173032c03f403380660c5c2084033817200cc0b780e5062e114c22b876902fd02e605c81531df502e618d871e806702e40a9814d083200cc0b18fcc8173019c0b1801e80cf0c5c0b8830703260ad200fc16f01ea0c6c18b830705fa054c09d832b00ce0b34316807f003e19243158fe5052e079413a83fa80cf05bc13d830705fa04ec0a9832b06360c5c085829b003e49cc771401f8216058c0b2801f0eb20f2a00fc2b70816007c04780670ed246848c680b880cf18b419d81b500cd0cae0b2816306990a5e15b874b1f5e3e9c14b81e506560fea15bd0cb1eba0ada1b3c6530a450d96129832485af130c16b4363896613e206ec0dd06fe03321b0c7a10fe60b621afc309091a123c50d433d933e33c2166c2cd03b7131c11d81a8815b3dcc056833d03b6463c10d865312fd0b3613d80650606146c0704065850a09ec28d8065059a0a44070c20f133a27b451986fb12e1019616682870b7a0c74129833f01c201941bb82291ec60d7c0c3433f810e003a070c0810a3603841128375067e061c138835f82ce476a166c2870b7a131c37081a90452080c19040df8976037a06cc6250a5a036211bc4b7097208da146c2cd06063b54146435d83e20c542db8f8a86b73cec37382d886ab11146bf43498c4e27ba174c52b07d63cbc1744337866a06820cbc13f032d0cd6269818e8667415c4f34331896e122c11c43298da227da097c37f025e021207ed023242e2aaa03bc07701f903de03b80f6819f01dc067422b80ee08aa058c07701610c9e03b83a8862701dc8d9411d80ee0472043c077010d0c4603b875a83cf01dc0f3430f80ee2042186c0770a810c2e03b87bc861301dc3fa430580ee1eaa177c07725d10b9e03b922c859701dc7ec42b380ee3f4a154c077111d0a6603b8892851301dc371427780ee2b82132c0771391098e03b89a684b701dc4df425980ee297212bc07713e9093e03b8a66846f01dc54f422380ee2b3a10fc0771491083e03b8a30841301dc559420780ee2c0a102c077160d080603b899283ff01dc52841fd80ee285a0fbc0771449077e03b897883a701dc52141cf80ee281a0e6c0771301072e03b85a8838f01dc56441c580ee274a0e1c0771475048e03b8aac8187341468f84eb1a3901be22f845b02450126024806f09c2030a0dec52922ea4b020d6c5c303320af418280848357011c0218426832f126c0e68299052e093a0c7c1150c41051628085b30a2d01de3218076818b0b341904023827603140114007a376001a070d043005e102a04ec5b115f502361448145215101be0378dc880ef47ac185905724be48c40708077011a06f4351862f220e104c2578587096e18dc04e8a03146e25d41c184ff0782268c93a818e813b12dc0a4809d13fd0236918905701c201dc0de925f093e441c2098587144227ac50e896f13f616bc312853307ae43e4010808d133606b493a8a0a81c3415c070862f06161a9451640e1895e0c2c03b925d220e18bc0de905713da28a44c286370c4a14cc43e897113fa21e40f7819703561dbc3d887cd0fc2029492291090cba038413183d5086d06ae29985af0c6e1a1420484930fc21ebc8fd83992489065e1f883ef14361544506418f8d5a0964001409d891212dc35681970d920ccc22081aa811b18dc3e687c90f463b2c32d84d9242101de82b928f06161a9c519928f20ae28f482b928f24be25ec0e281bd03860f5c8f5928f20ae27dc34484af0c5e1a8c0f7808d09260ccc04e8a1900ee43cc513409d8b1a1734265900f144e115c2298383013a110c0c7408d8a661dbc3d887cd0fc214841f5808d135229147798a18838b22bc82b928f1495070e1859107251e108a0dec6a30575067e2ba921a822304442e5823704ae10b421981ff033d01c62e58070835b12e422286c8800b18ac1048649000a19f20d5d00f0005068e26981fc832f0e0c24483d7074a08720cac7ed0ff640620bec29723fd04c60be8130831b167c1bd837f040905de6a08c951a8635341078d3c80d301a416584db09ba378a0a6c45708a6045a035c06b1bca4a946f4412b833a0c7a08fc10f005903f6371800e81cf1654400404d8fe212d402640df8c7e0fb480b87e70d3a155c2ac900c80bb017438240d18dba006c7d640cd8c16063205dc6890801026631287e480e30264038409b82fa026a05cc37503ed006e16a86dd0c92006a057c20122f606f2053c3ef08a60d5421d407b8c06087a032c37f0405003e0078d6d21b6349202fc72300bd003e6f08065014e01ec0bb8d250e4e1c3c3928f1b014e3784898914d001e366405c816319c1029e6f080a71d02138c73b407b80f63782053c16902ca36646f08ce104ee349203dc11f1a49019606f8e7680bf0ca41b0833680670fbc03d401196ae004486d8b7e8023053402f8c3b00222fe4053812b185e01946188033037e071c0e18c3f1812076c07280e7186e2efc59d8b1f09d608fc12d403396ae00cc0328c31014e04ac0088bf9008a017c61d814d0a0a140c28081ab0e7e1cdc3b380bb03be30dc1b786ef019a1a3c05740bb80be30ec05d836f186d02ee282850100222fe40d587390e5e) (ReplayFast.packedGroup 6 0x17841904001801a0a1400d804302e205ac09f802b05020a1c09d8139004a0edc2018487016a0b342de813303d20002015c28702520a8c1bb820280030a0479c872d0036133413d85e3063a01d415a86bd0a3e023c01581510d8e0e0402680270eca33e468e8cc301920002013d0db192e10c40bb40258b3e12b494f80ad070a492c0f487d2801b1334006811705a64722006c047010200342ed85df0502014c01285e1063a010c79c849b094a3d44013872d00aa05940ab4055850209ec1f480e100da07cc1e7877301dd009e140804700a6058c01a4025805e12b41408285050e42a48e08027004a0f94347828280a7010c023849b094a014c140827b003605b409e82cd065e01ac05082ef0cc207cc86d83550ca1014e00685df0bc2176c18e828100863ce4023849b095a034c243828104f6006c1428287015e01d415a8219059a078428f818b02a207541c083bb0e5a05ac09987a5009a030c07f90db0e26356c6b580611ac9013605082ef045611d42d985b7056608d40d7400d850200347a882cd009e436c34a400d80860c840408287008e00bc25684a50502003411285d90bba103c30281e102ae059409e804c801b0c8415582ad050209ec09285f505ea0134259816502d201940c38e7d02ba02441a182ef05c200340ac81af047e1462026c281017a0cfa023c281050e0edc8659173055e000a022c285050e0c74097812520d1010e1408285018a0c741484041895a063201dc5cd092d007607181d7049a023476b809680330c8400f8324801b0cf466a400b8b9a0a22004c0cb008a00246df80450012003471b8e39008e38f40208d9500863fdc00c804d0182031c28d810b022a0c0c00e889900760c54005401d82f20d641a9801d0695003602280091c7201046ca82e1013d002600c80cb0012154c0878072801300241568018801721241f688428013006408a80c101960064020800d00a6015402c80470216043c03980cd04ea1fdc00583770ed200246848d0f1a7234ac0ba850d03ba0ce2004c00900a601548ae8dc91dde3752005c00900a6002c67f8a731b1d002e005800900a6375468c806d2261002e02b800b1c5238847168db71c4a13ac32c8b8280af014c02b8d091a6634e432c82c8819b36747308d2d0016388a039c1b9020e01ca04fc04d1b7d010e17e8042809b014c02a8293026d010e178804182c6006201dc043008a011c01d8853108616cc020403b8086011402383150b6e06bc02088a2806b12b48ed403384661a5a00fc01f0076006c06e401f860600d404f804d05fa00ec13d82810066007c259831704ba0bdc06681df03de0b9c31b82c101060c543fd85ff05160b0c25e8f21034a07f415a844523bd033606680ed046600f2076c62309a6259c88884cf12d1033631184b303021f9c7658aff0ac2134c37d8623099e266c8888650813f0bf4066803a809b0bf401a803b003e0bdc18184d304ae09ec0ac85b70966006c15c86b30ff21b9c1408349049100d617e803b050200cc181897b05ee0974019803b050209ec00d804d06060bec12487ef0e8627dc4d481f101da1fb43d184bd0466007c259831b0422084c01a809f1466028444c8a3d1432064431d84451236197c29a81bd0686199c2128a27023604fc7b7849b2486203c50440ed89a6007a066c281059902e632a81f4809b00cc05c403b8066033405c803b009a0aea06ec3030141013617b8033007603340268623251a1fc400f84cf09a612cc1818a3301ba17e450c8a27088a122c06d40dd8c46134c17b928d099e188c50c80ed144d013600f803305ee291c57482050c460c1c4c8818109a6133c55c8ad509160132066c01f0076033426980dd060628b206ec01f060e00cc52380dd099e188c31b84b305ee0bf4181831120f61f9c7658f790d6615742db81fb064e44444e340cd803e00ec17b8307060616bc25980cd0b1645dc05040cd814212cc12e80cd01cb14cc0e140cd857648443fe87af014a163c0ef403b86360c5c7ea83170636007c01d80cd060e0c0c07284b304ba04b4294881301e904b618d83170c923f9207ac5af014a1f2476586b30c7e07f2072c4b305ee039494685ef1ec21fe479d84cf1f8212cc27882d9143903962c584b304ba1fbc3f387af1d9602947b085290c6a3f92066c0cd01bb0c0c10f40cd863600ec831801f09660c5c17b8307060628b44f889750df6268c13c80cd147e18f42d987df032e0c42066c649218606ec2608fcf04d100ee019803b060628ca01dc0cd0c8a0394181803303fe00cc06e801f06360c5c12e82f700761f2c09687e71eb603d2096cfc1147903d626984cf1432289c24587ad1fca157c8d140e580664b1a066c033258e00cc06680dd8b16163c1838200819b00cc00f82f701ba039401d878509a6133c066855f0b5a2b445788ab5091603d47e040cd84ba00cc00f84b306360c5c2e980cd06062912066c5290cfe1104066852b155e2b2c3208f670202444a07acf150f59039612e80dd0066081c2d683130ba5037601987cb007602e618181fe80771b9c01982f71f820c0c51e403386361b0200fc31b0d8600cc0b6801f063600ea019c01f063600cc01dc1530e3d00ce08580b902de039400f803306360c5c06e876900f600ec23480bc81bb03d40b740b9803e0c6c08b80678b7a08a405e401f82fe)))) (q (q (ReplayFast.packedGroup 6 0x11044d6809705a20b4c08a83f7045609fc04280a7143d0476077813106060c1c00f81e3028e0aec09882f704ce1fb43d1862301de007c19282bf2396021c20b927503f604720a3c0e104be044a098cf5120ae01dc0988128827b02cc0054131a0ae03bc19082bf010e0aec31180ab0262002c2478fdd027a1fb43d184170b26046a0a1d0570469050629980c2827f415c0fb413d8142119c07e40b381660c1c78941378c5612b413540778a3601da098c51b05c9000e28d8002825f146c328412d8a360fa2017c51b005d04a628d82ee824b146c52f411d8a362ad208dc51b1431044e28d89a8821b146c51340fd8a362912070c51b12f5030e28d8a3c812f146c0614087810e3d4482b89ec810f021c82b820e810f146c07e80e120ae025c16f810d010e3f043f38ecb152a286c0fd811b095628aa07ec51b05fd03860868a9501c2002c82b8a1b133a0d7c1c185b703e203f2070d0570a360b7c05580e0812f0c1c13980c3012d02e626981130171046e93a8a0c821b415c51440ff8fee0ed207ec683045903ee131825f03bd03760fe896d05f227a2069c22709f1033e13b8ec9038d03161278fb704b102667a8815880df12b4005405fa0ae146c0ff400b8a36108c7a890570016112c005811b018a028404c81a10666017c4cb82c10ff61e8c08686fb12d618dc030800b08d64a2403780c900ea13f2064c30701420524067404d8c6e0afc32c804d063e162c0a0406f860e1104037865f057e0c7a04cc33300be265c08686fb12d621a4436809900150316086805f00160ccc76489fb0142265c436886909761bec0d0896b0133408406981a71401017e005802ba35a04e40a5400b801649d4199802b062a415c4cb400b80560ccc82b8315132e068408e84b90c7e043404c86ad0666415c030805f0016057c7ba883480bf04340d0809920ae018408e805f057e03143fd87a3082e028202fd05713fa00ac19986ad0132006400580010e82043418a905700be06840309111018a1fe437380fd030208340648964818b068425c810d013200ac199905700c2444418a8f79018a2a544d940c580020324543928301890266199802b062a043482b80dd01320cda06ec2d500bd026682b81970612043406f8a830a22034202fc33301ba20d2015c02b01f60cda015c10d005603fc82b89fd0142280483b87fd0ff61ec435887a3013211244ff8591105a471480082c52012017c3a84099a0ae00ac07f8a01014241dc3fd87a3013227fa07fc0fb0342134c07d80fe805703ec0d08655096604940948a2f0056044c546402b87de3d1c3fe87fb0d621e8c0158a8a825303ec0d084b71dd626b44fd4125896603ec0c781a081f703ec25984bb09723fdc54140fba0ae043407d810d024a0474888819713f50496086863f0d6e04743fd87a320ae0284030891b222214a44fd85c90286051c0f4882d13fd047682b89fc82373b244fd40438dbe0b540214117898e016a086d057039d041e183923881ff044c0d040fd80c21a6207cc1cf0156077a07bc625038503d61a48330812b0fd404a40ef8a36002a076c62304ad038e0e9852b03850376163899680cf13542638002800f019c00340018002001a026c04d000d01de2e6807681a7488c00340d181a2001a066c2a1000d03261378006818b09b4003409b8b9a026a061c5cd023902d61c38006815f1c0c00340ad880a001a00bc5cd002d01fe2e6807e813f1734316409d8b9a064a04bc255000d024e7de800681231b74003408f8b7a001a046c5b9000d01d6370800680e717340e5406b8bd2001a032c5eb000d018631180a080b3188c131405780ea04c202ac58d05b5014e2c6809c809b000488140458c4603da020c001044100ae312810c804f123407c401d8b1a4382003c007006200aa003c02b098a00740268a470c4600ac022804100a629ec52c84bb24f60ccc53784a9000e16449009057004d014e02292c300a6415c5094053809a007452380530c46010493d90571405014e015801d0952001c37d905712e90136225802a808b1324015c04509a200aa022c04d008a00ac5168a4b008200745238623091618dc25b8ed902664ad2026c02b07de01141448415022a0854105404789a619543144045866a00ae28d8045008211ac130801d091600ac55c8047152e12b457a8f1d0fce3d6c3a781331e46292a023c041003a3f2c3138af480570114020846b04c2007424580472512013435f8f270d663de42db802b0ab90136020801d008a122c023928908d609840d084ad01fa1f9c7ad8f5902663c8c5094047803a189c82b8a36808b415c5164043860e0c82020ca9520ae2882015c1fb1375009e4f882f912e90096263816c803b415c10f401ba40a154c14f400d8c6e0aea000c00103b6007a000c00d0002482408a8000801b00040a683ef001a134c1a39271022d00360b181670caa10e2000c01b001a08ec0008759003a05940b183ca803b003411d801b00021d64140815b02ae12b401a91c10126492a000c00d050a000402280ae800300340128281050e000400e831d04060ddc02083b7006a059c138401d80020034012801b00861334140827b064204a403a82b50bb619b400e8097152a0b340ab816103aa07240a88133090e100c8ec8381009a009c6918d1d09c63412000c00d000200961428287025e) (q (ReplayFast.packedGroup 6 0x21440f2803b193d004e00b800509a6021c25b80130916049c3a1801512ce050c28840158b163d442d782f9002a07bc1468511025d004e82b82628013005c04384b71ea20bdc18180090916095c13185af062a0bac147856508de48d40ef40098012005c00f82f7000a134c04384b700220b547a886570026026400e858b01be0d6c1b0897d0f4e1f2c3a2825f03da45fc0528dc7104e390a00ec4b708d616bc0e68259018a163c12f863f0ffe371c01f84eb01b5004e008865705aa005c00f800900260c0c18a82630022195c16a8017003e00240098f51000a134c18182f701be04ba009cde71c9600dc72f4009860600142698017010e12dc2d78487095a002c04484fb03f9001600b8087096e00840b7816d018e042c013801d0012004416a80170032021c00980a9043600bc23080048013005c00f815501ae121c060800900220b5400c80870cae02140df8499005619bc2ce82c9074500ae00886570242012403680370eaa0f6c6fe401d802e007c181801105aa006404388190039009e010816d021605bc00b8097013e027434f8179006a009a010c017010e12dc00885af0266008404b803d04ba00ac24386eb05c6415c3d79247001606b440980e30ba500ae00b8021027604e4043801105aa00640c1866f03d2009e00882d5002e021c25b8019012e060c337864900360624015806904ba3d4419a80268057004432b8e0b1d5639ac3bb83dd0591009e25b85af09160b2c7b087fd10261ebc01f85d309d2079c1878ddf062a02c2010c017010e12dc00882d500320c0c00f8153029e035c00ec0110cae060c337859d074600e416440178022010c1ca86df098e3eb4117805b002e01fc02080d280230aec010805300561ff4008905703a6194c00e802583f6098a00ec011004e00c412b81f1004a0c5402284bb098e170c624804b003a03e2022c0271d92004409f402b80a6020401380311d9200942d78011085e483c062802b00a600840138ec9004a0044907804480a70204008905703f90086040801120ae07f4297802520ae008431b80271d92004414c82a903ee12ec90783ed098e1ff43fd86b10f5e12f407580631fea192c1a28263227a148402980f88043009c008802120ae13140fe404583f6088a010d057008a008400880590a52430c1864059804e3b2401280110da612ec0fb4021804a009c0188ec909ae004402c808100ee008412783150146033a040c4c5004d01de02c8027006200940088259062a028c0914021804a483c01084bb07da1fe479d80271d92415c254800b01923d0a010c025241e1fec3d18059004e00c482b802101da13cc22084c7035100860088025004e135c90787fb062a0fb431b84bb097a06ac3fe87af0e8e16bc15481df01f6163c010852114f214e429d80d5023237346e08dea80b300940138ec90022099482b84c500b2096c25d86d30a66071201ec08100f201fc1284027857603bc01383070646097401e805d8156002a01ec0ef004e3dd401286371ea2021c2d780110b1a0f5c02a9247007e1f242598ecb1fee10bc127802b862a0992013cf5120ae009c185808700160f5c01585290a5e00942d7801104ae077c0e990c30042098a015c087004e002c0129057002243e43e48ecb24220d042598ff703ed009e82b80ef004a12b424e8045005601dc00f81e3007a017401386d280bb03bc0438025002212cc02e8236807b0044294830d0a66430c182402b81de3d44043802500220bdc1158321096e0afc07286d2804f0afc192402580be004682b80250022044c827802a802316c4053802b060e0aec0458ec90062009401e87e70c46162c25284c50952002c2468383002202cc0f880bb004e0b8462340b3894a0ca409283631fb50046007801101760ca2053c08b1d920094026d057021900ae82b802501c2022c01582bb011600c401290571d9200f43f787af02260504290403d84ce0cb401e9057025100f682b80b3001612340864025809a1f9c7658025241e0aec053852f0a6614a401e90c324ea2aa201ec04d0fce3b2c012920f057610bc045803120ae131409740258576029c299808b00623b24531858b0576029c04580251d9202f4299803d138902f615d80a70a5e14cc294808b1d92430c5634025814e022c2c5804d0fda1e8c15d86230fde1ebc17b8ec90fce3b2c7a69057006208ac05e81af0a5207e40f48139021e009205ecf5f143e0ee44cd40a7857601343f38ecb242212cc3f687a30c6e022c31184a5243d013604582bb0c46099c19680a705f2013429980bd20ae3b2450e40bda52a002c05985c6809b0aec13380a705ee0cb40458623017a4a5400580b3009a0c5482b91bb046902f615d8267014e0bdc04580311d92415c115804d062a413c4cd404d81160aec31182f3009a05ea053c2bb011600c419680a700161234764905713d5029e15d832d0166099c04580311d92131c0d4844120ae08ac0d980dd097641bc4f7408b8576188c04380ef023a006415f808b0646097409884f3014e110405e41318b5e162c3f087db0fb21ebc3738ecb0baa0cb426d9210817b022c15d811d0c6e03bc04386230006121c11c84b30179022e15d80ef023a006415f85af010e188c2c582f704ce45dc3f684b30f4613cc270808a814f03bc1908077010e047415d86230c6e0cc47a884f32396) (ReplayFast.packedGroup 5 0x4a40438003003e032c0cf85f300e247bc15891af002204341a8800b0c5604dc08284ad03b21f1a001c01500360a5400c800520ae04a42c58011010e003c00485290ce219bc18f800304ba121c34e87ef0f5e150c0374009852a006400290570252021c004800b091e0f5c04b825d0c0216ac2d6807301fa021c00583d7002219148ea82bd0a4a067412581b71872004c0e04009812e006c004819b0021006e008862b08aa3c3c00d82950032001482b8129001e0044338812b06f2068a00cd057003209cc1dc80050039006682b801105aa00641838005063e09f405c811a803b03f406180110086021c013830705d214ac005924f1f25006e00882dd016d006600c80270035006600e858b002e1a5c3f38f5b0156002c04381071fde006200ec62720ae00140614019809a00162d780050036007454a8023004e006431f8a6d097208c43fe87fb0ffe17c482b87af097a1ba40d580ab10e6002c1eb83e121f2491c27681d10539006654a8019000a040a013c48f0279008e0028a9520ae008c7a889ea8047415c54a82df000a08ac00c801d0036135c2d78661141625bc31f80e7143900868d78110803b2a54002813e8037005c04340198022192416a811508aa026c1524015822e0042009c139021205b41e1816a801312b400140058b5e004416a8017010e12dc00282c724ea07ec004825d0ab607ac009800b061612241c1808909f608740a282088013004416a8649000a05f40fd80cb24ea005c0438009059601540058023002a006400d801d033a004a00ec01105aa042c231809a8037004416a864902fa008c00a8029048100661a7880a802b047c0c24013819607ec93a8017012e17cc1c280ff1015002600280cb0362004416a864902fa005c04384b70112122c375800b0266008c924810f0216202c016834f010a067405f4005802e004416a8019000a07e400482bd047a042c949805703d219bc8e4400980220b543a0827d0172097400b8087096e02ac005808905960152002c017010e12dc00882d500323d4423585af000a134c004809704ba004c04c801d00421ebc92380150016006c256922103ce07a409c810f0129006e00b8097010e12dc00886491ea2122c3758133004e066400d81af0c7a03d2013c03b1dd1008625b846b0b5e1ff4062848b024d007626985af002214a43378067090e00543e487af1d96049c06240158ba614842c581cc8027005c004809704ba00142698087096e004432482d51ea216bc009831503e20b04167807d0ffa1fe43c587471dca091c121915f034a42ac902807b056a0a2c080808305da037409a863f07da10842208447042e))) (q (q (ReplayFast.packedGroup 4 0x560018013010e415c002809100c20044888800f088a00347a882bf0632197c91c87d9133627ac115835c8027000c82b8005012201840078087002211140068001004e1d0482081948023000c00480050122003400790571ea2021c0fe89e90022266418086fb0ff225b4373903900b900460019057000a024400481fd00c200347a8904f01ba25b42cc90110b660ec2005c529015a002a007c00320ae001404880a0800f415c004812c800b000c000800700220014043800f00f2030407480b5019a05543c987c4800f000c00880010126002c0478087015e001c03287c500d60df41bc815302aa0a8c0ae873302d2013c07880f28023000c0008322801f000c0008364801300242298655022a134c2aa805102e6094c1ab818480130fbc023400581a2000e002805f0012001482b8013002e021c245801900661fbc3d787470e86003c2d880030b1600440a380e101863cc492381ed0a5214ac07e86450a4a06941228f5122be04a410940138c4e030a007c0050006415c0894009800a01340cb80108007004400482d70012000c00f80cb09a600840b84009802a415c00280870012122c247800b093a0432004c087052a006400290570252162c34e87e71eb6480c004813302361d3c0864009800a415c901924902360a5400c800520ae) (ReplayFast.packedGroup 3 0x415c009801904c600543fd87a3097a3d4412b800f010e0044222800501220034000891b082e14a415f8367063e0d0c17b841f0bfe020a00cc0150ff61e8c0098011001e415c0438019218603dc1e64019802600440079057010e005e0e980d9038500560018f5120ae004c12b8005012200347bc8f4f004a074a009c0030022415c0028091010e01848888013002a005c7bc81fb20ae2a5450f40178006415c002809100c2003c00080870ff61fe43d186e7082e0afc18f82f7049100560018013010e415c002809100c200448888001002a0c7c17b80170ff21b9c124401780060014048800d20ae1acc2db8a951335)) (q (ReplayFast.packedGroup 1 0x1c002805f001e415c0048001010e046c0868fdb00160a9a002c005000f12cc7fb8006800b003c82b80870022004c00b8013001e415c07b8003011a) (ReplayFast.packedGroup 0 0x42529233000601d4000ca950006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23925 : (runProg 6 (evenMask 217) (s23925,get4 s23925 0) p23925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h64 h74 h78 h79 h91 h96 h103 h104 h106 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23925 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1067 117),(R Z5358 u26 26),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2167 106),Z6430,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2929 57),(R (R (R Z7478 u64 64) u80 80) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4290 u26 26) u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1223 96),Z5679,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2345,Z6702,Z2345,Z2345⟩,⟨Z3104,(R Z7767 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z493,(R Z4628 u114 114),Z493,Z493⟩,⟨(R u78 Z1536 78),Z5866,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7066 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3380⟩,⟨⟨Z811,Z5113,Z811,Z811⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,⟨(R u117 Z2750 117),(R Z7286 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4162,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1118,(R Z5393 u26 26),Z1118,Z1118⟩,⟨Z2212,(R Z6510 u104 104),Z2212,Z2212⟩,⟨Z2946,Z7543,Z2946,Z2946⟩⟩,⟨⟨(R Z249 u14 14),Z4386,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1336,Z5795,Z1336,Z1336⟩,⟨(R u106 Z2385 106),(R Z6785 u80 80),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3200,Z7827,Z3200,Z3200⟩⟩,⟨⟨(R u4 Z560 4),Z4660,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5990,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨Z2659,(R Z7133 u74 74),Z2659,Z2659⟩,Z3428⟩,⟨⟨(R Z915 u114 114),(R Z5203 u26 26),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1939,Z6266,Z1939,Z1939⟩,⟨(R u117 Z2783 117),(R Z7384 u104 104),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4218,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1148,(R Z5409 u26 26),Z1148,Z1148⟩,⟨Z2242,Z6562,Z2242,Z2242⟩,⟨(R u57 Z3013 57),(R Z7626 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z4482,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),Z5819,(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨(R u79 Z2431 79),(R Z6883 u64 64),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R Z3259 u95 95),(R Z7852 u64 64),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u78 Z631 78),Z4698,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1761 u114 114),(R Z6078 u104 104),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2691,(R Z7192 u80 80),Z2691,Z2691⟩,Z3527⟩,⟨⟨(R u4 Z973 4),Z5284,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2020 103),(R Z6310 u80 80),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2843 117),(R (R Z7425 u80 80) u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4248,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1192,Z5559,Z1192,Z1192⟩,⟨(R u106 Z2282 106),(R Z6650 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3077 u64 64),Z7715,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4590,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1450,(R Z5841 u114 114),Z1450,Z1450⟩,⟨Z2461,(R Z7000 u64 64),Z2461,Z2461⟩,(R u96 Z3310 96)⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u80 80),Z4732,(R (R u78 (R Z704 u74 74) 78) u80 80),(R (R u78 (R Z704 u74 74) 78) u80 80)⟩,⟨(R u4 Z1822 4),(R (R Z6146 u74 74) u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z7244,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3596⟩,⟨⟨(R u68 Z1012 68),Z5309,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2052 u39 39),Z6358,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2903,(R (R Z7452 u64 64) u80 80),Z2903,Z2903⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3950 u114 114),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1087,(R Z5362 u26 26),Z1087,Z1087⟩,⟨(R u106 Z2183 106),Z6453,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2933 121),(R (R Z7482 u64 64) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4300 u26 26),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1231,Z5686,Z1231,Z1231⟩,⟨Z2350,(R Z6710 u64 64),Z2350,Z2350⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7784 u95 95) u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z520 79),Z4638,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u96 Z1541 96),Z5872,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7079 u74 74) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3386⟩,⟨⟨(R u65 Z845 65),Z5161,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1905 117),Z6214,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),(R Z7291 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4174,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R (R Z5397 u26 26) u114 114),Z1124,Z1124⟩,⟨Z2220,Z6524,Z2220,Z2220⟩,⟨(R u121 Z2973 121),Z7558,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z254 u14 14),Z4392,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1340 u74 74),(R Z5802 u114 114),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u78 Z2389 78),(R Z6790 u80 80),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3208,(R (R Z7836 u64 64) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u4 Z566 4),Z4672,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u1 Z1663 1),(R Z6008 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,(R Z7147 u74 74),Z2666,Z2666⟩,Z3471⟩,⟨⟨(R Z938 u27 27),(R Z5207 u26 26),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1959,Z6278,Z1959,Z1959⟩,⟨(R Z2805 u114 114),(R Z7391 u64 64),(R Z2805 u114 114),(R Z2805 u114 114)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4223,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1155,(R Z5413 u26 26),Z1155,Z1155⟩,⟨Z2261,(R Z6589 u95 95),Z2261,Z2261⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7651 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4489 u114 114),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5826 u114 114),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u79 Z2437 79),Z6914,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3292⟩,⟨⟨(R u78 Z635 78),Z4708,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1788 u39 39),(R Z6106 u74 74),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2701,(R Z7198 u80 80),Z2701,Z2701⟩,Z3546⟩,⟨⟨(R u4 Z982 4),Z5290,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6326 u80 80) u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u117 Z2847 117),(R Z7431 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4265 u26 26),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1204 u32 32),Z5567,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2293,(R Z6662 u104 104),Z2293,Z2293⟩,⟨Z3088,Z7724,Z3088,Z3088⟩⟩,⟨⟨(R (R Z384 u80 80) u104 104),(R Z4598 u114 114),(R (R Z384 u80 80) u104 104),(R (R Z384 u80 80) u104 104)⟩,⟨Z1470,Z5849,Z1470,Z1470⟩,⟨Z2469,(R Z7022 u104 104),Z2469,Z2469⟩,Z3337⟩,⟨⟨(R u79 Z749 79),Z5065,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u4 Z1831 4),(R Z6158 u74 74),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),Z7254,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3635⟩,⟨⟨Z1018,(R Z5331 u26 26),Z1018,Z1018⟩,⟨Z2056,Z6374,Z2056,Z2056⟩,⟨(R Z2909 u104 104),(R (R Z7458 u80 80) u95 95),(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3971,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1098,(R Z5385 u26 26),Z1098,Z1098⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6470 u104 104),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u121 Z2937 121),(R Z7486 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4306 u26 26),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1270 121),Z5691,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2375 106),(R Z6730 u64 64),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7790 u64 64) u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4644,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u78 Z1545 78),Z5966,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2582,(R Z7093 u74 74),Z2582,Z2582⟩,Z3415⟩,⟨⟨Z877,Z5189,Z877,Z877⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6226,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2758 53),(R Z7305 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4184,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1128,(R Z5401 u26 26),Z1128,Z1128⟩,⟨Z2233,Z6537,Z2233,Z2233⟩,⟨(R u121 Z2979 121),Z7567,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z269 78),Z4404,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u91 Z1381 91),Z5807,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u78 Z2394 78),Z6826,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3231,(R (R Z7841 u64 64) u104 104),Z3231,Z3231⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R Z4679 u114 114),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨Z1706,Z6022,Z1706,Z1706⟩,⟨Z2675,(R (R (R Z7162 u64 64) u74 74) u104 104),Z2675,Z2675⟩,Z3491⟩,⟨⟨(R u91 Z948 91),Z5232,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1971 u104 104),(R Z6294 u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2810 53),(R (R Z7405 u80 80) u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4230 u114 114),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1167,(R Z5417 u26 26),Z1167,Z1167⟩,⟨(R u106 Z2269 106),Z6610,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3039 121),(R Z7675 u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4498,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5831,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u103 Z2444 103),(R Z6941 u80 80),(R u103 Z2444 103),(R u103 Z2444 103)⟩,(R u96 Z3300 96)⟩,⟨⟨(R u78 Z687 78),Z4719,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u103 Z1796 103),(R Z6118 u74 74),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2715 u114 114),Z7212,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3582⟩,⟨⟨(R u4 Z989 4),(R Z5300 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6336 u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2880 u64 64),(R Z7439 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4278 u26 26),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1208 u32 32),(R Z5575 u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2316,(R (R Z6670 u64 64) u104 104),Z2316,Z2316⟩,⟨Z3096,(R Z7754 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z398 1),Z4610,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1496 u95 95),(R Z5856 u114 114),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2478 u64 64),(R Z7030 u64 64),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3353⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u95 95),(R Z5081 u26 26),(R (R (R u79 Z756 79) u80 80) u95 95),(R (R (R u79 Z756 79) u80 80) u95 95)⟩,⟨(R u4 Z1837 4),(R (R Z6168 u64 64) u74 74),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),(R (R Z7264 u64 64) u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3642⟩,⟨⟨(R u53 Z1038 53),(R Z5336 u26 26),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6394,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2917 57),(R Z7464 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4142,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R Z5389 u26 26),Z1105,Z1105⟩,⟨Z2194,(R Z6492 u64 64),Z2194,Z2194⟩,⟨(R u121 Z2942 121),Z7510,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4311 u26 26),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5706,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2380 106),Z6759,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3180 u64 64),Z7801,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4650 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1645 96),Z5978,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2639,(R Z7125 u74 74),Z2639,Z2639⟩,Z3422⟩,⟨⟨Z895,(R Z5199 u26 26),Z895,Z895⟩,⟨Z1925,Z6246,Z1925,Z1925⟩,⟨(R u53 Z2762 53),(R Z7361 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4192 u26 26),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,(R (R Z5405 u26 26) u114 114),Z1135,Z1135⟩,⟨Z2238,(R Z6548 u104 104),Z2238,Z2238⟩,⟨(R u57 Z3001 57),(R Z7602 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4411,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5813,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2407,(R Z6872 u104 104),Z2407,Z2407⟩,⟨(R Z3235 u64 64),(R Z7845 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4690 u114 114),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R Z1736 u42 42),Z6046,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2683,(R Z7170 u74 74),Z2683,Z2683⟩,Z3500⟩,⟨⟨(R u91 Z958 91),Z5280,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1976 u104 104),(R Z6304 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2833 117),(R Z7409 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4240,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1180 u95 95),Z5555,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2274,(R Z6630 u104 104),Z2274,Z2274⟩,⟨Z3072,Z7682,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z346 4),Z4506,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1432 96),Z5836,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2455,(R Z6970 u64 64),Z2455,Z2455⟩,(R u96 Z3305 96)⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u80 80),Z4726,(R (R u78 (R Z700 u74 74) 78) u80 80),(R (R u78 (R Z700 u74 74) 78) u80 80)⟩,⟨(R u103 Z1803 103),(R Z6130 u74 74),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2724 53),(R Z7237 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3589⟩,⟨⟨(R u68 Z1004 68),Z5304,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2046,(R (R Z6346 u64 64) u80 80),Z2046,Z2046⟩,⟨Z2892,(R (R Z7447 u80 80) u104 104),Z2892,Z2892⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4285 u26 26),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1216 96),Z5580,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2321,Z6682,Z2321,Z2321⟩,⟨Z3100,Z7759,Z3100,Z3100⟩⟩,⟨⟨(R Z436 u74 74),Z4620,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1509,(R Z5862 u114 114),Z1509,Z1509⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z7043 u74 74),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3373⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z5086 u26 26),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1854 68),Z6182,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),(R Z7280 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3671⟩,⟨⟨(R u117 Z1059 117),(R Z5354 u26 26),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2123 121),Z6409,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),(R (R Z7474 u80 80) u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3907,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1069 117),(R Z5359 u26 26),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2173 106),Z6442,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2930 121),(R Z7479 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4291 u26 26) u114 114),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1224,Z5680,Z1224,Z1224⟩,⟨Z2346,Z6704,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7781 u64 64) u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4630,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5868,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7071 u74 74) u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3382⟩,⟨⟨(R u1 Z814 1),Z5130,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),Z6206,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),Z7287,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4166 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1121,(R Z5394 u26 26),Z1121,Z1121⟩,⟨Z2213,(R Z6512 u104 104),Z2213,Z2213⟩,⟨(R u57 Z2947 57),Z7549,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z250 u14 14),Z4387,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1337 u74 74),Z5798,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u106 Z2386 106),(R (R Z6787 u80 80) u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3205,(R Z7833 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u4 Z561 4),Z4666,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),Z5998,(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨Z2660,(R Z7134 u74 74),Z2660,Z2660⟩,Z3443⟩,⟨⟨(R Z916 u114 114),(R Z5204 u26 26),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1942,(R Z6270 u104 104),Z1942,Z1942⟩,⟨(R u117 Z2787 117),(R Z7386 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4219,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1151,(R Z5410 u26 26),Z1151,Z1151⟩,⟨Z2247,(R Z6565 u64 64),Z2247,Z2247⟩,⟨(R u121 Z3026 121),Z7639,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u103 Z317 103),Z4484,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R (R (R Z1416 u26 26) u27 27) u32 32),Z5821,(R (R (R Z1416 u26 26) u27 27) u32 32),(R (R (R Z1416 u26 26) u27 27) u32 32)⟩,⟨(R u103 Z2432 103),(R Z6891 u74 74),(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R Z3261 u95 95)⟩,⟨⟨(R u78 Z632 78),Z4702,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1765,(R Z6098 u64 64),Z1765,Z1765⟩,⟨Z2697,(R Z7194 u80 80),Z2697,Z2697⟩,Z3531⟩,⟨⟨(R u4 Z976 4),Z5285,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2021 103),(R Z6318 u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7428 u80 80) u104 104),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4252,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1195,(R Z5560 u114 114),Z1195,Z1195⟩,⟨(R u106 Z2284 106),(R Z6654 u104 104),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3083,(R Z7718 u104 104),Z3083,Z3083⟩⟩,⟨⟨(R u68 Z361 68),Z4592,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1461,Z5843,Z1461,Z1461⟩,⟨Z2463,(R (R Z7008 u64 64) u95 95),Z2463,Z2463⟩,Z3311⟩,⟨⟨(R u79 Z742 79),(R Z5057 u26 26),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1825 4),(R (R Z6148 u74 74) u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),Z7245,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3613⟩,⟨⟨(R u68 Z1013 68),Z5310,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2053 u39 39),Z6361,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2906 u104 104),(R (R (R Z7455 u80 80) u95 95) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3954,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1088,(R Z5382 u26 26),Z1088,Z1088⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6454,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u121 Z2934 121),(R Z7483 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4302 u26 26),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1235,(R Z5687 u114 114),Z1235,Z1235⟩,⟨Z2351,(R Z6716 u80 80),Z2351,Z2351⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7786 u64 64) u95 95) u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4640,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5914,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7081 u64 64) u74 74) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3388⟩,⟨⟨(R u65 Z849 65),Z5183,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1907 117),Z6218,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),(R Z7292 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4175,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,(R Z5398 u26 26),Z1125,Z1125⟩,⟨Z2222,Z6526,Z2222,Z2222⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7562,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u78 Z262 78),Z4393,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u91 Z1370 91),(R Z5803 u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2391 106),(R (R Z6792 u64 64) u80 80),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3209,(R Z7837 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z580 68),(R Z4674 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1689 65),Z6010,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,(R Z7149 u74 74),Z2667,Z2667⟩,Z3472⟩,⟨⟨(R Z941 u27 27),Z5226,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1968,Z6286,Z1968,Z1968⟩,⟨Z2806,(R Z7397 u64 64),Z2806,Z2806⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4224,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1156,(R Z5414 u26 26),Z1156,Z1156⟩,⟨(R Z2264 u42 42),(R (R Z6597 u64 64) u95 95),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3036 121),(R Z7656 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R Z4490 u114 114),(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5827 u114 114),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u103 Z2438 103),(R Z6916 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R u96 Z3294 96)⟩,⟨⟨(R u79 Z637 79),Z4714,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1789,(R (R Z6110 u74 74) u80 80),Z1789,Z1789⟩,⟨Z2709,(R Z7199 u80 80),Z2709,Z2709⟩,Z3547⟩,⟨⟨(R u4 Z984 4),Z5296,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6328 u80 80) u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7433 u64 64) u80 80),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4266 u26 26),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1205,Z5570,Z1205,Z1205⟩,⟨Z2295,(R Z6664 u104 104),Z2295,Z2295⟩,⟨Z3089,Z7727,Z3089,Z3089⟩⟩,⟨⟨Z387,Z4602,Z387,Z387⟩,⟨Z1471,Z5852,Z1471,Z1471⟩,⟨Z2472,(R Z7023 u104 104),Z2472,Z2472⟩,Z3341⟩,⟨⟨(R (R (R u79 Z752 79) u80 80) u95 95),(R Z5076 u26 26),(R (R (R u79 Z752 79) u80 80) u95 95),(R (R (R u79 Z752 79) u80 80) u95 95)⟩,⟨(R u4 Z1833 4),(R Z6160 u74 74),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),Z7255,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3637⟩,⟨⟨Z1023,(R Z5332 u26 26),Z1023,Z1023⟩,⟨Z2083,(R Z6378 u104 104),Z2083,Z2083⟩,⟨(R Z2910 u104 104),(R (R (R Z7460 u64 64) u80 80) u95 95),(R Z2910 u104 104),(R Z2910 u104 104)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4125 u26 26),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1100,(R Z5386 u26 26),Z1100,Z1100⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6474,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u121 Z2938 121),(R (R Z7487 u64 64) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4307 u26 26),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1271 121),Z5692,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2376,(R Z6734 u74 74),Z2376,Z2376⟩,⟨Z3158,(R Z7791 u95 95),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z535 91),Z4646,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u78 Z1546 78),(R Z5970 u80 80),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2623,(R Z7105 u74 74),Z2623,Z2623⟩,Z3417⟩,⟨⟨(R Z885 u26 26),Z5192,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u117 Z1914 117),(R Z6232 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),(R (R Z7306 u64 64) u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4186,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,(R Z5402 u26 26),Z1129,Z1129⟩,⟨Z2235,Z6538,Z2235,Z2235⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7576,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z274 78),Z4407,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u91 Z1387 91),Z5809,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,(R Z6828 u64 64),Z2401,Z2401⟩,⟨(R Z3232 u64 64),(R (R Z7842 u64 64) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z599,(R Z4682 u114 114),Z599,Z599⟩,⟨Z1712,(R Z6026 u64 64),Z1712,Z1712⟩,⟨Z2677,(R Z7164 u74 74),Z2677,Z2677⟩,Z3493⟩,⟨⟨(R u91 Z952 91),Z5250,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1972 u104 104),(R Z6298 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2817 53),(R Z7406 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4235,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1176 u95 95),Z5525,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2270 106),Z6614,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7677 u64 64) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4499,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5833,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6942 u80 80),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,Z3301⟩,⟨⟨(R u78 Z688 78),Z4720,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u103 Z1797 103),(R Z6122 u74 74),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2716 u114 114),Z7224,(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3583⟩,⟨⟨(R u4 Z990 4),(R Z5301 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2029 103),(R Z6340 u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2881 u64 64),(R Z7440 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4281 u26 26),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1210 96),Z5577,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2318,(R (R Z6672 u64 64) u104 104),Z2318,Z2318⟩,⟨Z3097,(R Z7755 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z401 1),Z4614,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1498,(R Z5858 u114 114),Z1498,Z1498⟩,⟨Z2481,(R Z7036 u64 64),Z2481,Z2481⟩,Z3355⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5082 u26 26) u114 114),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u4 Z1838 4),(R Z6174 u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),Z7269,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3645⟩,⟨⟨(R u117 Z1053 117),(R Z5337 u26 26),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6398 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2918 57),(R Z7466 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4143,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1113,(R Z5390 u26 26),Z1113,Z1113⟩,⟨Z2198,Z6493,Z2198,Z2198⟩,⟨(R u121 Z2943 121),(R Z7511 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4312 u26 26),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),Z5707,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6761,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R Z3181 u64 64),(R (R Z7807 u64 64) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4652 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1647 96),Z5982,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2646,(R Z7126 u74 74),Z2646,Z2646⟩,Z3424⟩,⟨⟨Z911,(R Z5200 u26 26),Z911,Z911⟩,⟨Z1931,Z6250,Z1931,Z1931⟩,⟨(R u53 Z2763 53),(R (R Z7369 u64 64) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4200,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,(R (R Z5406 u26 26) u114 114),Z1137,Z1137⟩,⟨Z2239,Z6549,Z2239,Z2239⟩,⟨(R u57 Z3002 57),(R (R Z7604 u64 64) u95 95),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z304 u39 39),Z4416,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5814,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2413,(R (R Z6873 u64 64) u104 104),Z2413,Z2413⟩,⟨Z3237,(R Z7847 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4692 u114 114),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u106 Z1740 106),Z6061,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2684,(R (R Z7172 u64 64) u74 74),Z2684,Z2684⟩,Z3501⟩,⟨⟨(R u91 Z961 91),Z5281,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u103 Z2014 103),(R Z6306 u80 80),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2834 117),(R (R Z7417 u80 80) u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4243,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1181 u95 95),Z5556,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2279 106),Z6634,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3073 u64 64),(R Z7684 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4508,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1433 96),Z5837,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2456,(R Z6976 u104 104),Z2456,Z2456⟩,(R u96 Z3306 96)⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u80 80),Z4727,(R (R u78 (R Z701 u74 74) 78) u80 80),(R (R u78 (R Z701 u74 74) 78) u80 80)⟩,⟨(R u103 Z1808 103),(R (R Z6134 u74 74) u95 95),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2726 53),Z7238,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3591⟩,⟨⟨(R u68 Z1006 68),Z5305,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2047,(R (R Z6348 u64 64) u80 80),Z2047,Z2047⟩,⟨Z2894,(R Z7448 u80 80),Z2894,Z2894⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4286 u26 26),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1217 96),Z5583,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2325,(R Z6686 u64 64),Z2325,Z2325⟩,⟨Z3101,Z7760,Z3101,Z3101⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4622,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u96 Z1527 96),Z5863,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z7048 u74 74),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3375⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z5087 u26 26),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1859 68),Z6186,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),(R (R Z7282 u64 64) u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3675⟩,⟨⟨(R u117 Z1062 117),(R Z5355 u26 26),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2125 121),Z6418,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),(R (R Z7475 u80 80) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3911 u26 26),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1070,(R Z5360 u26 26),Z1070,Z1070⟩,⟨(R u106 Z2174 106),(R Z6446 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2931 121),(R Z7480 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4294 u26 26),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1226 96),(R Z5681 u114 114),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2347,(R Z6706 u64 64),Z2347,Z2347⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7782 u95 95) u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4634,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1539 96),Z5869,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7072 u74 74) u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3384⟩,⟨⟨(R u65 Z840 65),Z5131,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6210 u104 104),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2752 117),(R Z7289 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4170,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1122,(R Z5395 u26 26),Z1122,Z1122⟩,⟨Z2214,Z6514,Z2214,Z2214⟩,⟨(R u57 Z2948 57),(R Z7554 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z251,Z4388,Z251,Z251⟩,⟨(R Z1338 u74 74),Z5800,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z6788 u80 80),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨Z3206,(R Z7834 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u4 Z563 4),Z4668,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),Z6002,(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨Z2661,(R (R Z7136 u64 64) u74 74),Z2661,Z2661⟩,Z3469⟩,⟨⟨Z917,(R Z5205 u26 26),Z917,Z917⟩,⟨Z1945,(R Z6272 u104 104),Z1945,Z1945⟩,⟨(R u117 Z2788 117),(R (R Z7387 u64 64) u104 104),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4220,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1152,(R Z5411 u26 26),Z1152,Z1152⟩,⟨Z2248,(R Z6570 u95 95),Z2248,Z2248⟩,⟨(R u121 Z3027 121),Z7640,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z321 79),Z4486,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R (R (R Z1417 u26 26) u27 27) u32 32),Z5822,(R (R (R Z1417 u26 26) u27 27) u32 32),(R (R (R Z1417 u26 26) u27 27) u32 32)⟩,⟨(R u79 Z2434 79),(R (R Z6900 u64 64) u74 74),(R u79 Z2434 79),(R u79 Z2434 79)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u78 Z633 78),Z4704,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1773,(R Z6100 u64 64),Z1773,Z1773⟩,⟨Z2698,(R (R Z7196 u80 80) u104 104),Z2698,Z2698⟩,Z3534⟩,⟨⟨(R u4 Z978 4),(R Z5286 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2022 103),(R Z6320 u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2845 117),(R Z7429 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4257 u26 26),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1198,Z5561,Z1198,Z1198⟩,⟨Z2285,(R Z6656 u104 104),Z2285,Z2285⟩,⟨Z3084,(R Z7720 u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u68 Z366 68),Z4594,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1464,Z5845,Z1464,Z1464⟩,⟨Z2465,(R Z7015 u64 64),Z2465,Z2465⟩,Z3321⟩,⟨⟨(R u79 Z744 79),Z5061,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1827 4),(R Z6150 u74 74),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),Z7250,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3620⟩,⟨⟨(R u68 Z1015 68),Z5311,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2054 u39 39),Z6362,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2907,(R (R Z7456 u80 80) u95 95),Z2907,Z2907⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3959,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1090,(R Z5383 u26 26),Z1090,Z1090⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6462,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u121 Z2935 121),(R Z7484 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4303 u26 26),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5688,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2356,(R Z6725 u104 104),Z2356,Z2356⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7787 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4641,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u78 Z1543 78),(R Z5958 u74 74),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2576,(R Z7084 u74 74),Z2576,Z2576⟩,Z3412⟩,⟨⟨Z859,Z5184,Z859,Z859⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6222,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2756 53),(R Z7303 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4178,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1126,(R Z5399 u26 26),Z1126,Z1126⟩,⟨Z2224,(R Z6530 u64 64),Z2224,Z2224⟩,⟨(R u121 Z2976 121),Z7564,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z263 78),Z4394,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u91 Z1375 91),(R Z5805 u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6817 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3211,(R Z7838 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z581 68),(R Z4676 u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1692 65),Z6014,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,(R Z7155 u74 74),Z2668,Z2668⟩,Z3475⟩,⟨⟨(R Z943 u27 27),Z5230,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1969,(R Z6290 u64 64),Z1969,Z1969⟩,⟨(R u53 Z2807 53),(R Z7400 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4226,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,(R Z5415 u26 26),Z1161,Z1161⟩,⟨(R Z2266 u42 42),Z6602,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3037 121),(R Z7673 u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z334,(R Z4491 u114 114),Z334,Z334⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5828,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u79 Z2440 79),(R Z6934 u80 80),(R u79 Z2440 79),(R u79 Z2440 79)⟩,(R u96 Z3297 96)⟩,⟨⟨(R u79 Z639 79),Z4716,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1790 u39 39),(R (R Z6112 u74 74) u80 80),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2713 u114 114),(R Z7200 u80 80),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3548⟩,⟨⟨(R u4 Z986 4),(R Z5298 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6330 u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2859,(R (R Z7435 u80 80) u95 95),Z2859,Z2859⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4267 u26 26),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1206 u32 32),(R Z5572 u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2299,(R Z6666 u104 104),Z2299,Z2299⟩,⟨Z3091,Z7728,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z389 1),Z4606,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1473,(R Z5853 u114 114),Z1473,Z1473⟩,⟨(R Z2475 u64 64),(R (R Z7026 u64 64) u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3351⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u95 95),(R Z5079 u26 26),(R (R (R u79 Z754 79) u80 80) u95 95),(R (R (R u79 Z754 79) u80 80) u95 95)⟩,⟨(R u4 Z1834 4),(R Z6162 u74 74),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),(R Z7256 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3639⟩,⟨⟨(R u53 Z1027 53),(R Z5333 u26 26),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 Z2095 57),Z6382,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2911 u104 104),(R Z7461 u80 80),(R Z2911 u104 104),(R Z2911 u104 104)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4126 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1101,(R Z5387 u26 26),Z1101,Z1101⟩,⟨Z2189,Z6486,Z2189,Z2189⟩,⟨(R u121 Z2940 121),(R (R Z7488 u64 64) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4308 u26 26),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5698,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u78 Z2378 78),(R Z6749 u80 80),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3175,(R (R Z7793 u64 64) u95 95),Z3175,Z3175⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4648,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1568,(R Z5972 u80 80),Z1568,Z1568⟩,⟨Z2634,(R (R Z7117 u64 64) u74 74),Z2634,Z2634⟩,Z3418⟩,⟨⟨Z887,(R Z5194 u26 26),Z887,Z887⟩,⟨(R u117 Z1917 117),(R Z6234 u80 80),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2760 53),Z7329,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4187,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1131,(R (R Z5403 u26 26) u114 114),Z1131,Z1131⟩,⟨Z2236,Z6541,Z2236,Z2236⟩,⟨Z2999,Z7586,Z2999,Z2999⟩⟩,⟨⟨Z277,Z4408,Z277,Z277⟩,⟨(R (R u91 Z1388 91) u95 95),Z5810,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2402,(R (R Z6855 u64 64) u95 95),Z2402,Z2402⟩,⟨(R Z3233 u64 64),Z7843,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z619,(R Z4683 u114 114),Z619,Z619⟩,⟨Z1724,(R Z6028 u64 64),Z1724,Z1724⟩,⟨Z2680,(R (R Z7166 u64 64) u74 74),Z2680,Z2680⟩,Z3495⟩,⟨⟨(R u91 Z954 91),Z5251,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1973 u104 104),(R Z6300 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2819 53),(R Z7407 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4238,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1177 u95 95),Z5527,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2271 106),Z6622,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7678,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4502,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5834,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u103 (R u79 Z2447 79) 103),(R (R Z6945 u64 64) u80 80),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,(R u96 Z3303 96)⟩,⟨⟨(R u78 Z698 78),Z4722,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1799,(R Z6126 u74 74),Z1799,Z1799⟩,⟨(R Z2718 u114 114),(R Z7226 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3585⟩,⟨⟨(R u68 Z999 68),(R Z5302 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2042,(R Z6342 u80 80),Z2042,Z2042⟩,⟨(R Z2883 u64 64),(R Z7441 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4282 u26 26),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1212,Z5578,Z1212,Z1212⟩,⟨Z2319,Z6678,Z2319,Z2319⟩,⟨Z3098,(R Z7756 u104 104),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z424 65),Z4616,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1499 u95 95),(R Z5859 u114 114),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2502 u80 80) u104 104),(R (R Z7038 u74 74) u80 80),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3357⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5084 u26 26),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1848 68),(R Z6176 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),Z7275,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3647⟩,⟨⟨(R u117 Z1056 117),(R Z5338 u26 26),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6402,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2920 57),(R (R Z7467 u64 64) u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4154,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z5391 u26 26) u114 114),Z1114,Z1114⟩,⟨Z2207,Z6502,Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z7518,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z225,Z4374,Z225,Z225⟩,⟨Z1325,Z5792,Z1325,Z1325⟩,⟨(R u78 Z2383 78),(R Z6781 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3182 u64 64),Z7812,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4654,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1650 96),Z5986,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2649,(R (R Z7131 u74 74) u104 104),Z2649,Z2649⟩,Z3425⟩,⟨⟨(R Z913 u114 114),(R Z5201 u26 26),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1935,Z6253,Z1935,Z1935⟩,⟨(R u117 Z2781 117),Z7380,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4206,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1141,(R (R Z5407 u26 26) u114 114),Z1141,Z1141⟩,⟨Z2240,Z6553,Z2240,Z2240⟩,⟨(R u57 Z3010 57),Z7615,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4420,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5815,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2428,Z6874,Z2428,Z2428⟩,⟨Z3243,(R Z7850 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4694,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u106 Z1743 106),Z6070,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2689,(R Z7188 u80 80),Z2689,Z2689⟩,Z3505⟩,⟨⟨Z966,Z5282,Z966,Z966⟩,⟨(R u103 Z2016 103),(R Z6308 u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7419 u80 80),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4244,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1182,Z5557,Z1182,Z1182⟩,⟨(R u106 Z2280 106),Z6638,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3074 u64 64),(R Z7686 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4510,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1439 96),(R Z5838 u114 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2458,(R Z6981 u64 64),Z2458,Z2458⟩,(R u96 Z3308 96)⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4728,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1815,(R Z6138 u74 74),Z1815,Z1815⟩,⟨(R u53 Z2727 53),(R Z7242 u104 104),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3594⟩,⟨⟨(R u68 Z1008 68),Z5306,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2050,Z6350,Z2050,Z2050⟩,⟨Z2898,(R Z7449 u80 80),Z2898,Z2898⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4287 u26 26),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1219 96),Z5677,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2334,Z6690,Z2334,Z2334⟩,⟨Z3102,(R Z7762 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4624,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5864,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z7050 u74 74),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3376⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5106,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1860 68),Z6190,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z7283,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3691⟩,⟨⟨(R u117 Z1064 117),(R Z5356 u26 26),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 Z2163 106),Z6422,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2927 57),(R (R Z7476 u80 80) u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3919,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1076,(R Z5361 u26 26),Z1076,Z1076⟩,⟨(R u106 Z2176 106),Z6450,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2932 121),(R Z7481 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4298 u26 26),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1228 96),Z5682,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2348,(R Z6708 u64 64),Z2348,Z2348⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7783 u95 95) u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4636,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5871,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7077 u74 74) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3385⟩,⟨⟨(R u65 Z843 65),Z5136,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),(R Z6212 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,Z7290,Z2753,Z2753⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4171,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1123,(R Z5396 u26 26),Z1123,Z1123⟩,⟨Z2215,Z6518,Z2215,Z2215⟩,⟨(R u57 Z2951 57),(R (R Z7556 u64 64) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z253 u14 14),Z4390,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1339 u74 74),Z5801,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2388,(R Z6789 u80 80),Z2388,Z2388⟩,⟨Z3207,(R Z7835 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u4 Z564 4),Z4670,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z6006 u104 104),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2665,(R (R (R Z7144 u64 64) u74 74) u95 95),Z2665,Z2665⟩,Z3470⟩,⟨⟨Z924,(R Z5206 u26 26),Z924,Z924⟩,⟨Z1948,Z6274,Z1948,Z1948⟩,⟨(R u117 Z2789 117),Z7388,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4222,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1153,(R Z5412 u26 26),Z1153,Z1153⟩,⟨Z2249,(R Z6585 u95 95),Z2249,Z2249⟩,⟨(R u121 Z3028 121),Z7641,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z4488,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5823 u114 114),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R u103 (R u79 Z2436 79) 103),(R Z6902 u80 80),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,Z3291⟩,⟨⟨(R u78 Z634 78),Z4706,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1787 u39 39),(R Z6102 u74 74),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2700,(R Z7197 u80 80),Z2700,Z2700⟩,Z3540⟩,⟨⟨(R u4 Z980 4),Z5288,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2023 103),(R Z6322 u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7430 u80 80),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4258 u26 26),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1203 u32 32),Z5564,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2287,(R Z6660 u104 104),Z2287,Z2287⟩,⟨Z3085,Z7723,Z3085,Z3085⟩⟩,⟨⟨(R u68 Z372 68),Z4596,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1469,Z5848,Z1469,Z1469⟩,⟨Z2467,(R Z7021 u64 64),Z2467,Z2467⟩,Z3331⟩,⟨⟨(R u79 Z746 79),Z5064,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1828 4),(R Z6154 u74 74),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),Z7253,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3633⟩,⟨⟨(R u68 Z1016 68),(R Z5328 u26 26),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2055 u39 39),Z6370,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2908 u104 104),(R (R Z7457 u80 80) u95 95),(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3963,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1093,(R (R Z5384 u26 26) u114 114),Z1093,Z1093⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6466,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u121 Z2936 121),(R (R Z7485 u64 64) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4305 u26 26),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1268 121),Z5689,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2362,Z6726,Z2362,Z2362⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7788 u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4643,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1544,Z5962,Z1544,Z1544⟩,⟨Z2581,(R Z7092 u74 74),Z2581,Z2581⟩,Z3413⟩,⟨⟨Z864,Z5185,Z864,Z864⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6224,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2757 53),(R Z7304 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3726⟩⟩,⟨⟨⟨Z35,Z4182,Z35,Z35⟩,⟨Z1127,(R Z5400 u26 26),Z1127,Z1127⟩,⟨Z2230,(R Z6533 u95 95),Z2230,Z2230⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7566 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z268 78),Z4402,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u91 Z1377 91),(R Z5806 u114 114),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6823 u104 104),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3230,(R (R Z7839 u64 64) u104 104),Z3230,Z3230⟩⟩,⟨⟨(R u68 Z592 68),(R Z4678 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1700 65),Z6018,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,(R (R Z7160 u74 74) u104 104),Z2671,Z2671⟩,Z3489⟩,⟨⟨(R u91 Z945 91),Z5231,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1970,(R Z6292 u64 64),Z1970,Z1970⟩,⟨(R u53 Z2808 53),(R Z7403 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4228,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1162,(R Z5416 u26 26),Z1162,Z1162⟩,⟨(R Z2268 u42 42),(R Z6606 u104 104),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7674 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4494,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1424 91),Z5830,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R (R Z6940 u80 80) u104 104),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,(R u96 Z3299 96)⟩,⟨⟨(R u78 Z686 78),Z4718,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u103 Z1792 103),(R Z6114 u74 74),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R Z2714 u114 114),(R (R Z7201 u64 64) u80 80),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3550⟩,⟨⟨(R u4 Z987 4),(R Z5299 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6332 u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2878,(R (R Z7438 u80 80) u104 104),Z2878,Z2878⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4268 u26 26),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1207 u32 32),(R Z5573 u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2304,(R (R Z6669 u64 64) u104 104),Z2304,Z2304⟩,⟨Z3095,Z7730,Z3095,Z3095⟩⟩,⟨⟨(R u1 Z392 1),Z4607,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1495 u95 95),(R Z5855 u114 114),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2477 u64 64),Z7027,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3352⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u95 95),(R Z5080 u26 26),(R (R (R u79 Z755 79) u80 80) u95 95),(R (R (R u79 Z755 79) u80 80) u95 95)⟩,⟨(R u4 Z1836 4),(R (R Z6166 u64 64) u74 74),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),(R Z7262 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3641⟩,⟨⟨(R u53 Z1032 53),(R (R Z5334 u26 26) u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6386,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2914 57),(R (R Z7462 u80 80) u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4134,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,(R Z5388 u26 26),Z1103,Z1103⟩,⟨Z2191,(R Z6490 u64 64),Z2191,Z2191⟩,⟨(R u121 Z2941 121),Z7501,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4310 u26 26),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5704,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2379 106),Z6754,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3179 u64 64),(R (R Z7795 u64 64) u95 95),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4649 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1643 96),Z5974,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2635,(R Z7123 u74 74),Z2635,Z2635⟩,Z3420⟩,⟨⟨(R Z888 u26 26),(R Z5196 u26 26),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1924,(R Z6236 u80 80),Z1924,Z1924⟩,⟨(R u53 Z2761 53),(R Z7342 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4190 u26 26),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1134,(R (R Z5404 u26 26) u114 114),Z1134,Z1134⟩,⟨Z2237,(R Z6545 u104 104),Z2237,Z2237⟩,⟨(R u57 Z3000 57),Z7594,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z281,Z4410,Z281,Z281⟩,⟨(R (R u91 Z1389 91) u95 95),Z5812,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2404,(R Z6869 u104 104),Z2404,Z2404⟩,⟨(R Z3234 u64 64),Z7844,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4686 u114 114),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1734 u42 42),(R Z6042 u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2681,(R (R Z7169 u64 64) u74 74),Z2681,Z2681⟩,Z3498⟩,⟨⟨Z956,(R Z5279 u114 114),Z956,Z956⟩,⟨(R Z1974 u104 104),(R Z6302 u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2821 53),(R Z7408 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4239,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1179 u95 95),Z5554,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2272 106),(R Z6626 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3052,Z7679,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z345 4),Z4504,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1431 96),Z5835,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2454,(R Z6958 u64 64),Z2454,Z2454⟩,Z3304⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u80 80),Z4724,(R (R u78 (R Z699 u74 74) 78) u80 80),(R (R u78 (R Z699 u74 74) 78) u80 80)⟩,⟨(R u103 Z1802 103),(R Z6129 u74 74),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2721 53),Z7235,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3586⟩,⟨⟨(R u68 Z1002 68),Z5303,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2044,(R Z6344 u80 80),Z2044,Z2044⟩,⟨(R Z2885 u64 64),(R Z7442 u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4284 u26 26),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1213 96),Z5579,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2320,Z6680,Z2320,Z2320⟩,⟨Z3099,(R (R Z7758 u64 64) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z428 65),Z4618,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1500,(R Z5860 u114 114),Z1500,Z1500⟩,⟨(R Z2503 u80 80),(R Z7042 u74 74),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3359⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5085 u26 26),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u68 Z1853 68),Z6178,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),(R Z7279 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3651⟩,⟨⟨(R u117 Z1058 117),(R Z5339 u26 26),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2121 121),Z6406,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),(R Z7472 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4158,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1115,(R Z5392 u26 26),Z1115,Z1115⟩,⟨Z2210,Z6506,Z2210,Z2210⟩,⟨(R u121 Z2945 121),Z7520,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z228,Z4376,Z228,Z228⟩,⟨(R Z1335 u74 74),Z5794,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u78 Z2384 78),(R (R Z6784 u80 80) u95 95),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3183,(R Z7817 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z557 4),Z4658,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z5989,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨Z2658,(R Z7132 u74 74),Z2658,Z2658⟩,Z3427⟩,⟨⟨(R Z914 u114 114),(R (R Z5202 u26 26) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1937,Z6262,Z1937,Z1937⟩,⟨(R u117 Z2782 117),Z7381,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3739⟩⟩,⟨⟨⟨Z88,Z4208,Z88,Z88⟩,⟨Z1146,(R Z5408 u26 26),Z1146,Z1146⟩,⟨Z2241,Z6561,Z2241,Z2241⟩,⟨(R u57 Z3011 57),(R Z7617 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z315 79),Z4478,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1394,Z5816,Z1394,Z1394⟩,⟨(R u103 Z2429 103),Z6876,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3258,(R Z7851 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4695,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u106 Z1749 106),Z6074,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2690,(R Z7191 u80 80),Z2690,Z2690⟩,Z3506⟩,⟨⟨Z970,Z5283,Z970,Z970⟩,⟨(R u103 Z2018 103),(R Z6309 u80 80),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2836 117),(R Z7420 u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4246,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1186,Z5558,Z1186,Z1186⟩,⟨(R u106 Z2281 106),Z6646,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3075 u64 64),(R Z7701 u95 95),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),Z4512,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1447,(R Z5839 u114 114),Z1447,Z1447⟩,⟨Z2459,(R Z6991 u64 64),Z2459,Z2459⟩,(R u96 Z3309 96)⟩,⟨⟨(R u78 (R Z703 u74 74) 78),Z4730,(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨Z1818,(R Z6142 u74 74),Z1818,Z1818⟩,⟨(R u53 Z2728 53),Z7243,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3595⟩,⟨⟨(R u68 Z1010 68),Z5308,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2051 u39 39),Z6354,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2900,(R Z7450 u80 80),Z2900,Z2900⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4288 u26 26),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1222 96),Z5678,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2342,Z6694,Z2342,Z2342⟩,⟨Z3103,Z7763,Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z4626 u114 114),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R u78 Z1532 78),Z5865,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7065 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3378⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5110,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1864 68),Z6193,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),Z7284,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3692⟩,⟨⟨(R u117 Z1065 117),(R (R Z5357 u26 26) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2164 106),(R Z6426 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2928 57),(R (R Z7477 u80 80) u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23925 ok23925)
