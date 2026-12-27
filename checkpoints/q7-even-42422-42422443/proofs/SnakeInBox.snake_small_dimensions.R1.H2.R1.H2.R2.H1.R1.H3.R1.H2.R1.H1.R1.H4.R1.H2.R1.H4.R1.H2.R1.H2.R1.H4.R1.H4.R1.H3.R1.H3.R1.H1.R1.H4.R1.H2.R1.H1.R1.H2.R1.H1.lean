import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s35664 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2089201) (lf 990895283926171696) (lf 90117)) (node (lf 10847144907794660253702) (lf 1035953267547095140) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98530627489893313900199942) (lf 136354072559706) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025179297) (lf 6936714439023520940044) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1384593) (lf 3309863) (lf 122060556337232) (lf 1384593)) (node (lf 103915728511117) (lf 1026943867054456860) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 1022401787740766228) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642281) (lf 990906276760911886) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456909) (lf 3277145) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 963869282075836468) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595529) (lf 1022408385884373028) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584210991) (lf 1044956069761974292) (lf 7584210991) (lf 7584210991))) (node (node (lf 33537319477275) (lf 1089543) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638710399003) (lf 126457528238156) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509769) (lf 16846127166) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007157) (lf 6936804522011184791584) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335429) (lf 3260681) (lf 7674692312553558081592) (lf 1335429)) (node (lf 3825606697) (lf 17046683655) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 9372026978707803340900) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843875) (lf 7969840193544191967244) (lf 843875) (lf 843875))) (node (node (lf 11476787339) (lf 3473717) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 7895990184446622285868) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 124809469132820) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803241) (lf 990876590349172756) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 126455917625396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107603027) (lf 1022424878693253158) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762097385646) (lf 120958627545110) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 122056529363086) (lf 1080959575597105159) (lf 122056529363086) (lf 122056529363086)) (node (lf 33539064504365) (lf 136353267253326) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610379350227) (lf 124809469624400) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523800679) (lf 8560172043696106668064) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1155205) (lf 3195157) (lf 120958896029756) (lf 1155205)) (node (lf 3959791659) (lf 12482723868) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 1022405085738827788) (lf 14027399365) (lf 14027399365)) (node (lf 128108474179749) (lf 1044956069225103372) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7527046280383705464964) (lf 3178821) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071953480082866318) (lf 125355869110316) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 113813078204559) (lf 127558583386134) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958125) (lf 990882087907393556) (lf 1958125) (lf 1958125))) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 8855401027962940342330) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486509076) (lf 1022435874480783408) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16175145169) (lf 14899970070) (lf 16175145169) (lf 16175145169))) (node (node (lf 1843361) (lf 1080976068271767559) (lf 1843361) (lf 1843361)) (node (lf 1548449) (lf 1144039658134208596) (lf 1548449) (lf 1548449)) (node (lf 14832845004) (lf 7674485122781442850828) (lf 14832845004) (lf 14832845004)) (node (lf 13872496543863466164280) (lf 828752495550857252) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 335877) (lf 3473693) (lf 120960775290942) (lf 335877)) (node (lf 26941055082509) (lf 1117005965339246620) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 1022401787338113038) (lf 13893198019) (lf 13893198019)) (node (lf 128108608413863) (lf 7674566188674247294990) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1140973581) (lf 3457359) (lf 1140973581) (lf 1140973581)) (node (lf 11879702673) (lf 8855401021365870575662) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192783) (lf 1022408385615937568) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194661) (lf 990895282047123476) (lf 7584194661) (lf 7584194661))) (node (node (lf 14564139161) (lf 3473785) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 1008918473160163404) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1108004270019068102) (lf 891816086956720188) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023669) (lf 990906277566218266) (lf 2023669) (lf 2023669))) (node (node (lf 99517413499043) (lf 1080981565829988359) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042086981) (lf 9150611998930776129622) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699579599) (lf 122055186104332) (lf 140202699579599) (lf 140202699579599)) (node (lf 9187586568371679461560) (lf 6789194543922755797030) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 155655) (lf 1974497) (lf 120958090723376) (lf 155655)) (node (lf 11745419427) (lf 1080990361923141639) (lf 11745419427) (lf 11745419427)) (node (lf 118210990497987) (lf 125359358771296) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709890961617) (lf 6789194529629104635916) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1646761) (lf 3457325) (lf 1044957173837004888) (lf 1646761)) (node (lf 130304812884133) (lf 1035953265466703900) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 1022418280415428628) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835916005) (lf 1044956069359321102) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14027202705) (lf 3391835) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 1144013269855010868) (lf 12550824099) (lf 12550824099)) (node (lf 132505178579145) (lf 1022420480512458788) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735119) (lf 846764694902669334) (lf 8523735119) (lf 8523735119))) (node (node (lf 18143888187405) (lf 1089564) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 139651667968076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043033) (lf 1022435875822960708) (lf 136903762043033) (lf 136903762043033)) (node (lf 7852564565) (lf 999900283083882528) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1204363) (lf 3195149) (lf 120958627594296) (lf 1204363)) (node (lf 11879653543) (lf 11543085084) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 131956831289446) (lf 5973286983) (lf 5973286983)) (node (lf 1892579) (lf 936825693676224524) (lf 1892579) (lf 1892579))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 102266124582956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920481182758551622) (lf 124805575901206) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9150634525732254580904) (lf 6936696429023057936404) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 83418980732527781374738436) (lf 3457383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996995749) (lf 139650057355316) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134419) (lf 124809469280294) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 122058407641110) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14899429518) (lf 12080021509) (lf 14899429518) (lf 14899429518)) (node (lf 11658617006051033448476) (lf 1035945568885194836) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 121510733373595) (lf 138003475005528) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130775) (lf 990906277968871456) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1105927) (lf 3162391) (lf 990906279847919676) (lf 1105927)) (node (lf 12550774955) (lf 1026932871938015260) (lf 12550774955) (lf 12550774955)) (node (lf 15638077641) (lf 1022418279878557708) (lf 15638077641) (lf 15638077641)) (node (lf 9003074085041039229092) (lf 7674512145478718750734) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9961448974183116652550) (lf 3293509) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189365801) (lf 139649520484396) (lf 26941189365801) (lf 26941189365801)) (node (lf 131406606491791) (lf 1022413882771505178) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941675) (lf 6936768486617095995412) (lf 1941675) (lf 1941675))) (node (node (lf 5972893719) (lf 3359091) (lf 5972893719) (lf 5972893719)) (node (lf 16577405095) (lf 8855446063959214129210) (lf 16577405095) (lf 16577405095)) (node (lf 12618104419557713788998) (lf 1044959919931719728) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8892402629997261095088) (lf 6789122479731647971354) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013838499) (lf 963883579015348302) (lf 12013838499) (lf 12013838499)) (node (lf 1450145) (lf 1144040757645852756) (lf 1450145) (lf 1450145)) (node (lf 140202833862875) (lf 6051198665889813790732) (lf 140202833862875) (lf 140202833862875)) (node (lf 16712130777) (lf 846766894060372004) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 335897) (lf 3244321) (lf 7674737355146901635140) (lf 335897)) (node (lf 90673421238059478307651620) (lf 125351037141020) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 1022413881966198798) (lf 14698504331) (lf 14698504331)) (node (lf 9076870068535266394310) (lf 7674584203072756809742) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731789) (lf 3375445) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 8855446057362144362542) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418129) (lf 1022420480244023328) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315693613) (lf 972858889278570516) (lf 7315693613) (lf 7315693613))) (node (node (lf 50031738707979) (lf 3416479) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416622745) (lf 13690896460) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 1022435875286089788) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007219) (lf 1044956070164627482) (lf 2007219) (lf 2007219))) (node (node (lf 125905692598437) (lf 14362386518) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943860034904068) (lf 9372026971011221946454) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9371954918371161194702) (lf 6936669403027247153164) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2089211) (lf 8560118003799113007142) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 286731) (lf 3227907) (lf 990906279042613296) (lf 286731)) (node (lf 1384489) (lf 16107044869) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 9372026976508780085344) (lf 118211393151171) (lf 118211393151171)) (node (lf 123709890896033) (lf 990888684440387596) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1812045835) (lf 3457327) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486564) (lf 1080990361923141660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 1022424877485293588) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404841) (lf 972858889278242836) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812111379) (lf 3539291) (lf 1812111379) (lf 1812111379)) (node (lf 31339638579237) (lf 9371909858729212428340) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906966728) (lf 1022431475628900388) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194319) (lf 122056528363542) (lf 16175194319) (lf 16175194319))) (node (node (lf 10478020867438799962124) (lf 918828887084204039) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 103916399648923) (lf 8855446074954330406990) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117012018962432152) (lf 1022431477910601798) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114405) (lf 8560136014899087638560) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597587) (lf 3162383) (lf 999917876880801848) (lf 1597587)) (node (lf 12416524453) (lf 98961684070428) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 136355548954736) (lf 7047028805) (lf 7047028805)) (node (lf 57731139018789) (lf 999906878811570188) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 80999653353768227677749252) (lf 3440955) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 963864884029325356) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300615) (lf 124807723646998) (lf 114912858300615) (lf 114912858300615)) (node (lf 892971) (lf 999887088138846228) (lf 892971) (lf 892971))) (node (node (lf 83572884127876) (lf 3342697) (lf 83572884127876) (lf 83572884127876)) (node (lf 101716973625493) (lf 112162668904506) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369429) (lf 1022420481317765168) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192074449) (lf 891820483057057814) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1297054836503805968) (lf 12482723845) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 103916332548268) (lf 14630469716) (lf 103916332548268) (lf 103916332548268)) (node (lf 9224371956933029675162) (lf 15235530972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089207) (lf 8560262115688654241824) (lf 2089207) (lf 2089207)))) (node (node (node (lf 581639) (lf 3293463) (lf 999917877149237308) (lf 581639)) (node (lf 11745452171) (lf 13690830876) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 1022425976460066828) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 891790796242731022) (lf 1892455) (lf 1892455))) (node (node (lf 11745239183) (lf 3260743) (lf 11745239183) (lf 11745239183)) (node (lf 62125695672337) (lf 112161863598126) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125297806) (lf 1022425977399590938) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958059) (lf 828743699457835028) (lf 1958059) (lf 1958059))) (node (node (lf 3825475609) (lf 3506547) (lf 3825475609) (lf 3825475609)) (node (lf 135252279705766) (lf 126456320278586) (lf 135252279705766) (lf 135252279705766)) (node (lf 122610110881991) (lf 1022431476971077688) (lf 122610110881991) (lf 122610110881991)) (node (lf 958515) (lf 990882088310046746) (lf 958515) (lf 958515))) (node (node (lf 8338730055520019054755) (lf 13825064967) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 16643981396) (lf 13356277955) (lf 13356277955)) (node (lf 15101321423) (lf 6936642381429482881036) (lf 15101321423) (lf 15101321423)) (node (lf 16712114393) (lf 999902482375606308) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1253511) (lf 3195173) (lf 8560262135479863541828) (lf 1253511)) (node (lf 97318390292645) (lf 688156) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 1022425976594284558) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908841) (lf 990888684574605326) (lf 1908841) (lf 1908841))) (node (node (lf 5436088337) (lf 3490133) (lf 5436088337) (lf 5436088337)) (node (lf 8855234388183685070992) (lf 136351119769646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 101553901283135817486237712) (lf 1022425977802244128) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177901) (lf 8560172037099036901396) (lf 16175177901) (lf 16175177901))) (node (node (lf 12550627475) (lf 3441023) (lf 12550627475) (lf 12550627475)) (node (lf 2039993) (lf 119860458373196) (lf 2039993) (lf 2039993)) (node (lf 53332287348761) (lf 122058407960636) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023603) (lf 7969732118148251156512) (lf 2023603) (lf 2023603))) (node (node (lf 8412490009117514285188) (lf 14630821978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 918844288368394372) (lf 8855446081551400173658) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1585320401054597152) (lf 6789122472035066576908) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1720444884832141422) (lf 828759092620623920) (lf 1720444884832141422) (lf 1720444884832141422))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 999917876343930928) (lf 548899)) (node (lf 7046766631) (lf 16643981317) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 9150621013826612281444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101272225) (lf 7674674273965792755724) (lf 15101272225) (lf 15101272225))) (node (node (lf 10403029131) (lf 3260721) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 16107044892) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 120956211978260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789388489) (lf 6493947549655459119124) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161191059) (lf 3440993) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 8855464075059188760628) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906933904) (lf 124809469263908) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040911023) (lf 122056931065878) (lf 16040911023) (lf 16040911023))) (node (node (lf 14966595739) (lf 11543085061) (lf 14966595739) (lf 14966595739)) (node (lf 1126003273486385306) (lf 9150621001731984375886) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1558312547387064394) (lf 1044959921408114758) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2023543) (lf 122056528609312) (lf 2023543) (lf 2023543)))) (node (node (node (lf 106501) (lf 3293455) (lf 882808885621538876) (lf 106501)) (node (lf 15637881001) (lf 927843783054671900) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 1022395190134030348) (lf 13490512069) (lf 13490512069)) (node (lf 130307766132933) (lf 990910674673270796) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112711552835723) (lf 3309885) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 117659287601196) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 15235514390) (lf 114912858267791) (lf 114912858267791)) (node (lf 811083) (lf 738671706910261268) (lf 811083) (lf 811083))) (node (node (lf 1252013892092182534) (lf 3285391) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 134702322458773) (lf 1008908577555513402) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544182333624451366932) (lf 1022424879364341808) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507057856689) (lf 122059078811670) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10625756950164750401552) (lf 112159112200268) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685090993) (lf 1035953265466703956) (lf 12685090993) (lf 12685090993)) (node (lf 123709890977997) (lf 127558584352872) (lf 123709890977997) (lf 123709890977997)) (node (lf 2039929) (lf 6789194542823244169252) (lf 2039929) (lf 2039929)))) (node (node (node (lf 139271) (lf 3244315) (lf 1044942872669356094) (lf 139271)) (node (lf 1417261) (lf 1008919572671741980) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 124809469067276) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563297027211302) (lf 6936669404126758780942) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13892706443) (lf 3391821) (lf 13892706443) (lf 13892706443)) (node (lf 11216124826914660876304) (lf 963865983540953134) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750412365) (lf 138003474497562) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056363) (lf 8560117993903508357140) (lf 2056363) (lf 2056363))) (node (node (lf 12416393365) (lf 3375481) (lf 12416393365) (lf 12416393365)) (node (lf 66524279119913) (lf 8265069198701746569292) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804653068487) (lf 1044959920468590648) (lf 135804653068487) (lf 135804653068487)) (node (lf 811091) (lf 990893083426488346) (lf 811091) (lf 811091))) (node (node (lf 88253503491431971867082756) (lf 688135) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 8486511197877514797142) (lf 14161600707) (lf 14161600707)) (node (lf 14967070935) (lf 999880490532110348) (lf 14967070935) (lf 14967070935)) (node (lf 16712016089) (lf 999913477492047908) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1253509) (lf 3162407) (lf 122060556255302) (lf 1253509)) (node (lf 103915460059277) (lf 1117010363385823260) (lf 103915460059277) (lf 103915460059277)) (node (lf 12248998395249496195084) (lf 138003474399246) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66528037642343) (lf 990895281644470286) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715087) (lf 3473751) (lf 10805715087) (lf 10805715087)) (node (lf 3959840787) (lf 8265060178308352278580) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573325) (lf 138003474546720) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 990910675210141716) (lf 1957999) (lf 1957999))) (node (node (lf 14698373275) (lf 95666437472263) (lf 14698373275) (lf 14698373275)) (node (lf 16711622837) (lf 8855464088253328293964) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769417) (lf 124807723647038) (lf 66526963769417) (lf 66526963769417)) (node (lf 1859795) (lf 7674638256163890004000) (lf 1859795) (lf 1859795))) (node (node (lf 1368103) (lf 15033171973) (lf 1368103) (lf 1368103)) (node (lf 1026932878649892996) (lf 9150621008329054142554) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15101321437) (lf 990879888347234316) (lf 15101321437) (lf 15101321437)) (node (lf 14093884496544902529086) (lf 7231970450385677025328) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 155653) (lf 2089185) (lf 999902483180912688) (lf 155653)) (node (lf 11342766243) (lf 1035953267681312868) (lf 11342766243) (lf 11342766243)) (node (lf 98531217785703672605851654) (lf 139652607492186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321425) (lf 7674584201973245181964) (lf 15101321425) (lf 15101321425))) (node (node (lf 1646737) (lf 3375405) (lf 1044956073788506192) (lf 1646737)) (node (lf 130304812916909) (lf 1035951066443415580) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713566560397) (lf 1022405086275698708) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751456828358694338600) (lf 999913476015652878) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14026940557) (lf 3293529) (lf 14026940557) (lf 14026940557)) (node (lf 1532083) (lf 1008905279020630068) (lf 1532083) (lf 1532083)) (node (lf 123709085573265) (lf 1022413883442593828) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735143) (lf 120956614033430) (lf 8523735143) (lf 8523735143))) (node (node (lf 15944730714125) (lf 139646903238663) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064487963) (lf 131955086458956) (lf 33539064487963) (lf 33539064487963)) (node (lf 136904298930391) (lf 127558583386174) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131109) (lf 7674674284960909033504) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1597573) (lf 3293449) (lf 990895284463042616) (lf 1597573)) (node (lf 7046832169) (lf 17046757502) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 136354743648356) (lf 1646665) (lf 1646665)) (node (lf 811075) (lf 990895281510252556) (lf 811075) (lf 811075))) (node (node (lf 13624270987) (lf 3178809) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994319) (lf 95669054717996) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898083468) (lf 1044959918052671508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579048063176) (lf 6051252713483388846100) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 46731190542357) (lf 3457381) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 9150666023434607001652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 1022431475763118118) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 122058139172886) (lf 1974385) (lf 1974385))) (node (node (lf 14899478682) (lf 11677319173) (lf 14899478682) (lf 14899478682)) (node (lf 33539064504349) (lf 139651802185806) (lf 33539064504349) (lf 33539064504349)) (node (lf 122610379350219) (lf 1044959922079203408) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523800663) (lf 7674737335355692335136) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1220741) (lf 3277077) (lf 1044938474622795836) (lf 1220741)) (node (lf 3959808043) (lf 927853678659469340) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 1022407284762116108) (lf 14564270277) (lf 14564270277)) (node (lf 130307497435301) (lf 6124985643284297842702) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 918828891447050372) (lf 3195205) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071953480082833550) (lf 126455380754476) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609439694991) (lf 1022405086678351898) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941731) (lf 8560027921910960783380) (lf 1941731) (lf 1941731))) (node (node (lf 1677910037) (lf 3482023) (lf 1677910037) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 117660227125306) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 124809335144496) (lf 1761367) (lf 1761367)) (node (lf 16175145137) (lf 127558113624086) (lf 16175145137) (lf 16175145137))) (node (node (lf 2617548835) (lf 13690830853) (lf 2617548835) (lf 2617548835)) (node (lf 12416589985) (lf 1080990361923141716) (lf 12416589985) (lf 12416589985)) (node (lf 15034196172) (lf 990869992742436876) (lf 15034196172) (lf 15034196172)) (node (lf 13872496543863466033208) (lf 7674674287159932289060) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 204817) (lf 3490077) (lf 122060286918718) (lf 204817)) (node (lf 33538393350157) (lf 13825064988) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698537163) (lf 1022405085873045518) (lf 14698537163) (lf 14698537163)) (node (lf 135805726941351) (lf 990879888481452046) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731791) (lf 3244369) (lf 2214731791) (lf 2214731791)) (node (lf 16174686383) (lf 9150548926545760272430) (lf 16174686383) (lf 16174686383)) (node (lf 62127843434513) (lf 1022413883174158368) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194637) (lf 999902481301864468) (lf 7584194637) (lf 7584194637))) (node (node (lf 972878685320454292) (lf 3506553) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1405189058262794264) (lf 1026932871938080844) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1108007568621101254) (lf 936852083230507068) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2056437) (lf 990910675612794906) (lf 2056437) (lf 2056437))) (node (node (lf 125905692565667) (lf 1117010363385823237) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 125358687682646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038159) (lf 5903651734897633214476) (lf 14967038159) (lf 14967038159)) (node (lf 1040507) (lf 6936768496512700645414) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 286727) (lf 139654621692128) (lf 7969876242132420296752) (lf 286727)) (node (lf 15503515811) (lf 15435874309) (lf 15503515811) (lf 15503515811)) (node (lf 118211393167559) (lf 8855473106447699329120) (lf 118211393167559) (lf 118211393167559)) (node (lf 15101305049) (lf 6936768482219049484300) (lf 15101305049) (lf 15101305049))) (node (node (lf 7379454317793767374980) (lf 3506477) (lf 127558248792168) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 1080989262411497500) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 846758100450377748) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608659625) (lf 720657306387398676) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7674638256168252850316) (lf 3440987) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 8043744285419708792884) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353741) (lf 1022424878559035428) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735087) (lf 891800691847462934) (lf 8523735087) (lf 8523735087))) (node (node (lf 33537319477269) (lf 229383) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550600218) (lf 13825114190) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454570696) (lf 124809335308356) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7852564533) (lf 846764695037116448) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335435) (lf 3244301) (lf 990906279579484216) (lf 1335435)) (node (lf 12416524455) (lf 1144008871808172060) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 136354877866086) (lf 7047028807) (lf 7047028807)) (node (lf 1859779) (lf 120955674804236) (lf 1859779) (lf 1859779))) (node (node (lf 1155085) (lf 3309881) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 9371783753541599313964) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920481182758551566) (lf 124805710135318) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9150666052579047833768) (lf 720657308400746516) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 83418980840614172431630340) (lf 3178857) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996995733) (lf 7600977394952135344186) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569923) (lf 1044959919260631078) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510795824) (lf 1044938474622779414) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1318945) (lf 12080685108) (lf 1318945) (lf 1318945)) (node (lf 12685107381) (lf 1117010363385823316) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 124809469689944) (lf 122610245066907) (lf 122610245066907)) (node (lf 2040055) (lf 999913477223612448) (lf 2040055) (lf 2040055)))) (node (node (node (lf 122887) (lf 3211543) (lf 999913479102660668) (lf 122887)) (node (lf 11611234443) (lf 1035940071326973980) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 846753702403866636) (lf 15638143177) (lf 15638143177)) (node (lf 8707908163813707907236) (lf 990873291411587086) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9961593089371192508422) (lf 3342661) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62125695688749) (lf 7896017207143898185774) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125297862) (lf 846761398985261082) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958115) (lf 7674638249566820237332) (lf 1958115) (lf 1958115))) (node (node (lf 2214797333) (lf 3391859) (lf 2214797333) (lf 2214797333)) (node (lf 12349489318) (lf 123157785346106) (lf 12349489318) (lf 12349489318)) (node (lf 12618104419557713788950) (lf 846777891659677752) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974965) (lf 6936696432321592819738) (lf 974965) (lf 974965))) (node (node (lf 11476983971) (lf 1080977167783411719) (lf 11476983971) (lf 11476983971)) (node (lf 103366442483872) (lf 1117024657037197396) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321435) (lf 6124985642184786214924) (lf 15101321435) (lf 15101321435)) (node (lf 136905775456473) (lf 7674692301558441803812) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 598057) (lf 3277089) (lf 8560181070686570725444) (lf 598057)) (node (lf 90673421184014633310388236) (lf 126450682986524) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8043708269824413548682) (lf 1022418280012775438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394278) (lf 990883187016384526) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 3391829) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 123156980039726) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 87967574507552) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315497005) (lf 120956211675156) (lf 7315497005) (lf 7315497005))) (node (node (lf 10404368996933625331722) (lf 3359103) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 16711622837) (lf 8486466156383682871372) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882133) (lf 120958896332860) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056439) (lf 6493992592248802672672) (lf 2056439) (lf 2056439))) (node (node (lf 125906229469349) (lf 14362001415) (lf 125906229469349) (lf 125906229469349)) (node (lf 112713432342723) (lf 136353804124246) (lf 112713432342723) (lf 112713432342723)) (node (lf 1843297) (lf 693631312589963276) (lf 1843297) (lf 1843297)) (node (lf 2056411) (lf 120957419634726) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 999913478297354288) (lf 548875)) (node (lf 2751782949) (lf 16107217008) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 136354475212896) (lf 127007486173379) (lf 127007486173379)) (node (lf 15101304993) (lf 999895883695128588) (lf 15101304993) (lf 15101304993))) (node (node (lf 5033271307) (lf 3178801) (lf 5033271307) (lf 5033271307)) (node (lf 8707655931444491223180) (lf 1117019159478976540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 1022425976996937748) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835915977) (lf 120956211347476) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812127763) (lf 3318163) (lf 1812127763) (lf 1812127763)) (node (lf 31339638579221) (lf 119858847760436) (lf 31339638579221) (lf 31339638579221)) (node (lf 8265082710607389065360) (lf 936838890701586468) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194287) (lf 120957285203990) (lf 16175194287) (lf 16175194287))) (node (node (lf 10478020865789331144716) (lf 1026915279751708679) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 103916399583387) (lf 123159127523406) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150593986187843141784) (lf 1022435875957178438) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712114357) (lf 936836688792502304) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1597603) (lf 3211535) (lf 8560262128882793775160) (lf 1597603)) (node (lf 15637749925) (lf 1008905279020367900) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 139654083887216) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076773038304280644) (lf 8560172032700990390284) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000833945388945089052676) (lf 3473723) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524477583) (lf 1116987273641623596) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609573945547) (lf 124807857881110) (lf 122609573945547) (lf 122609573945547)) (node (lf 909411) (lf 8560009907512451268628) (lf 909411) (lf 909411))) (node (node (lf 810731505810817156) (lf 3359083) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 8265069188806141919290) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 846773495223779376) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194321) (lf 120959432949782) (lf 16175194321) (lf 16175194321))) (node (node (lf 10625756950164750401552) (lf 12483338298) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216705583) (lf 1026943867054456916) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956933029609626) (lf 16846143708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781975) (lf 122060555943968) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1171591) (lf 3326231) (lf 122060556173372) (lf 1171591)) (node (lf 12550758563) (lf 1144026463994478620) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 1022431474018287628) (lf 6107537483) (lf 6107537483)) (node (lf 57731273252903) (lf 936826793187524622) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13892722831) (lf 3293511) (lf 13892722831) (lf 13892722831)) (node (lf 11215841098488869093392) (lf 8855364992568851546158) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092566125265038) (lf 1022431474957811738) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859787) (lf 7674674278363839266836) (lf 1859787) (lf 1859787))) (node (node (lf 5972959257) (lf 3539315) (lf 5972959257) (lf 5972959257)) (node (lf 16510288038) (lf 131953878499386) (lf 16510288038) (lf 16510288038)) (node (lf 135804653084887) (lf 1022435875017654328) (lf 135804653084887) (lf 135804653084887)) (node (lf 974947) (lf 747682204699901978) (lf 974947) (lf 974947))) (node (node (lf 1351717) (lf 136347495596039) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1144050653250650196) (lf 13624713411) (lf 13624713411)) (node (lf 17114603743) (lf 666609714825691148) (lf 17114603743) (lf 17114603743)) (node (lf 136905641238745) (lf 8560136017098110894116) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1384583) (lf 3227941) (lf 122060556238916) (lf 1384583)) (node (lf 103915728511147) (lf 1008923970718318620) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 1022431474152505358) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243941) (lf 6936804512115580141582) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436219409) (lf 3359063) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 139649654702126) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 1022431475360464928) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906676941) (lf 990900779605344276) (lf 15906676941) (lf 15906676941))) (node (node (lf 14698111123) (lf 3473791) (lf 14698111123) (lf 14698111123)) (node (lf 16711622825) (lf 9371927886321861476428) (lf 16711622825) (lf 16711622825)) (node (lf 53332287332425) (lf 124809469460540) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056419) (lf 990882088712699936) (lf 2056419) (lf 2056419))) (node (node (lf 8412526037914533249156) (lf 14630469639) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 123159932829786) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 193520556769312) (lf 6936696424625011425292) (lf 193520556769312) (lf 193520556769312)) (node (lf 14093884496544902529086) (lf 990893084902883376) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 8560262124484747264048) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 16644087928) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 126459138850916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101206689) (lf 990893082486964236) (lf 15101206689) (lf 15101206689))) (node (node (lf 11476770955) (lf 3309873) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 16643981340) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 124809334915092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789388457) (lf 6789095454835348815892) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12013756563) (lf 3490145) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 9150611980239078457396) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609772716176) (lf 1044959919126413348) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718415) (lf 846773490995822614) (lf 17114718415) (lf 17114718415))) (node (node (lf 14966595727) (lf 11543814188) (lf 14966595727) (lf 14966595727)) (node (lf 9224218816401005428890) (lf 126457662455886) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1558312547387064346) (lf 1022435876628267088) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 8523817079) (lf 1044923081460006944) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 172037) (lf 3326223) (lf 891816085010497596) (lf 172037)) (node (lf 8560118009301034123428) (lf 102260219002908) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399367) (lf 1022398488668962828) (lf 14027399367) (lf 14027399367)) (node (lf 130307766132901) (lf 999917873928011788) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 112711552868493) (lf 3309887) (lf 112711552868493) (lf 112711552868493)) (node (lf 792729753094504590) (lf 119858310889516) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 131406606508239) (lf 16846127126) (lf 131406606508239) (lf 131406606508239)) (node (lf 811051) (lf 7231862348601457147924) (lf 811051) (lf 811051))) (node (node (lf 10256777027746147745798) (lf 3375473) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 6936804533563976614036) (lf 12482936890) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308436063486623764) (lf 936845486160740400) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16175177937) (lf 120960238354454) (lf 16175177937) (lf 16175177937))) (node (node (lf 1319065) (lf 1008918475643289676) (lf 1319065) (lf 1319065)) (node (lf 12685090977) (lf 1080989262411497556) (lf 12685090977) (lf 12685090977)) (node (lf 123160135155916) (lf 5903597691702104670220) (lf 123160135155916) (lf 123160135155916)) (node (lf 66528440164409) (lf 6936768495413189017636) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 204807) (lf 3277083) (lf 120960238354494) (lf 204807)) (node (lf 26941055131661) (lf 1026933971449659420) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 1044959917515800588) (lf 13758980291) (lf 13758980291)) (node (lf 131407277777063) (lf 693632412101591054) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13892968591) (lf 3457357) (lf 13892968591) (lf 13892968591)) (node (lf 11879702701) (lf 1035923578652622894) (lf 11879702701) (lf 11879702701)) (node (lf 62127843434573) (lf 124809469181978) (lf 62127843434573) (lf 62127843434573)) (node (lf 1663147) (lf 846758097967349780) (lf 1663147) (lf 1663147))) (node (node (lf 14563877013) (lf 3408249) (lf 14563877013) (lf 14563877013)) (node (lf 66524279119897) (lf 8855365009061525962828) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061571270) (lf 103360737296444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811059) (lf 990895282449776666) (lf 811059) (lf 811059))) (node (node (lf 88255274378863047984037892) (lf 1008923973335646294) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 8855446079352376918102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612367) (lf 8559955859918876213260) (lf 140202699612367) (lf 140202699612367)) (node (lf 16712016057) (lf 990910676283883556) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1384581) (lf 3211559) (lf 990910679236673616) (lf 1384581)) (node (lf 103915728511141) (lf 14362001436) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531386380) (lf 124809469083662) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 66528037642341) (lf 999902480899211278) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456911) (lf 3178841) (lf 11879456911) (lf 11879456911)) (node (lf 1482931) (lf 9150503893848021368884) (lf 1482931) (lf 1482931)) (node (lf 132505178595533) (lf 122056528912416) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211047) (lf 999917874464882708) (lf 7584211047) (lf 7584211047))) (node (node (lf 981886983751221386) (lf 98964972404743) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711622825) (lf 9150611993433217990732) (lf 16711622825) (lf 16711622825)) (node (lf 103971162662587912732344344) (lf 124808529051710) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1859763) (lf 7969786161343779700768) (lf 1859763) (lf 1859763))) (node (node (lf 10846892702916925472774) (lf 15033475168) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1630279) (lf 126458467762266) (lf 1630279) (lf 1630279)) (node (lf 123710025212065) (lf 999887087601975308) (lf 123710025212065) (lf 123710025212065)) (node (lf 17114783967) (lf 7305757426680649449520) (lf 17114783967) (lf 17114783967)))))) (node (node (node (node (node (lf 548869) (lf 2040049) (lf 8560136023695180660784) (lf 548869)) (node (lf 11745435815) (lf 1080989262411497479) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821732469624815622) (lf 8486529217773582450784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025113761) (lf 7969732107153134878732) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1384601) (lf 3391789) (lf 122060556402776) (lf 1384601)) (node (lf 130304007577741) (lf 1080987063388209180) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 1022407285298987028) (lf 121509793849485) (lf 121509793849485)) (node (lf 108807751488355205353373736) (lf 990910674807488526) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11879587985) (lf 3342681) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 1116991671688134708) (lf 1466531) (lf 1466531)) (node (lf 132505178595473) (lf 1022418281489170468) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449927759) (lf 122056125661206) (lf 7449927759) (lf 7449927759))) (node (node (lf 33537051025429) (lf 131948911755271) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576115755) (lf 9372026965513663807564) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709622509721) (lf 1022425980218163268) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131093) (lf 7969822190140798730272) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1138823) (lf 3326217) (lf 999902483717783608) (lf 1138823)) (node (lf 7046897705) (lf 810742494416699420) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 9372063007504822370404) (lf 4899528773) (lf 4899528773)) (node (lf 811043) (lf 999902480764993548) (lf 811043) (lf 811043))) (node (node (lf 11476885643) (lf 3211577) (lf 11476885643) (lf 11476885643)) (node (lf 34637770743823) (lf 98967589650476) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695823) (lf 124804904730646) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 6493974571253223391252) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 46732801187861) (lf 3359079) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 131953475846196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698602707) (lf 1022435873809694758) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 936852081955274774) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 122056529363086) (lf 11678031918) (lf 122056529363086) (lf 122056529363086)) (node (lf 33539064438813) (lf 1008923970718318676) (lf 33539064438813) (lf 33539064438813)) (node (lf 122610379350171) (lf 120960775381080) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986798679) (lf 990900780410650656) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1351813) (lf 3293461) (lf 7674728343549600366652) (lf 1351813)) (node (lf 11745468587) (lf 112155823800348) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 1022408384273760268) (lf 15638012101) (lf 15638012101)) (node (lf 134705543946405) (lf 6936642382528994508814) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 918828891648401540) (lf 3227973) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071952929991475342) (lf 131952938975276) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122609439662223) (lf 1022407285701640218) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056429) (lf 747678906165018644) (lf 2056429) (lf 2056429))) (node (node (lf 2214797335) (lf 3506545) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424645268) (lf 8265123232001670463546) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587207) (lf 138003474677808) (lf 48934106587207) (lf 48934106587207)) (node (lf 132506789224625) (lf 127558247841814) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11208532131) (lf 13691297868) (lf 11208532131) (lf 11208532131)) (node (lf 1515697) (lf 1117019159478976596) (lf 1515697) (lf 1515697)) (node (lf 123710025195735) (lf 5682263784414951669772) (lf 123710025195735) (lf 123710025195735)) (node (lf 13872496542763149099064) (lf 990893084097576996) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 335889) (lf 3178785) (lf 1044953867785797694) (lf 335889)) (node (lf 33538124849165) (lf 117653516222492) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 1022407284896333838) (lf 13893197963) (lf 13893197963)) (node (lf 131407143297191) (lf 999887087736193038) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473615) (lf 3260753) (lf 3288473615) (lf 3288473615)) (node (lf 11879686313) (lf 117659421818926) (lf 11879686313) (lf 11879686313)) (node (lf 62127843418185) (lf 1022418281220735008) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194605) (lf 8560136008302017871892) (lf 7584194605) (lf 7584194605))) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 11511308765289616048152) (lf 1035940071327039564) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1108007568553951430) (lf 1022431477239513148) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007267) (lf 8560262112390119358490) (lf 2007267) (lf 2007267))) (node (node (lf 125906229436579) (lf 1117010364392734806) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 126458199326806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587351) (lf 6493947545257412608012) (lf 17114587351) (lf 17114587351)) (node (lf 1007707) (lf 990888686185218086) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 548871) (lf 3162371) (lf 7674737344151785357360) (lf 548871)) (node (lf 15503581351) (lf 15436128358) (lf 15503581351) (lf 15503581351)) (node (lf 127007486189767) (lf 126458870415456) (lf 127007486189767) (lf 127007486189767)) (node (lf 123709890961569) (lf 7231916387398939181068) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1138699) (lf 3522861) (lf 1138699) (lf 1138699)) (node (lf 130304812884109) (lf 1117018059967332380) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960662733) (lf 1022420479438716948) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905372803303) (lf 828743699054903316) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1204243) (lf 3473755) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 9150548929844295155764) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 1022425978070679588) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449731119) (lf 972865486348091414) (lf 7449731119) (lf 7449731119))) (node (node (lf 33537319477261) (lf 1105948) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178115550791936065562) (lf 117661569302606) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008925627905540248) (lf 124809469526084) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852433461) (lf 990895282852429856) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597579) (lf 3260685) (lf 999913478834225208) (lf 1597579)) (node (lf 15637749927) (lf 11677319196) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 9372063008604333998182) (lf 5436416069) (lf 5436416069)) (node (lf 1859747) (lf 1044912086343729164) (lf 1859747) (lf 1859747))) (node (node (lf 24740957921293) (lf 3359035) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943849737030778894) (lf 112161729380396) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920481182758518798) (lf 124806381305878) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9150666052578913616040) (lf 7969714097152671875092) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 99516071190675) (lf 3228009) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 8265060181606887161914) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569875) (lf 1022418282294476848) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488242360368) (lf 14764458006) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 53328528777241) (lf 12080021511) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685107373) (lf 14362001492) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 1044959922616074328) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783975) (lf 990910676015448096) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 188423) (lf 3227927) (lf 8560226102284798001212) (lf 188423)) (node (lf 11745452195) (lf 1080976068271767580) (lf 11745452195) (lf 11745452195)) (node (lf 8560262142083443769540) (lf 1022420478901846028) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003056068993060733092) (lf 720654007852515342) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81605370723237347941498886) (lf 3162439) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688721) (lf 98967723868206) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191291231262545068174) (lf 1022420479841370138) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056431) (lf 990888684977258516) (lf 2056431) (lf 2056431))) (node (node (lf 3825410069) (lf 3424627) (lf 3825410069) (lf 3825410069)) (node (lf 135252279705766) (lf 8486529196882861523002) (lf 135252279705766) (lf 135252279705766)) (node (lf 122610110882003) (lf 1022420481854636088) (lf 122610110882003) (lf 122610110882003)) (node (lf 958563) (lf 720660606935629850) (lf 958563) (lf 958563))) (node (node (lf 12013854883) (lf 13825064965) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 16107044948) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 6493920523659648335884) (lf 123710025162959) (lf 123710025162959)) (node (lf 136905775325369) (lf 7969840206738331500580) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 79791760605869320014184452) (lf 3326241) (lf 7969930296323065118788) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 131948912214044) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 846754801915494414) (lf 1679437) (lf 1679437)) (node (lf 9076843046387410583718) (lf 6936768483318561112078) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957261) (lf 3424597) (lf 5435957261) (lf 5435957261)) (node (lf 16174686377) (lf 126455514972206) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192721) (lf 124805307678752) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177957) (lf 1044916484390240276) (lf 16175177957) (lf 16175177957))) (node (node (lf 85232590957988797898440714) (lf 3383707) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515689) (lf 9150548943038434689100) (lf 1515689) (lf 1515689)) (node (lf 48934106603545) (lf 124809335242812) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023651) (lf 6789140497428692369440) (lf 2023651) (lf 2023651))) (node (node (lf 125906229502117) (lf 14362402902) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311491) (lf 9372062999808240975958) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332287299617) (lf 990876589812301836) (lf 53332287299617) (lf 53332287299617)) (node (lf 2056379) (lf 122060555993126) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 8560226095687728234544) (lf 286739)) (node (lf 3288670247) (lf 16107233392) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 9372063005305799114848) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101272273) (lf 6936804511016068513804) (lf 15101272273) (lf 15101272273))) (node (node (lf 1812062219) (lf 3211569) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 15435874332) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 1022431474555158548) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835915945) (lf 122055722975252) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403094675) (lf 3375457) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 123157382692916) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855378520966094717072) (lf 1022435873675477028) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718439) (lf 122056796831766) (lf 17114718439) (lf 17114718439))) (node (node (lf 10478020867438799912972) (lf 1035922479140667399) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1126003273486450858) (lf 9150611994532729618510) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1117015867454455960) (lf 124809335324742) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16443547829) (lf 972865486348337184) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 122060556140600) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 12080021532) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 139654620758136) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280612) (lf 990900779068473356) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017446539126980612) (lf 3506491) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 11543412780) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 124808529051670) (lf 114912858300559) (lf 114912858300559)) (node (lf 909387) (lf 6493992585651732906004) (lf 909387) (lf 909387))) (node (node (lf 98966046916740) (lf 3391851) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702591025301) (lf 8855364999165921312826) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 1130506872374657072) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194289) (lf 122058944577558) (lf 16175194289) (lf 16175194289))) (node (node (lf 1297089471455658008) (lf 12482723847) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 174826577149998) (lf 1035951066443415636) (lf 174826577149998) (lf 174826577149998)) (node (lf 9224362949183415074970) (lf 127558584336488) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2023655) (lf 1044956070567280672) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1368199) (lf 3162395) (lf 1044956072446328892) (lf 1368199)) (node (lf 12550758539) (lf 113255335444508) (lf 12550758539) (lf 12550758539)) (node (lf 6107553867) (lf 1022435872064864268) (lf 6107553867) (lf 6107553867)) (node (lf 108203214782563847118798918) (lf 122055320322062) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 113811198713999) (lf 3342663) (lf 113811198713999) (lf 113811198713999)) (node (lf 11216124826914795126800) (lf 113261375242286) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8781650092016033906830) (lf 1022435873004388378) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859755) (lf 7969822183543728963604) (lf 1859755) (lf 1859755))) (node (node (lf 5973155865) (lf 3195253) (lf 5973155865) (lf 5973155865)) (node (lf 16510238886) (lf 136351925076026) (lf 16510238886) (lf 16510238886)) (node (lf 135804250415303) (lf 124809335210040) (lf 135804250415303) (lf 135804250415303)) (node (lf 974931) (lf 6936768489915630878746) (lf 974931) (lf 974931))) (node (node (lf 55528894308389) (lf 688133) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 17046683732) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099727) (lf 7231790286609372577804) (lf 122610245099727) (lf 122610245099727)) (node (lf 136905641238713) (lf 936838887815757860) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1646727) (lf 3260709) (lf 990906280519008326) (lf 1646727)) (node (lf 97318390292621) (lf 1026938369496236060) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1022435872199081998) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755045) (lf 990893082621181966) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 82209907429036952849072140) (lf 3408215) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3959857203) (lf 7896044232040197341236) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461164236816) (lf 1022435873407041568) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15906676909) (lf 990906277163565076) (lf 15906676909) (lf 15906676909))) (node (node (lf 12550627467) (lf 3506559) (lf 12550627467) (lf 12550627467)) (node (lf 12416622761) (lf 123158993305676) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769429) (lf 1044938474623098940) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056403) (lf 990883188224344096) (lf 2056403) (lf 2056403))) (node (node (lf 8412526040113556504708) (lf 1080987064797626464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 8486529214475047567450) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 193520556703776) (lf 720652910354235404) (lf 193520556703776) (lf 193520556703776)) (node (lf 1720444884832141374) (lf 8560118009296671146032) (lf 1720444884832141374) (lf 1720444884832141374))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 122060556075056) (lf 1138821)) (node (lf 3825541157) (lf 17046683653) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 9371981942711529554020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8302034753247350751392) (lf 846753699920838668) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13624254603) (lf 3375413) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349391) (lf 1144050653250650140) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707800064226900869260) (lf 138003474448404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835899593) (lf 6936669407425293664276) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161240211) (lf 3514795) (lf 14161240211) (lf 14161240211)) (node (lf 64325255864357) (lf 8855473082258443518004) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 1022413883576811558) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 120958090608662) (lf 17114718383) (lf 17114718383))) (node (node (lf 14966546575) (lf 1144008871808172039) (lf 14966546575) (lf 14966546575)) (node (lf 1126002723126591642) (lf 9371981930616901648462) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558312547386998810) (lf 124809335406672) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 8121147495) (lf 7305793446681575456800) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 303109) (lf 3490065) (lf 936852081955291196) (lf 303109)) (node (lf 1400875) (lf 981886979388424220) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 124803965173772) (lf 14564270279) (lf 14564270279)) (node (lf 134705812644037) (lf 8560262104693537964044) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 774698310208405636) (lf 3350935) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071953480082866342) (lf 9371927868729675431980) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122609573945487) (lf 15235530774) (lf 122609573945487) (lf 122609573945487)) (node (lf 614443) (lf 7674584206371291693076) (lf 614443) (lf 614443))) (node (node (lf 1252047977019793414) (lf 3408241) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 9002857885867424759972) (lf 1144016568389894202) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974708232082422267924) (lf 1022431476434206768) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175177905) (lf 122059749982230) (lf 16175177905) (lf 16175177905))) (node (node (lf 15100813465) (lf 1026932874152804428) (lf 15100813465) (lf 15100813465)) (node (lf 1548473) (lf 1117018059967332436) (lf 1548473) (lf 1548473)) (node (lf 15034196186) (lf 6493893502061884063756) (lf 15034196186) (lf 15034196186)) (node (lf 66527500640313) (lf 990888686051000356) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 335879) (lf 3375389) (lf 122059749982270) (lf 335879)) (node (lf 24741897609229) (lf 1035941170838618140) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698520779) (lf 1022398488803180558) (lf 14698520779) (lf 14698520779)) (node (lf 135805324288199) (lf 6125039686479826386958) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7600842263877932630150) (lf 3490125) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030849709) (lf 1116988373153251374) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412361) (lf 1044959918455324698) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224444023323630321834) (lf 7674692292762348781588) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12416458905) (lf 3424633) (lf 12416458905) (lf 12416458905)) (node (lf 1405154423310975000) (lf 113263388508236) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 999917878962176198) (lf 882808887701962812) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 679987) (lf 8560136011600552755226) (lf 679987) (lf 679987))) (node (node (lf 88255274414891845003001860) (lf 1026938371845161046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 123159664394326) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 846753699786309644) (lf 14967070927) (lf 14967070927)) (node (lf 16711884985) (lf 122060555976740) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1646725) (lf 3227943) (lf 999917878491414608) (lf 1646725)) (node (lf 97318390243469) (lf 1144031961552699420) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531337228) (lf 1044959917650018318) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 66527500738601) (lf 120955809021966) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14026940559) (lf 3211609) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 112162266251316) (lf 12550840499) (lf 12550840499)) (node (lf 114912858316945) (lf 124809469231136) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523751535) (lf 8560262109091584475156) (lf 8523751535) (lf 8523751535))) (node (node (lf 18143888236565) (lf 102263507337223) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622809) (lf 125358016593996) (lf 16711622809) (lf 16711622809)) (node (lf 103972048106303450790821912) (lf 118753900298302) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1728691) (lf 990888685782564896) (lf 1728691) (lf 1728691))) (node (node (lf 88859811084653856798556166) (lf 15033171975) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 131956025983066) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025179345) (lf 8560009903114404757516) (lf 123710025179345) (lf 123710025179345)) (node (lf 1148555360443678942) (lf 7674692308155511570480) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 90119) (lf 2040033) (lf 972874282441359408) (lf 90119)) (node (lf 15503532199) (lf 15301910628) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768226848774) (lf 8855464099248444571744) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101321377) (lf 990882087370522636) (lf 15101321377) (lf 15101321377))) (node (node (lf 1646745) (lf 3440941) (lf 1044956074325377112) (lf 1646745)) (node (lf 103915460010125) (lf 15033171996) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 1022408384810631188) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789404901) (lf 999917874062229518) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14027071633) (lf 3359067) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 12080283700) (lf 1466515) (lf 1466515)) (node (lf 123709085556937) (lf 846766896543399972) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927727) (lf 828750296124751894) (lf 7449927727) (lf 7449927727))) (node (node (lf 33537051025421) (lf 229381) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665770) (lf 136353133035596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136903762043081) (lf 1022431477776384068) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131061) (lf 990893083829141536) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1204359) (lf 3178765) (lf 8560136028093227171896) (lf 1204359)) (node (lf 11342766245) (lf 1035922479140667420) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 139653278580836) (lf 5436416071) (lf 5436416071)) (node (lf 1876195) (lf 8560136003903971360780) (lf 1876195) (lf 1876195))) (node (node (lf 13624369291) (lf 3227961) (lf 13624369291) (lf 13624369291)) (node (lf 34637770711055) (lf 7896044227642150830124) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 124805307432982) (lf 44535523106831) (lf 44535523106831)) (node (lf 8855486620552901755048) (lf 6789122476433113088020) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 83417800140907063963435012) (lf 3424615) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973740197) (lf 136351522422836) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134467) (lf 124809335062566) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992464) (lf 120958896013334) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14899478670) (lf 11677319175) (lf 14899478670) (lf 14899478670)) (node (lf 33538661785629) (lf 1026938369496236116) (lf 33538661785629) (lf 33538661785629)) (node (lf 121510733439131) (lf 124809335472216) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130791) (lf 8560181050895361425440) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1613957) (lf 3326229) (lf 990900782289698876) (lf 1613957)) (node (lf 11611234467) (lf 1008918473160097820) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 1022413881831981068) (lf 14564335817) (lf 14564335817)) (node (lf 9003074085041039229124) (lf 666610814337318926) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1171471) (lf 3260741) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 136350985551916) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 1022408385213284378) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941707) (lf 6789194534027151147028) (lf 1941707) (lf 1941707))) (node (node (lf 3825410071) (lf 3539313) (lf 3825410071) (lf 3825410071)) (node (lf 12416606375) (lf 119859250413626) (lf 12416606375) (lf 12416606375)) (node (lf 48934106488855) (lf 124809469362224) (lf 48934106488855) (lf 48934106488855)) (node (lf 16174948529) (lf 6493974574551758274586) (lf 16174948529) (lf 16174948529))) (node (node (lf 11476967587) (lf 13690830855) (lf 11476967587) (lf 11476967587)) (node (lf 1515681) (lf 15435874388) (lf 1515681) (lf 1515681)) (node (lf 123710025195727) (lf 5903624713299868942348) (lf 123710025195727) (lf 123710025195727)) (node (lf 16712130793) (lf 8560118002699601379364) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 598033) (lf 3211553) (lf 14899970110) (lf 598033)) (node (lf 59926403915789) (lf 123151745450012) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698504387) (lf 1022408384407977998) (lf 14698504387) (lf 14698504387)) (node (lf 135805189808295) (lf 6936714440123032567822) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957263) (lf 3342673) (lf 5435957263) (lf 5435957263)) (node (lf 11879686289) (lf 119858445107246) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192781) (lf 846764697520144416) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315693645) (lf 936830091722735636) (lf 7315693645) (lf 7315693645))) (node (node (lf 50031738724379) (lf 3219847) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515701) (lf 1117004865827668044) (lf 1515701) (lf 1515701)) (node (lf 1777753) (lf 972880880249536572) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 122060555894810) (lf 2007251) (lf 2007251))) (node (node (lf 99517413531813) (lf 14362001413) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 131955757547606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114587343) (lf 6789095450437302304780) (lf 17114587343) (lf 17114587343)) (node (lf 1007675) (lf 8560081975002093977638) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 155659) (lf 3195139) (lf 7969930285327948841008) (lf 155659)) (node (lf 8486285992611741450374) (lf 15435874311) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 131956428636256) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101305041) (lf 7674638245168773726220) (lf 15101305041) (lf 15101305041))) (node (node (lf 1006739467) (lf 3359023) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 15301640220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301325) (lf 81370504740884) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789404873) (lf 846758097832820756) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1543675923) (lf 3490139) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286643) (lf 117659824472116) (lf 33538930286643) (lf 33538930286643)) (node (lf 132505178579089) (lf 936838889090973732) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 120957016735766) (lf 16175194343) (lf 16175194343))) (node (node (lf 33537050976269) (lf 918828890909671468) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124557991190806554) (lf 119860592590926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454570648) (lf 1044959921273897028) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13724918087123332661300) (lf 999902482107170848) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 1335443) (lf 3293453) (lf 990910677626060856) (lf 1335443)) (node (lf 11879653541) (lf 927840484519739420) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 139653412798566) (lf 5973286981) (lf 5973286981)) (node (lf 1876069) (lf 7674728317161321299980) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3391803) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510375) (lf 113261241024556) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920480632667160590) (lf 103360737280022) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 893003) (lf 990879888884105236) (lf 893003) (lf 893003))) (node (node (lf 810731505810817156) (lf 3309929) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 8855355991966666555450) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369477) (lf 846773493613166640) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194345) (lf 14898675734) (lf 16175194345) (lf 16175194345))) (node (node (lf 53328528777233) (lf 1080966172666970119) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685058221) (lf 1144031961552699476) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 14899970147) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783959) (lf 999917875270189088) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 319495) (lf 3277079) (lf 990910677894496316) (lf 319495)) (node (lf 12550791339) (lf 1117004865827602460) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 1022424876948422668) (lf 1663051) (lf 1663051)) (node (lf 9003074083391570215076) (lf 846754799297937422) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9961593105863934074886) (lf 3211591) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 62125695672361) (lf 102266258800686) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781587041621250719886) (lf 1022424877887946778) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958091) (lf 6936804515414115024916) (lf 1958091) (lf 1958091))) (node (node (lf 5972893717) (lf 3473779) (lf 5972893717) (lf 5972893717)) (node (lf 16510288050) (lf 125356808634426) (lf 16510288050) (lf 16510288050)) (node (lf 119311441748167) (lf 1022424879901212728) (lf 119311441748167) (lf 119311441748167)) (node (lf 958547) (lf 990879889286758426) (lf 958547) (lf 958547))) (node (node (lf 12013887651) (lf 13825515598) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 1144046255204073556) (lf 5033746499) (lf 5033746499)) (node (lf 15101321431) (lf 6789068428839538032652) (lf 15101321431) (lf 15101321431)) (node (lf 16712114409) (lf 990895283120865316) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1187975) (lf 3178789) (lf 8560226106682844512324) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 136347495596060) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921925) (lf 1022424877082640398) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870067985174806694) (lf 7674638246268285353998) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 3473749) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 131953073193006) (lf 16174686353) (lf 16174686353)) (node (lf 101553310987325458780586000) (lf 1022424878290599968) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177933) (lf 7305793440084505690132) (lf 16175177933) (lf 16175177933))) (node (node (lf 10404369013426299748362) (lf 3408255) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1515673) (lf 117661435084876) (lf 1515673) (lf 1515673)) (node (lf 66526963769431) (lf 138003474776124) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023635) (lf 6936714450018637217824) (lf 2023635) (lf 2023635))) (node (node (lf 6641602578041397330052) (lf 14630469637) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840344261) (lf 139652339056726) (lf 125907840344261) (lf 125907840344261)) (node (lf 193520556769360) (lf 6493974566855176880140) (lf 193520556769360) (lf 193520556769360)) (node (lf 2089087) (lf 6936804530807277813808) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 990910677089189936) (lf 548883)) (node (lf 3825541159) (lf 1144046255204073479) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 139653010145376) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709622460577) (lf 828739301411323916) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9597722763) (lf 3244337) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 1117024657037197340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 1022435872601735188) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803301) (lf 5903651739295679725588) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013707411) (lf 3408225) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 8486529193584326639668) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855446076609906966672) (lf 124809335046180) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040911055) (lf 891803990382395414) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805797007) (lf 1080958476085460999) (lf 10805797007) (lf 10805797007)) (node (lf 1126003273486450842) (lf 125358150811726) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1794139) (lf 124809469542470) (lf 1794139) (lf 1794139)) (node (lf 136355885383860) (lf 120957016981536) (lf 136355885383860) (lf 136355885383860)))) (node (node (node (lf 1089541) (lf 3260687) (lf 1044956072177893432) (lf 1089541)) (node (lf 15637815465) (lf 1144013269854748700) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 138001326563388) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076771388835266596) (lf 990906276626694156) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81000834017453136398098436) (lf 3522875) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 96218744414351) (lf 9150548925446248644652) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609573945543) (lf 124809065988118) (lf 122609573945543) (lf 122609573945543)) (node (lf 909355) (lf 6936714443421567451156) (lf 909355) (lf 909355))) (node (node (lf 98966248267908) (lf 3457387) (lf 98966248267908) (lf 98966248267908)) (node (lf 103915996881045) (lf 113262180548666) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308436063486623812) (lf 882802290632196144) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507057856721) (lf 120959567183894) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1297089471455625232) (lf 12483354682) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 174830805049390) (lf 15033172052) (lf 174830805049390) (lf 174830805049390)) (node (lf 9224371956382669815962) (lf 138004280344680) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023639) (lf 1044957170078908448) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1630343) (lf 3195163) (lf 1044957171957956668) (lf 1630343)) (node (lf 6862972516324592599178) (lf 963883575726948380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107521091) (lf 124809334849548) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563847118798886) (lf 6125012664882062114830) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11745222795) (lf 3375437) (lf 11745222795) (lf 11745222795)) (node (lf 11216124826914795094032) (lf 9371873826633658515502) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1712209) (lf 124809334964250) (lf 1712209) (lf 1712209)) (node (lf 2056395) (lf 990893083023835156) (lf 2056395) (lf 2056395))) (node (node (lf 10805780629) (lf 3252619) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 139650460008506) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 138003474743352) (lf 122609976631495) (lf 122609976631495)) (node (lf 974899) (lf 990888685379911706) (lf 974899) (lf 974899))) (node (node (lf 55528894341157) (lf 1089620) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 119861129461846) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612375) (lf 990873291277369356) (lf 140202699612375) (lf 140202699612375)) (node (lf 136905641107641) (lf 7969930278730879074340) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1187973) (lf 3309861) (lf 999917877820325958) (lf 1187973)) (node (lf 95119232770189) (lf 1035945568885194780) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386436) (lf 124809334865934) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 57731273498665) (lf 846754799432466446) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9731956877) (lf 3424599) (lf 9731956877) (lf 9731956877)) (node (lf 3557187603) (lf 102266661453876) (lf 3557187603) (lf 3557187603)) (node (lf 114912858317001) (lf 124809335013408) (lf 114912858317001) (lf 114912858317001)) (node (lf 15906480301) (lf 999913476418306068) (lf 15906480301) (lf 15906480301))) (node (node (lf 14698111115) (lf 3539327) (lf 14698111115) (lf 14698111115)) (node (lf 12416622745) (lf 8486529206778466173004) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865689) (lf 1044959920737026108) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056371) (lf 6936768493214165762080) (lf 2056371) (lf 2056371))) (node (node (lf 8412526040113757855876) (lf 1080987063388209159) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026932878448541828) (lf 125358956118106) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025212121) (lf 7674566187574735667212) (lf 123710025212121) (lf 123710025212121)) (node (lf 1720444884832075838) (lf 846773491130138672) (lf 1720444884832075838) (lf 1720444884832075838))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 846777889176649784) (lf 1204357)) (node (lf 7046766629) (lf 17046741118) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 131956697071716) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 827491) (lf 7674692288364302270476) (lf 827491) (lf 827491))) (node (node (lf 10403045515) (lf 3424565) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994343) (lf 17046683676) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898132620) (lf 122055723606036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835899561) (lf 693635710636474388) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 945853788618653843) (lf 3391845) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 33538661720085) (lf 9150620987438333214772) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167571) (lf 846767996055027750) (lf 5839167571) (lf 5839167571)) (node (lf 16040714415) (lf 122057602236438) (lf 16040714415) (lf 16040714415))) (node (node (lf 10738679950) (lf 918829990421299246) (lf 10738679950) (lf 10738679950)) (node (lf 1548349) (lf 131955220676686) (lf 1548349) (lf 1548349)) (node (lf 12765696388194831515674) (lf 138003474939984) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8121147479) (lf 990899680899006496) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 565253) (lf 3178773) (lf 972880879511126076) (lf 565253)) (node (lf 3154485291) (lf 1008908577555300380) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 1022401787203895308) (lf 15638012103) (lf 15638012103)) (node (lf 134705812644005) (lf 122060555780108) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 918813498284261508) (lf 3547567) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 123156845821996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967695) (lf 16846143510) (lf 131405666967695) (lf 131405666967695)) (node (lf 109412288176133264657432618) (lf 7969732111551181389844) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1252047976952643590) (lf 3441009) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9002857885867424759956) (lf 8265105217603160948794) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308434414017740820) (lf 936845487771353136) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507057660081) (lf 120960775290902) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1319057) (lf 1026932871938015239) (lf 1319057) (lf 1319057)) (node (lf 1548465) (lf 15301640276) (lf 1548465) (lf 1548465)) (node (lf 123160135155916) (lf 6936615359831718608908) (lf 123160135155916) (lf 123160135155916)) (node (lf 13872496543863466164312) (lf 8560081973902582349860) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 598023) (lf 3440925) (lf 1044949469739221054) (lf 598023)) (node (lf 33538393350181) (lf 1080977167783411740) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 124804099391502) (lf 13758980235) (lf 13758980235)) (node (lf 135805324288167) (lf 6493974567954688507918) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187857) (lf 3440975) (lf 1187857) (lf 1187857)) (node (lf 11879702697) (lf 11677630510) (lf 11879702697) (lf 11879702697)) (node (lf 62127843434569) (lf 1022407286104293408) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941613) (lf 7969840197942238478356) (lf 1941613) (lf 1941613))) (node (node (lf 14563942553) (lf 3449251) (lf 14563942553) (lf 14563942553)) (node (lf 1405189058262892568) (lf 963882476215369804) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1108007568621101266) (lf 1022424880169648188) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 111830139851395718072385586) (lf 120956614328346) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88255274414894044227608580) (lf 1035945571099918422) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 46734412161093) (lf 8486529212276024311894) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 120955674476556) (lf 17114587355) (lf 17114587355)) (node (lf 136904835801273) (lf 1044956070835716132) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1253521) (lf 3260711) (lf 8560262142076933308496) (lf 1253521)) (node (lf 130304007577765) (lf 14630469660) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301387) (lf 124804502044692) (lf 121510062301387) (lf 121510062301387)) (node (lf 66528037642313) (lf 990900779202691086) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10805715085) (lf 3227993) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 113261777895476) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573321) (lf 1044959918857977888) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211023) (lf 122060555845652) (lf 7584211023) (lf 7584211023))) (node (node (lf 18143888236557) (lf 131950321729543) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 9150621000632472748108) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584074776) (lf 124809065988158) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9224480056518695862450) (lf 999895885037305888) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10847144904496058220550) (lf 15033491552) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687948871) (lf 9372026973210245202010) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101321433) (lf 6493992581253686394892) (lf 15101321433) (lf 15101321433)) (node (lf 2089209) (lf 7969840213335401267248) (lf 2089209) (lf 2089209)))))))
set_option maxRecDepth 524288 in
private def p35664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x480e47d884992ca21228f5c15d23d5252e4b4894b0ebd48060d991f1a3e2213247ec8fd1083259c42051ffa3de20728fec869037147ee44d8913107147e6087813aa277229c44b4829a27620a28fbc05506a947d63c5894d92be25343af51f390ca20c64b2883091ff23fc8f8c95710d123e63d2854911f219528f7c967105147b60af91eb820a022a8f4c05506a1479e083808aa3cb20a44b3884aa3c70f7429b51e191d214ea410c06d104224028efc81f12ae238a8eec053058921ce4ab8872a3b703f404551d982c2022a866c70b0f4643328ebc2dd23ab1c4c16051d3828e05542a551d18a4a0f6420c51cfa37e16d436e852d0a56092c1238034a39b0c2c184917ea39722dc45f8910a1af435c48348f792be23da8e4c109011524a645f88b68fe7250c49447578fc61fcc3ab8386a38f1ca416382bca38b148c2cd51c38a4616628acc62122b147063d087030fe146fe36987790b6946f61279174a3770ffc32a50d58dd602bc86a51b99dd6062c7cb5155860645528dbc4fb099d461622c8498a12b111404550938fda424c1cd909506120c2c8c2485592ca21528dac86b2367208403650938fda1b6c1298255212546c643488a792ae229a455c913115546be291854aa35b198435449378dfa1fc235fc9370d7d46ae37884632321460e3f6877d06120c2c8c185b6a353136c39551a78606458a8d2c1650b1d468e3f6824f073146868bf86dca33f036c268519d92da241a3fbc7e30fed466e20b908e92371c243fb4817902e246a853c7ed214d4506036914106c9466612a817522e942762b4854a8b1f1fb484e458b8b16021c2c751978fda0e728cac7ed0d49464e3f6817922e5158e3db83548abb158c3b7855ca3231c4436e518f88ca118401a518d8fc61e8438187f28cb3188432c518b8c521c5c20b87b30cdd462622c916aa30f08b41138648926718a4316820e9033206449986be921f205c487490992d224228c2c4692307119c01a5181849242ba8bfc45f08b600d28bec7f10a2f145c484517b8ce6195a8bcd15f12e145de315862d006945d63f68303073945ce29285d90b6d45c63d187f091b7250c46d516f8dca136c22880af08f545b684b893aa2d71bdc88c51698dfa459e3f187f292d720644b5516581b6093c160496b92d61fc28b1c7b7069d45863be8564a2bf257c493515d84860aa28adc23f05960aa249ac9350d7d45661ff865891f324a44a188f8a2af1afc4868943126d455636886cd0729454e1748290a19b1f9412183b302ce1fe686687f8a2a3059c867514f8a3e15228a6c60b0b29452e29287b70bb215923f8c7e30fe120563f18814a28f166423d9147120d45264b5914792da235a40ac927102a25c43f8489192862242156c7e304860ecc15687f91122250c4b951458f560dc43f0514386c601b48a0c8a9104324e4410513f860e0d3a32dc3d108350ad602a865b056a083a1a2c045044e07140f9433b86761da41a240bd80820a0405e513d908244ee4b38866a27314942d8513781d206c289ac119022e1dfa030c06500c20244058513385fa0e52898c2fb069d04be02182fb060e04ba897c0430f2604da847c7b5211d44b62a685530efd3e8e21484331f4544ae0218159011544a631486650db9449e0e281f0a24b0cfc19d87930f2a08cc354512380ae0f5c22c8418896712cc2fe8512a24301541228247041d447e313862b07e53e9e114822705213e8637986ef0d4d3e767ce8fa7084a3e827cec42b08623e7288ec1cb04ad446e21c843b093144663f682490db9445e38b911588b21b72889c04105161244060511180aa08ac045510f822a04ba886c22106b9442e08a8159025d44263f590f3017e441e12286f7220b117436e50f184360044000825f03b243c416945598ab2155c3bf5103887612dc28c51018e82146a87fc057087e022a87ec04121f143ee14390f2a1f30454198812ea1ef43cc05f86f7052143d622487db0e821aaa879c041017943c644a887192ce21c2877c3c307763fda876c013000e00040368401103623364b288cc86fb141c045437b86f60df404550eb8892022a874c94d12be22c2873c17921a1439603f858ca1c7147c2b48548a1c31c7c26a50df82e605dc01a509b8a4a1fac84d85b708ce106a456c96d1159080e182836d04060d3286ec4d50876436c86e808b09fa170a86ec20505be0b0a86dc1bb034d436685b85eea1af25b448a48138bd6170a28bc81312dd144628880830a2d435626c845108f5424684885b6a1a713642fa50d18fda09241d68398915f1f8c45788b51026205c4b7890f0fe21ad42ce50cf8fc60ecc38582430fee4336856838aa14b187c3c586e92149432e092853aa1930bf41a150c7920e14841f0881911d214da862c5690bdd430e3138646a18321344ab8834a17f1edc3bf50bd8fd611742da50bb86f20cfa85cc3030efd42de84b8914a16b0fb401a50b38fd614942ea84630b5d42c63f585250baa118c2db50af8fda0c0c1ca50ad92de42ae4b488aea1530bd41c350a78606093c1ca50a583ae18da851c4d90bdd428622286aaa13f1fb40bc909d86060e5a84dc4630a4a16da49ac969126942663f285210b31425e4b6896aa12b16d43be839aa12716d4848c52b0a5a00d2847c6290e320834337508d87ae1082352c7b10ff91a8e35180890d49) (ReplayFast.packedGroup 6 0x1b293dc56b0a9149e64b392778f7e247648e8958a4eb252c4b75273849e0b12938c357067949be11c86a6a4db08e4355526b8a9223dc485526991362072933c159026549961278394a4c744d40995261903a226c16b525f844a085c4af525d901e20ca92dc793067d496609d88491021495e27c845909950b8617082df0115495617a838ea4a715d42f752478a4648b62298598a45316e42d75225846e1a9a910c4550b31484617382e50115482e476890aa3f31e142ba87bea3d7207444d82d8a39f14942d751c58ade1efa8e1c243071d46ee47b8548a2b708fc35f44cd8d9e13328a3c3d10839442633a87bea1f315ac3df509988a6426287bc039242142a63f591cea1371f948a35091860e48a247cc62111f137a63f5909092db01048844969808243da4b3c7a523750ab638582ac92cb015c84d495f8c42491a1cec7ed073925760c58de892af1f9c8544955809a47e24a9c621241525463789224929f1bc49104949846a47aa4a1c7e3238925063d4922c92731f948e1492d8e02456a09bc041026d12ce22384b2924b056487c438b8fce0e2a319c61f0c65049e01d81268cab188432a41db807a076a0eec03d03b9076601e81d887cb00fc1f243e3807e0f8a1f3c03f07cd02d601c80b4816300e405840b3807202ca05bc039016d04ee026813a827f013409f413d809a04f209cc04d027104ae01d812a8193012c06440cd80960332065c04b0195033e02580ce83fb013c0fe41ff809e07fa0fdc04f03f50fa601f83e883bf00f40ef4201809e0802094c03b0251100e0288402880b0144202440180a21002203c051080d1fd63f187f48caf188432b488592d2221246cc96911b123ae4b488ea923f25a448f482392da208a48ec96d124923ce4b688f2918f24e4463487f927221fa43ac93910e920b649c882c913324e444c4837927220da468c93911a1006e4ab801a918b255c49648bf92ae231243ec95710f921364ab884c911b22fc44640f5923a03d2478c91d11e1237648e88dc90c7247443146bf92861afa498c943128124864af895c913f257c44f48ed92be23b2465c95f124122f645e88ca925f22f44984905917a2412473c8bd11cd235645e88d49227244c49748bb922622ea45cc9131171226e489889a9103244c4404877922621da3c7c9670f1d203e4b3880e9187259c461485792ce215a406c965101921e64b288788f1f25543c7475f92a61d7a41ec9510ebd20964a7875e904725243af40f5907a03d2036c82500d92076411806c903720740364811903601b200dc8110035203e407801a8ff30ecc38587e302ce090c3fc48b7916e22fc4bb9166a2f71bec310917a92371f8c48d43878fce0e1a1c7c7e7071d0e263f38388871b1f9c1c6459d8fca16722ccc7e50b31166e3f2859a8b3f1f942cf46358c3e18d231bc61f0c6d491602b92448963015c25852318c5648c2915c4fb2455474602b91d0a3af09148eb42b584520ad205ec1010179461e31391868cb7015c32d51658e3e4592928c70922e145ce3f59172a2731fac89c51338fda44ca893c227224d442e021910aa21f010c88751138206444a87ec15921f943d611c90f4841f0154107441d80ae1072210c0570841106e02b841a8833015c20c441f80ae107a846c05721191ff63f487fc8d4b1fa435241f1808a07c22d9c7eb0b6516c63f585b08b6f1fac2db45af8fd616ba2dac7eb0b69030e02080c2817f010405f41d18c5a07421edc62b07b504d602181348263010c09840dd80a60372337c6290cdd030602080c0818b01040624133808604ca927c043026d192631386488c9b189c326466d8c5219b2335c6290cd519a6314866883df01140f741f7808a07da0f9c04503e507d602281f487e7011c1f943f1808e0fc21fbc04707ed0fd602383f487f3011c1fc43958fda0e521cbc7ed072d0e663f6839887371fb41cd464b8c4e192a327c6270c9d191e3768646a42f1bc490b51bf8fd646fa499c0551265447e023911e901b203400d524d81461b721ecc41d0c560f643bf52498efe047c924524b8a4e14a401a52498daa1b4c0549176a48f1c0c32b44b1896249161eb841aa4871f943f38b46a4831ba40eb8268a47f0c0c2b1523d8fca1f8c601523b88a2136425552398f421e8c5f252378e161c0c57652359c563bac0c48f96a46714a49165231887a110c1ed522f82fa06246f6522d8b121582915c71108b21342914d1f7005e083c1aa52279dfe062471f5219916e22fc90c49278f56249a912c2e90531488e0a69142a4430ba412482929113250c444521f88aa426290ec18319853d1e7a38ea5030637ba854c243215140e611291429e973d2c82148e1928623827a5c63120713bb67768e2d03123e6a6f9cde91be6060c7a54de982fa06246f4521b8a9e1dfa90cc9772319248e44182689143248c4a188a0a42f010402282dd048a0a4a90ac189131148363c9920ca1d343a43af520d8086011417d920c911f25b44475213842634aa8ffd1ff00d90e76158839ca42301b48ff80b6924f0dc41a64907920e25b448a85ee8c8f189c32348df924e257c46f46478f221a5c323520f9286248a906c3710681482e381865489e713cc472c1b711ca24e4435481f92ae207c036520991ce06cc45e886ca3bf477c0365207868a0d42902c551034d23fe0db88ff0afd)) (q (ReplayFast.packedGroup 6 0x2562a24c02f03e5511e4ac87c2a88b1eac1a749678c42259a929c9072441435e86b9252a887175c3fe5419a8321c9a93cc6ff0c4219e493c51838b6e11a48c154418a4a156aa1fc4170f66156aa1ec20b06a147f640f91fca8771eac85c5193a32605e436d9196a87319ec3df543782f20e5a88bc629222d42e63f690b8a86b25c449087bea867425c8e0543188ba45caa17c249075a42baa16c79503da0ebc19e542b8b8a48a2a14c5e30ab9509e17d9162a84b03ac16980b123de2252a11c7bf2843247432a541f860244d41a1541da2ce1adc1c3541b8f825066490893e904b1afc4125417a652459a0fbc23303ed505622283f2a8271a243f0494587fe49444b988e10951237646e8944a8231bf437184e70e4d503e1208386a81b1ed43bf540b85220a5c17380bea30b13e48c2527192e625c490789210c6a1f040e99270a8131dc419e5403a80625caa03c2fd21920cf40ac8130923f247c49e5351a6a225c2a02c67b0c654c069079300928f19c48a2488d911a251aa01c9310e5150063b787e0a7ff1eac1b59130a7fb42dc3f853fb82b61632969c6f525a54e869d083f08fa71f4c3e5877ea7f300bc014932ea7ef0a9c0fd53f586360762989c41d0832448c98953f391aa20ea9f8c71905794fbe9ee8810a7db14cc087812aa7d71b04367849ca5ab1a9c96a86ac8947128c363849aa7d3125c24286dca41303c490484eea7cf049c1ae88ab10894f960ab8130a7c70ae497653e18ca607f29efc65303fd44561fa83f10de644529eec84902714f6e01c80ed1021197632e855508394f6636486db093d4f5e0ae80f921294f560c48128a7a704440be8128a7a30cc409941d583aa0f9a9e7c06b00d2129c200813d279b235442944d38a660f341f144cd899a134a79cc051009a3ce29e5c7150ff94f26084851aa78f01fc2c953c5891e146a9e1c1030a314f0609c801503f54efe21f841e95671b04367849e95632acc2ba856f15612ace5598569156d4bb637b92eca77b057c2c953bb909225529dcc089010214629dbc42b103d4ed617d9358a2c31edc8b08562a7671ed438c820d0cd54ec636386db052112061ba83ca86a7120424886dc86970d4c3b8834aa75f053c08793ad8a8e04ea9d5c06300ca1ef41b053a98c2a146a9d3c4b901b94e9608d8099072205ea9d1c7f310494e862c684f908314e7e08d877ea73b043c094539b85f61dfa9ccc1c903e54e5e304858c867308cc017913506724e5631f81f2a7271f2c2aa8590a723049c00780b0a71f18542ca538d8a8616329c5c11502614e2632083f4a70f121c1f853858222060c094538388361a1c28c5381813202fa9bfc87910dd4df6424813aa6f7023c06580b326f347bc41953778dea1b7413b8648a6eb18542895373824e4c5409d537187a20fc29b7c30700694db63a08518a67b4cf441a536b822605ac09d884d10b14da631e83f48eaf425c4568756a6cf1dec3b68350a6cb1d4c3ad9363a2ce42b41c3536181364d7e08180bea6bb08bc0f9535b846207c29acc7ab06994d5e0a29343022620d4426813aa12b011c84a4017a36601b442788d50276005c20053558c820fe29a9c09721e54d4649087c0a69f148c28f8bb0a69b1e7c2b78548a69715a48285349904625629a3c11302714d1607280e31ef14d0e04a80caa68303c40738e5ea67f10cc216900aa67b213409c4ebb807600fc01e8ebaa6771ed433753398866368a99bc1c303fd1a164898684a66b3df4999d0170bda4042998c7850f0e2c22997d24b0abd4cb63d0918d22f2254a995c77d0abd451e21c9146a65324844b8532783860762992c27d03e14c8e651831f1a354c86023804109394c7e3f68303217d4c760ad924ea63715a409293198a3e14ea98bc0ff01894c56420884aa6271c5c36e531181ee0312987c70b22cd4c360928322a617049429f5305a3664c12984c70b15d14c1e3cd87f4a60b24042be525b841a0d5259ac36b24b52cbe59a84d9165d4c0e03f8130a603074c31a52ff8e2e1ecc20b8668a5fb075c3c58634a5f71af41c7525b85f6496a97cc7cf0cd14bde1d692a4a5eb1e744a652f3860a083a978c24505294bbe12282c0a5db091436e52eb878e0d3a974c5210b354b9e1c8877ea5cb463c36e52e3852e124c32752e18a764b7e475896ea5bb1e5486152db8d72166247ac8eb11e94b6604b8034a5af1c743fe52d58f4e19ba2a5c56b0a9514de2b58536a5a707b4324515b8e1a456a968c25507314b3e338866a96b711542298b5aa59b08fc40c52cb849e4a62964c9210f8546d68da81b0a58f207c41a52c5811202142ca509d8a3e427285dc79321754b0e36d8294a58303fc24e52bf964a0e8c5a952bd8de607c2562cb25074e2b1295dc08307e54ae62098034a56f01fc28d52b585fa0cfa93dc51f24f54ace0f692b18dea193a957c6f307e94ab617a838ca55709041c552a98e3e1b72953d0b70be54a961248394a5470bf43bf431391da24844a6853b06261f0a950c435044a477e8ef84f0a53f092494c529d813643ca94dc1e1052148a622e9228a5330eac899529787aa0fc294ac78d12994a4e84b85990d6a1fc2948c67107f619a2947c90f0b354a3633885670f7d4a2e38c8668a51307240f7528781fa0b02942c3d108314a0e2258668a503230c1f2527f9212166293ec3e3117a) (q (ReplayFast.packedGroup 6 0x12dc7fd93ad1e3555ee880874102061444abd8e0aab2314cc1f88ff8ab1f0f4421c83f0ab1b122c289558b88861632ac4c0ed08ea02caac3c7bd2b05561604880b28bc31ebc2f0871aab070f1c7f75581884e1002900c145240204eaabfc239011555f60a3822502720d8c98ac8ab10a12c6e0a19315163555ee25284bd1cda55e604780e1019546c60d891b106c555de21e8418aaeb219c0dc55739eee06dc4328849163555c604b80f7017d55be11990feaadb111c30b8592aad702644b45569822a54a29dbc051276d559e00f80270115009600e8025011544be8978130866744d4098432786660c9c3bf5391a3de4e42ab2c07f01061652ab1c447020e144aab0c3d307e5557e22384b70aa21062897d12f2269557624983f0a4fb01441e6927ca20311243079100aab708e435455598e2e19aaaabc3d107e215548a384190f4e13e42c55267865e499a9e9c14b27a5026e04d809d0db94e262229388aaab0a9c064546f844e51baaa9c4a7019555460408089018200b41f855078076541aaa7c03b029e10cca83554d879a194c201554b81ee43caaa4c04101fe022aaa3c4b5097e1b729d4c44727511c6e38d87fcaa8b17742d755438982131c36e55418846020c46084d308da02faa9fc261016954f60198413041d54ee21f8661248954e631f8344aa6f2074a9ac8ab06b954ce44081feaa6300cc01783f5010e04caa97c08301020fd401981f2aa5b05140899201027154ae10e835caa53056c0985527898a1062872c08321c9549610981c303b94c5698a8128800b23448d980050801525e07794968563028415880dcaa4710e42629284a1d7042487555218566083c01580dcaa3f00fc21791b2aa3b11049c3551b812a03226e2c335293525764ae8dc503023742666cccd031a060461f55198daa189c3169253017e020408081f3052135fe2a38cc09af735fc2f68d7a950754540c094ee95032a0c540551599aa17b466954f39aee060466e52538daa54526a6c52124a53226a798d051a9a0c7c644551781c631caa8ac29726ba0a52a89c72519e554461b58c0a94db14cc536550f9906053c67a4bb98cf22ee2a74c319029a049a5bfc1431637043c09c4b198ce62dfa58bc6270c522c5c58d86791631484ea748d8f085a368a680cd012426346aa86c01503b1542e18f9326aa13054c0a58c96aa0f46cc4218128aa0b05440899491a92206c2666cccd02fe3132a81c39502f554060228041052d53fe0148130915346cc3de88a8a9fb03a4a7dc09101614d76313862d26b953e60ad8594a9ef04c419f54f5827632d2591c27d07952c7e5918b1ea9e753cc6468317190953ce18c831b1a1122a64548360a9e302140f3924ea9df35942f68d68a9db123c05f4d01843e086468054eb807e00f468554e9886a10c46c354e7a9ce062c0c08c80a9cf32340be8ccca9cb03a40788c52a72321049c84a49949619d45244bab89260fda5d3cba71755538e01d803f192134ae6958c4d03123232695c18b1a555386012806f017d537e5448cdca9bb0cc460554db9b4617b46d654d986ce302aa6bc09701b934ae0c68c3a9a3b34746a482151a55347611182191a39529621e94a4a9ab1c9416c54d39b4217b46d554d1992e17b464a54cf82c210f42ca54cd99de05f4667526f8e8a49baa65cd9d29931c946a14a898c4e18a454454c782ae493a5b2cbbd0ce62f125b1cb6716ca19d45b14a978276480c2bd4a8b822a04d2544ca97151619e433d8a88964719cc59154c590620322a48d3dd10c9302e313862d2921301e6aa87bd1b4d30166038c050cf6302a603c6750cf2301aa61c029017d530625c841aa97f18c467754bd828a04eaa5dc8c7109d52e607791ea975301440268cb294d700a40994a6994d619d45344ba78c4e18a45d48675174d2a463b687790c5218ac2b0855f096e106a545c6270c522a4433a8a8aa96f034c26854b599ee52ce6ce85ed1b4d52c6313862d046607caa57d20b0a7552b6677853319e952ae291859aa953189c31583f4a94f244c40e54a58c5218ac2a8841ca94747bc05854a1890e527e22083f2a3d31db43bd91e8a917010ca45549d8eda1dec1a74a978c4e18a45468a970ce62a4aa4dc159249d29b6313862914da29ac3398a68a91f523c5185219876648644ab549998ae062464d4a83950619cc54253c582064f12a4bc81f28e149a693482d2a92b040c289549382ee05cc8bb5491846207caa47cce519be0c6c641548d9b2e36ac2a38cbca917045404c9176a91311243a2948782121462a42c71b0bce1a92a41c6fd0f36459a969c79525a546b621f91ac904320842bd54818d821b24160547f88520f3429984050afa2344480547d868a51bca3dc6f5218551e61d5858ea8ef10f42c851ad845a46b2a3ac3d107e951ce23184d0a8e321a40db546f838a07baa36c10121e54d36291934ca8d70c0c3da834ea8d307cc1a282330cd5519e1848253072951966658c4b030605fc6458ce702ae04caa31c64f0466430aa30c6f307da193aa2fc6f7052d51760ad910ea80b1e0ca0252f98f4e4be43bf52c1820e4b02a2dc6ef0a120fac24e54598e8e0f2aa2bc57527fb1e6c9fe85f2a8ab014c0d4545382f251468c1944ca89f11742dc85b2a89b05e4a269196a3071df48c1544d8db6094c12a8de8a5934b244b8544b92d6) (ReplayFast.packedGroup 6 0x37c9f7463faa8218fc3178ec90ab23fec3228ff90a66050c026803b00c200a400f830d060207b49f6833f1086231c8d983e901be11b487f80c102ba382c0748f76aa8319147fc8ec90286043401781f3061a5662a5dc143021a00bc1e68533272a4fb418681f30c5e0f9c89288c0a72b043441f912590924eb22acc559084a19147fc45599d92050c026803b00c215647ff844b0c8a3fe48928fef272a400ca5d90010bee162c3dc9142a977009c00f80df0116057c7bb80e901e2038c7058ffd1cda17f425e9495279f123c8005395879a112c0268061021a009c00f85430276568c425884f0ca2230c46891b30802037c252808b02be16142c48f770d5203a4078862f1c163ff41f2846d29294496225804d00c204340b095672b36037c2a19258905b4f34202464580624e222acc02f0062569c9d7884b1082050ca3f93ed0c5e0c340f94339828601340308029089211147fe8ff927b6550470540619e3601847f78225200a0ce421f8ffb08963ffc2a384451ff20f342248ffd00d20194086813b10924f3c4328e6d2006066c7bb85ed036d0ce60308fef044a401410e8fbb042e3f8c78d806b00d20194108810d005e00c46988d350ab2045408c83391eaa1d8432f940d05361eac3db86a9083a18bc31d86411ff63fe41e681391096213c461883707ca546c2368e6d056e55c4705829508ea07bc7fe812d01fa559a2acc0611fde0894802821d1f76084401780311a6234d476493891ff244940f993950c5e1914183855929761f4c3bf87b7105952ee030876f227d15660308fef005e0c1c11290051e3601ac0148027003e00c46988d351ffe51fc7fd836924961edc2ac855ea8ff14cc1e693af29760f9a322c03100c23fbc10e8fbb044a40149c48ff91d92085c7f18f1b00d219443308ffb2b563ffc322854706b251faad5c03100c23fbc10e8fbb044a40149c48ff9042e3f8c3308ffb079a00bc108912503e61a2432f8651272a3b2478d80651a6234d4ad585910b16057c2f58f772b5e1dfc08e95acab5f3c6c032811b2b5b3d540be952cab573c6c0358069021a150cad1c40511aa214c09d541f82be5522892c03100c23fbc10e8fbb044a40149c48ff91d92085c7f18f1b061a0c0419f91250ec21d9c3c98661023e3fec3228fff105a1594800860b03a95036017820f060e5032936c27727d202fa322c3cd00d601a432293ed0a6618bc42188c707cd19162a3806b00d24fb4299883f1086211c46688c7120a15ec2be87b90c891f562f68ffd200610ec25b841883ab16942de40618052009c00f802f006234c469a830700c23eec109821f1fc640141a481d50cc210fc1b4924b0efe1f54936941f1012533aa0fcd351a6201847dd82131fc60d241838029005e007c0138031043e40140ea866106d2492c3bf87d5235a18f47fc862f021a3c6c03485432b4604ea0eac37100c23eec1098fe30692087c8028029004e007c01781d502c2112cacd924b0aca17fc2ca41d59ff607547ff464580d608441e68401080a0f8c32884d90d5211247fe41d5821a3c6c03485470276212c461884123de01847dd82131fc60d2410f9005060e507cad58ff9079a1914035806927da14cc0ea55ab80ca00c46988d35088a0fd41f8863d08da44d43bf8ec9023a3d5480084931c1656a60c19584a83f01847dd82131fc60d2410f90051e3601a40188d311a6a0c34a0f8795066a3b249f68ff92b4b11141fa40619e3601a4086803100c21ed41a487b71fc60864802959b1ffe0da47fd85470276212c42088c32b4a0c341988ec927da569e9c48ff8ab4b01ac108802f03e618bc3208ff9079a0f9c2998645a9363b221b4c43f083901861838f1b00d20844086802f1a6234d41b48061064e1dfc0f9862f0c8a3fe4ad285430276212c46195a7200601ac2a88ffb079a0f9423685ff0b864002ad3cd351a621dfcad1d5a31ffd569669a8d31060e0da4030877f005e084419381f30f223c6c034810d105a3ffc09c802f042207cc3228ff90c5e568e800884b118601ac6e28ec9023e14cc1f4846d0b821694801482d8b16182c80040619e3601a4108810d005e1d9c08c8529023a3b247aa8139109621040308fff105a567c186836b024e162c0be8f770c1a4002acfc1ef28f607ca416c16108861f742c8406180d23c6c0868139109621040148061061a4fb40938ff902fa3ddcad0900080c301a478d810d02722124432884b23de01941088029005e07bc0f982590dea430c80080611eee05f40d994fd0bda382c7fe9003091e11044164061ab420184acf55a18306567eaca8e0aab3b382c800959581fe4e1624980be86d30c1c78d806b00d208440868029005e34c469a83391d920da40f9862f0c7e19043bf8ff90a5204747aa813910962104461959b1ffe14cc9e9938507d23ddcaca8e0aab3705843ef959c86d334c469a83391d9200c4186832706d60da429493891ff2566c7ff959d88961642acdcf1b00d20434accd3ed2b2f4f7441f51e7804e007c22091e6ab2b11b4ac9c0ff017d44f6093913d036155ee07f90f2924711b423a80bf1c1520b60a780312b220434094884110ce210c416883f00ca06e441880651a6634bc2f585ed20023ff4abd9005043e564c289949501fa382c736808f016202cc06580c90dd61144386823f1032248aac9c849021a)))) (q (q (ReplayFast.packedGroup 6 0x66c73645599e360134049900504ee3ffc21b81df1d9215642a18579120a3dda410c7b7265d15e601d8061005200c40be81891a663d5470590011ffa15e414c85ed104124162ac85431e360134049900504ee3ffc21b81df1d9200ec030810d004e007c09d8851109e214c45591b3120a037c045815d1fde1ef42be812506c9156678d855900620134049900504ee3ffc21b81df1d9200ec030884f2366400c34bc419096e549c7fe80e71cd9156678d81df270509de049900504ee3ff421a85591eee077c7648f1b01e21a5a412c061021a18fe02693ee84ef09dc7fd843d012600a4018863f01fa12e420d93b301b918fe2ac82771ff6077c049863f2009197e1f8846d09164dec705463f9eee39b4071804b006200a47648d33087a0184800863f08624e1c7fc463f807646d213bcf1b00523b242ac8f770cbe3ff4699844703be024c8028061021a009c00f802f1a6234d431f80df01d2038c0458e0b027239b40b0885110963fbc4408841024e0c3418d8fbb222607bc13b954729ae0a6c8d682b9104946b6223835326e918fe7648093200a10ac02881df0c7d34ce0c48e0b200228c608194ec904b3f8c32982008cbf15647bb8f1b00a2018404990050856077c764803b01e25502322c17d036515660ef8093200a3b2401d806104ba3ff418a8ffb0a63400c0cc819b1eaa39b40738095094e4edc41a80ca862b400c21e815f0aa218042c642678306024407691ff2b110976223931283bf097476440939d92009c04981df0296053c7bb8af91ffd077e04981df0ab23eec7648027003e099c18a8fff08962be47bb85310116164406f85430a6a255478d4535909221940d985eb0b2914c60b08f1b1fde0c6c08684d3ab2e049a18ac2670126077c7648061021a00c42988129107e210c43c88c7062a11b457d8ff9085e134c1f483e31ff618bc00c843f235a1aa47f1865103fd0c5676481df267e024c01885312986018408680df0206553c7fe42678126077c2ac8fbb1d9200c413383151ffe14c62998ff920021114aae43158f720184086865e84cf15640ef87db1d923eec7f7833b063628c2049cec9012609760a18f1a81273b240ef8e0b01260434094883f10924e0c78d4093a67e077c2ac8fbb1d9200ec030810d004e00c46998d2f1a6234d43228fff029e14cc29a85311ff2400422283f507e218f423684871ffa03b421991b31036207c87b884323de238c133825d024e02cc18d83150122023c0498fef1eaa39b408e811b27ae1dfc7bb87990bda209427a86ff09dd4cfe0268f1a8c8b077c2ac8fbb1d92400478d8061021a050c32287b90cbf1f7c7f7831b024e211445583608c8b050c225810d0cbe049c18d8fef02c2191232fd3a7107d19162ca85f720050ce6306815f0b29077e2ac8fbb1d9234c469a81df02460494322933f1c16060c7aa9001023a046c78d83390cbe3ffc306815f0fa6165232fc339009a00ec03080311a6234d429995911ff2121c1fa8ffd0c5e18f407684330efe46cc40d884f10e254947f1865f0f6e4ebc1b48ffaa67f00a401380ff017e2be47ff85331ff22bee249900095f3112ca0f4645824600ec030810d005200c46988d351eee05f40c48f551c16400408e811b0af23c6c026833905323ffc3e9955d1ff219147fe842d236621ac42794bd0a86162c2f581b68c8b040c247936112d10a66299959109263fe20efc5591f763b2401486451e36077c7bb817d03123d547059001023a046c14c8fff0af22be4219842f1ffa3fe4243935e95f3050c34bc04d0c7f00ec03095408af3037c0789381091e3ff214ccd311a6a1f4c0a1810d05324e0c0b0884b1fde210418d812a8533050cab3859501be17acab941df9d92191478d85591f7634c469a933f1eaa047408d900103be559c14c8fff0fa618fa14cc1071ffa037c0a1804d0076018408684332366210c095831b2b05077e76485590c8a3c6caaf8e0b2002050c0268fbb00760184086807f02be05747ff8fef06760c6c0958843108a21d4455829903be4c9c3178fe3272a3fec8d687b906c10a660308031015a02bc8d9951f08663fe47fe84870c220fcc57c851b0af21a5c57d428f851e1b2414c555f82863eec030810d0052009caa480ff21e6057c0ae896904b23ffc7f7831b025620fc421884910ea4c9c7f191210cc24ebc7fd533f9e36050c0308029004e060c70590012a9203fc87980bf091e56840af815d04b211b47fe8ff91ffe3fbc99f831b27da210c43a88c703b200641f146459e360ce62258fff029e10fc7fd8423021a449419c45598ab23c6a31fc60d0b29156601885591ff619147fc863f085e10b47ff8ffd27ab557c80143df811e062403391ef108202cc1ef93d4a627057c08395668c7f15647fd8ec90286013401d80610c7e5664989554190224e9e4249382a627050c026803b00c2007c017803121fe05847f7938310a2213c45591b3262607cc186835ca707043409c531382be3ddc21f80f101c63ff473684b9083216149c1463f8ab23fec3228ff91d9200bc7ff95410c7e07bcad3863b0c5e14cc21f8143009a00ec030810d005200c46988d352b560fa446088c31092206c9d38277017e4c4c2a1813aa74f382c14a80ed01c209147fe93a71cd956ae014846d017e382c23a900122023ff2ad3c143009a00ec0309599821a) (ReplayFast.packedGroup 6 0x1a140ef81b48d2f1a5c7fc41b581d2382c0a281b50bd6024c0408089279e144a348cffb0ca64012342c2771ffa01340a2810d297a213c298825d1cda024c0448061006248042f586971ff200fc8d9842508623fec80284b908361a449dc4277809a051408694bd109e14c442591ef01260224030803101e2400432e8ff92aba382c13b83f08cbb00fc21691b28a63024c0408061005200c40be817f1d92382c8008117023246b405f8ff9091e00fc7fe80f10a61097608694bd109e0514026809301020184014803101c609740be817f1d92382c8008117023246b405f8ff9091e00fc7fe8531853246ca12ec0e326ae129408694bd109e20dc42591ef028a013404980810112018401892010bd6400c12e8ffb083215447ff85ed2a3e3ff47fc9001090e144a12ec5eb012a0204044857d1ffa144c23680b3279e382a049c061021a00c40498f1b009a09747bb81450cba3ff43ea8e6d01c614c47ff88fd0206382c01c87cd1ff62094a5e884f236610943428ff8904b150c80185fd21c91f3632e8ffd0a623ffc01893d48a63209412e8f770faa39b4071865d1ffa024c78d8145022a3d540268061021a00c43e68ffb200254747fc803f085e547c408884f106214c23e6c25d1eee1f5473680e31e3605140268061021a4eb4427951f0f9a3fe2412c25d1eee1f5473680e30cba3ff478d8145009a0184086843b088e11047fd8fff1ff24eb4a8f884e8fab19747fe80fd0faa382c9e795708fab024c32e8ffd11fa3ffc3e68ff91e3609747bb8145022a3d540268061021a00c4074817f104a06cca8f884f02764eb42a187d51ff523f6013801f02b6111c04548258f9a3fe401f80931e3609747bb8145009a0184434886b103e547c2118fff02b6559a3e6c65d1ffa1a5e0188685aa3a400232ec25d1eee024c78d8119022e0184086802900620a6418a8e0b0cba00fc7fc868501ee46b2342c09304ba3ddc0788f1b028a04547aa810d1cda1a147fd933d0af91a1632e803f1ff200c421c83f10cba00fc7fc810d00c2024c78d825d1eee00c408b811905320c5457d8e0a8cbb00c4049811702320a6412e8f7701e23c6c0a288248c7f10f4045457d812a554a14cc423086a109c80282991ff50c5601c80f1028a18fa14ccd311a6a10b42198ff90afa3ffa12ec0930232045c01380311a6234d40ab825d1ffa0a64ab395491c160c5421a842d0866109c8028ff91ffe3fec2bed3690cba1dfa18ac1151eaa3c6c07c8e6d012200e406f804d0232045c0308d311a6a0c547fd9553106a400440f814702923fbc7ff8dc50c1a53e43bf87a921c90c5608a8f551e3600e40268061021a00c418a8fff0292204441888490a634d0c09d84a50a86106214cc2991ffe10f47fd84431ff200fc225900504ba3ff478d83c71fde051c29845798f9a1f5c89a453180c214c214cc42304ba3ff478d804d00c20434018814905323fec21c8ff9007e15e42a190030ab24fba2bcc03f1e3605240268061021a04ec42783e923650a6612e8ffd0af23fe478d85470292108c041804d00c200a414c93db23fd15e678d814908460434892803f1e360524026806110220fa6482900284bb024c0ab8f1b00c2009c00f825d020e3ffc0458149089210ec8028ffb0a8e0a6445194c7061a561c1b283671fdd0a6678d810d26f909de236958483bf12f480140938126401413b8fff086e077c7648061021a00c478d804d07d20a647fc85332a0e15e42a1854720063fec2acc6970876444c7fe429987d23c6c049900504ee3ffc21b81df1d9204342be85591eee0a642bcc129277620fa14cc4370d0a15f402682990af11a162be804d0076018408684411ffa03c492c4299a00210dc01d80610062564414c846d090e382c7fe80e90bda4f6c9db91b3119a20ac4718901016613d42bf80130cf210122bcd001086e15f40268061021a00c47fd84392b1e0a642438e0b0af23ff22bec04d0076018408680310a86151c8018ffb0872106434b84a5096e207ca838ffd11c615a4ac8846d09dd1566014959d0d0a3fec21c83e91e360134049900504ee3ffc21b81df1d9200ec030810d006215f47f7815d2ace037c07c881b2a0e39b48f785588afb3fec21c843700c2043401887bd0afa564447e8ffd090e400247ec04d0af115f609488fd0af91a161f48f1b009a024c80282771ffe10dc0ef8ec900c2043401480310d0a4ebc4258849108204a480093851c164f6c7fe8441090e5642491c8d500d9240e2d285ba8d0b10dc01d8061021a00c404180df01fe03e49db95071c1639b44158559ab22023c23680b287d33c6c0268093200a09dc7ff843703be3b2401d8061021a0fa47fd85470ab23ddc4818ff90d0a037c92c490384ee3ffc0499005086e3b24a5d8fbb0c6251fa342c093200a09dc7ff843703be3b24030803112463ff48f3844102ba3fbc3de90010c22121cac8851b07e615f4391862f0d0a240a989c48b017d248e014892323ff382c8d6d3852001248e049900504ee3ffc026843703be01840868579a6fa4f6a2acd0051ffe10dc01481891a6615e47059001089a020c9c243e99e3600a42ac8083087610e47fe8ff91246400c1f4911381e224147bb43e984ee3ffc7648533009a024c802843703be00ec030802f2366206c42188c327da0fa4186862f0c6207cc7dd490581ce)) (q (ReplayFast.packedGroup 6 0x5032a3fc42928fd0c5608983148c8b051432254d78d8654629fcc07927f125163848944a6cb1acc9b24491891e12422bec0e70af95316075953ea98310c4aa654bb888e555a9d6c1492759529e109950aa8eb03eca90537b81c24dea9f0c21927c14fd610e93f4a727112c9c9539f8f5a4e7a9bec43f26f94da61199368a8b7057cab6468b88be1a2aa16c6172ac550162319544a64f084c99353f788b6516a9f6c6e12809494e3619252a7bf05fca7e53d182b24f429dac36b2769259e3828966a64b08bc992534581ce4d129a0c0f32681497e3d0925e92bf1e844af52338f5248ca4aac14312a9254e3d08952826f055c09b4925808624929edc0e505ae224ea628892a7af025caa553d582ae4e2a9e7c43928e94f2e07b94d6a78f110ca5453bb8f5a4f2a959c79525654a1621c9284896310ec258465b8872196a893c045224d4ebe38f80db0589444e18091129d9f062476752f185ba4bc22cec1670b3922be457838ca757145c8b353a785f60d9ca16539f8bca4f2a9cec44b0b29476611a91d89b8b08bc0f7401782b2005a0efc3f103be0fd212ec1030189005e6e28332800b005c002800304b94e560268149103d4b760f792dd03e14e1e3c88648856303ec06e82b12499033600980cca707094415c924ca6fb198420d53758e3e133a9aac44526a94da632081f2a6c308940aa881ea6bf1bc43a4535782021f3299fc6d10db6135299ec103091e4e0247ec15b11fa04c2989c6c10da20a42957c89910d54a8e3d48564a4db122cac751ff81fa0372875c23721d5473e05380a50db946b608482370e8a0bc2892c1070a35448e0819312a2270bfc01a50ef87a254727ffc4bd1ffb03f42894ffb8e22116437786dc9ff31fb4951447788a211da7f1c43b08353d5641888490196003c09c42c381064f1a15dc2c30da20aea736c689276534d618186918f561a42699c9770fed12463f58491013246fc04d46858d0a126258dd2af093d126e24d849f0de651d257dc62b0c4e021c1fa49058a4a175c2d7490186ce44c2461c15702624e2c08c85b491571c8c40548758ed20d3a412c3a307111f561e487488fa703fc3e6c09921e51a863d2856b24f11a5e3f7880a8d230dc41a7468b8172092c05446858dee43cc251465f8e1e19a232ec3c70fc115662da81990b5d14d62ec91ce8a63043c58d43e982864e721b0d1b3120215fa049c4cd228e563c891871709a1018694283d12229006678d8093010a02246988d350032150c0308143028e05247648fef1ffe15e42c8433986c20a6698a81388403529c34140618032150c0498089010a01847ff90030bfe163209fc11d273d018600c8543009a024c0448061021a00c42a38ffb200610642ac84b71ffa10cc09f8f55022a3b2401d93ee836b023c14c413f8032400c2a38ffb0062024c04485430832549c73684a50ab2043499e9342803306d47bb8019027e3fba00cc0191ffe0524086813b10a222ac00c8fff0292024c042806106ba0d8c18687bd200a08cc7dd831b249e3b2200cc2011fde051c0da8f770032185c049808501120184086813b10a222ac1b187b90b290cd608b9162853303840594201836a3ddc09fd0ef012608ac7f182311f76070c11c9005003202240308031027e214444081ff27be4fdc3288ffb298239b200ccffd0032050c76481471fde06d47bb8201027f043409f4201812608e480282311f7608ac7f180890062214443b82011ff218c4a92830d298d0806a6383f107ea0cd40efc6f30c91006602680930102018408680290062077c764811702320a6400c813b109e21248d993db007a382c87994f11f75006601881df1d92045c08c829901260204030810d005203b40738e0b1cda43ccab8825908da04ec428884b10ee230c1008fe3044e08b47dd900520024e147fc863107ca00640ed4201821a34d40738e6d01da382c69881df1d9204ec42788d110a221dc4408093010200a48798259010a018410084a520024e147fc83391ff6131c9368fbb264e0c349274339879a5602100c093010200a4879808900c200c4a6b829b048a08044b486510466106c34841df836a3ddc1f481df009a09dc427803b00c219748d98ff9012602240188435084e40147fd841b0d1656920efc03b009a024c03080310a6221d40ef865d23663fe421a9005045a08cc11c8fe31f763fbc0e1831b03ba18bcad241df81ce39b40768e0b00ce14c443a88d1036a3ddc0498081021a00a409d8851115640049c28ff903be0ce47f141df8126020401490f304b212946988d3503be3eec119926d200a131caa68ffa83bf024c04080610052070c29a81db1fde18c40ef453586364c9c12c90f28673024c04480610456089c1168fef1f76401418d836127561ee47ff8339200114c64278277821a04ea0efc239200906d60268061021a00c40a281b51eaa047408d81151d9200ec0ef8ffd01e20a6492c425d909e04ea0efc1b51eaa0454764811b023a0514026810d005234cca5e884b109e210409481df0d2e00ec04980850102022403085331ffe400430493b90a26165424786a11c16401407484312365077e0a280291a66213c01d804d012602140448061006234c469a84a503be39b4071865f23663fe421784311ffe40143e98534836b0514026810d297a213c424886504ba39b429882771ffa) (q (ReplayFast.packedGroup 6 0x2a1c29081672d562c541d1812525d21eee17a87851216244448788ed113e24a429d8323071a1eec35d883cad631e7c2b5851f11ee24842a4929121f15abe57596ad848a0b6cacc565b8ad6596ab55c7b112015aa66078b9317ba1a8460656a7845251d2b52c22905e15a8e5ba8b9309b6303ab50c7b72d3f14942ec855ea6df0c149b7569d8db6119c234950100695a6e23185dd0b655a662ec913886530ca43bf56978aca10f492256958a4a175c2db5693a12e220ab48c04500860d0a38dc71d2885176e2ed871aa8871ebca21568f8a4a17643db91632296533c2af568d818653dc12a9174a2fb45f484c568b83d60794107568981b60aeab43c1792aad4b6e4a6890925b55a1638884fb0e911d7e3f1875ead0720c4067568181b648aab07d1bf2c1e16d2a0ec227041d4d963f58713220d1d7e9b2875f129a24a44b8941ca6cb1aec9b2567f834e068cb3ec09f01b959ee04780e1016954663899518acf3110c2ca56778abe1574293841aaceb57742ed950aace7177c352555389f6554ab38c6870e91583e295852d2c1e1b72b37c6ef09f65762b36c3fb07fe423c606566b89f659a622c849caccf1794352566583f25872269c10f0286134a2f3c5e70e35598e8e795f29bc7063c6f156619c724dec74250d789c2435c90f565f8e2a19a29a4c79f269243e2b2ec7af0e3a5962b2dc67920c959662f287fcacaf011c022864ea3c7478c86156558bca069aaf2c51f2bc9152e28f854aaca7117424f56518a52047ab27c7b506994bd631092f4ac9b1edc1a8564b84fa0ceab24c76d060645d40ba91f702e245dab23c09b01855916369877eabff05e4aff55ef8b7257baaddc5d12b75590e38b8668ac83444c3bf475b8d761d6c1c3563f89ae18723c9c7ab0f260dac3f0563d8de61272a31c79128c550063b39400ac77060c6fc563987c211dab1bc17922e958d633883dd218558ce21a84eeab7713e4add56318f4e19a2155c04f00960aaab17c7690ee21f82b16c6f3270d573e0b395cea7db1efc29793ecac371efc1fd961aac5705f429d561b8ace586ab14c6712765589e02a80570cdd21fe36d829283f707ec43f884eab971becae556258cf243e2b11c089041d58860bc8494ac3f0714107561d8df619e43ce8656ac371ebca205619a3e606cab0bc111024d585647188bf07c9584e33c879d0f815846379864a892b0c0c24a52cf8c424b3a89ad135026955161829544ac1f09441268034ac1b136c23b560b88c6467ab04c6b50b3d581e3ce8654ac0b07e432b560391e220f2b00c5250efd57fe2e5944eabfb173c0d150f98f0a43e2afdc59f0d7a0e2aad9c7852b6514de28f8536aabf1e14aaf55f98e3e118c36e55f7813205eaacdd59b0c3943e63cf90f8911b223439555f581e24802af9c13f02f557c62e5952aabdf172ca27952b21bd57b637f867b0dc20f8426d93ed2bd7247c39355e982fa3d62af3ca8b03454b3e3d2894c8553224449882a90e5207e4967555f8c421e74aaf450d85fe1432af2c56b0a75578e22183f08a1b091c28655e18d8e1b6c14b55c988b2572224dc4a30872126aaefc04500820a3aaeec71d0d49576e238872a8a971e7c2a555d988b2127a882c6ef2209575e05786eb04d957567708e2303123e32ae9c18f1f1911ae1e9846aaba305649c555cf8a42573622a859ea3531bfc8d455cb8cf21ca2ae4c4f909a119263ca8648ab8f30c460f86751851465633d8c2a892b465c36891948907120c24a86dcab8b24c439555c38a4256faae0cf591f0e05fc70d4ddb831606346ed55bf88a6167aadec09b017d56ee22c919eab73040406255b78d821b3c24c50b58e021ca2324c6f3218642d432455b580da239c27755b38f3e15ac3e155b19efa3b340be8f56840310d410055af82b604caad6c057082a00d2ad5c30322c648fca3bc22b041d4a0e2c894772505569e36785b6a2af455c2cf55a182061f32a10d4210f8156763398c2eab3308349f8525b8f6a496aacbc679183956460538099093d561e14a957125dd560e02981a6ab0316440b0834aa30f461c10755738f3a1bec33c8657123a1f02ab6c6e504d9558e01881deaabf1f94290894aa143461c32490a10c9d5576042822b02620d02350c7850d4151460bc85cb28a142d60f290b4a8c7193ca3181eea33f1c7c8cf5557849e465aaa9c4590dde48ac9eb849ea4ff45c4291927f12dd53de04c80c2a60319ec3c186e12806520c163897326020a42a03c2fd280e0454864935b067d501e17e940703e2021411894f6a8131d84a04529b848e4a6aaa7c20d0f6a4ecc1a6867106ae1f02aa6c6710e51552e1279132aa93034c2665545849a08240e855418d6e459a2d8c5b10b6614b4a9fc469006954ae29584670b5d14360f081d086fb14341be5351a6a2520aa93c78317a1548611c86aca8071bf437094830cf6500aa8fc23f2481471e38c93b3041a19c48e35519848a1bc436e550ba11e4ecc21f8418a8571494a15541ba8361ca2a05c02b048e502aa7ed3292905503e17a83a1281d2ee633d8bb8800b013400252e38de64b8a1efc14b07bd018621c8060a4fb109493e4339828e0ce297cc62925f14e8621d93a0a7cf05349f352798f4a49e29bbc62726ed0f6602b83d8a137114c84d54f180fe4e2a9b0c43726c148060899200a9db0514a95540d9266) (ReplayFast.packedGroup 6 0x59d637496ba8e371c6cb3a55d38312574aafcc7eb2bf144163f59104a7f301c49fc56718dda59c232cc7a10cb159ae377966aac931b54b24560b8bba582aa93c7892a4d4bf637492fca7df013c9f752718f0649c2b83c2db2e0d5cb6b3f80fb034d489e9138fb2ae57111c289565f8f5a597ab94d3d7228e59aab93c90b1222253449486bb07195c9627d84caae470e8456446878d0e192ab90c07f0a25438606d90e0a8331bec33c9418ae3f1bfc2708726a83350648fc5373821e4dca1c3c243070d46a637191a8adf31eccb7c571d87a20fca97dd0ab12124beab8dc56f17595c662e1969aae2f1bf439357158dc62ab2883c7eb0c521c6488356718e1e59c2b89d2af03614b9638892e4952f052454b571183163a4a412c16710494bee97d859eae1f07149b4570d8fce1c2c12186bea8731e0ca1c570b8e12515aac3c2452b0d5c2623786beae0f0914148570581b60b6cb81c71f25dd5c062b785eeadff2c4c1d78abaadfb091438982dd057958264948977116a243c291960922cd1d662298758adf719e44b347598eb2167aadfc1672b7d5be620b8564adef1c4437784fb077e1d22b7ac4e10bdd5bbe38596eeade70e8c56656f184e209fc36e56ef8e122b52347c68f0f661c3c2078668ac7f1efc39385672c7d5bae379917f2dd600d2b76c1212bc95bae1f68498add30e9cb73c23f0596575a135c23f059609aa191c12507460c8aaf2c7852bc95b9603f82f087d714241f58498adc710441ed56e18dfa1c245c856dd80a6067a24ac49529054a462288727252212a289cc5250b6e5b7489c56df916e0e3ab6ec45d0b855b6e545813506160e5a6bec51f0ad635f44a6518382f217648c19192adb3492cad68561273a19a2b6bc6790ca95b564a1851722e15b4e37e9170ad9b473c0bd52db8fca1fc44b892db12dd4d263c2851f26910d468938350ac871ed4b2156af8132564ab54c6fd2d1f1e6c3f8566d8766520a450c1d725fa22841925635a4961582a3ac70f0f6a5ac2a26c1d7074e3ada905c79f24154fb62b5851f0f0a23b449093ed0a794d8e1d9870b04864d8a9f6d63521f14b86292931ea4171e1428f856b104647828ddc67b0dc21e6c3c2897312e246ec90789210c6a0c443e051f1929a242c2cc51e38a76482c2cc51bb8cf6187c3cd87e30f0a25cc4b8920f12424fb44a650e981b61c7c86ed19f0db60b027cad12706953b7e17d836706992416a2186cf12091eee12882c4892b25bc855940e87071c34228881886270e0c58a8495182e27fc4fd8785150e04943dd831316960c0ca2691930bba2f745c9851f0ad64b8492843138f760e0c58a8a87024a0c4c24a8c170f3627fc4fd87b906fe0ecc1d1947515d6162c5ee851f0ad643742ee871f01b6118cb0590e121b610ec92782e11dbe4bbc1d847bb87062c545438125092a305c3cd87e30f722fcc2de86b916961fb4181942f157e0e9cb5483bd22c6162c5ee856b1df22a2c9278135237a0d3c1a5808502321d84a0646b98a4204943c282f502ce0e8c3dd859f0d7a1ae4874838c8ebf036c0d3431387062c5424a8c170f361f8c3c287b90ebe2d2c181942f157e2a1c09283a71f2a5a3c2c58bdd0fea147c2b5831312e13e562de90411dd60ef4545924f026a46f4a35834b010a00bc10743139afa0c4a3afc383162a125460b879b0f0a1ee41bf82f51f2a2a1c1d1875f0a4251d45f94f9587062c5417a8495182e1e6c3f187850f72162c5ee851f0ad61d7c6be83a1129a2afc4b89167231a1c2cb578c0c8f2b47c409e438386ce0bec24a8c170f3627fc4fd96c516960e0c1d98aeb22c62f7428f856b0f2a3e5486ecb9324a259b48dd89709f2b118c2ee871f01b6467c86e96cc8f2b147c5438bf302ce166c487897524b647046064383ad8a2d2c543836705f6125460b879b0fc61e143dc91630b162f7428f856b1afa1e54575870b0486459c4b8896f11da24844a690ab21f20e0c1c583a5157e4e9c604867512021ed46064383ac560e0c7ca83c1207d1e563dc82fb06ce458c5ee856b092a202c28f8c170f361e143fa897111da2484aa790f9181a19c433a8c090f2a1bb48f156d18da20a52b67c6ed21855b36a9585b30b5e05dc0b9876f006a5b2e104834cad931df49b784670b6d5b1e17483caad8b4a7c181890107560d9c96592990ec21ed4a338397280e1b248c3834aad871e142bb835b0f855b0637b96bf85b60a4aa9fd52b2a7e16baa3ac7eb22961764b50968f00ae533c21e834b0ef60c141838595010a01e486d81bb034605dc9b795ad08ce54ac208820f0b8651d49f183b1079550fe38487f0a51b4bfc946943ead7b1bc414a56bb8cea4bf232cc7030cb15aa61cb8a8b1dc1586e1d9930e892b1ec4b0d8801092a176cb54915b8606464a24ad61b06061ec43f487b90b7a5aac5438b15024a12542c58bdd0ad6369c77c8017069d1256b0d942f157e2a1cb558b15024a16f45f987e51002303c37285e11726115490f890d0bca577424a8aeb151632648ad56b3a14e519c107561b8f621e14b5985db1002303cb0d96a9ad525ae638a9672ac371ec42ed8b930dfe2a1c5a585d70e36510cb5593bb15d61b3c58a8c0d04865a541d182f50f3a19e40b2838d116622c43f989212c361952b5bc55f299e1592b5ac24307195a2e3ca968b06815ace9218bf31696))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca41de8a22955759142e04a238c52189c1b886a3186630941b38c0b1a361b548578d772646288c1e2910b1b06352466e825f07022aaabe6cc2703ae2b22511cd770daa1b0c14b8a2316ae522c6c1838119b95f2e18d93e6af5705440d79142af3b0ebc0f84b9d8df61bfc5ce54c9a99236d2acbc08301021a9a616c6290c565e72612c629184a19ec3398c2c984b189c3149597184909ee313862d04f65dde11781f0a997532c6da551399fe544c6715601a24e4d9aad6cd170c62362aad5c6d30c4e1b0c31584412643127c1fb531f86320c6c7e7523faaca47de2238518a34f1124bd8519396522a7c0928bd48f2f03a40a581890361102e8cc923f2aba5eac8c9830324b6142cb2491a70f6e47dc3f68797072e56ac1dd95fd033e0374041840b249e5942205c20b24961edc20593208f2f5eac0b8850b2c9248fc10587b7060647dc925931f2b5a5ddc01a93212326496c3cb96010b2a1b3c91851938a161edc18191f7234e48fc0b0919302ea05c499057c98ac20fecb1a51db888e476abd5d23f234e08ac1de96b2ac6b47048bc8658a327469c0ac81610a1648fc11587b7060647dc8cb91932ca2095499055218626304a990c7b7041656b4b1a5193aaae5eac10751558066082c20d479786e2469a285c50b214e0ef48d3450ba85e266caae850b0aaf26241d389aa8a1755748d38371247e1edc28580210456083c9cf8077008a011c1e387970aae198420b864b2cfe1bb42e7880a8aaf1d9c03c807d0ac25ddc2ca450ba34e0f1c1de923f234e08ac499931f06e20084107807700fa0c0c8c987b7215e455436486db0aae595ca9097c90b7a17042859320af93010c02095d513115f1e37a8689270d155e33492ff0aae59faa23c79b0f0a5e249499446a17f4dbc85f57c589f21332be1c7a90b295f0603a80710b1946de388805700a611648db568f88a22512884c79d221158c6384968ea33f115493f50e1a33e5ed487045b1aa56437c2d8468d8d1a58c2ab7c0452add5dce17e9772ab57178c8ba97ab04aa56ac92596f8a8171bd40f1940aaf7f015c2b2525da4ba032a8c2c6f723095ef605f80c50de2026abddc5e3034518fe02b863eaf27116424583d1099d25ae4b588d6ad2b4104715818f1dd552e611094b8a8875a543679442904b0bd441252ab874a4aaa31bc30324b50c864b8889f12e6222490786e904820bd41d0878b03ae4bf413483212f260c9431b84310446488abdcc65b0ab90336036881f11aa20d40668402ac1307e41a555d78ede1df4ba455418f464c3a97dc1891c390e3e291960925f60e3c4b79540ab9b148cae6488d8dc61c04165888d2bad5ede8c6917912bd5ed621d841caf670b1c15d51598f4a4562b20d3ab0fd61b4c2349640ac8b1facb2285b6a52b148494a446588ca036426a52ad82ce4ab223ec2cb235111e623e86af08f15ec631486270d515ebe0b296b4af5b08cc0f857ab8612094c8cb57a9813602f28acc70522b15b6623383daac030c0c3db95ab2e925b6260ac7eb2c0122de3ae8755076622dc8e144af8cb2237c2574bedaf1230542b48becaf4f068c04f81a6af4b4eac022804306815e8e27e94b6aeaf4eac19e80170685557617d9756a35f089caae45498a9246bc20193cd02715c9622c9724af4320045fe579f90022e7aa11c79f07fe1c14a1151c58f3e4712bcec43f08355e6e3838654a5e31bc49785799838e095abcbc3af159149ee3cf927aaf2b447488245778ce20fecb2f41238aee048c2a054398f3653f4a1c54238cea508abc9c26f01d609a2bc8c0f301da09b2bc7c1392a6b54d4428578d88ba437c8b95293a33a4a4abc5d21f0a2e50fabc4c57506255e1e229927e89e7054c07884f2af0b425ca1f528d8b9a4a32bc1c79b2d524ca4a1c5781a7662b92bbfc7a314f14c662b49318aefb04049c0577b91d6245abbcc11105f2470a7a5cf4b1f915dde3b387610b9e1592bbac5eb10155dce1d59436aee315a45f5576f8b865012bb6c3b30fed5dae37e87f6aed319cc4b35767822244f60a5913ca5731c5c10584d10996036495c55a7ace6177cad357658e264412946c7810ece4a32bb1d60b0c1e5012bb0c49d0b855d7e1279598aebb10442b2575b90060c4a93bc79d24ee257abacc71305c61d22babc36722c54eae3b0890097970ecc8ae4bc3a756250a5ddc4552ea12b5e37f870115ad2ee65dd8bcb0cea2f0a5b2cbb916c9308e33c8673184546ee8dd96a8aeab139c86c5753887a1072b5ec2e92d7955fe224957eaea31c2493f574f88c64382ba6c6eb015e426a862c4d921895d2e4b896a8a1971e34865574986de0d3aa57c5cb2451437630596a09293487c0928521295d1f5e12695f888171dfc3eb8594820b1edc2f1871f01b606a40d3810521ba08241029749265e50a42af80a508161df41608949069d5d260af808b087a111c26650dd8bc645842b193af082209449b7410581b61c7c083810521b95d1e015802f02f55d1687c932922e14f06426887d27815d0e04780c8ae830a049ab573f8efe04fc2d3817aae7b110c023805301f64762322c0e30c8a47cca8d510f82ae443ab9dc6710c955ce622c84fb09315cde2b5895b12c62424475881725d257940be85f2ae6b01fc09957338e6a026ab98c10109454aa612792a8ae5f148c91056bb88a61afa1f5c45b07d5) (ReplayFast.packedGroup 6 0x30b4bfa85a5199e06046af945b02fe313c6c38d391b1210cca758cb106d3054c089836926b6480ca5e43698c5218ac2a1854706d23612a75c12119221db43b297dd0fc134e60908c91294a1f643ee9529263a363c9098d4f175200a419b822502a202f4a7594971a71516e6c380f10f72048464885ed035a3624a5287d90fba4c746c792131a9e2ea41868337044a53ac8a04c2dafea36340908c910d961b4c36197f928b633bcbfd8c13153630b46c385ed1b12362ca7c95290b4a112c2e18029199e202c24e81810e9202f46af4c2daff6516c6778d8d2fea5fe454d97f31a9e30b46c585a5199e202c0bf87230e8e313c69c848f146255c46bc808d18de601615193daafe75fec6c58a9b1b1a5fd42d28ccf28b65fcc67757fba8b633bcbfd8d852fea36342ec858b1b125e246c58d8d2fea16946678cb10a8e29945d2817f0bda313c6c397ff891e170abfdd45b19de5fd46c686cb0d865f7ca52843f087636246c78d870bda30143de8749078a353aa2dd7f50b2e3634314862b0bba066c0cc85d9084231bc6678d791962361404a81130782357c1c0816f10b2216c4268837275a15f46c4945b1b0d5fe66c685df2fe930163138629180929263138629149153fea7f90f2afef1d948a257f58b7a362abf9c181077a357abf6c7410d454bae3b6877b25d55ed6247825ca99b014cbf654a78c5218acbda535b8af65e242bf526f8bf23632090c1212939469e11490f5856624ca690c09101d602c2685c3c11abd30b63138629042208941108d8f1a721d1422486a68773256c3df41278c4e18b4bd683af296104863148c2d024e34e41e38cef029604846858869077243d46c74d0b81de06c21dcc1271a72088c1e38cef01de052cbfd803b234e207a093c127300a04860908c2d0312313c99e8d8a824f0484bf988410c4e18b41dc8c4f264a5d046858d5f063e0f0c677814b024e043c65843b99a420ee4bf998091a160f0c677814b27220994c054d2181d260121dcc30d1816342c18f980a82430ee467797f323de333c0908c4f030634841e18d389a4303ac9ad94fa8773333c0908c4f2fe647bc0a593df1a424d6c1dc8d5e8243333c08897fb185a5fcc42094a719de53340a58127061a302c68591a70242086c10f8d3924de363aa53d8072fea348608897f310820614093830d063e302c6854121999e0444bf9884119de53340a58127061a302c685831f1abe04841dcc3b91a710486677814b199e00ec077881f106a0484637951b054635e2090c04102421de43bd862d0c56014c04b811f006930b6bf988710076361cbff8c2d1a425fe4a538d39078e33bc0a597f71af1600e3ee8594afef0854027829f30064982bfac3bb1abd4d6e313862d04b209849ad8d0aa94f6014bfb8c6f294e313c04797f310e230b469097f9009e5ffc6c391ef0076052cbfa81891a1606d4109881f10d220d4c06c0cb09b206caa53c3b90c5a189c9928d0b185a3484bf988711082357c18f94a704b251b404c8ccf02220614093814b300b0f0c67757f7afe621c46168d212ff2210402998091a160f0c677814b300a010404b9177021a5fdc6af831f0316049ac02cc2d1a425fcc43897f93012342c627980530170ee46af5809846a5fcc313862d181607c4992832d061a09646278d5f031e4e44c03c1431961601613294a6aff3361c313862d01e6039c0768d3918de313cbfb93252ff2357c6858259294d30b6bff8d87045624cc61680f301ce34e41598c6eafff108cc024c2d985a32c40a197fb007646cc4278b7e985b08ac499829b0c4e18b4bff8851109e226c41b98071a720acc6379743019e313c25284a7264a36146858c2d043e363ac03c22b12660a6c31386290c5a086c1118d0b1b1e54440f886a304b21c8c16a57f390965ffa8d3c6290c56108cc0297f3234e363c2158d85083612dc6c651a784721f7c8d357f388461db43bd87730c521d946c4842915225fcac02c6270c52361c21992131b121f7caad58038c4e18a439187251b1e1f6c35158018eda1dec1aa57ff96fe32c2bfec04f0432206abfdc04d19614d763bd876504f60cfc9ae57f9812e51b2bfbc09701795fd613d90af1abe09640c680b0afe70f646c257f181de5c4eb8982d2afdf038c0778c68a3bb19d43398c309af7189c314880710121a8a676cd7b19d90bae17580550d961b548ee82eb8ef60baabf6c0430c5a18ac04f811500695fae0c48c42afd321940d857e796525f9654f83a316ad5c8e5ab972316515f8e6558cc10ca632ca515d21d14555f86bf08cf0a6734ce421b84351b354ce699c8daca943189c31594a0afc333843298cfeafbf18a4315841d0baa106a175d7db2aad079e36186d52a021b2c04582eb26be079c14854ada95a320abeec32f293552fea5f8cfeafb705c40ba9176a4df189c314844924dd48765ab83a5153d454e90e818902fe3202857c6270c5a5dda612cce304be33a2511d49d077a52741b38b291816288c36a862722a642bc61251538daa1b0c8a957d98106142405f4d65989a357c23a8d64afaf3104671826119bd5f560f8832d05295f4e116820ea43b487464157d188965ec2612cc2516ad5f3e10e82211a05079e02286d50d860a540f3810301150fce24583f2a97f52fc66f57cda9de33a2aced59d184d3096be68ac907423422511d49d06ce)) (q (ReplayFast.packedGroup 6 0x2bec92788590ba60cbc0d98c6199ae06046b641b38d862164a6e812107e62e5499c85d329661b2c6c5874918c235fc36586c302420fcc3a494dd0ba606cc6638d011b1a55c49eb846d05ba4f2c25292091b3936366328d8d18cd331e8d3952d18bd318666e8cd5198a054c01e821f1b1a331c8d38c61009647f26c6c03d1b1d362e5ca8d8b1b1a33726c7c04f23f9362e09083f3172a174ca598d8b1b1b1e4c5444d8b82420fcc6c5485982420fcc5ca85d329661db43b287e11b1e3e8c6c6812107e61b2c3bd86270d8618b43b288589f47363c5ca812107e61b2c3bd86270d8618b43b28fa310b31d24992885906793e8e2e9812107e62e5466b81811b3a36d46b683bf162d216605e802910b1363e57d924e9b1b537c5448d8b8ba604843148cc1163a48042a1914695f72bec09048a18f1622826c4d2af05a5361e3de90389b0b03bc0748c469aff054c0a28cb6980b29cc6ca41b38096174c0908629180a06cc14d886510d620c49a184a50cb633948d9803d1a2215f46864ce5842224cc6804c05ac32546a5dac0f12a2d2ece5da867517652c7666e8da3198257d46d68d7f1b312c5e3b687650fc2301ca648c308ba74bac2e948c38c522c5c46191dd0cf62c7254bc113152d2e565ca81208ba7174c09086270c56318cad28b9919fe301466f821f007a33cc21a8ce5278e33d46a78ce301e636149ca8ca69b0b5334661882b19ee189c3158bab07ee310423680912989353e1e2949c99cb33fc67984351906353c62080ed1b0a361c0a6814f19ca5cf467a4d87980a337c8d38ce1009e33fc10f803d008e189c315881b23de361c6618d792b51361e8d38ce100a618b4315809f006a329c08693ee9b0b33cc6a78c4101da320c67f8435180a337c10f803d0d961b543618ce32a261d24beb8293132e329c0a191ea9af311b41fb4d5fa34e60026a7d571092633da602ccff180a33941128b9919e610d43b686270c5a18ac3b293c719ea1f840aa87bd1a9e4d74992827b215e53346208ce904b20fdc9e78cc301da11b4678818700a243da6a7c6cb0d86544c3a48c30980b33fc5cc8cf30c4e18b41188c0b29ba07c4186832d19064f1c67a814f19ee30142499570980b00ec6748259086a1b543618c41052a03b40c793912ffa43d46704b1f847244aa52ac62d0c56014c04b80350ef21dec0cb811e918718a458f8b168cbb301460945d38242230c2e98a55024252a42208629094a196c31586272b4a34e49e3876d0eca1f5432e8a889a73368c2538d989a17050c9b94cb1811e4f6a52ac629094a196c67884a714a9174e46185d302422e6409086270c56569406386cb0da632442678d990c4e18a452e8a5b0ce619d452f880514c1174e46180c702421b2c36986270c520fec2e98a55172a2e642678da314ba296c33987d514bd313e44088388c03189c314860094ab2e6467946018e8a48922e9c3fb1186031c36586d309ae133c2e98121278e33d41fd876d0ef2329c2b0854714ad174e36983fb0d96031c26b84cf1186048452a8d0b1b6232c452b860115f61b4c3bc85590ba629cc2218c4e8c03295c6d886d30ef215642f4860114e5342e2498b951486184c26b8a590faa139c52f4a55918604841fd86d30d96031c26b84cf07f61db43bc86270c564f1c2b08a57291a29cc2fd83f714aa2964236856926f63152539cda70a8e32e2461c12111864bac5398cf719df189c3158baa94e7330c02580c70eda1b2c36986270c561d94620803922a603840c393c719ee33a467a94a119225f747d18cf3099e33c41fb95a519ca1f84253846d19fe05543de8a72999f177c2de4cb1a78e1db43bc85609923189c9e747d58d961b0c3ea4c4f8b261ffc2f443f38c4e18ac22083f29187230c6278121185a36c2627c121189e56aca544c4f818e048436586d30c525284268865b189e31be6d084a71b2d313e09093c70c52196c3bc876d0ab652345c64c2d8c4e18ac04c849325764e125ccc4412951230e0cc88c2972b189c31595a4918733dc2d288c294e7189c3148b99172a19cc33b91de918717e42de485b822a2166a54808702610da631581210c4e0fda19cd379016104866c5926f024105be3b6877900ae15820b5c05325b104866c68121192218a431597f50b2e05bc6c585a5199e0ce4677815706d217740cd842118de32c46c28095022605ac42c885b109a20dc9d6857d1b12361c226c4470b190da66c685d92fe90ce665883391b12054c6c697f51b161694667816f0b2e17641b497df1b0a151c539936b0bda02340488d871462313a1b4c339185a0da422497f686d3108c19c8d891b1a5fd46c585a5199e18a43158d870bda0da42ee842108990ce66c697f5024232440ad85d90b1a04846488cb1263a0c34a94810d185a1ee42258d8f06721f746a74339844a0ce242bc747279105be6c5816f185a5fd46c6812119221db43b285a5199e215ca9493e519de06040bf8d5f189e123c081926722021f8242bcd8d2fea1694667816f005228c4627817f030e342c677416fafea165c6c68121192218a43158d871a7233bc46185a5199e53ac07f85dd03361764658842118de35e40898d85012a15f441a8833109a215c9d6816f1b120e049f2931d1abe00a41d790f2a9d7230ca2dc6d30d865d82461c121192234e467797f50da6230a69ccd8b1b1a) (q (ReplayFast.packedGroup 6 0x113213dc169188209ec61c80e5188e0e761e1949c84f705a4620819b18b105a603380b701d2038c13d816929ca30e41b491a718b6311418a8c51079a194c61e85d3187e044c1ce83f3080a4f34a5e43f3862a31442a1854718b231542fe844727f50e760b480e9187a019ca7280e3187209ec8d38c4506d2316c18a8c510ca60fcc05b83cd00a6037c61d83f70a8e3154223839c8ba7067462c43f7905a25521f9c0b70c4e18a40228a010c62310a0b4c16904f6357c5da41698c5a09ec313932501c602dc1b4816918fa319431883f307ee174c02a8c7518e206ac05b8c5f28fe3174a45819e8ba7038c0b483f707e631c405b827b06d231f43168627264a31943188c670ca60f1463a8c7d0eda189c31487650fc231ac3de8c1887ef038c0b483f318e202dc13d836918fa18b4313932518ca18c402080df0c52111c1fb8c670ca6280c1ce41c383860194a9943f780aa0e721f9c0e302d213d425b8c7a873b4764a4e4315897213d20b4c169267a06746d8416980a6010404b917704f6469c1b4862d0c4e4c9402c80df0ef60c541f980dd05360e741fb84f5021a02dc36987790c5232946548cab19665f8c51881c3079a4f845a885b502d221ea27ac6290c563f8a1fbc27b062a0da466043f380a6010404b9177021a09ec1b4862d0c4e4c9425284bd09720fca0b4c0b7007e189c31481c30c62203c0b48bf487e71dec3b2876d0ef2591413d91a700b202dc01f86d50c4e18a46948d1919b6365c6dc81c3079a18c432994c117ea233c407919702d22d321b4c4490c010c5613d809700a601048bb862d0c4e4c940868a3106290d861e68400862b09ec8d3806300ca037c68b8d2703860c5406e829b03f707ec09c4315897a36c213dc0ef01e25fbc6c28d3d012e28c46a141b98c4e18a4bf641b38c4e18b4108821b03e6345a090c42b236502de09093c70242189c31595a50ba6189c314862d293a02dc1088315036636b40dc8223043e08646a08d25264a09ec1f9820e836704840d986270c562eac05b836104320c54a4e8121036652842e983f71a4617b41b443f78ba60c5405b8361043e5274108822309ea09ec03283f684f734ac13d97eb190913d636a86270d8618b468197d518150fde314862d041e0a6c8d383f3190a310c6548c652e8643045bf43f38c4e18b40f8827b2a224bc4544436980d2019410886270c5a321c6228d01181607c4186825903120da21b0c315016e01a40328211293a04840d994a10ba6189c31694db19460d8460581f1061a0cb412c8d770316312462d8369a72255d21b0c0650ba604846808ce51a360a6c10d8d491982469c5bf8c7d109e191441b8cdd2e8630b462d4315816e527409081b32942174c313862b175653740ac93cf271606e418a94db18b6216c58e4315a9ba019410f8361188621646548cc50bda05fc90041b99b5a087c68a40b7a93a04840d994a12672174c313862b09ea366c05b8bab02b231549c58314816f13d458b8d93016e174c09081b32942366c0788dad0c4e18aca848c9700764edc43483f7092606e462a40b78242189c9e78c4909ea31542e98121036652846cd9339295202dc18accd5062a32da05bc1210366528499c84f518923154a4e835707e62ea41b4846d0ba6366c07886270c5a021c044938b2a12534440d818923de02dc12c81f11a2a09941de94ee89eb04840d994a10ba6331c2e984f5024206cca509339162e2ea464881530c4e18ac5ca803b103647bc1fb8121036652842e985ed29a6054c236849318a6062453b81b5033a31ca5cac5d309ea17b4a4e81210366528499c8b171752054c1ab86270c5653445d5815907ee2e541f98c5308da206c8f78cd289eb0484313862b1af204840d994a10ba6331c0d9812129424ce4a4e8c91162e32d45d485d302a60d5c6a88cef07e6343440d806d23de239c66984f51926574466844f5a94232040ac8b95271613d439283c51991320664a8c81094e31740ce8ca09a1b2ea42e9815306ae0fcc03688e71a1933be67781209aa306cc09094a1267252746488b171752174c0a986270c5600ec036881f11ce21a40dc8bab1a1b0484a508c5309ea1c941e28c468373174c0c481b8996b2ea42e9815306ae0484a5086270c5652a41fb8087092653941f9881b00da47bc47384ef1b22314c6698b95031202cc87685471969334e0bf958487e700ec01e803907e630ea5ccc17d1731331e06f8bb529ca025c9c24c918242189c9e785d3024206cca508da301e2536c0a993391b3201446248c5b0072216c8fe4c49824233bc0d94b998222541a42dc5d3024206240bf8ca310b633725cacc952716334a58bcc91024129de2e98189024206cca5080e92a2a29dc6488d9094ef024401c86270c564edc4158d79016506ce0908b99036520a641480b694eb08e484a4a738d961b54314862d0456083c8888109250d2166a6e8d0d0a8e32a21f9cc4329ba31220d9c1210c4e18ac36181b30da64c821b0c225043e3544a6e8d108367174c09083f3036603c46ce41b3972a36d442c862702421de40d993cf0ba654241f98b95267252cc3b68da71936365401d80510ac229cc313862914ee0d8453a4859824206cc5ca83f30ba636d442c8afb99ae05f464d43618cee19d41b048599b3a1b2c3618c9b031635b4ba08749077a2c5a0d9cafb2716) (ReplayFast.packedGroup 6 0x2c7a280490876186479e80b11381012605186f50de21bdc0258e551e725c7479a80491e7a03f40ec40499e72013c78c80a30de21bd40058f450dee00246f080b108ea2702004c0070146012c72a804f1e323ce49e584b91e7a002437b828b0de21bd478a800b1e8a02c41398a04801708b421f86610d4d002602593d71ca9001e0258e55000e378407b800a800f001c12c84b1009639540278f1905663c7c051800d0012016c02f805d04c23c54a379127061a0cb419b862f0c863c8c74a8f35221a4f9c45280af2501002e003825900964d4c72a40078962028c0258e55000e378407b8097051a130406040078962012c72a804f1e320acc78f829b0146002c003805900b601741699425112e2254453887323de02d40248e9503123c441dd8f23221a4fd41868f15051251ba024cf390c3211b40278f19040a0834104804b1caa012402186451e7a03f425c808b0a26106c20f8585005a2082322c61908da11d49b88f348c3310ec21c8f3d08ea3cd2258c04f1e32012c72a82b31e3e0a6c003805d1e5218642588f110c8a3784a128187032e3c12322c04f1e32012c72a82b31e3e1864ab884c1809e3c6410695dd0146014437b899d2c6a2652258c04f1e32012c72a82b31e3e186425884c08c33028c0258e55009e3c6412c825f04c63c546f091270de64c42260c04b1caa013c78c82b31e3e0a6c02c805b00ba5c4a258c0a3009639540c68de11e82125cab842ad9b1206da139c63101ab3cd421c971c8147012c72a804f1e323ce465f8cbd0146020c13982b70572035430c86dc84e7028c040804f1e323ce415681cb04e6199c10742ad9e5e012c72a80a301fa3cf407d80810106013c78c8f39197e32f4aa19155041e1994330912927763d143a483d70162268420c8a170766102c4d742738096395405180fb1e3e3cbc07e8f3d01ee3784040804f1e323ce465e86d10db6072c352820f0cc23d143a480b11342285c1d98901135e44644cb946f04c23c52051c04b1caa013c78c8f39009232fc65e8273014612e426095431e7a072c20784b10cc2105c7a28645016220b442c89a112fe278495c808b0f460ab44d7946b02e205740d14859905a013c78c8f39197e012c72a8cbd04e6028caa184b10826198426384b90e923cbc0278f191e72199c0258e5501420f14024834f28d64dbc4bc83b312f920b679c804b1caa32fc0278f1904e6028c2588cbd2a86072c32294850826199c20780a10092260c045936f2e9102c605887251e3d19160278f19040e12c679c804f1e3209cc65f804b1caa028c65e95430396131c25c8f3d00a2083c114822d290a3c7c3a48f450e4a2824b1a8a16881f0224206820e81470374016802b0142028c8949623083509ce0258e55009e3c6479c8cbf197a0adc15982b92a863c7c36e953b1e8a09cc2078749276612c2207cf3907ae113c4e58619081e542c84644af82e20c2caab440f8096013c028840f2cba282450b8705095d1866a9d93b3248909ce0258e551e721c8c3928f3d087612e428c860f1e8102c6391804b1caa013c78c8f39197e32f407d822905660bc4058861922421c8c0278f190452012c72a80fb05660bc465e8cbf1e7202c430c82731e5202843228f150092199433382b1120254f41e28f23069e0c5c4bd936e81631c8c0278f1900963954159822901f60bc405883c51e450a0e21d81d989721452058c2851bc20a0c794804b1caa0964003805900ba0764439882b016206341e48f108c8b09c413f861883b3013c78c8f39001632fc65e82590c8a1864139827103b1191612c828304fe07667948f15062e076230cc2b32a865a9c33282b08c0f02040428a6b21e5180698e93ab0665174e0428089249e04c49d59562873b0514a48436986363b9200ac169002a4bac6534015a93a0f1c00a427b9a86039463b401582d2005467980e701e6318c6af8ce2802b005413d8169267a33da13dc01504f605ac0cf4315896e13d213dc27b02d200540148a3119ed09ee0b48cc3022600543bc877b0c4e18b467980e701e6318c671816b27ae4c9408f825904f605a466f91a719c2018c186932727ba21ba13dd49b293905ae020862d0c5605aa00ac27b002a03ac0708c6902d2338c0cd8d46802b527413d80e102d200548d383c318c50056a4e839d06d20c542bd94a702d2018c0338065016e174c1e18cf519c25f8467883cd0a8e1014ad188d3002a54ca2e9d49d02d20f0c653457b8eda1de42e98560873b0e7413d431584f60c541cec0ed02d233cc07583c91a790c562bd827b01d6038406f84470c020e7463483150c0e1464402876d0ef24ef40cd85648c0f0e7413d80eb01c231a418a860102be111c2bd876d0ef212f42b2858c873b0e74300c4470af609ec07580e102d2037c6318ce30c0212f43a385188c0305a467e457b84f605a42bd86010c2e182467b460181da05a430c8cf28af709ec07681690eda1de42bd85610abe173427a860719e515ee13d81690c02191441688590af6329c3088cb890b333d43088da6905b02dc1ee86d30d86183c250457b8bd603ac070816900c6019c05b86270c52186c6318ce319e20da48d383cd0a8e5f842028b6b17be23341f088fb0af5191613d80ed02d233cc6ce85fb1b41180613d80e101da18a431594a7084231cc2628da08ba710ec54843f382be)))) (q (q (ReplayFast.packedGroup 6 0x385a01bc0430082011401b828f1c16266c1d2855713664eac864403780820ef4704831b00b626aa011c02114261ab402180410046374401b89b3014626ac2ab83171336373c1e295de806f010402183b31ba5008e0218041077e37346e982cb0766266c1d689b280431ab400f80430082008403d87390046016c4d58989006e09840eb8a0700ba275c10781251b960a7c6e9403780b21ab401b805b1356201450d879b016226cc4c4807900860104022807d10120f044fd83b70a1615bc2c98ebf1c0a06247b8467d824a275a02cc805006e008c39c8079008201f450d805904c220244eb85952f12388202cc6ad006e016c4d58a1b0f3602c44d98079008a01f440489fb076e142c2b785931f9900de39c839f006e0162011c023073e19f402cc059135519f60118739006f0c342ab40238d5a1c8c385801f00420114023807b00b626ac01b8023140e286c376805d0c961e6c3c3864f041e19c43b0876901620d341ab87c112b2425c239d171076d02c617a9362806f016c4d586ad0e7208fc38587e30dd2075c92080b1110e232c85292fd086211cc4c08043008200dc0228805077a0f041df8a1b1f723dac75a8dff0cfa0d6c0748189236911ce2278041008a011c7dd8e010e8e1cf4239849d13891ce639c8041008a25444cd473993361ce44028a1a8e7301040228737129e26ca39bc79b073e1ab49b182f5075e26aa38dc5a902f51ab600f89a486d30c5c1b4468d808a011cb0846878082011412483ad28bd199e09295e489631c3c346405d8dda0172051c043008a4eac1d590c880bb01140238686803f017400f8179237a017200fc05d0962266c96589ab0146281c0eb89d7003e010c0228989024a3b04332c8070b79028e00f87910cca271402e84b113364b2c4d589d7008601044c48125015e375c40385c280bb275c00f804300820114023807b00fa483402e89ab13120494333899b048a485c14596ad2d7e284c50386a70dee028c4e283e11de1199e4c489ab008601040228259076251346e88a07015e1e444e28665808a011c379864e8c8f1bf439443b793d2102c4d9428b808a011c1db40a38ce219cc145405d803e48344d5839f214e26cc1d0805d1335008e0238a070c8e284a00fc01f0cca010402289c513360914b60401f943619944e28023003e25c4333401f93ae286c33289c500b626ac011879b0f0a0114023807b00fa232c490801f05e6553c5069675140e028c379864b10121ab200fc9d71436016c4d58665138a007c4d989210e362624092839f113e093c011879b0f0a01ec03e832503ae0c0c50386672a9e189c051896f141a1c4c882955f13e11c6e4eb8a1b0cca271400f90a71365007e02d89ab00461e6c3c282590fc6010c020801f06fe09041d082f50cce25c44b790ab071a05944c483b128ca049435c894d1dc627c428f85d913d11ab633891f913f5199e02080472d5258c4509966b139d199650d89d70cca15ac4f485670cce5a844f846679436275c33380232132243c4ba96a90d59199633389d714361e1433280230f360114023921714265aa4bc18971140e248437a973b0f7d1ab650992170ccb19944cd466780f201f450d89d708da010433385952f121a962e18e388ccf286c4eb80430082011c333856b13d21a946ec85331c611a960118a1b0f36275c2e685c5139e27c4384917c8ccf199c03c804100fa38fc71c85cf0b21199e020860b0bf238ea332c0af13111916503867b1425190e02692588c77428c30cd0b72c61166617191648983187c8fa44b1875a0172244cf6d063e3e02011c0230ffe287a1ddceaf2c763d3a1dbc7912561008e0118a1e86733744754817f1d3909ce0a88ed4804709cc011871d003e0074b39817a8513036c99f93ae8047286c4008a1313ae5d6c4eb80770082008c023807b00fa17ac144890b06721aac35695dd211e1c6c88189f10a4242642cc89c5089e58f219cc9d70512246403c807d0bd616542ba83390cf63d940208e3d0122010c77e8183008e41c414d90650bde562441788bb076d0ce6022804727660ce436f864b140d0ce603d807d141a281c3ce94190146139c4e2428993ae2484144832d8f3a19e48fc42898aea1e14144867105174ecc50642898f8a0d5c5068283841a0d2a139ca1f214e0c0c3d881d9877a0d3a06ac08f01c20ce4ba140b18c3e206444192408147011402386f32cae192c3c886aa80bf1edc9d582fb1829017616d95de80b70bec1b397a480b34eac17d9690809301543be876f06a900261e6806d11aa4e342004007809e012c79c8f191caa028c00380091bc2012402c86ef0de6449c0058f151e8a016c78f8261132e264c05886311e7a122479a405b81f65a9202cc0a31e72016437680d500b63cf40278f190092028c02c86ed224e3c540048de108ea26444df82610c623c7c39c8f4480b7013c78c80490146016437691271e2a00246f08f3908761cfc39b971d1e3e3d1479a82610c62264a02cc04b1caa3ce402c8f3d01fa0a0a02cc0591e8a02c402d405980b201240048de1000e028c0258e55009e3c6411686390c763cd478a84751322098478f80fb05e1016e02480091bc2265c4e080af1309016602480091bc2013c78c8f39224e002c78a8f45016228144e086310c325c7479a404980123784051804f1e323ce437b86f10dea) (ReplayFast.packedGroup 6 0xb824f8c01d249127a600e921093c300748e649d7803a42a24e7c01d2125272e00e918e938b00748bf49c1803a45da4dfc01d1bd126f600e90fe806b007401a408b803a022a1bdc01d06f526ee38588a09373098c12f8e02936700743bb830b061209249724105803a04124d7c7090f461fc485b90c4935709f41b3946e934b007422391c89343051c09c45d38112122caa881e907f107ae2e98085011204c4927803103d60fd24cfc5eb288d13ce21984f2933b1f9494a467d843619f21cec11307390e3e3d1838e82471e1409146e78dce58e24cdc7832845265e37e974491431e8c5e146e98dd222824cad3ab235d264e53680b680fb136c03e49918fda4aa245bc70b116d14de3c28536931f1164bd143238f1a0c8a396c1110e590d86212836093131774ba749858a4e5b8a4c1c6fd15ad2606070974287d71bbc1f5497f860e59424bed3ab256925ee9d58ff8867b4eac19e4343a7560d0a19fd3ab067d001e026800685bf0b7c10282ba92f305a4a824957a75649c24a7d3ab280d237ea54911486470bd419148d38f1a4c3235cc7e50d712346363969c919f1e6c9a848cb807e49f244ec3d127412256371960c911f0074225823723d921ce110949690df21bc33083d890df4eaca9c485b84fa4d5a1dbc475076d216638e92ee90af1e3498d482f8d821b1c267482d9bf23ea423a8f9e9043054c0a887c28f8b015c29292a28ee30f1c1a54739a452513c22e942b250a474421d843d2236128c30e86f70fa51cde26484c30db91cb60c294e886834eac1a0470d8b9e4582356c01d26de158a346c01d227e4682343c01d2afd19f613094c50022076a009c83711a2032c0098400866308c4198944927a11916216803f01e2054440d437386e64d62300c7b70ac1155e1ff934c8a83020c04086aa8a731e7c37f83ff0cf2195446f84a88a2b0d2c979834e8a17036c38f927288e71e6c3d08bf888e3111c42b43b781d2334a1c1c42d086a41aa1b1c03b0072371a152c15b0c01028e37f893111c2136c948407d88a21bfc254407b86c64c5409e407985460a847f540779ce239ac14f8e7c80bb1b9411f82cb04d1016e0b3838c80b300b4018817a808f05240a3902e808b1bdc12580b90525010e00e87710efa5efcb7180348083052409d402189ce136c599401f8a821d3c29c401d80b6017450980590ffe286c051807700fa008402e8059100614643ff801d003e01e4022804700f6010c02086710cf60a944cf89bb137a1384325859513721bd4bc482f1131e0b2c80742a580b2200c3ff80a30086010433d86710d1a281a021c07700fa008402e8519003e01e402286e5134a27ec4cd84e10086275c2ca97891fad010600e89c513561e1c051807700fa008402e805910061464020804727d627ecb8f893f12424714b3389e8814700844e7401d8042273c35682a500b2017400e84db09b2200c4fa401d803a0b2c051401d8dd608fc03b805d003e01ec00e82f10e1a114403e802108da145469f8d3b126a24f43958a12854b266c00ec05d142601dc03e805d004211b428a801d003e037402284db0086343c6898e691faa1b8c15182a523520e0c49d4043803a01dc00f802101ba26ac0218041008a0edc7248471051e3b741e283171da511c61df8ee705463b2a1dbc9ab063e0c6c1db9021008238641e0898903123e0a1dbc041008a0ef41e2828e86d31b6c24e428b8596547a010c021290a287a051ca1300bb200402cc021143d00de0c4817d1bc9008e1b49027063e3b62010c05b13560a2c0118021003e01dc022807b006e266c17883b70aae3eea01bc03714360a2c0108a130d5a1c2c0208045008e01740519483140e25cc37a89310c9619c4394872d0dc6135ca1789c51366127439b95e0806f0a2c010801f00ee0104022807b08e20bc402c86ad00ee008400f807b08e20bc402e8a13285e00dc4d94059873e578402c44718516008c02180451d6a0edc7dd831906e23ee21dbc041008a37fc0218eb5078248547b5428b8046008450986ad0e160b1c165899b2bbe0e7c1d6898913660ecc12182f501621d5c3a5889d0cfa0c92011c02114261ab400f807700860104022804700f6008c16382f1077e0f14af0833b1356016450d879b0f0e028c50386f50c965404338824913660ecc058831726a1028ea01805d876650bc4d940598042284c356870b0082011c403828b13f6281c02c86e112761cac26b84e7138a1bdc24e40238042284c35680230596266caef83af073e0eb44d589b3076600de4ab892912ee5daa011c0230042284c356870b0fde00dc50d880b00ba24ec84b9483076611ca02ec0a30f36008450986ad0e161f8c02280470e521cac33886450d1a192c02e89c50dea11d4238899b1a6e4b32051c02114261b8c37289c51336577c34387371365017602e89d70f02256447487290e5619c433c868d141a271423a91a9139e14dc94689e8806f008450986ad0e16201c02c893b006e281c3c8805d808a011cb2b864d0dbe553202cc02114261ab43859097111e5b4c1db8371076658248ae40378dc2275c4fd8079008e01f4394872b0ce219cc31884e1141a273c97f89e90b1a15a480540239312008450986ad008601040228023006e0efc1e2833b13560c7c18d8e14806f010401b82cb1336577c1d683af077a26cc4d583b30636)) (q (ReplayFast.packedGroup 6 0x7141a14deb86f2202a065c0cb10625fa26f4c14502a63a426f2c62d0d861dec96e83408243014409048a9886e22a26f0c29f0546390a6e8c1030a352e560898b9497330f4401a48c78dde5ce2421c6f507c71e44861400d82964f4c5cc8843001a231c1f14dcb8eee1dac1a74dc78bd61fac2de8db29b5b057cac543c387860cf4992827d005655ea6d1c7eb0b79342e18c8d0a9b430f1c8b14267885a099a1b0c54306c115f636186d309390d86253857d27e60d82059c0ed1022207c418882b2af213640594d979b2e3fcc10d8fc49b2f08741108fbc9b27364c6cb8223042a3fa26cbcd931fc208647fa4d93842e08941108fe69b1f3dd410b8f869b1b0c6418f8fc0962306c48f980c8819b012c2538427019922e631f844b2515101e2a393ad279a101a452c21d29da228c452884910e2543409c484595ea2c441d98aca87530614b0b8381108a22e41d44d8b828654d45bf4d89a5a200d24cfc521133d257619c818d12b936163d985609aff06140c38dc6867337cc19c4011854200426bcc0810a29241e2b789072e5d357e35992da9aa305ecb6c80349a8f148c935972e98eb31d4b184d418f1a4c2a343d3ab0c521ed49cd415d82ba041c3434d3fad2e27ea194d3ab065107be0e381ee952f044c2198a972f1230fa69ec225007605349db4d3b829e054c0aa8ea69a6f1b4c36584ce9a53124c9c04d2582061104ac64d2388924db268cc42d2c2a13ba689c1c5056a01542228641224e5bc44e295609a1f057c2c64c3b8bde30ec2f946198c325bd2686c0852dc9340626d974c99eb5b4c96f931899e315a486c96d299cb15a4baa96d2907b339441e494382ce0e348e5894299df3a7c7a681891bd53396478885699c304940eb8ec099b73e5c775817d1ebd33567ec831b2059223611f84e71119334e0cf81a301b617a2668c4e72e9933260c1817f1d55331e0dd8162998b03ec0454cbfaf4e05ea65ec4590e2e133a65bc055069532d6a2a81a9034603e40454cb38ce25042654c055045a022a653c37122c532862cd896f238121ce0a8887298d31e2486395c2937326e46504503831e063475844ff8a0613fc04548f991f237d47c5818f1d5523e647c818b18d1296627384d914bd291e5428a4709b62962652ce251dc606247c7426584ca2cbe3188ac0945f13845174b2b81060224178402180422cbc5a4402180422cb42708b2a99433f2c1308e1e992f059cb6a4c9587ba007a649c21b23d532460b38ad2990f10948f54c85804a559c0bd4bab811202142c6459ba15624240b3859d0b361af45d54c818e2251ca63ac975102e434a639c3a3016125263c68948963b3f2480f831b1db523e697d8eda8e9f49e433c874f11f1119e2338b1c98e3177453b4c6baeae4eac042823106660cfa2a2c67325f90e5e3cf915f12424bd432a85450f7d0c2e1858171072d31a6755818d1ba5319e3f2915698cb15442c54c6382f2273a62fc23f11193176ae2897298b7021c95b4c59846608e41a04c55a1c21b6c4e58209275d0b1617a84c0841b08341624c53896e17a2449c25f01ca086c15182d321e2224a1cec0e902fe0e7211ac23504620a3a628c1112f95312624583f0988b1b8c49895db0d7d30fe0a4857f2406010261ec5250baa5be229cc4db0a7130ee07887c30f7e208495046b38d6a1acc8f844858d8e1b3c242809b2b252b8631387910efd2b4e94787f492371bd49c341fb85f60cf2008c215278220d4064800f002207ea3fbc15b2b150b1638b933b0826036c162825114da496a3fac9750fea25d43fb8ad312ea4c1cbb5891b1862463461493b3041a1f6c1a54ad392ea4634bb5891b18521c2438587a315c22b4c2f18416987310ec25c8ffc923720144ba9307123530b60b392aa87131d741c4491b8fea1e8c8c6891b0fee1c2c6158beb15e2466c5d04c1981a606fc0d341e583ca461a5fcc2272c3d2fd6ba490db01b229b25efd7a714d9286628294b694234304abc40c181360302232c4490a35105e3da87172c4e462c20b820b08ca27d42b247bba11e083438c925b082a29b406b87ba933306fc0dd808a91af451c267488b859642d2443c7e52d75217e06180c500524c0a227c7c905490c9650c8d351416235c22783af073e00e401e803b13f2261c4d889a905ea221c0c9885f113e0c943c689d4910f0594443816713ce50c44f7488785ea1f9c31087a513aa206642b878d17bd113e1cf8621007200f401f803b13f2261c4d889990fce09044028a110df61b9413788871106222c476881910c6113c0c9816502ce27bc8b989d513ce15a400f48d794161ffc40289c313f2287450884792866235a5efc51f2c0509ae372826a88f300e401f84789787259c8bc92509433201c50c4bb582020bc223cc4e708f12eae3ae838c84d700e401e826a972b051c4d0931522192dae077839c94e705240a78e92803b00745394b4d803a476a175c01d05d52cce00e97da94ab007452a4b1d803a590231fc01d0c7d2c5e00e90be8b6300742d84ad7803a5e32548c01d2dd529de00e945294db00749b74a6b803a437a518c01d2a7d287e00e918294370074b644a17803a583a509c01d2bdd283600e945094130074b244649803a19221bec01d06f9281e00e9112940b00748ec4a03803a43aa500c01d292527ee00e932e93eb007492542e1803a) (q (ReplayFast.packedGroup 6 0x3b847c6817d1eb53f9e80190570e4a412a7f2c151028a3c827f1cf671dfe05f47d94fe1a1a24a748cb4dbf81c603a46df4fdfae4621145a183b307422a82417c459105e12627eccfd9209206047b04fd99ed2060482a872520013da67ab87251ed13f5e65b89e891af32f446b4fd5a6ae3aca760cee11dae0c5c7604fcd82963b5a7e5c22f28de4a244934fc78fa2202a7dfcfbf1f513f0e3d180b09f8337f475587251a723efe77a81891c6d36de76395a09b1332ec6db957d1aad246e6c4807883d307a448d4fbb8dc21b945604fb9825e0d3a7d1cd451a860a927c9c30b28f204ca513ca2715813e46868929d0731235e22c8ab311ae128a58ccb1916f53e0e08a817a9ef3530c9f2464f83c6193a79bcb4b07462c5276ed31f1b153aae79b8fb49c0b1b8c5284dc19c0a37026f3d0e523ed373e6f3817f02fa373a73eceab1db907be0f786dc9b2302dc8fe8e7d084a36426dec0ed01e6039c6de430982ea0c2401a4f77a0923d1e0c58ef49bdf37bc7c94ec78dee09e436e4037806e3d1a75ac45926e93aae7558ec7062e3ad24f8c7650ef61de44f84e0581de38127bac183030a388a721c6f7048e0a4a70fce431c3d3dc618d8d8a802303940084f3589b6298a799cf351e663e32773c02d2ea53a9611892889c5301d4038859298fb08848da4281850256e21ddc4470a35099e7c38f7d0442099a153cc7d077501e67b08ef502fa3ea203bc07900ee0a9c8044e0b85660d2a6f7ce2903123b9a6e6cdef1c1637340c68ec89bdf3ddc6f7818f1d49289e3398a268023051c0084e0b8312062c70543698d920da27b7d3c71ed52c6e251802d08be2c6a054c45f01513db6151905e9e6b3cd4711817f1eb53cd60c08f349e6f3c040c48e409bfb3db47be4ddb9bb637f2713c04d1e6d00de713803702fe3732783cf071c953db670881891d993dae36186d30931394636186d309413626ad887251ca128cea33830b1b1128be5178a329ecb3ea4824818d1c6d3d7e5ca9000854f0a9c7f24f4d85f60cfa7a2c2470b6127063bd877913813d0e12389be9e7306147a74f0b940e0cfa772c7ff1006162a765d3b109a13aae76e831f06323ee2704c04d1c113a5e0448e969d3701440268f0a9d33020c03f85909cd3364c734881e9c1b00fc01c8e0c9d2f02142c84e2f9d46420a6f1ce2f1d563ee410f8ff49aff38dc06a8e8084cf3abc6fc8f871f523d3c7cf8fa5029a0144133432986523a7269ccecb1f5131f69178ea102fe375a4aecd3918f90ce64ae83391afe378c74b4e27806e3a626f3cde703123a6a6edcddb1c4e06247724f35831a37b2799cdf9030e3d3a798cddf03123a4a414c829226d01e603c80769a6f529469b4e35831238d2797c0b901761a12791c15122810a5e36186d5052d3c7e59a9399240d0a1613a82850db93c6634280be9e2f3ed482a818b1e013c5636392c29e271b04b684eb39e263acc75743b98f0e252c1dc4f13abaa06340c58dd69d67574c6fc4dfd9f223acc0c78dfc96ef19ec33c8b769ca33ed47b4817d1e0133167288cc4948f1c8c5238a5909c2290a788c43d083d3c1e0c48dc29e0b0bec1a04c1d8c3e188460e41f5838e07d25cec6fd17393bc64e584ce9dbb3eec7f7831b1d913b4e57e84e7162921fe363887e9d7b3f2c826863120893aa6aee8ed48d574eec3554ea3886210ac8344e6b829639aa71dc7d91c7539ae0a88e6a853b052c0a88ed284b7096c14e80d4891312247518ea7062e3aa274fcebd1d3e3b7418d8fca9dc727a41e54ebd9d3e0c6418b8ebc98471b94b8a4c1b9846465460d4edb82a246c274fcfc31da60c7c8104dd5807600fc01c8dd49d3b567c9cc8e9c9c1f0d1c3bf86d51db537de7078df69c1301447044e8b884e10b47984cc5998a3a2c0a38ea69c5f3aac74f4e0d9c5e3832707c0ef1c1d37de70780f301d637da6e4c03b007a00e46e44d318e4a3eaa681d4bf2fae2b02623c0b7051e311c6988d4904ca340a76dc2c112650e0e21383829cc3398410e82251fbd3b667998f430c623c4a76ac7b10a29032e04a80ca9383047c4e04e0181ee025c7004ecb9efa1c947da4ebf81e210d48fe4e7d807e03c473e4e69809a39a2721c0ef1c85387e70f8e429d6317843d793bb1d6139460a58e508f2b05143ca81b09d63196c2b24e1f81e6387a755c223043608847488fc69c67023c89b8b1110ce0b2ca514e2f9c661c947174e9f9d223a3274ec62d0efd3a56089957c9d230844a3e8d929d1b08741128fbe9cfb10b48fe4e6f84be2b02735cec70e4a3b62734c051009e3c5a730cfc5043e40da726c04d1c99397e02a822901151226244831906363dba729c5ed203139360258e4c9153089445442739a7609ca71ec13d1ca533160a6814b02863c1a5acc053198913a627684e909c62d62707ce3d01d203c47074e3d9bde03b47bc4dc19c7a397c0708dee9b77370473080ed01ce36ea730cdf701c239826e0c0e901e2038c6e04e55a02a04848064e5182a205147464e4980a603dc0454e43a68a4d047374e3d81d2038c6de4e3b8896164a718c6c50dae127a710c7192c4d0afe128924d057d387e0728e608873015c21c808a9c33420c2f690869be701546f94e1784c22b02704c04b1ca12cbe1308b2e9c0b03940758dba9c075a0c4324e01a5ae03726ffc437000e46ca6f9ca07006a) (ReplayFast.packedGroup 6 0x281c2eb85bd0005281e3918043101617843d783c1140e38040d34a078e46000c40587af0ffa4fac75885250b79004e4aa8013109d1756a1885bc8a9b219c3cb4329828a06c2021c3c1008508ee08994bc8087000c2e185bd0fa21f7402187a9182a17543e285250f520d2c2b281cd08222b5a021c7a90fba44c400185bd00861f4497083b0839313845314043800616f42e180430fba1bdc22e87eb0b12161ca1885d92b06452c902823b093a4f3c1f6938703c629aa0dac45d0fd615349f1834a80870f0402140a995d6305c5a58b1524323032021c7a9000616f429280a903aa5efc3e887eb027e06d460a85c3090e117424687230b0e4f140bb8329130a010c50381cf039219a614983b08653000c2de80a902ee1ea429281d52f7e1f443f5813f036a170c2468487218630543918587278a4ee40028329240a354417f8e43076102a62c380030b7a1fac3e885c3091a121c86187a9182a149422e8723278a1f7485891392772154419483db0152240451740a98b0e42c428c806f0f5214943f586690da202a458b4a2f86960c0c0e6820f145e0ec26dbc0b707ba4f0c7288510815300149e180a90a21364e536834e9b1354845334d7981420d2a4d9c77b136513ce2f684f2861305c41844273829609ca38dc0a70e3528663888a18864b1ee4192488b828a04f239cc6e511150ade2dc87388427084c99b40a181420ada69ec0ff1ef134de69b839099b310d47514c9d84423a32624c14b1bd12d362208c48890b1b5c242469f8e225c92238c61508e107a634f81e89637177cb10498588c226122a4c75d0a911a3665b868c85531c041544b1181c66032517c2452d7d285e3f58a169423327466c8cf89237176418285b080070ef400148dfa7ae09e4aa3412180a2012c73f40038242000c1e088df263a0ebc1b248df91be0f0400181a291bf04841e080030e4617942f1880b0f72161c2c487d92786067c724821127960a6c07b8097123633149eb90fb1a723da412c83af11be5fc47808a2f1fe60c6c7de451b81de03c48084365a7ae067a11dc09701ee39249e593d721f64f8c11d41218782000c508812102b6146ca6587230a86068c2f2855306ca202a518c0511c4d28460018723088e284489283bb0a2203f42f181a094230484223815b0a8616543d48a1106cb1ee40ad931d02620c340868fa3054a32ec6ab81470276088498a8364944f1b1436b84a094234f1c72848df9e76420c74a902a82430f04090466ba52e563c2b245e7888e041c28c4121800604840d1451b8fb24e72090c51b00060a9c39185430bca178c2a88005198a37dc40587b90fb23da469c81b110ca219c42491ef0bce40540d8886b059e3edc81b80390e4a048483a45e79fd64f7c4aa8dde8a37000c0cf44bfaaba0ec2166c2a304a7039406791fb05a500267318eaf1e1e37e45088954800b03f48fb40038006027c0ce80050f5e179c96b93bb1af20372002c72310161c8c7e38003033a014c2c387d90f9200143f581730a4a42cc29a952b140228c43bf856508361b3c0e6866a800b1ee40cb9569013e0014a658d39001205ec1d683ab27ae3f046fb8d93206e1c9481c902a8013043480740058b12161c3dc81972ad2331404f819d00a61c8c2a18b4d01fa08449dc851b094a036c25f84b9096a4bfc2b283250eea1de4294852713ea36dc0bd8253075a0eacaa388df0de60b347558dfd000a3a6c7ce8df91f4a3e7c0758008800b03bc71a8f3108560012166cd93145a0b341658a27206e3ed2001c3c12ad2000c2a6d20522950e4636986cb09a100967488de28007000c9028391004a178c26643918aa6069a012c0250ed2458a012c0250e46069c2f2880a804b1f642c387b9240a000c70f8cc5034e38242a68b1b004a0e440da805529c2447c909951329c6526468e91b4804b000c3dc85870fb2069c58d8589240a150c02c95e3004a042e9d29162804b38246628e1f02163f047068a471a7206c443288491c7a367c012817b021a53d409f4025836221ac0468025162208448da8e551d463db258dc54d1ede06d458d93a5013244b40bd810d1b112c6e58d8e312be506d63f692e6800706d4001483790ca21a441880cf1cea392c7448d3d1cfd06d62f181a680071c8c2a191f7247e01bc3e881a70aa20e44391923f0a2211b48fb80df088e4f0c0018dfd03690e463f68391166644b2001c46d106e33143e487d90f7238cc91a8eab1e0e3cc471a822305463b3412c82d3112e21349db800329793b3689883b09c67407c71948379d5e37e473188371e1d06d67088f1d1ce23b340da91e512a920de4aa884b109e47bc41b967b0596260281bd01f206d40e6077901e9b273df47f98e111b2603a476d4e339cea38cc70d501f84423b6a6c9cd9328de3a3280acecd16fe3c72807cd89027d4036731937b1bf1402e22587cb0b213bce3b6876b1d8e43ca735c4590d0918d6af58634853b39ac14e42b7856e447271ace351de53f6614390fb010207c25bbcfd91a712c665bb8b18a01345a48b686469ff355c48c293d69ed33da47b04fb79c6e1c947204d319f6e34c47bf4ff594da593a7d5cfab01e203bc8094fab9efe03cc7d54129829604a266cc17d19b13fae75094fb1bad3c0676687251e013fa68298f6703023eca79ccfe91e723abc0c08ea09e733fa40c58f389fd3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4248d682f12c5e08a41b94f3188ba118c28845af80ee16bc798491f87462cda319ca8f0dc21ca448f86329e631fac7b785ab10161eac51583cb05b60b941a78ad92c5e1a4c4f48a8b198d18ce54786330f1628d22d7c07710160f2c1738f3108ba3d1c2d794012bae280a7a3c7ab0bba348c7b64f318f5611947b647cf8f9e1f1c3bf4ecd9a721c947a34e19a57e2a62595c10327012b8e03b880a95bb0c143d58ae095b31eac28a499ba66a266c1318f9d1bf128ae9d5939a942f29b4a1e499b9c72098c9998f7a92db38647da48a99eaa2192445cbd50ad22fba39dc15511511aa635485750ad22b8a354cadd0ade2b621f6cb2b279101de631807686ef3b340c68fac80ef1cec445845d0dde01dc85e876f0a5a0ddc82b8a1707d91206b99946c87db3edc8358a2a86ef222c03b90bd0a5614b43b7877d08ba1bbc39d84992ca620143f582e9208a275c05c870f262600d40f18f312a623ce45478a9b14f6298c4cd8a9480ef222c22e873b0dde1264b2988052b2201dc1718713049a25b43a48a6b010602041e883ed211e1aa203bc73b11161bbcb298f6f0b5620147db807726ae50141e5835720ea3e5c1bb901f1d521e142ba900e86ef2ad41d28b3a80ef1cec44586ef2ca63dbc0ce845d09323edc05d837700ed0fbe0c58ef880ef0ba41e58fff207211141f7935f26260d1403b437785d20f2c377929b09020ddc53583eb011541d654f906b945a29041d98f969117222c83a8f3920d6217c799506ba0d655c40cf5075911641a6b4d89ae91171cec7b787eb0b5a222c171951929ee41a475995d107953fae1b383ca91171cec7b785ad0fd6222ca7b90691fd63accae8817707961cf439a86dd039f5e6412b81cf0679222e39d88051f6e3dbc17485dd07960d9c7ff8f9711165f9a834c9af0bba3dba50bc713142d415e79c890102691cee39d85090a1e415a826c37706ea3e8a39dd069209a41d417187130e76561c12e8f33135d41d68348f9f209a41d4098802923fe067a83ad069209a3ce44d7506b8de20ba478a8f1313ad41a6b4d904da09a3e7c9c587eb0e761ccc8e790691d6626ba51bd7e5146d26be54f8a7b14c629c44d78a50a0d35f64a4a505b888210ec1ed5057a0725162826c71108c61fac2ee952b0b5e1cec744877d0ede14b48e7803503960d52233c33d28121df423385b4a08b1c4423186f113ad40e61b7836d011540de12b81cb0695222e1d9888aa03f4874564488b96862d542b7888a9f2f418482d85ed1f2d40563cd944b0f81403eb77879b25921fc27ffca2d2de62b3a4cdc56f13352d16a0a949f0e912ce6a6b809924a52cb65a28b3f165a2d2459c86fd0f4645f27f5ca8b29ee3aca7d2cf0f1f4a151c7d642c58fce0b127f2c6fd2da93ef62ba863a97db5dec2f74baf97da2ebc5e9c56f0ad22f4a7a2c7eb08c617747a28ea2849b0934bb240479fca011c7874fb7a09e3e342f690489edf3dbc7d94fa38a1e14240454f9f810e5c827cec5ed1c6d3de69ff8a8a9edf42042f690849edb58bc1a74f538fd646aa798c1e12ead26ce4d985e89e0f038c0654ecd9c7253dc7b14ec59eca53dc7b049b38de226cc9524eb198260c4c5db4eab81fa5caa744c7331d113aa657883b316a93a8e378919096671b543bd8b33232d13469eb80c304ba02742684e9ba54e58c2362c6c527d6598a72dcf311e1d395e2f296670e2a3aa252ccf071cc5293652c8a4c9c8f391c14f82a31cad391e72d82a11ea537866f08ec50542391a748c02b2a8a0372746c49f0e661b726afc5211abd3a2639d86dc9cff112c22387489c5f3abc2988f0e9c271c4426a4db781de03a47094d999b323df40758df89b3303bc0748e10995b056cb3c4383870638ba643c4471ffd282605b8431084a3662102c2050695222e598863b166d12fe5a98b2501622bba1a8c7870f0a2c1a0dac6d3140245ca0d9c805036a28240da83bf036602dc01f8587295218a431587650006150c25f91bf216636dcab4841b175200541a88259075e0ef43ec83c1004a484c66291b323d6213c656888b19c50d463bd86270f520ec41bc8351068112fe0d985d90b8606d40d9862d0c561f1456b41b3897e09640da8003075e0efc2de931d1a86326c0d98db1016e00fc2a8801519722ea46ca8143190d34ce4948d329c83014c02b84cc9c7b082c01a4e358a42478a5efcbdf069d38ce3f187a124ea4702658c71301a24bba60ac5050115287e3779684942b5a2c89349498d12210a0dac7ff0369246e1518cb0836b20143d480030ace06d43f683ab054a252459241b5800628541e087d1077a1ea42b3955d263a2c940da8e330b86246c60a41b580062d4c5e68a9918660e7c2b383b1263a2c9417a878d024a38cc0da8b5315de389c385824326c61d5c3aa91e092932f3454c8125142a287c4a44e33979a2a6409289498b7a2ff477f89490bc62e7a713cb5307662bba706d3ff0761286e744937b1c81000e1df83bd293a000a355d0c1130117562ea85c28087109c1fb40038086000c3918a1b1c1a202c225939d03aa021435546d7840e0d2a362c6c50dae1272706c7231436000c40594430b79380685885ba9bd30f34212840494371f640214a078b6e11a450d40438086281c391880b0bc248fa503ca070b86000a6f1d3d70f9a06a2517ce012ca9281e39180431016) (ReplayFast.packedGroup 6 0x3fa480e8f671f662dac7a040618012005c2f483cb033e12f406980d9098a130c7db8f9700ee3ce479981b102b23e4cab88f191e9e3e9453a806107022ddc5a04077802e00241e585e9033e12f406984c91f6e0dbc81c837106ce202c0309571133628a49af869900ed06c60c08f630bda3d82059c5ed1b5101864638a75143d002600b800900c2414c7b780b304a611b416a9459101638fc0d880470f723d047d990851b6640d40748edb0b661e54112821d042e09642a3908b1fba3fb483c84490f8e21bc17d946e85ab442c8268dea84a7005c00480611ede02cc8298e3f00720b3c2888f411f6642143a08747028a063407491372116407443582231bfd06c60c68fb28167045404c95a1076a05ea030c009002e17a40ce81b104a602cc55993d9094638c403088d68167005c00481b1022a06741298dbb1f6e17a4252816505aa0f1402380b31eca0b9c40587b906ea0ddc2f689b3086637e47268f872af200e441a9143114e08746c7835f1ee607141868dc486eb0674b8282e506ea0ed694f8a8a86eb0454ba389cb0f563ee4ba4876915b20d2c8a287170cc2133a173c3c51b760ba43a1837712da17b44d98df91c9a3e1cabc803926c220d2059c0470e4233e47d48df9201a3eb47318e4d1f0e10cc01c808f105a02cc112882885ab3e5c7db8165266a0f2c4cd892522160a3c1868a291d8a0ddc2f689b311263dca129c017001217a412994591ef2202a167c25328b2316c9c54253a21637ac1ba85010a0a44aa0d8c5e9022a02640bd9467139606c41298a9115164a7c4a74253822a53dc9c0929f2e6906c625d95a122d62caa004c00903623acc71f8f411f66421477f8145226e21944338849108225542b483e8836300247b790531656122c2d58530819f143c81c4009802e17a40ce84a5001211b40678eb32cde4034b3085ed101606c44d9937b1c6d06c6759846d0bd212948068467189206c4434966118a613f427b89af0c7238240b18a030116286c108822f086e372440f40cf802e17a40048459033a0b9c067935702020f14b828f2f05d20b940b18439101632f456c40cf802e17a400482e71f2e3edc23684a5033a4cd470f8253059e0fbc1d289b30546033c41c88bb07690b3e3b18a7313660a8c0678835107620c4473886503623ea47578f0f086613c401d82cf2729094e70f83cb266a3e5c7db82531c3e4cd416a8f9685cf568427b89af078a2932004c0170bd212940ce82e71d660fb47db8f971b7600241e2933513360b563b1866f1366202c15180cf0e4647ec16a40098e4200247d685691c5d0fb600b82e71d6617a4252819d18a6275c20c86a902120f143a3880b07da1194b1790bb24ca0e82354c3cb0b5e1aa41e544198bd2314c25d970511360ba4084846505ca0ba41e2880b28021064b1792f915b1226e1e583710bd2202c354c5010a0a40e2173c5e9094a0674a7b8b2b270209647db8f970106037c1738a4d266a1aa4129c3ef13660a8c06782531072088c44d8f1705aa1f6c45549b39d0217b473143ef87de3eb2354d4f727022cac173933501be3e5c2f4970504b212940ce866f0ec6202c4d986a9175e0ecc5204a4d8796058c4f445319dfe41cc8428f410a6614c24ebcee11cf2413c7c690471e4e038c21485470025273e0fc9634935f13ec1e58639101520a610e8d8f12da344c7b947639f5a3a1462481b10546380a390c0471b7606c443288310e4217b479d8f551d011c8671c95791d0919be7cb93350796387c3ed896d044619bc1668e628cdf088c62481b12fe221ac151889929aa3a022d9c0e91051119e07480e31b8510663b1876b0fc108de2808c14846b0ecc8e1407785d21bc44a88295046a091c0f940178b6608dc03b87eb0e42202c20c8f391e66217c22e90bd0ece1df43b7852b002e44d419987e118d65d5c03f93890d0a126401592bc883301dc390880b1f6e16cc11b89cf0fd60e849d58deb08ce5a6c4d7845d217a1df43b7852b280242ec1998c6b2712021c24c95b7083219ba1d0ca41146a0e84514466f9f421bcc893866e8e4308dc03b85af1e6216d43b7876710161f84224969b290e0f2a248c49121e516ce11b80770e423ce42d98deb293516ce03b82370e423ce42d9880b0fd6275c22e90bd0dee12643b3876f0a56500489a938908cd275e11b872100ee3ce4799880b13ae2c8c23349d78fd604d49278031005e00a408c8117010e021403f85b50f9e0fc405f95e1108607ca2d9c7eb1e6216d42d987670ede0ccc043807f18b6146437b84bb13ad1c8603b880b06e201dc56e880b046e5a6c571845d217a1bdc24c89d70a565004ad293892f8e4c4c16d8720948f291c5264ae3846e41a256ec23700ee16bc79885b52d36144437b89d710165004224948927863c4a31cc4fd09ee0dea2d7c371101516ae7d9818b1dfd08de11b837115c50ad63b08874846f01dc7a38f6f101616ac2d78791287616bc1e58f471ede01dc40587910b5616b43f587ab15ba451489f82370d3a1a240bb85dd083e0d2c56c8d51056a0abc31c86dc8b5f318c2d783cb1e8e3e5c7b7807710163edc16385ab0fd61eac51597231c323eec0bb8173069e0d2c182962f0ce2002c3238d511276111484b92252da6423c7ef4f6d8dca28a27a3c5af00ee0f2c084880b0f560dcc0bb8f472a5616c453696ca86e7)) (q (ReplayFast.packedGroup 6 0x32c5a54325873e119cb25882881971bdcb298259219e2bac88382db079643ec70f8d39064a06dc6cb886910d620dc40f84df019520b69c096a31f7d20a61cf846706f20f2a3e3c6fd2daa2fca367d61b215a08d234dccef199237d40be8dd287e71de43b683f28a073a9c6f881831e910eeeab485bb27020eec7e0444d994a140c6fd818b1bb10e0e3ec802307060dc43d586cf089a008c0d1838300460dc43d586cf1a6a1a6a367d583010a1b3a34dc7ab06e2008c34d86f580b21d8a34dc38306e2582c8728bab0de90e0e1b8869b07061f1c07dc09f01f51f1e01181a681f703ec70580dc87071f641b883828e6f48d46fe82a314b10e0e8728023100a0e0c8fb84470f92560c39b4763ab062f7a39bcbab0b1a1b3e3af86ce87032a145ed838118210e0e0118805070616f434d9569206a4204845901d1dfe3ecc21a8725007627dc439472daae20a9a1c1cbab00461f24ac183832c161b3c37ac63f2c862b62367cbf50a2a104cb21438380460e0cb3f46a988861fac22e86852e7e169c9188a6c8707008c0d38023100a560c53b8c0f07961a6c50095690fd60e0c22e93ff06964f8c1d843838046170ca9595772bc60e0c66285c32ae216c45188dd51bee34e40db88691cd2207c0e28e608d37068c011c0230b150fce3bd8a012c89008e1b883f3004515661039558899f088416643e3900a162a011c58b100a008a1c0cb4917e2433457440238046112c68740238b1634d42c583c100460f243e48c0f1fce0656898846680470fcc011411187023fda011c58b078206640cd87ff004617a408883990da21b6c34d84ce8223008c3dc815f1c760f040cc85bd0de9008e0df83c10332008ca1b83991f221df436486db0d521562011c5dd100a1ffc0af8e3b079206fc1e081990336343c21e80230d9e1cb45a58c1707662baa011c443087a02243f587d10f921ee40af8e3b079206aca4088b907c652742278f1f0676119c012872d0d8e168c35480ab00462a04088885d212e2f740ca8c168047008c7ae41958f4604e2088cebb1c1206540c881110046336439b957d24463c940738e4e8e6f39cc7f790210e4a12ea011d027200a3cac7e9802317291cb67fb9043207a39dc81d8725094e2e42390c2df01151bd636386cfa7fe119a363d0551eb6408c74a8f268d5336b4bb0469b887a343a34cc82f1dce39aa33dc7eb0d8e1b3c22e95bc8cdf32dc6c9464f816e0f742be46339f0e3abc18d8f728a6314c42ba97708b5f08c41a54531ae362f42244c4890bda3a7a0f0c1e10a6116ae043807f0a3114c65af857516d9143677a902b06324122280c5010aea15a45864501960215bc58243819e963f2470b8e1c82db04443968381107e21540b644fd979e15a45f444f78d361a6404544f1838e5dda262c441252d12ee04a98048873461c1a244198d8e1b3c3a443ed860a51121cec7ab14550bfe2228ca8855f0d2c3d5944519521da43f041cb83960abc12b42cf8d921b443a441e18ade15a45b3418d960e15a458740cb91320b4c72a40c18fd6118c7a18ea28167040414280c0802700243b68d6d00262ccc4808466802700240598da719ee054c0b494b31b6217a425e84a518ee004c66b8c610195004e00480b31b4e33dc6d885e9296612f463b84a5294e365405b842f02d20f7465c85470026326ca458e51059d02ce004862d0c5629ac8df4009831a02cc00496c520a650bc114418d8166414c004818d01663fa451f8f670702419a0c6c0b320a607840598009150e3ecc2d5818d022a57dc71f42e781323e0a0f0c009073a05cc0bb80b30b6254ac17382ff0a1a07846f995d106790e7605984c920a50b9e00480b308ce414a129c67b12ad04e6b7087f0816700240598139033e4f5c129413981660024868813905ce17a426284bd0976119c7ad904f1e4e411c20c904885cf002405990d10272177425d84671eb63e34793839d1c4655c49e5936507d9094e7998a868273067c059c19d0166002409c8c630bd2129421c822906ce07eca3583cb069608bcb59413989923e3482781531cf2038c0db8865109220c48208f27087204e45bf84a5021a003c77085e901920a6c151900126ae0b9c1298d0d0265132654384c3957e0e945a540b3833a002405984bb86ce5b1c12940b3a85e059405985e902e6119c8278f8d1e4e39e40a980e3036e21944248b7f026a3b82233cf37150d02cea1785dd2e0a02cc5754439a09e3e340a98f8d1e4e39e407188a9036d10662a38a9687df5e1c5ba43ed85b60b521f4d03907950ed655f8b9316ea11f4575438f8dea193a1bbc36703c207ea1bac3671f2a07ea1a9cd0d07950b9e3f585ad02ee0b9c1b3837122163acc6c442e787960d2c17382e30e6a447436e42e78e7a0f2a16ac5af079502ce5a58b15182e0bd41d980b284a74ffc4054229957e2a1c1d38b1483634f3c736914681672fcc1c78bdc814315a453c407794de15bc5324061820601dc12e401793663a12004c0090346018400480170bd2067c25e84c9098602cc0d88f33014106c614293d6816733e40598d9e8143018400b85e90012067c25e8fb719a6163c1e285e90986131406c80a110160b1c1a587ab27fe08a41a785151b26386451b877d2c5e1a241ed86fd0ce20f7431940a1878a1cf4174834b1b96028439b4077a53a0d4a030c00900c2) (q (ReplayFast.packedGroup 6 0x2d5c8c98b29186630d4bf28bd50f3e1ae460186ff05ea152c458893f0ada5ad41c68af3047a1ac48e3456d8b9605940d1454b91da5792260c80709822d4c57b8b3b16aa1ed48dd96a9024a2d3c4b889212d6256cc360835710ea4fb229fcb2718e62bc2260c7a3100e1ed4260925112e225bc48486730a7e15b42a58e19097e2f3438c96b08adb1e8c5898bb118e65ac438c8ae68a9749444b8892111ee1ed40e085cb0ada2c1c4d489ad2d62152c93d95b321f21c640a383fd0d0259fc06f95368adb172c1a8925112de42ac4b888ed12e61ed43d187e303820e8c17a8c730ada252c28e851f295e2b7c3e48b688adb1aec6b88cfb071a0ec40be96ad2bca2b7a29fc7a30fc62f445938c010a3e0e8c17a878d18e6172c4a68af11ae25ab41d844c18f461f8c5c58aff174204941d182f507de542c9d996ad006219c41d8813519164d221f7cba326c62b521dac45318cd0e26b3591470d3d0e061c495fa80433ac43ff8021150d0bae50093648043008460b42298de2092487390d105d20eb41148294853b23748b741958b7a59ba010c195004108a62df94e12d5e004a09cc2eb049e5d92011d47706a90086011802102720a744ed8ba52a420e042de82288703008cbb98138853b303c0118139253e1e8c17e86fd2ee616f44fc89fd269e2afc5db8bf30dca45f494996d524fe2dd444188e91276059435e8455053a555c57582cb00ba1ce4395956d043e135c21a97910156060cada84a30ada3252114c2fd075642ec18593e5002504e65ee8c0f0042008c40a822902720fbc0108023102a08a409c86fd0f460e042368b1517e64d3c55f8bb715d61e34092927f25261b94165823f08aa115c44188e912761cac920853f2f22346209ccb15176e147ca90878d13fe1e8c3f18c71027225cc4b888891262227c1da968705e6234c26092cf06ae302460686892c5d0ed655f8aeb076a017439c828b03a619c4b168c0887df008c8de81650f8d0e061c083ef17e520a60bc945514ed2056a1780228f931c64051c6e301451e8626d968e8f27059c4a186b72da91a9e17a87870d371f9cb93467382ce57322bec5232b7d140e33c8bc28507177405442378dde48acb94869e8047008c0cacbb7100a5482054c2e301b643a416f90db046d016e1ff96348047202c60b8b4b181e0a0c01180210dfa1fc44b987f3181a016c9d59145276a19c4b02405b850606546068bdd00461bf43f8897312621fcc907802108ce2c5405482f50a0630243c889470fe225bc85589730fe62f0c32b8b9303f217749d78bf3047a016a281c6732ed21b842a2872917262afc16380db2e050a0e5a58c0f0f4e06541418deb22610a0e37e87b908ce2f744fc89fd13fe2c543d180b10fe22bac4b9908f1cda083447083fb181217a45c9807d06422dd48838abe832b0dc43d581950f560a0c01085030f263b7c33881f9182e303c60680230dfa20544af45038a060a0c6078cb700422f7460b8b4b162a30343f1802305ea18842be91452c5e1e043c88927176e30240fc851f0ce64e8c4af457d981a305c3388bc317265c1406d83b121b60b7c34d869d0af91a6eacb86a7137a1124266457d85c2022c0df82d48a071eac48080a905070dc41418bdd06e21e9c0ca83710f4e44c45758b4b182e3f0c58a44e9aab2590c105841314d5137e3d387912825120e6e78502813b0314879806127d2120c377809d0931072e0e5834a8987067c25e81a2889f35e40cf439d8bd23f8a1c1c6b32da90c960ad8e7f0b250086010858a86035174759429da1a251e411440218ffe2a1c0108c1682332bec67b40cba9ce33a2011c7a30f422f62010c8050042046406580230b7a4394be0947916664c7415387c90fa23f843be90b8823300842de83830bd22eac87280cb0046046414e83010fee056c47e94ff09450c0601180cb0b7a20a214ec4c3165a334c19241198b7a008c2b397050232116437b83011e720ebc14e4301975643943fb88fd09310a761c0846709be0c943f887a3167d0466b8285bd21ca008c14e8b2d1e720e7c192402180420e0c06585670bba51e42274021860200841c185dd1bce1fac87284e90d361fdc0ad813129fe15f408c839c8d37008c1c180cb0bba008418084e906f2379c5d587d90d3620a61b282a68d371fac2d0869b0c9e0e7234dc4931bca0e72274c567089f137c09c87a317b90c0601086f708ba0e0c2ee8de70046113c3fb815b263a04c424e92b306f20ebc0178301067a4c941e5444f8706008406587dd089e0ebc7a6444f8bba159c227910709be04e48e087a317b1137e4b888ed17ba2edc58a851f2195113e5758023089e1a6c1d98b4a889f177401193cb033d008687280cb0046008486894790b86031498e82a6853b056c98e8131075e00a405f8f3280430e0c2ee80cb0046379c3f590e50b86303c8df844f054e3ce403c80210fba1f6414080c509d234e4ad88259050e0a7473082ac8043336c03c83b300410e0637e9308864b0e040b38bf281972a1c4028c171a6a20a41c180cb0bd255a4872802302ca137cb828381073e119c759837906490e061c087c717b920a60ea838281970e0c0ce80230b4a17740bc81770b5a201460b956921ca032c26fc7cd1c1a3aca065cde72ad24394be08165105a1bdc342965308864a142c6837b1c1205043ec8c0f064a) (ReplayFast.packedGroup 6 0x1744049864f0326182c0de914724ae5f14aa486cd01b2068c0bd811d022a23e41df83bd0556058c17f834a837b11b425296690de61a8c34990591c5a41947cd905f085a03b40a988e509dd064e55984a3228e495a049c27f071617440558093034e4f5c0de92570df20b445798bef186a300c5ea879f02ce1ae40c9846116510b4691c916712e22484168816717ae30045fd8bb12c4a2ff2168d23922ce25bc855890905a211843e396d5104a2c3a168c39f075e0e043e341bd87f606f45798bef186a30bc354879f0dbe2474bcd41bd834e0fec91b923922ce25c449082d1034619c426393d701a6036422c84a52e8e01640bd841d0112103c848834b0ec21dac77983c506ce4ddc2798c1b257d024e2e88e991d2e182c237844301263924ac081bd2e8e083a237cff90d310e2e2e88e410e2e174413f8385ab92495c4c7820c856f00840e0802110120ada168d32d17ca30ac87c8bc6856f03d401085d10346008407a85d109820adc30e85b905a21fac72087e71402169c34a84e50ce20e2c2378af315ca2b4456f8aef15da2bc491b86e321f218844b0895b269224c447583850e4e5c2429b446f8fce090c1d98bef186a30bc5c48c3317aa1b7c31087070dc625844ad89310d7e23ac393846f0a6d0e2e0b28673073e0e2c5798ae515be2bbc57894fd21f10e2e121838b116224a449089770d4e133436fcbef21f22f52353cbeb2a8230d2272d3810d4e13941df84611516376c3548e2707663aa433c8aec8d5330d46178679186513962728357077a57441b38dcd1bb61aa45778aed0cf22bc2354c3b3053e30d46178c33266255ca272c6a91c4e0ecc7548ae5134e268c5688adf09ca2bb2354cbef143a288461a8c2f171230cc5ea84e58ad619e483f901b1f6240cc27288728d4f4e0433983bf05570aac5728adf15de2bb4b2d8af08ce7118433942ab848605941cf83bd071622c4494892112ee0aac1d88a2b0f324c3c5f78c35185e30ccb128bd48557090c0b2839f071622cc4488df703260ebc01c8a8b1bde3bb41558c33247212fa155c4350e021c948038ff1055634ec6c346958042174460c46939836571a279cff7207e40f48218f8b0e4a13ca0c9c243073e0ebc1c588b51252218c4bb81932326133691c930e85a3118c720871705a10ade2e88693099a174472082b71d32182cb4d9405270255a43be876f03b23aca349c4631c821c5c3da928328e6132c0b080d90826285c29744cd8ba21834b4d952b032e5d4c2664673a7022a2c47c456d87460e945524559881a1a4cb21452f94d626fa28bc7a70d2a1562106c40d2072083213fc67304fe2bcc1dacae515ce48dc64b427f848619cc0e08517101214bc0b3827f18662fbc6178b890e021b8c2918621076909fe91b92390766059c121865522ce0d9c4b78909215630b411a838b0eba0e7cadf83cb03f62e0c55681ed04e209fc9808b7c8a5f300c5fe8bfb08e62dc429783b30dc619e4186836720120b1c165856c8ce719cc5798ae515ce059c40496d50dfa2bba339c5170a9614bc32a857d82ce2fbc5c48b290f3e148c2be97e50d4d19560b383b30e161e6c63988a1161d14be6018bd716261e8c63945038766140a28bcbeb186a2bc46008ea90a07059c4dd41bd837a068a271d5cb053e45a2230c367079607ec117961f06950ff63da836f17ea575c86d820d08c20f6a1bec7170f6a560c23181a309d219c4b8b84d705a3132ca39840d041a034c81c40fb8f6a03ea144c79d0df619e4b0e865503f20fec144429d8ba207043af420d81a603643da8413081a2fd47fa8207011507460fc93b481f7388410640498ba25d8c3be852d0a56012492d8c5481eb00844048021100603d45f780f5053a00845c68be501f62d0c8e087c917ad03ee91c8be513da2f9c5c6880701f61b7c37286e30dc22ae45b78be3295e284c0f187670efa091c85081d081f72eb45a18beb13da03ec15bca13005652bc3bc876f0ece172ca2785b90382575c101837d0c3a3a64354859081f71e1433c86210e121f8c5b7845109b65c5c49f893d1276248446c8935212e1efc44a918d0a5e0e1497a40f5853a03d46178ba31866130461a86a117a903d614e80f5098230c45cf8c2907fe49444b888f724f62f3207ac29d0042201c07a8b3716a2140c5aa40f580420a744038b9d01ea03ec15b9251178625bc33c89090ce6300215bcbfb185619cc28b96a881f7325c5c740f580420a74403881501ea0ffc2e59251178625cc33c88e100fa2e1c2dc82b720f103d640a8c2b2d5225c449088f712ea282c50785cb0f460704416830d06ce2f1c28f927b21f256cc1fe8c1b044a474c0d381a3274e54dc06393d701f62b0c2718db705a202b407a482d83825aa44b885cb0f461f8c59082f50f0e2f1c28f8125129a579c64f481597422e6c33c96a912e2248440a43b985ea0ee240ad0f9171513064038020853b0084260829d17de2f5c5c68be71686201c5f596a90f9325bc48495cf17590a765f78be71686201c5f5879b0f6a27b45c685cb03821f243da8b6f0dc6136c40a978115ca19c4b569717053a2ae240acc7312022c3a3e4d4af0b72284c15b877d2bae080c105834d06fa566c33644c1898200823e3cb1318e62b9a35dc52302ce1a9c33944c18a9613022b6d6ff0795152e3da89008983201c0e084c11746)))) (q (q (ReplayFast.packedGroup 6 0x560c1c5838f07261eac162839783d21452162c5dd0782560c1df838b0f5605dc162952b14da0762162c2692e0a17741e09583077e0e2c1c7839302ca0e5c1798b5715e62f54b5a851f058a22c21cbc2690bd60efc1e0838b0b4e1774ac1838f0f560e4c54581770fd6288cb9f87cf1f8e30cc8c9888b2b3a3bf21c9c6f702ee05cc2ee84630fd61c5c88b82470b6229ac2d384131aa2121c265438f84d217acbb7877d0ede07621c5c5dd2b06118c3f582690bd65c642db969b034a1bdc3b3851d0efa14ac06c852f048e445c49381c50526124c1c78385983a30bc1c0c7a516ae2ca45ea87e705ea0e02162cb2911da215c59e8bc117921e9416243818f1a20f21becf7d1eae05fc708435b9f0e57a476b43539dae3e1c0c48e1a86232f3c5c28c6918410c0e70a8ecf1f0109ae5458eb284d302b4a428092815b0124b6280ac849f2ae4bc38aac82e31c449eb922b09a1048e0578b72815b00840498049056e48f41c08809285e0adc403837d02e248dc12780ad18622c945f3917112e223b43338bcc815b02b45878b27159a2c8455296d30cf20e12056d2372472129409189eb13ce2fac57282d115722f943c386e5047e0b2c31086790c8e506c49f893d06b20d6c8af8921110a24d44a987bf0406115c2148401015a248a091d23702462bb45788679132e2b7a091c5232da625bc484922d12e223b44b98931111212941348303074e1b94165826b0e72080c39595cb183610d434080ab015a135c5078b810de659a4ada8123178d0c0e5618679132e2ad2134cac7170e0e9c372823f05961ce413486711836074c379864b07ba35045e8424f97ae2ff46008b1315ce2fec55d87870cf20e9c39c8311127e1d741cb417186fa201c0b88c31164a2bbc3cd83530e16512a0b8c5d10382560c18187b52e9205c4338837d285e093c5878acd154a5b4c1c2d16d0e71093e1be8807285e0e145f58ae515721e6c12743858ba20704ac183030f6a5d240b8867106fa201ca1787a32da625cc4b8893112420d4c5788739158d0d4e3c38352849f1e1c127431185961c0437287870f3e506c394893f127a0c4496743819652201c61a878717de1e7c15b8c030a4648f44048c3306fa2bcc380942f03262b2437282cb049e1aa461787292836188449e893b10460c46442831100b9093e18185d10382560c3da83532e9225840b88931049d0df68b283bf214d0d4e2e881c12b060c0c3da974902e219c43e08357069d05c63da91992c8655641a9840d040e05c465a43538f6a590caac84131c79024e01088030125095612a957a856f172c41442ab84120d52049c0492d8a024a127c6710e71064e59483a71591024e01080491012201ca1780932bfe064c1278bef171a2fac5f396a912de242414ed21f1759093e404824f18662eec5cf424f900e093c5d18c3508aa2ca43c3919317aa15ac71a424fada625c44b789092e5e23b44038aff1742199c5c5412387ba048a0c9c19315760e9c589419397ae2ff460186fd171e49444b9897111121fcc49888ed1576300458986e52df62fec0c98ae7049e471a0c9c78700ba1ce414581d30ce22fdc379864b17624d3c1ee856b024a14f2049c021009250bc403880901264a6496594792ee608f40b2923d03262f5c5f58be71846260c5c68bef08aa58c44b9896f0d7e24243ac8b6e8327064c291829d08aa167c486890f126225d49288c3315922bcc23e8b88853b2e7c7f28ba283272e3c0c992511805064e4b9893115762b9c5b8847d17f9024e0108049285e20240e081932d1a024c8d183391f2605641a94093a85e20241cf829d17ce46f4049429d877e0e7c0e096dd141a202414e82ab1866148c1c542ab85562d6cba88b9e8557148c37e917112de2424916972f16b90a765fe82ab2ebe0a720c9c0210092064c15b42d1961e0e9c55c42b7a85e53dc0e082b70bf25b6c75942b7adb611320c9c04902f20594010942f100e20241df83bd07260df40ce8193070a0b4429182b70702260cb6a838b95922e246808ba2870b2ff4a3582aa87031c64160437d809200840e0942f29ee05e454585c1244d064e5f58be717de2e345b781931571024e5c68ae516de024c55c42d1973e30cc38496d4856f2e74b6a8c2f17122e8c61a84530a710aae5fd8c03171e1e845b8429d95762b9c5c7809316e106f609281bc84ff243c4ba963084071b94165823f04d906f62b5920b19324c746d24193ad5245248b741638c4238ca07ac79f0d75024e26d8c5e809303d4a42809301ea00845ab816301f62d443818b3b2b762cc45a187a3009245f45a341638126008407a8b5702c6064c5a181bd16a22cec4038b550cf2265a0dec9b70ba21c5c1c2416390122d5c567816316a22cc459d8b430f462d4c371880716aa1e142b5867924ee43e44b089591262425c271416382c6064e4048b5282c72cec5988b43100e2d5437181c10ba2152c57b81252bca23bc4748931233a0df484c8b46812703d4a4280f501260a74010411da3263b82049c0f50042024c27c84c104fe00840e0802101ea024c2e8860f2d365014a95817302ee1dbcaeb9583006a080c27f4093804207040108809004203d426082b70716024c08e8af317de30d46018c3317aa1aa43cf86df0d722584594893108c21ce4bcb411d87660ed2049c4c1004203d415b827f0716) (ReplayFast.packedGroup 6 0x23a414a8b2483a72ff402ec26900ba1bf40e98b131fca325c0b28af722ca0efc8d141d384d25b4c4b888ed0dfa017442b8bb11fca325c0b291bd1675017602e8bfd164a1e8c291929311d20a5202ec3fd00ba17ac2de8b131fca05940e9839f030e0614b6d83991e7209546eb41d3ada625d440b897311122a94566818d040605fc2f9405dada625c4476885700ba2ec48d28fe480bb5b4c4b888ed10ae25cc4988889073e2b7c55a87390516017433881d3177d06c600482692e0a50bc1fe40b58246002405a81b1161e177441483b113da2d0c0f180db0e3e2624b0582df21b6263c21d808a83c709a42f58ae5050a48e463941d383a658b20d8c0b502460024b8290e701c31bdc2ee87eb08b22c3c57289ed168631cc91c8393222e078c7a140b58802002409185dd04d220a41d883011ae60ff44c481b10e3e17744c7960b0922262402b863909ae036c41483b108da129473d90251c4a55e4070808f106647bc05a831d03ea0b34592431d891a414a0fac7d72bf2518c0fa8fd103ae0c7418d8c1f19ea2efa200c2690012439cb8283fd87fa3ffc3d184bf159a2b7c092878d19e90ff63d1870b0fe225c44b7897511da42ac40b83f107fa2c1c57b818d0be606040c582350ea24c621fec7a30e161fc44ba881712e223b41f88b0715ee063428f90cf26c617cc3a8962a87e31e8c38587f112e223b463983bb90ae2cea1dac0af2f0e0e963858aa2872f2dc40578aba82472014091438f95ce31cc5a3438b8f460e04bc38c9716610dce17a8792860307a42b68af683d30e9c1d18aa88247048c004826906e607a45f3838b2e0a0c021c5cb0f070b2f5c5728b43074645421c0c7c7168d0dce0918009285e07a45f382690603308c37e8bd715722dbc22980af19a2139c23d875512d507a60918269001207a45928bfd1706491c48588ed052b215c5e641e98dfa07a4589978715f907a613496d312de24244b888ed10ae4d3c5d8922d16d1048e00481230bba09a42f5971902ca05e4a7b83b1052a07a45f38ab905a22dbc4468ae483d307a459296d312e622245528afd159a2bdc1d296e683d31e8c0f496d32d260c0214ac9892c1610ec14a430187620c042b680b11c4a2a8c0578ad086032cc455496e9159d048e004826902462c3c2f58b251da60b366788b068247002413485eb2e3205e4b82812316862dbc5f38ae513da0e8c37e83b318e6090c3cc92390eae13a449d8cb282475c1413485eb2e3205e40b287a303d25b4c4b888ed10ae048c1d18b3a824709a42f5971902ca05e4b8287a3024607a65a98aef05ea1b3a091c2692e0a1e8cb69897111da215c09180b115bd048e2f5971902f22cea004c805001209a40f48123059a2fbc1808b291806064c19ccb5715920bd41208167071a472ca554301832617ac08ec5bd2db60472166cbef186609a41d8845914462b2416684af0a162644a3786f3165217ac61385bd026a33845ea42cd965209a46018ac9032617ac2de8af317aa222c42b88ef11d223b4444919d1232080c14594ab015605fc61385f10de6135caec41238012064c13481e90bd616fc5f7830102462b245c485230599048e5ff8b730246139c711825d2091048e0918abc8603002469a83b0859b334461941e9801220145f785dd10520ec413485eb03d2036c38f89892c16015c21d8295131e436c3904295a24a4f2416a41e98bba20a4b9183b104d217ac3d5837103d20a1414a8a8b059a022428a42cd86e217ac16681bf0376343c15742cd86e217ac16a8fcb1a1a16341b9934b20a2122458442958bba0dc423185b70efa5112142c371196e1c5c2ac8517131e266417882d483d31774414972307620a52004c80500122fba069c69b29550026a17800904d25c141b887ab0a2a07a419c40b98f221a7442184430fc10026a1782692fce02e41b88cb70f56288c2f587170ab2145c4cc80d305aa27a4ba48777060e0c144e582850b7a00241808f3281a709a4a1797e70172145c2ac871706e21eac51185eb077e16f40698cb71332096425282cd15160c4406c80991bfa0d4c91a84cf14b10c4602c866e859b2664166924f011602ec15342cd8dee1164ba4877709863b1caec40d3ae0a2bcc13485eb144650bcbf380b9077e16f428b855906e21eac12c82cd00b2034c1f8894881a709a45118259285e5f9c05c87ab06e2156428b85eb077e16f41668a8b2e8e059438b83f928d2034c5ff84fd0621034e13483bf0a2e0dc465b8559133212941c28c8501a60e045958736870b145c1b88cb70ab2266413485eb094a316c1fe819d07010b3665b89990bd612941c2858d249e022c153835b2b62034c6e8822105990e16ba487690eee067c89a872c870317ac2df83bf077a365c16687d921ca0eea166c0171f2e0b3499a40b997de201405c42c580a6015c70940b9a85e02e20f1c0d90d1502e6b828269058a02e40f187ab06e20e5c13482c50172078c19ccc1d17aa30bc28f8380852b17742f585c320a5078e0bb85dd0e2e1e9cb13839306e2204ca958a6d288902e62ee84630bd65c642db969b0ece14743b7852d0a5604d41c580b9070a091c0f192e28173177423185b70a561bdcb4d80b906720f2414a9455049614ba05cc463091e02e472089be87171bdc2ee84630fd61c5c88b96270496091c29742c58bba5c141df83bd0782)) (q (ReplayFast.packedGroup 6 0x4a4c0fa41398f4604e4b778b8b0fe24b7c42b411d812617ac5ae811d155e5a34057858b0d4904761f182288183028c00480c1186a024c5d1879f04962f5402e83fb07fe30bc3da86710cbd034eb1b858f077e0b3a051cd3501a6028c5a1880500122e344f389eb01261ee45f384e1023a48e45f2893712e625c44ba87f3113e205c5d683230bde17d492f85732f55047638482f5074603ec5f384e115ca5e04b568e6d0ce22ae47dd8be303ae1e2c31a40fb876634cc1c340a381a634d400480930bd6028c2f480fb02e20bd43d187e30bd616f408e8daf103105c6384919f168d03ee59b8b8f07460dca051cd3501a605c440280090126028c0c080fb1799060604987a3030231cc577908f07f6065602e8bcc8147002404996d312e223b442b80a303275b4c4b989310fe623842708709178e0ff41ff894522b212b435781f9018e5ecc39540a38126028c0c0407dada625d440b89731262238446d870908f2504444a807d247646a485190d50862014411180e50ae249a2051c7a72da625c4476885712e61ee41fe89d513b21c640518b69220e2ad47368321177d060604987a303022d4c0ca8b5107fe064a0cac4b107f6064e02e8b3a8303024cb69897111da0eea0b8c0090126034c0708805173d048e40c8b8a81830024060411d8e12467c5d840fb8f461e34092805d19ea0ffc61440e1ada625c447688571715034e5f78009100a03065d18093186613845ea888b016b2fb442b405d90ae23d48714009a90a0174587805d01a600240608bef15722fac3cd8bd701c22d0c134800900ba2fbc06980b517d61e6c5eb87870b322b9438587f112e225bc476890904aa2eb2069c009018201745f78269016a03ec0698b0e81f717740b8846314320b1434f922b041a0e22069c0d30bba20a41d882d10bd603ec0578b6e81f705c42e18e2281a7177423182c510522adc553879b18e60a0c550405d84d204743d180c10012048c02e80d3164e15bc1808b130a464a4c48a85f303023f94b6a8ac50e16166456640d380ba0024060811d02461e8c0698af716261fe46508acd01f62c82069c26900120474060812300ba2c9c2b787a3094a5dd43918599154a26a44d68b13159a148c385823f25261fc49fe978724fe5b54441891512e206bc0d686af02fe17bc47b826f04da4d3410d842723bd017600480c1023a048c13487a30fc6064c2b7878700ba0e9c55d8523252624544ac85f30f860604187838280bb03040ca83b1001204740c9878704d215bc09187a3094a017439181e308da07a429180d3252626d44d881f5922a256461d41e989f60e3c06d82e31d6a03ecb4483fb139e2fea0f1c7870ade1e8c2f585bf209e0b0c0628e23072e034c59880af155106563f68009018204740c9878704d215bc09187a30bd6129405a87230b32078c23691b70dde2ccc0f48523252625643df8671143e12040ca41e993de27cc573870b0fe225c44ba8921102e30ea0f1c7230f0e15bc3d1968d03c6148c9498883122a25642f985ef0f7e1f0c0d781ad086a0d640f481f51386271c8ef41f5876a5e1c37586b70e1609b44d389a324c107a61d2824e83c717ac2df8787072e2b9c71f8e231c5638e438583bf0fe238444b882a31242370c3df8c87033a19c416791748327048c13487a31802148c94988e910ae2f42091c2690bba20a41d88123164e15bc18085dd04d217ac0c941238bba20a41d882690bd607a440581230ade064e2c59050824707a42ee83b102e23894091968103c5048e56380af170d04765948009018207d40c9811d0672300a08ec269001203040fa8193024617ac05a811d2dee19c461a824b8f0e47144ad88eb10ae2f52069c52305ea059c0694123818200240fa82690bd616fc0c9858b17a6048c1d8880b07820efc2cc8fad2d1a418480b8af31c720a8c0bf8e851ec6067484241f584d217744148bd30bd6162c0c983b120a1048e2f5858b0b862f4c82740e1874e090417a8167115d030609180b50e22002413482e92e0a092c8db8a1f0ce20a1406081f501c22c4c57b8503159903863d181e30f0e47144ad89591212425c3f886b512720e02060c0e109f6177464080d90bd6162c8db828b0a0236ac7a980c107262a2c0cb83891df63ebc13c818b20a10a2e3d185dd0d3e0fec27d8c8101b246dc0f1856f0f0e1efc6d5896112b603043f988eb0726254c42b83f115b50a16599918884975c1413485eb04960a2c14a81f583ea0a1214ac295164e2bdc589865515990a563d187e303c61e1c1c0838b0a461c2c35982f5159d0a2e86883ad16720a2a125c2690bd6118c2ee9719058a280414a4123944602d400482690bd60ba414597e70246287c338824b17de2ca4bf38b57186a1e7c2b787870f7e256c2cd8c02849746dc51185eb0bba3d4c2c58baf049603041c9838904f24142091c2690bd6288c1458123144617ac23185dd058a0a562e18f4485171c443f68249231208a41d696bd05865ef2142cb0b15ea2b2c4228167116e2b4a12ac5750a424ba4b15945683eb2fac3cd8b4318e62b920f1c7a30361074e17b8548836314fc5aa412396ae30d42be8c02816b002402ed77504d10026402805d001202d409182d11a6a2f5c5a181671942433c5f280fb15c9048e587942f2e0a0e1202ec0b5024600240d882690f4601740e985232526) (q (ReplayFast.packedGroup 6 0x21940db8fb7266a3b3495f43239df240bc7ed8f711e7d0c760d882c58112202a11cd10b079506c611c80090b9e060430e931d054e3acc1de81b1075a0b120d8c0090b9e187498e81b11d650c3e2aa921a847300242e781810c3a4c7411c830f077e3ce2187c5cf0c3a16042c293572b0627a211cc009047257f2178d7111e4d08e608580090b9e060430e85850b024c742f5854307960bc420595f7034e043407b95711c9211b411882392ad63c5c12293cb094a0bdc28d830f2c663dda187c8e311ce213443694bd036e052c74942f79f1a34e495f42f1a7ae069a085c009077a042a16fcf0f0c663e1c6c58eae859b03f406942c580b208a63db876283df560c3db81ee83eb08a40fa907f086241b214ed2a505e1060612a818084e709840ed4229886608a2127c2731a76093a14ac87f0dee01147218b990939092e69d824a8517157402b87b304d2068a142d3131d9507bebd381ee84db00ec01e8eb683031994044880b0c160604004855d00ae09b4bd381a30f6e07ba0dec1bd1e1109fe3db81d684df034c2b2426d801206043328613018f06ec0df83c7018d034e25c80d2818f1edc8b181d70efa031a106c7b7041909a604c81ee84ab102c004424f9f0a092e0a681511d5908a6216843520e1083604c840b03dd07de80c8223211107d6217843720dd07beba389fa83d316242c3808a83c701340258e4e83af4cac8b141d3a9360f2a0dece8f031237720d8c40b076106b62d5924e832b526c0c9c335026906369eb82db2795060e6c68eb9062e3b420c0c0090b9e16f20b8c059083610ec32d86c509ea193a09cd023263e3b82092c0992a05048e98e855e823b493c09a931d27f103d6219857e81c3519cba340d388761462063c565258a18fa044c0090ffe200c2f294852cba1ebc044967f018e020429296b71cad02262f294850ffe200c9cf87af078e395c04492c52ced031e2f295832f4e068c9cf840b2cba1ebcba38059062251dc35640c183063b8205ec15724c502d60fb82330de607ba057c43b2249024e13f921e80fb07840578ab080bb3be47d681891c71002602e8b0f00ba01f4004809315fe02d459087a507fe02f4589818d1a8d02f657f8b2107fe177c40087ff164a2c9c772856f0cf241dc9df9088816b4eec3ff88010bbe2c9c5928b1309c2241a051d04b0bda3e3a02ec00900fa01745c6809301462f5c3ff8beb10022f9c86b8bac81471ffc5f585df163620049dd8b4317ce2f941d186210cf21e74aee8ae50a620bd43f387870f7e0ee44ad851d2156028a02ec07d0012017404980bd0ffe02d4b97890d1216238447b80c7100203045a992bf01ea30c2060d72f233a24544888929121a24c447084550dfe1384b8084a916aa0fec1d1965f255a19c4358971e816b1ffc05e8093018202d4049880118521e941ff8194816b024c27080d30ad202d2069c09317a21e1c2b79279178d03062f593bb0bbe490c5a38c0105ea2ec42de81bc817b024c3ff80bd2e5e243448588e111ee248406080c7818e200461485571861031e22a86ff09c2241c25483ff1855030640080c118621e1c9a685772389030649888e108aa1bfc270890709520fecb2f86712e3e1b94a178ac6817b2c6c60087870ade02f45fd92792f4102f658d87150f5a20045fe86ff09c250bc31b8abb15ce1b94165872b127e5ac45d8405d80fa0024bcf80930ffe2e842b787870f3e02f45c787e50bd63b945c585bd10ae049402e973721f236944748e35241610ac19696c311e6115c0e940bd8bbe2c6c9dd87ff166e2e6c5d087e705ea18843ce812281475ebcad3407d80fa2c3c03e8b29017a00240498aff24a22c9c2b78975102e25c449089ad13523a6c2f781af035a137458390f9014656ca05ec07d017a201459240bd801201f457f8093165249444ba8817031a5bd2051c2252a6d01f60048093014601f45c68bef17d61e1c3cd963112e225d44908817018202f45a18c7315ca031c37785310bde1efc26b86712eb102f60498b8d01822fbc5f5963112ea205c4b7890912e22484476879b018e02f414e8bd6817b2fac3c381790a622eb42f787bf024a135c338801f233258dc2c783dd017a0da2063cbeb17de2e345f385310c3103065f78beb2c6225cc3f988e111b61e6c38485eb16de18ec86a923b0ace2ae406380c1168631cc57282db2d5a475c15d8be52cca2f9a060c229101502f605e82ce80fb002404980c10146034c070925112e223b4490885700fa2f443c3856f238a19c408e86ef012649444b888ed10ae25d440b85ef09ae5d641f88ade823b49444b888ed10ae2f443c38921238a19c45e6819327660ff203ed25112e224844b987f311c2236c3d1807d0f0e15bc8e2863b0f8619c4598835718e62b449d98b812c12456203ec7090f462d540d88b8718e6435491d807d158e031c8eb8c3081c31e8c0498b3717420bd41d183ef05ea1e8c3f180e10ce24ecc5cd8621024503860708b9f05c615bc3c383a305ea1e8c8e2895b12b2258c8559097102e47043f885f30bde2e6c35b84d72ce25ab41c68b97155e05f437440d38012024c06080a3023a49444b888ed10ae5dd45e8878724a225c4490856f238a19c44b789092e5e23b442b8975102e17bc26b8bb102f2034a08ec0930f462e844e889cd0f0e15bc0708b9f023a11b409c8b8f0a46) (ReplayFast.packedGroup 6 0x1ccc7d18227040a00144a88009081600143778009035a05dcbca41ad8f6e372c8e7831081571bbc3a480ab0e1e06b20d7c6ef09f659a417f8a1e835b59e4bdc419588ce5f9c0c085f52f0a24520c8c09707820f1c0df80050012048c0cc819727021f3404c933d0dde475c0c68055032208b457c827e83230b3c9af89691f4e1c3cb0f418d8ee2025a0bcc2bb2dfa4f5a09bc7b70a29048e00288090baa002204bc0051012002404b85d48147028c82840978012048c04b931d2d41025e00288090b86025c09185a902e600242ec80050dde05e43978741093a193c8828137048e4da4ac18295229505e600286ef0012048c04b85a9143e04dc0bc80050dde002424e850f143e1764ac182eb2cfd04de0918097026d05e624387490e1e196c8a541378012176441483b10bb2113204bc0051012170c09185a900120014402880902f204dc04b812282f3001400485d910521fac1d89583017609e417581b51d4659fa005c04b0015048e00288090b7904463db840b2cc503d616c91eb112e109c2168e8b109a255477740ab8dde106424e400b85464982002c005001202ac29a84690da61764005952b0a4a1fac044880b0f8a5a843e88b1681a70f240d140ab800a0024055800b0bb244e2055c0d30792034c1e083c7037e065c887800502f205dc0b980ab001600242ec85250fd602242a1880b0f721ea43e2855f0aca06d42e187d10fb207a41878211069607341138b17024a0a3ca308dc907a2179c180811101ea045c09189b91d7a2b02091c1e31b7a10d439281231ce6246c70a4123a286488c0a38e8e822f3c6c73e8ec91b163fba07acf2b204e01ee0a3807a81a7045c07a800502f202ac00580090bb21494044854310160f143dc87a90f8a048c06985870b121f644f48ddb06020c0c1128303198a01ec0de41378796533c8a5411781ea002c044880b04d2034a07ac00500160024044880b03665a82055c005001203d407f80ab22e61b4c33d40ab81ea001400485d901fe04dc00583c7035602ac29287eb011205940bc933d2d5e065c3e98d29092e202c1e483c10f521f142af8565036a1f443ec81e907f60c3c012834b05e607e41138fa70dae0a1411e811708ce4afc0c084e1205a3bdc66a8d8b1e79060648f8afe822f0644430885d0fe622b41c68b510cb22d5a07ac00b001200142ec852501ea1ea43e2811727ae157c2c385890fba06cc7714117801200142ec81a681eb002c16240d3800a025eb5080088017002400285d90382002cb4c952b1516025c75983bd0451025e0e08009000a1764a159571034d002e00290dd00110016005800502ae04cc08b8da10011002e004840b0302025c3d48005037606fc1e383c90782458c1a58cb707da1da43be8307032a07a410882270016178c09280d9035257dc147830101a5002e0048097000a06ec0df83c722c61da43be81950302002c1e083c90816063407a41958f5245141578193887e158207ac7b90fb2179c07a86c6831b32dc20587a9033201640eb85650b0e07a436b841a81cb3b8480090411cf2413c82a8f5b0076053c02580e50546546c21b92c6824b00d44fa975c81eb4afc7b481851e023bd2069cee120463b7479340c18aba015c4fd409780160b1203cce2301823d6a005c1c1000b0024005809701ea01e4069819f09860012069c19f01fa034ca1481ac80f303d404b81810112002479c80790016060404b80f50112002409282a71e724f5c146810301a60ef440587a9142215843bc940111be348a092c097033d03d604b95fd0011025e54580970016060404480091d6656840818125031a03d42f19103278647dc2b080750a4e14a40c995f681eb00240448181012e002c7598125031a2cac245810301ea47dc4c281032b42560c0c995f7034e14a4137419386124bda0c6c7a9101504962e7861501eb560c1064097951603d4004880703661ee4044800b012e0ef41df81810a8637f41a9824f044201ec72d40f58112202c004800b077a18542e7827e812f2cacad08103075a57dc02c8529012e202c3d481b30ac2440c2af40978b9e185427c85070aba0a2c20d400b83020024005809701ea3ccc0cf97bb031903d604b800b030200241e280f528ba3f5418e85890b0e3f5a07ac097030209ac00583c5012e0024080935704ea0b9418e8a8b0f5203d42b08cc7137a042eb17916281eb1df42948124812f0efc005c1810016025c75982391e65025e04b83bd0326002204bc1b10112002403c800b030200242a1831d0f7237f47df82a71bee0ef41a9824f0442017421980971ede17b40ce83631c9a450a04bcfbf00ba10cc1278df701ea23fc47d8eaf1092255472d400b80120604005810b032a3ce2005c1b10112002400580798366202a005c3bd021606c40c080890012150c40587b900f25eec0cf93cb27ae0a6c1228259050e04d49278031021a021c0a092331b2e106c32884df27e20fd400581f5012e4cd44b68255035e0b4c44b884d118a52f476c868284ab3e1cabe8f0e812f025c28d88ff055a405a04bcfad187e3c3a03cc0792b62093c1ad80f30442067c9eb80f7012e0964143827f0bc6037416f8323053617b4156410b863a042c12a82698fba0f2a12ac10b00120c743d481810a8608e412a95f7004e0434134819d0796387c3ed82f71e2e312417894bd1092))))) (q (q (q (ReplayFast.packedGroup 6 0x5e439183bf006e1fac0bd808d1b2e360463c98051a8900de08a80ab02f6029c74480052aba00da055c5ad0bb23a2401bc0210e46240ca7b8005061a55a499a80171f2e0a8c0de402b805600dc0bc800507560d942ef87e9000a4eac3fd80aa805700ac0bc8365006d00ae0ea880b077e05e4030803700560ef406193d723aa0014aae82fb068203141ce8a1f0e22231cbc99388818b0bec1a0845d0b6a44143b7870f142a3b7a061c06102f200dc9eb91d5077a00ac00287cd01020bec0ca834b12020d0488286632c3d00ae9eb94f7018a030c12e802b1016037c03f8081010600141de91d506b61c8cad8830d2aba0bec01085930682092c7cb81f1031a59c41078110806f0604667880b077a00140c080370b7e01840ca40378362060403083bf0b4600143f58e891bee00dc2418723198a0c340e3c2fb069624043da818d0682089c14d961e836307540c04195aaba372c7fd85e883030a9c0ce81812d56001204dc7b52c3e0d02030c06102f206549eb819f29e24a72030c179032a01840ea836480c31b2436886d902f2065403096472f52026c00296ab10161b2436d8499059e0ef40d881c70c823f620d8cf05000906561de8179000a0eac0ca81d5089d06560ca80050ff624020cac1b1000a065419783ab02f2113a0d8c005032a0cdc19786d10db21b241d58179239e072c36c86c90da20454b66819d239e1b6c002830d10161c8c0eb96530a1212843a081e304ae4e2c0a081b0839b00e439d41b1853606c47f98c9d06ba228c41881cc836337040c681b083c74eac01981de83af1b6436486d1022a5b342ec880b03c61c8c0028021033a473c18681d7266a40dc14d81bc83c71b44364832483af1b6436486d1022a5b342ee8f9f2715073670889811ce106f66e081b5036340a46cb81b11c3506d60aa818c832b0a9c0ce8181877e202c3918181077a0d4a0c0ca59246a37f415181810442003cc02418d84420b5c89d835c82ab05440aa41819bfa08846e082d7112e21344d08e5a82f30ebc00241758b4216f20aac14702aa3c32090cd2b188233a40c78c828047008c1a7411ba93233da08bc43b01fd04467238de1053e0a8c0be8e5c81ff123ca4a40138b16004a07ad11b083502160428ed481cb1dec0ec4085810a3ee2069cccd1a0503365198175006902f63cd94170f8502ee3db840b2d425d1c06040ab827e57da043ca8b263a493c04380aa812f1edc6c9401984924a72004c7670eea1dbc3bc9134800b025c00c800500120f241e282ed05c602ec3db840b04521454b968c3d00b102ee00c809701a5029621984352065025e04b80a50012176400280190e7a1cd41e483bf05d23ccc759811508160c040bd8d6f1ada473a052c019079200242f18019000a0b8c17493cb013b4d5c0cf40978012173c044c5d90b79006600480970f6e006429285d92d42452c85985352a565efc21e841b08d216c4536820b0ac500660048005003202244048805018d022600c800908161edc04b80892b06068c0d397a700b25d1c0f7910b0d5a27d40b0822b0aca10f472481bc81130064004840b0f6e1bd40d140278cc25f4a00cc019078200640cd8089078e0014391809700121edc8b187691b961dec05e81b5060a0d2c65b840b06021bc48eb8027051d022600c80090f6e03fc1e391630ed2372c3bd80bd069600140cd81990816025c3918089060251bc94e809d20461cbc64e818d022d022600286f1003200243db85cf01fe0f1c8b187691b961dec05e8305069632dc0cd8191033206ac2f1840b012e022440281bb004e4c4c148809b2b7a19bc1f58999195216546cb8207059e039426b846703025f9c0ca85f50eaa11cc48b89092441009e21c82270d1e266200cc00908161edc04b800502f20674ba38019004e0ef41d881d90696372c18886f123ae1da4052811108720a4a013c2391d6500660bc819d000a2014004840b0f6e025cafb809902360c4400c925b290247548eb81910db21b5436d95a129ee020c09f84992eb218f4aad40198012102c3db817901320c441b695f70236076402c80270d5a0b9cba3819d000a178c04b820f0ca21a3c38783e901be040cb3881f301760c04a7b80190dde1d249be826d039a39e47c68f2720923f3c82382a3028a086c06640bb8012102c0bc97470f6e0264188836d00b257dc01386ad041e001408d81d90d1e0fa4081967103e6037c387893306ae0b9c0ce88050bc6025c39180890a86096437880bb26be0a445a2867126fa1b640908ebb027e1e040e681d71f1a400479390491f9e051410d80f483af0604bf38709202a3aa20e6d1b9208105e600485e30f6e025c0bc82a71e660ef40ec8dcb0ed21dec89a41798012067c3db8097000a55c49eb93cb0dde1c4c0bc8209048a07341de8dcb03a7527434641cd83a63ce20dac1b52d2906f61de83c71d6506d681190011cf2388c110891a829b05340a88fcc829b3e1c0a68eae8363246c73a411d8f5204720d7d0231eb2061c70d41ad8e6601820c8d1d7253a47520c6ce791eb641046cb84ba82473c3c6ef817f1e050446314870f022102ae292855d0abe1ecc4b24097800a20242e18005012e06ec0df818d0dde0024091819901561cbc1168ca9137a39fc2ae40ab812e0014404818d078e06ec0df8191035e048ca4e819900aa0f0440280090156) (ReplayFast.packedGroup 6 0x1494c819f0b4a321201bc98d0019009630786cb001a014c36980570bf213543bc876d2f7e05d402386270c52182ca4689e513ba277c4e4867512b9003600680250eca0fcc2de400da93a0f14006401d8212111c502400d801a00741e381570eda3ee200ec00d004a05d436586c3003a162ca7c85bd0bae39fc405401d806e0f2c0278037001a009436a86270d86537414880e5003a5ed462381f1047228a436a86c30522189c05b83dd03aa034a00ec00d004a05d436586d50ef61b0c3a48395003a032c5448d7729b6132200ec02529160072072c6d50d860a4405b83dd0c4e081a065c17529e62a0c32e404fa93a05d40dc80250256189c0ba86292ab600dc36a80830d860034a6e829102b253fa00ec64f12050036027800d003a00940ba86cb0d86032c73f93bd01ca1d242f1819901fe0972072c1750ef6189c31497b12ab631641198c89019f001451a40cb804a032a027c3c1003b00dc1e5800d006e013ca528a090d961b0c0b08ba9019e39fc3a4801d1a3a03940f58c0b0462079a072c0150d861b2c3a480b7007e1b543bd834305220014bda8181029646d2067d4d902ea1b543bd86c306860a440028a891a9235dc68d932304be2892027c175001a112cbd8822d0c52189caad9366801b033c027800d004a1b2c3bd86c30b7a07542cb83c7067e2704002808d01ca1d24bff825c81cb05d40f18a891946360c6ac816d19b9033e00683cb004a013c2e186cb0d86032c3a48509019d032e2de81750bbe202a027c00d01961dec1e3833f000a013a065c17503720034012877b0b86075432780cb01ca0cfc027d4b1009d03960ba81b90196362407297cd039618a431386a30ce218b41ab955b010610fc4008a2319da0444bd68c0b04b20c341d4820d198504460ba86cb0daa189c36186290c5a0a444b48a8f15364f5c0149527202a3bc4381870914b90036006802503aa0444bff876d0daa1dec1de919704521b543bd86c3045504460ba80011b121b2c361874915120f04a6d8cfe801b00942de85a50b860f042368175000236240dc81d7016e079407283bd024e04440de9515041a07cc006831b0a66354a072d4d119050096307860b004902660ba86270c522d940b540258c2600943b687790c5218ac2fc855f023e062ca6683910842523404c80e514ad02662fc811f006e0094090818b1af6353c31586290ef21db42af94cd07221084a4686cb0c4e1b0c3a495d12c021dec04c833d05a1062e2fc864f0eda1de43bd87651555048614b94dd2939047e2fc8025006e35ec6a7812102ea1b2c3618749151236e204cc64f02ea02dc1ee86270c52359412b8d7716322de2012cd4f006e0094a4585f9013205d436a86c30522537408f8d7b10122a2467f8cdd198225e46ac411f8daa17e43bc876d0abe1deca45839b0bd6012204cd3d70341013e6448a34804b1db43bd8025078a0d3a012c7790eda00dc08f85f90abe026400a81cb03ae17ac05b803f07ba1dec31387651af6098c19f802503160d14027881f28e233f20c5c0b707ba1dec19f8765004a1b0c3658749002a05d401f876d0daa1dcc31489691912020c46183d91aee33fc6518ba903163642131c037023e02641b3876d0d961de436a877b0ee61b0c3b28c0b052225a49eb80811c1e0d520b5c1750c4e18a45dc411f8ef21dec08f816b0bf20682114c229044e0d3212ec76d0ee6066c4f84257816e34243188d7684ab182c125c5ff1b61092636a86c3052202dc1ee86271ada350c6da8d172b5a39ba11ec0b7007e33dc7918d548473097c1318c428297052c0a28c7e84570d0433441b38b0606ca114c0b707ba1db43bc87730c4e18b43b2979d1d3908360b494d12ece54520dec77b068206f4a47420799be52fc6128ac083030a5c05b8627030107ce68a85ed1a2107c605b8627189a34245978d7683d702dc1ee86c30c5a08c496e41e582d233cc0798ce283c735a46bb89931919044608897cf043634120ebc0b7085a10bc6cd41cbaa12543a0dec0b707ba52b20d8d3ff00090656ab88d368303337c6748c4104ca33fa0bac371293904ae05b83dd28b5048e299812a82235f3c69640e598de31ea027c04f009a32aa065c0cb29ce330c0c28c82818b304c1898bb28187557400240a7a26207ec1a587b52839029632989de81370004002809b05d20b8c1ba83670dda4eac1ba81fb12020d2c3da81e4813700047f5800480c30d9c0fd404780ea01ccbd840378eda0392000c0010eda00da015c2fb2262026c1a5400187820002005c7b122610006015800b000100de480800480171dac002832b03b1000601b8001000a00ac19b832b065e01840bc800b000a4eac0ba877f0ff6202c0cf93d72aba3fec37787fb000a4eac2f4845d220a5d94744870f0e5e12740f5834b041e50349818e9080170efc000800500560cdc1978179061a067c9eb800a806f170c1df8001000a00ac19b832f02f2217c002830d00170df4ae08123028e2e547a78ded1ea209844524001800a5aac015800507560674197806102f200dc1df8dcb03aa202c377811500020b9c0bd80a71d19000640586ef0e46001418685ad0bb205dc8828e8d1d120084879872f1c3e0b0c7cb933512da088c00b8047054660140c680012056029400540ab85da3e8a01bc80b000a240c01581150756067419b832f00c2)) (q (ReplayFast.packedGroup 6 0x46e0069382823300341584111801a25ea07dc00d027d03d6006833281cb003419340d3801a15e2066c00d225d031600692ec816f003436e405f80be16e40528a7f1006029402f85b90bd6033454f898b130e29c44038a9b0bf2202454c80c5016e29ea066c0a50bd617e44038809153e262c4c38a7115362a6406280cb881629ea062c7850f3614842b58997252641f47d786810cfe2564078882123f9029640180a4816f07bcafe40a58186029204cc6fd0e0630a202fc05f0b82563c05b805f0132563c1ee88071012294453d8a9b14e22a6429b88ef11e2236c4b1889521f2298c33886792c862a5205bc5c5016d026640185eb0132170205bc7b7288102b6a3380cc80bf202402f40718f3a02b202fc05f153201c402f808790062a7a038c00d100e017c03885c10b96021caf3890106ce1ed41a581f9153629c453d8a950f0a15ac33c927680bf00342e085eb000a283402f8048815b1becb6b4099ad4202b2043c05f010d01c605b8a99001a02dc06288070b820264038805f153617ac0fa807506ce0efc1278a7114f6262c4c3856b1f5634c40fb91fc80e317042d08070818b02dc54c80b710062a7c2e08099100e02dc54d879b06a21bf43f18a0d2d4229c453d8a351482147c2b580c5152a4ecc51683b3016202f418c8ee8818b188433c83b880e300342e487eb14561a1c3cc8a9f0b9217142e380c500e219e454a40c5949e2a7453c8a610f422a4a05bc5c10bd6200c002800d00be02b2052c5eb015902662e088072d42170450685eb0092200c54f80970ce22a6437e809880e31bf42e380710fe102663f8897112422a6c53890f914f5025e3cd977e80eb0d9c7a640738dfa1c2452f407194a22a64371897312623cd4393406f996e025a02bc70b01f5015616e8cb080a70ebc1bb405184e213c2027cdd504cd012ebdf8d3e808f0f147eb40379faa3ce2012c429080d005610e8c50801b0034025803702be05d43b686cb0b2a4e742c584472cb21f54405400d801a369c01b80b7007e0f74369877b0c4e1b0c0238e512582013c6da802527ca531c09694ff061a005465c83af009a1cec1e1824929ba3552012c00d1b6a02dc1ee8e511ed611b46d380370da61b0c314862b19360094299814f118e03d46ca87470196295413d404f816e0f740068f6b02ea06e2023c00d1b4e00dc05b803f008e36d402894c7061a005465c804d0e76013a028c00d1b6a369c05b8c9b0a6605d401b83c7180e2f42023c00d009600dc3b6804719362404a634047801a011c62b8175016e014423a81b91b3901460068da7016e14cc0238c5702ea1db43bc8b61148a07840c78d6d0002157a023c1750c52189c02386a2809f0f1c6aa404b806e003405b83dd1af636d412a804b1ed61814027404b816e00dc006804b18ae014c028800d006e4f5466b94c702ea02dc1ee862700e6061c6b697dd066e301cad68b7a80a700346d38037016e326c299806f00a311d430d8d9c809700dc69e8025008f02dc0068da7006e34f4b578c9b19ae14cc023818514e1011e006957118ee012c6d380371a7a326c0a780b7262e09642178723007e35b414082871a8609ec6498d16806f01440388075006e05d42ca804680a3003467b816900a200dc0ba80b707ba162cab292c50a86015404c808b088e3dac01b81750c52189c00692c501ca36d40628db11b3a02dc02b805314920f8426c847514b6065462b4099816e00340728db5086200fc0a0815b02c2326c6aa8cb9021e08943214057801a015c0298db080af05d405b8627014a293a029c175006e55940068cf700a655a40694055801a014401b8175258a03946da8cf702d202dc1ee86290c56026402a846d1ed63e8c28488c70282058420d8d551b2a0894465405580a2015c01b8175001a4b140728db52aca33dc02a80532ad2034c6d84057801a014401b8175258a03946da86290c4e02dc218956507ba1db43bc87730eca2f145de95ad0cee3a74186817513a6003467b816914de015c02940e582ea5f4202ac6270c5229a2028c0b707ba00340288e5108da00dc0ba86290c4e015406294b519ee369c0b481531b620c546ca80cb0ad214ccbc48c9b2916034c0ba857b14f1034e006817500023182065c00d016e026446587470446350a039ca4902ea293a028c05500a201ca052c3e115190146006803702ea18a43138055018a52d46d38db1062a02dc3b6877900a215a4bc483e10ac22f82028c0b7001a00dc0ba86290c4e015406294b519ee369c6d883151b2a0f34028815302d210c401f80990e8e350c111806d11aa22f41f380a50a864c1433a8404814b0154006803702ea18a431380c5296a36c418a8c05174d01ce006803702ea18a431380c5296a369c6d883150eda1de42b081e080af537411e405580aa00346da405582ea06e400694b5006e05d4758404782de05d4023805700aa00343148db51a4e365460280a4806f0034125803680df05d4313862916c500de404803680a7003408c9381023500de01b8603009f00346d84037801a05d431486270d4636d430e88030bd62a242e780ac804b05d431486270d46003405b8da71b6a326c2998098801b009400683c723d100960068025006e05d402380570eda1de431386292f7e38a4a4689e513ba277c33a8db8806f0034038806f00a601cc03a86d5006e) (q (ReplayFast.packedGroup 6 0x359c0948c8b02b6070c67388bf10562304466803f01923584079810118960edcab48cca8193188c31080c882532304091c84916fe32ba064c4a70805003e0e18ce7117a211c6578063001e322c08781230a66049c094400f8c4232bc46088cd0586358401f88bd0386339c15f8ccb109220c4464891310ee013403182b700fe05646a582311aea0194036821d042e08846838d1f1a5e0714013829b056631b44d0800f01910b0e2a38de880cb189430f806501de03a46978c4b0f9a216c12c81db1a0d0ade9c582c31995070e460803f056e35c2079c8bd119232bc02680630c4210f431f821100da03cc6978e5f045e347c0e18d0683e31884217842d086210946b38d631aea35840af810703e255bc109cd1f0426341a161c8c1057f21246578063268d0ade657804d0c4a188c0cc819b199631b40898095101906260c4817d1896332c99e8d6a83ff10bc0ff425b8c4a187c18d81dc8463188430f87bd044a10dc34141ff8c46187c29983e68293121c6b54145888e4e5a0a1c60d1ad5018e0318ce7028a32ba031c0631ace05246574063995e051c6a58143191630dc03180699a3e0d24095406380d2189431081ff10f621f441a806318da066c6b8406390e2051c6a58143191601a4312861f00c602540478ccb1896443c87e830d03ba341a031c0632aaa356a115c1ff1a3d06b6543800505f6458c0d6836b2a41039653182bf01ca08ac37f8a9f153629fc3cd917d14e108ae53882bf153e039454d8a631f7a2a1c15b82bf153e039454d8a631f7a2a1c10586e31e6a039454d8a630dfe0afc54f84511f7a57b45478231145229041158a2d150e29ec350818b152a57c4a854231953e2a6c3cd943f150e2a7c54d879b130e262c37f897312e224c449087270ce219e4340867f25a62a5451a96c3285e2904b568a2d07665c3411881c119d5082e03896a081cb0afc54f8a631e6a29c407282c314fe243422886ff11c212ac49885212f161d4c12d40e581ca298c79a846d0e46494453d85d9100e14442e1908081cb29c45318f3512e625bc4ba88db0fe6242440b82c30416176429287a90fd61b8c3738477151e0f74162944101ca0fec338868912a62a52162c5670b065bd454342c3a43e29fa105c975102e25cc49888e114e2298c22886ff1e6a1b8c393867114f65a3c86284a9152a2a1c1fd87a70316172c336820b04d90afe15f846d0316170a15fc2bf0ffe2a6a15fca630f720afc53888031b12435c53f42bf94e21ee479a846d0e46200c288978920f624142c542bbaf1217ba115c3b3059608aa056c30b01590ac6308805e855b0b0c7b742a98bc6554a0d4c1a9034603e406e42a58a46058a050ca3d243e28e203bceb1014201da133c27f258a04da11cc2391f31096e371909b2352096c4434243844e16ba0f2c1e51f11052e3db814a824f0c340024087a38a4ca48e04073926258fa038c40b024e20242c18071054a29c42b396ad145a021c0398a99153629043c2879b04860ecc8b480bd287225c44b78a8f21564e9c98e8a3501620c6492a839f02ca25fc15485c5285614942db940b04cd0aa617a8a7f133a173c64f412790062a7c03888090b0a16042c18127145a2a6454d8a4114520ecc24a955d1469049e12b908f24b656642a784150ed21ddc1288126854b173420b4071901201c42c18a9a80e32a6454a8a710f0a159c3ce86fb0cf21efc4b087f300e2195c1fd81f90e190a7e385976c831717e430786130c16062a118d4971d7e1caa062c24f018905be118816e853308c43dd418b8462062a02fc23100bd0a5e1188a06815b08c4056401d84620072055c23101550576118815c802708c400941e9846207a2092c23102490a56118852e852708c44cc428384620a0a054c23101510a3611884f6851708c481c428784623c2a140c23118e109ee11886ac84f308c44d242758462507a138c231111d09be1188b1e824f08c4093426d846216c2135c23115ad0416118810484d308c4548426784622342132c23114d5098e118864884bf08c4501425d846227d212bc23105c1095611889e0849f08c44e2424d846226fa125c231225500d61188034811708c4045424984620dea11ece53202507960f2902c8473418c2f6905c803300649ec41e38dca078a118c23106ce32da118c005131908ae62e948284531e6ca1a9482841b32fc0d140a1af1202820b7c5fb02dd081e2498d3c83f70a8c72541f78ffe3ac20fac1450bda10cc0108543027a480c9ad41f3828a4d1a0f8c449195103ee07d95f683df55c406293d683d717aca9641e7896e4a120f2c5ed2061078e11f82cb0551059e0b38c910fea1d543ae890f0b3a1af435a96de83c3059ca5541d7a10a000482741d586020e820e5c447271d06f6ac7866b0b0e1572072cae10f221934a3d962f01ca3a920d6c1ad16060bec1b39163004106b618681ac8373173c189955d035b0014533418b80be1872029c053031506862708d4c832b051c14c835e83170d9c053418583f607140534181989e26020bac09714fa1e7c54e416f8bee017a0b6d77927cd02d604f91fe80bf183c02f400d801a02d20b5c00d035902ce00680b282d300341264153801a12020a7c00d1ea5052e0068a2a82830034b31413f801a0afa096c00d090904ae00682a4824f003458b4121801a473a08fc00d2a31) (ReplayFast.packedGroup 6 0x206c03484351ae900ce0068d5d001e359c6b58493006501ae0068d5d001e359c221806b0a86050c687406b995e4f54645810f00760134312862312aa212c427880f00d602fc625808f00d902fe0068d5d001e359c9ea8c8b0076110c6b18caf009a018c13a8197042231b407391b280d700346ae8caf1ac6003c6b393d51916010c6b0958f08da0f444aa884b23de214443b86250c3e01ac21a8d7504e24e246978d0703b619f412c87d31895010e3118621008501b60cb8c6c803b11b4ac78d60801f003c6738d63001a3574657804d00c61894311806d191635ac9ea820727ca332c625810d0072024440780b3109631b409d801d1ae102ce073800d1aba32bc02680630c4a188c40780bf10961294253813b1ac2150c942406d801a3574657804d0076043c6b8806d0a86151c00e8d6118da4a1407384a5017e02cc6b540bf8c4a188c92e40b3801a3574046808f2b2a312a036cd71195e043c01d800d1aba0134312862312aa212c407808d1ad65654625808f012231b40ce8cca803b00346ae8caf0a86151ca918d60801f358c00785670039009e31186210a8e101200ec1ab00be35aa007c1f5195d0036311861f001e00346b3842f03fe0f941f38c8b08da35ac00e8d6308ea312c69e8ce700be17b4bc485bb182600843d4969e803b00346b38caf0c4200746658113004e01b46b0401d801e00346b381ff191600740ab861f0c4610bc6b583e508da00fe02f85bb0b4a35c2013c00f001a359c00e86230c3e10bc1f2846d007e009c7cf403f8c1e35aa00ec00d1ace187c311800f085e35ac1f2846d03fe322c65786212716332c089801d00da358402f803e80db4eb49e682c2807f01b4007800d1ace07fc64586230c3e10bc1f2846d1ad600746738caf2716332c089803f009a018c3128c390876045c6368513189636fc04a810902fe203c4068d2f1066206c4138d2105922602036c00f001a359c0ff8c8b195e4e2c66581130c42009625280251ac2009e25b8d70803b18442e1400d801e188c30f80271ac600346738617003a0f9423685c31ad500760138d63088e0034673815f020e022c108801d191610c421281f11aea358443d815d2ade21c46a5825b1a0d00360138d63001a01963048d6a801b009c6b18447001a352c0b09802801b35ac311861f001e01b4625806508da0f942128d61086235d40138d6308fe03a400e8c8b031232bc0878063186e1e5c89e85b310ce0c3418d825907be341c0068c6d0e620b32032c0e9004e358c657801d1916043c01f8065084a358461c8c6d07be1532036c01d1916009c6b18189088e00fc031933d278a123c07f8ccb094a01b403284251ac230e47838c6c80db1c4461b80ef01c634bc636873f096a02ca032c189195e01340318c7d08e234ba013c00f007e32bc02680630c46188430f842d07ca11b46b580271a9600cc67380f100ca1ee43ec8d75044a0802032c00f0c46187c21683e508da35ac23a8c4b0066339c0138d4b007e32bc026806300ca332cbbe93811a5e559411085eb292d019600786230c3e10b41f2846d003a322c6b5803319ce03c4657817d00ca07ac2c54065995e188c310854307ee35842a88d70804f188c30f800f085a0f946b5846d004e339c019c60d0b85009e0b08d6b004e35d422587df2299009e07886230c3e003c21683e508ea312c00e8c8b1ad600fc657804d00c6188401387b904020864111821f1a3e34bc4d58d06804f11b4657810f009a018c31286232ae231b401380bf27020234665880f02fa219c4198b10804f182cab2401d801e00fc61b86230c3e056c0138d7508620f94236803319ce01946a5801d1ac611d46258131025600a406980bf0f6e3a6200eccaf009a018c310861f003a34bc11180ef00da24bc033c6830f72072a032c0271aea08940198ce70c3e188c007843107ca11b40ad803f195e013461b86252ad204c40958ccb021a01946b184750c8a312c4079571012a31b2032c4470c2a5f0c2c640338c3e188c00780271aea10c41f2846d02b634f49ea8c4b08ea358c6b58617285a38040a2402782b630dc0138d6302561f2c0e540278066358430f8623001e009c1f2846d02b630dc23a8c4b2716332cab8812b18da0d84805403382b630dc9c9812a804f112c0ad86250c3e01ac033842d084a358c6b0825f1a5e004467381f1020e21ec045956f10e2341c0ee81db061a09641308607189500462258063002231b407e84b900d221e443281b70bd6348a008c15b04be34bc2258caf004e09bc6548d4b0022347a013c6250c42040c62580271a3e0a840c081fc804f040c6258caf00c6198401385050fb21502013c66126fa3c440198543004e0a6c355813c801f232446088811062003c211806b085e10b421884251ace358c6ba8d6100ca34bc0918c8b00d203f40818c6d18962604abc829b0542129468f937d0066009a034c6250c42056c654822a80cb003c2128d61086235d42168d63085e359c21188c110621d146b5860929124f1416684a5189655e4636400f8386339c4608849119221dc657800f01be0194079400f8252322c01f88bd001e359c657804d00c630dc03680c91a5e088410a80691a950326657804d00c622f401f806d0422003c6b381291916056c0e18ce71182212413c8d63019231b46b8819d01e707cc66540c9801e)))) (q (q (ReplayFast.packedGroup 6 0x6acaae8005150e02cc05b85e3002a01bc5278a5314865c2c5b4406f800a2a1c54f8a6318ea2a6a00ac0b7033602ccaae8005078e07041e481bf10161bbc6e580a1002a28b4102871303220a4c04893f700dd00561e381bb003602dc0cd81992aba033c00283c107920a6c05c80111cfa0a8c7398e671cb2005472240b9878e02e41a540a1878e06ec00d834b08160704059880b016e066c2f185d92aba001406783c12fca075454d91d70f3628b438587f112de242405083b3002202e61218bf90d1e0a4a050c0a1147502de0e080c6816759742f293bb078e070413340af81b20492019c5212526256447487852f12267c8fc80330a76089417a82f927cd026e186819480f7088403d40959e9a28d2048c251027e046c160408fa63e3f1418f9022811b1ea4a00855b0c3602ba032ceff063240d2028c18b101500de40288091d620f24402880901360ba402883bf006e1d1c6e38f6f00ca55a47994051812201441e48805011a023a048c2e927ae4d5c1e48805011a0692028c0510792201404681a280a30f24ab4805f1b460f24ab4805f022a0b8c17483bf078a1cd43a1873d0242001404882fd22660cf402882630b85024609081cf0e3602da047c3bf089902360b7809a8087201c54385250bb21fac1b8814b194e20141a596a1229628d408e83ed011a010c0d98265082a10441078bf927723a7c0e48a98811b0dc4b5082050b1206cc2c3829304ae0f2a042c029005e1edc0604079a84e0012036c739145901ae52880e5153101a62d0824c80cf1ea40de40658e7a054a031c2fb24b501363c19108809706b401040438efa0a5a020c7b1010900fe18282aa807b1f9c1dc403b84ba012a01cc249055d00ce3f28d5e804b51bc05c83448023060c58e400f801e4f5c0bc800f27ae00940d58011000900960128f4f03363d9a012c00f27ae0014186806106ce09f41e5819b206a40745ca8f40802301841b38b22801f003c0128f4f00220014799832f1eb2054419b8f51043a37b4074830d06ba229c43481b70bd63d9c013d3ff000100960cd800f1ecd00762f580011c7d003e00783bd001e0f0401383bf06fa57040938b94801f004479994c7061a009400e800f05660612012c3c71e6500763b88024801f06bc00e800f030e3d7a012c01100723ccc19795c1066e00cc10e830d004a009a01cc0391e660ef41a54039a98e0042019cf7302fe381a013cddf02fe3c3a00ec01d1bbd009608981472f1d00760c38f26803704bc8b14011854e00441e080791eea061c6eb40119d4237b40c7807907820a9a007cddf1c2237b45ca8e1a801b003400d800f056235aa006ccaf0022322c087801b1ace00e4020884b001e188401286230c4a32bc0088c8b021e00cc026880f001a357400784411a4a312c0478d6b18da121c7fe401b80360194007401b801e007400d8c6d001a35740a48eaa803b003c00d8c6d097a35c200dc6230c4a32bc0088c8b021e00cc026801b1896023c407884b16fd006e0068d5d001e2d34016800f001a448c6ae4011801a357400784410c4a187c013815b00760044625848b020600745a683f90116341c01895512b5e096496981db26fe01a2008c00d1aba009c0ad800f088232bc031861f0022006c697810904be09e472f822f007e35d468f8d0710f62204215887110a23584a92889d061a150c13b8132803700440068d5d004e003c61b801b1aea10ac6b094bb0255006e01d802702b600346ae800f0882189430f801b107200f40458069046621ec683887104e5006e01d800d1aba009c0ad8033001e1104657804d0c4a188c440806901fa31b4047803d106a006c0868130807b003c07e8c6d13020a8c6ad40118076009c019800d1aba003c2208caf009a018c3118621007a233443c803f1a5e03ac40e8913008635d4034810719ce00446b084051ae2150c2fe87f6808700ec013815b001e188430f8066807f009c0ad800d1aba003c2208621021209e472f822f042500f601d80270066003c0068d5d195e013403186210c3e24ac40880e901d6339c697861704e232b46ba87b90d0500ee0068d5d004e056c007821104f234bc11082230436352c6ba8d070c820cc2013c00f001a35746578d67007235ac24390ef2a3a35840188429004e4f9446a8ce710a608ec01f8cca8073150c007800d1aba32bc2a38d7103ce3582019c00d1aba003c01d8c8b007a341c01c8c4b003a359c081848b0c42282c2208caf24da174c26283f926aa35841258d851aea151c6a584df0f7a278a00ec1030882056c2e9808a801f00346ae8c370c42003c6b38443003a00ec5058c8b02b604ac3d387b30b2100766b88033033a0072019c01d1ac632bc63680331916043c059808f189635ac0078d671ac600346ae8caf092634a4ac78d610086150c6b885f721c900ce00795691acd00766b18caf1996044c00e8c6d012a02ca00ecccb003a02340488c4b01ee00340198d5c803b00746738caf022601343128623101e212c0f94033a70a35aa00ec00d1aba003c6b384431ac632bc02680630c4a188c0af806b1996044c0198c4b007203b4048880f101a209c05f8c6d01f2022c108806d1036322c213801d2b5102fe6578113016501b63118625195e01ac66581130066312c01c804d0122203c43d8d6301da00346ae800f1ace110c03180810422) (q (ReplayFast.packedGroup 6 0x4540398a351b8a021e1e2808e80cf01dc40482e3100a0bb42de85d5011214940bb806680ef20241df8037100220141e4801f0026427c2de4073878a0a1a033c7b72d6e04dc2b284150cdd016eb508a870b7a3edc20581d4808b08bc0224053a79e137c32d404d900607da020d05b290d00ae01582431e0900be00d801e80470c1c01787b7082e008a01ed55d003f003453d40118bd61a5a006c073153e007c0068a4100820dc41a58a3505ea201454c87a303f200441cf9363007a28b2008c1f9146a1bf43d583712da625cc448804d079606ec6e58fb900a600449d89313051e0ecc516824503de0b02029c227004a0a4a026c2c705b62f2c5164041a7fe007e00f800d00820ebc02940418f46290400f8a2d07661c2c8b389710fce28d417a80b1010e2a6a00fc00d003e5bf40fc803dae0a298cb56805b1529007e00f80731015007e00688092d5a017c54c400d803e201c01e804d01421e8c52087e7001a28b438583b3261e25cc4b790ab153228a454d82cb14a201043ad8066801b013454c80a1001a018c02fc05f153500360508a41146a07541d8800d15360bd43f38a7100be58a49a4403d809a02843d18a41153229c428f80771536017c2b580af145a018c9d98a3503aa0ec4338800d007902be2b5878501421bf45148a41076659b424a80bd287208a44b8896f146a2a3c34090ab27561bcc0b693ec80ef201c00f404d9012007e039804d101601cc54f804d15325b4c4b987f31122483c4c589870f7228a4520801f151e0c8403b8a35152a4ed403181f9145a0ecc496401f948228a40398a9f009a2a6400f80af076628b47368a950d220bcc0b1851f14e102be3d596d312de42aca078901146901de3d2854522f6074451a401f803e2a3c3c48a70803f1d445208a29048201340398a9f15325b4c4b790ab003e0e349ff81d4803f2a1c0398a9f009a2a64b698f6d14821f9c3a68a2904821bf44b986bf003e28d43c68a70803f5b4c4b888f70e96007c84e8a70803f0de418696d312e61fcc31787810f72007c3c7886700ee159c2a384df152a251c4a94077ada625d440b85f30bde13b4194401f82265b4c4ba881712e223dc476874b19ca15a48718cf10be60f3c27684eb065244f44339281003d013653880a1100a150c03b8a870a8601cc402817514822a6c0198a7f009a25c4928829f14c60a0c516404d8f0a147c47b892128ea4274ad98a9506ae058c02682b505ea2a3c26986ed27d9028654f8073a90a200c5318a870ffe200454d8a9900e6138454a93bb0bbe241c53f407395320ffc3828a87153615bc3a740419c0a005451a839f0e46290403582fb00c25aac54f879b00be1c5c03187b5145a59b41d9897304a6078c54781ed1451005652082f500822a5418681d50f721c8c0398a9f2d5a28b4b36896f215608d40b280a1002a01ac538879b2862006c0d18a7f2bfa00cc0dc401582ca0052050ca41061a07540208a9505ea01ccb568a2d153e59b44b883b30f361f9c53d808792421e1c1868a710a3e56cc6be894d06324c746474073ad7229fc4018a87290a298c86b8a7080830c340ea839f0ca219e402f97e500e60d5c18b831900820b6c42c95dd03360f2a020c651008101ce328805f2fca290417a87e70f3a19e437d86210f0e5084ab9961307f607e44ad89631296205c3d88803150e01cc53f85db14c629c427082ba810b0ffc53140738a4629ec2f2916080833b54020834b048608b4761406d8b9e01c413f405f952a01cc02f8a410196017c52086790dfa2f0c0438a63150e0a042e88a7f22e20a944b982f30fe624c497b828900da28a2039c78514e1017e02f87b90fde22aa02fc05f1eda01cc1cf86790dfa021451683b3119e5edc1ab9608810b070416d83cb06ae4052039c5eb0cf20dfc3cd805f0dc23db454793a7146a02c451681c12e0a298c5e18a7b041606e403880850419017e0e0974b0cf21e6c37e915f12425874b0387bf03f20fec2b3870d00be29ec4b38a630fe217440398972812b15a40d0408f811e3b02046c197001d01ee1179398802f01ec06a801680f737e471c85ed1afd019e11f8889188a080a022c27d176900e674185ed1d0d00c611e8f7e802b0054bdd401b80f6005401c87d1037e07a400d80670f520f1c1e083c903761dc411383ed0062011437b93132e0e0a4436c80f5067600140218141227e04940d44031803606fc6f1807b002a00e43e885870fb2070403387a9078e0f040dd803104d6077c2de8a2701ea0cec06781d5027100c600a81bf007207a400d80670f5220141e383c1038200b4018852708b604949f2856527720cec24d8005008616f203dc015037e00e40f4801b00ce1ea440283c10382460405694670616456c6f1802d0a4e116c2de81250aca4ee424d401b838217642de819b002a0f1c1e083c9037606fc01c81e92aba006c03c8243040a033c5168011011e07ec73e4039878e0ad400a87a9078e06ec0df87e10f52329c01c877d0325019e03383c700f1019e00a87a9100a1ee41e383c10a8607041e481bb037e2a1c02185bf00f6178c0338985015a02346e380cd012a40a479690411a163baa04ac5e321d228b420b87a9012a3d341a583ed227e2fe40578e7d050a023c15181d51c89023623293a9011901ee288806f1e76404403d902a80df291c54340158382) (ReplayFast.packedGroup 6 0xbecb5586911155003e00a83bd00f201242f58005077e0f0403680170002003c1a5806d0bd60f0448081a30ede006440994052cfe02d415640198bd608242e1826c801f55c418685bf1b32003c04f817b022a0d4c6fe814d038d005e1e0800121b6069400683bd00f2008400b83bd00f2162a00bd4f72716170c02e807d003900460f28155001a000c002830d05f6063401c8901034600ac1a587b502e64e2c19b8995041e004403f8e90802b0eac0028003802a00f40014015802a011454380150026005c54f806d0816025c54d8a7b0ade5b1451a8787003625c44b788f71242242453891c5003202a48a7867114a22a540448084803700540098017153e58c48b88a630e1645945164019802a01b454d8a87081629ec2b78017153e491c53f82810c76298a00bc047002b005c00f955d0029005eb6280158006010454f80151536017cb5489710006102c53d80a914e1005669a8002801b0ebc1d68002801304b478a4003800a033c00f8a4100120e7c0178015001a000c516400d85ea006a001c009000a007c3db8019019e0ec4006802f002a076400f82990f6e173c00185e301ca00bc1df85d904b21da43bb877d060a0c1c3008023002e020c068841b00b2067a00bc6c1003e0a6414d87b70b9e000c017806f002e035c15c827b069610241454017803e173c54385d90bc6067c07d81711206005a011c245057a03140fc8a532f92292a006c01f0b9e0efc2ec85e3148200bc00a8259073e003402d87b7004609140338055010201cc0ce820901ae0974012803503b21ddc1a3807b03a60f5c23585bf2ae218045188d99025612cc6ea804f0f2a3cec78e8f211d1600b2012c7b7060e0762011c2f5145a006e02b8a9e8033001400f8009076200bc3db81a32f4e02ec03883bf0006006400d8023024a083412380948037068cbd380bb036601c4012801a8033016c00d87b7020a0a64068803f00ce00ec045807b0516372a00ac39f0051002600a80050012024a00ac005003e0754004802f00325f9c00a85d90b9e023c53f8a87148201b454d879b006629c200ac005003e075406780192fce00240558005003e033c00a8a9b023a010c40385bd06e20192055c02f14820bd400f83cb00da0d5c54d801b0f0e1e6cbd381a3017605942b387c312b625648559097046a58c451680db14c5024e0498005001a00bc8018f8f01de1e547944093800a007c2f285e30bb2298c53f8a9f005e0f2c1b88a9b012629c2054c9212b660d5ca3540418e460102008c2370021004e0098010814705ac00840a1aeb2004204ec0a90021026e1468010813305a40084095829e0042047c72305a9015602a8010811739fc0084089943e0042043d6cf00210206b7e801080f7047c0084077a7ee0042039d1d7002101be391910280db2014008406b8e820042034c7330021019e389801080b71bc400840538dde0042028c6ed002101362878010809713ec008404790020042022c809002100e611c82a300723992020cb1b290a200c008804b08165aac0028a6314fe29ec04a8a70806f169c034401b8036069a016c1512971006600d8018805359742f285e12caa068cb3f80b5010200a41de8e568033179400c40118022030c54c401195320044577803718662f9c3d1802d16a631cc592836705f6586c4b888ed179a1a4401596ed186100b60168bfd2ee60012016c02d006e30cc0088a992d8a2d4c7138166806f5aac016401195320104016803700920044b558c3280832f9c0168063185200dc5a987ff276a30cc0fc8099153245c4b1a896f07f60ffc4848b9f03c226245fe4037a59600b60028a9880531ffc02680a3034659543d787fd0e3a17844018025aaca59f200cc0190f5e17845174019a7761ebc3fe871d1e260f1478982e5026d0026004880300522c6c2de8029061602b4a338013001252144018045049e006408493b900821df4932829c803300a4a33830b008a093c056802d00121ec4134804707aa04440128a35006e00641ca807b010d00de03f952f078a00da023d7310d0901160049485002601aa014c009290a0f2400f85e52cba5cb2004c3c500260024028818b0b7a010c84f801e8013002400f9467004a25f451a91811b8a023a012c30b00265b6c098954b253e3432004c00900da2a1a004c0470012331c012822f006d002602385eb0026202c3d483c9008a01fcaae8009023a04d454589410bc600a40cf910301ba3edc16d8076808b1ee40668131249e32ec6ab810d0135009602385eb0026202c1e48cc7006e3d3451a80251f6e3dbc28685e300de042c029804504fa216c8d181d480a7128c55984452e1e190402992d4804b331c009880b0f52042412f808b2c5e0094b2640478bd6004c4058043079216242c38047006e08bc5ac819f01c24e2c59a8dc4806f018451a924f011d004e1e482ed100a0b8c4008809077e019c2e18013006e178c1e28417026d00de1e482e32e5a1d1c01b8801100a0f2440483bf00ce170c00982e91d620b8c17683c50e8601cc7db805b2aba01deb6d81d480b73d3402d407398ca154c32f813680cf0efc1e4806728b20dbc055406780ce1bbc1df8077093e4f640398255072901de17483c927ae0272039c07707920b8c17782e900ce0aa4b3f85d90dde0efc01b8e311566128c24f811908be0f4c0cf817b2e8e))) (q (ReplayFast.packedGroup 3 0x1e402480171b8e06c400a83bd00f201242f5800500025aac45540018782005c1de8079002a01242f581b10b1600047b78005061a0efc006839f00d6028c6cc8e3f03ae40d400381cd211500061de8079002a01242f581b10b16005c007800507820034b5588ab00224f5c000401180a617ac2de845d061a0efc1de83c10032004414d809d00c602640488037052a01dc20f83db090e37dc0f281b5006100461e08011009a012cb3f4011877e0ef41e0801080330efc1de83c100d2019c008cdf7002200c200bc015077a01e402485eb004e0012007c015077a01e402485eb002e003a000c00527fe00040d34017800a) (q (ReplayFast.packedGroup 1 0x90c6e588ab038a029c005837500f601cc004808c8017055c028809b010e02848f393e4800f0294000800506ce0f2c00981b1001622aa000c3bd002a) (ReplayFast.packedGroup 0 0x3000200149d5836700ea018400383c9038206fcb5593ff0696)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35664 : (runProg 6 (evenMask 217) (s35664,get4 s35664 0) p35664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h62 h64 h75 h78 h79 h91 h96 h106 h126 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35664 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u96 Z3299 96) 128),(R Z7648 u46 46),(R u1 Z4 1)⟩,⟨(R Z942 u27 27),Z4674,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1787,(R (R Z5835 u62 62) u126 126),Z1787,Z1787⟩,⟨Z2487,Z6796,Z2487,Z2487⟩⟩,⟨⟨(R u68 Z169 68),Z3505,(R (R Z7837 u46 46) u47 47),(R u68 Z169 68)⟩,⟨Z1116,(R Z4883 u78 78),Z1116,Z1116⟩,⟨Z1954,Z6106,Z1954,Z1954⟩,⟨Z2684,(R Z7023 u46 46),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z372 68),Z3729,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R Z5373 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2062,Z6350,Z2062,Z2062⟩,⟨(R u53 Z2810 53),(R Z7168 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z655,(R (R Z3967 u62 62) u126 126),Z655,Z655⟩,⟨Z1450,(R (R Z5700 u62 62) u126 126),Z1450,Z1450⟩,⟨Z2273,(R (R Z6588 u46 46) u95 95),Z2273,Z2273⟩,⟨Z2946,Z7434,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3355,Z7691,(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R (R Z4731 u62 62) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z5859,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6843,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3568,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1135,Z5064,Z1135,Z1135⟩,⟨Z1975,(R Z6158 u47 47),Z1975,Z1975⟩,⟨Z2710,(R Z7064 u46 46),Z2710,Z2710⟩⟩,⟨⟨Z440,Z3778,Z440,Z440⟩,⟨Z1310,(R (R Z5410 u62 62) u126 126),Z1310,Z1310⟩,⟨(R u57 Z2089 57),Z6418,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2857,(R (R Z7244 u46 46) u75 75),Z2857,Z2857⟩⟩,⟨⟨(R u79 (R Z753 u75 75) 79),Z4239,(R u79 (R Z753 u75 75) 79),(R u79 (R Z753 u75 75) 79)⟩,⟨Z1505,(R (R Z5750 u62 62) u126 126),Z1505,Z1505⟩,⟨Z2322,(R Z6662 u47 47),Z2322,Z2322⟩,⟨(R u57 Z3010 57),Z7466,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3413,(R (R Z7737 u46 46) u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4824 u62 62) u78 78) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),Z5970,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2602,(R Z6879 u46 46),Z2602,Z2602⟩⟩,⟨⟨Z277,Z3632,Z277,Z277⟩,⟨(R Z1179 u95 95),(R (R Z5181 u62 62) u126 126),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2016,(R Z6226 u75 75),Z2016,Z2016⟩,⟨(R u117 Z2737 117),(R Z7091 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z546,Z3829,Z546,Z546⟩,⟨Z1338,Z5555,Z1338,Z1338⟩,⟨(R Z2162 u46 46),Z6474,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u128 Z2902 128),(R (R (R Z7287 u46 46) u47 47) u75 75),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4499,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5778 u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6725,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R Z3074 u64 64),(R Z7513 u95 95),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3455,(R (R Z7787 u46 46) u95 95),(R u4 Z150 4)⟩,⟨Z1088,(R Z4856 u78 78),Z1088,Z1088⟩,⟨(R u117 Z1909 117),Z6038,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2649,Z6940,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z335 4),Z3684,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1216 96),Z5281,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2038,Z6298,Z2038,Z2038⟩,⟨(R u53 Z2754 53),(R Z7133 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3862,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1418 u27 27),(R Z5665 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2239 u75 75),Z6541,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u121 Z2930 121),(R Z7384 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z895,Z4607,Z895,Z895⟩,⟨Z1729,Z5804,Z1729,Z1729⟩,⟨Z2444,(R (R Z6761 u47 47) u75 75),Z2444,Z2444⟩,⟨Z3102,Z7567,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u96 Z3310 96) 128),(R (R Z7656 u46 46) u95 95),(R u1 Z9 1)⟩,⟨(R u91 Z954 91),Z4695,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1793,(R (R Z5841 u62 62) u126 126),Z1793,Z1793⟩,⟨Z2491,Z6818,Z2491,Z2491⟩⟩,⟨⟨(R u68 Z173 68),Z3531,(R Z7846 u47 47),(R u68 Z173 68)⟩,⟨Z1120,(R Z4889 u78 78),Z1120,Z1120⟩,⟨Z1962,Z6126,Z1962,Z1962⟩,⟨Z2694,(R Z7032 u46 46),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z379 68),Z3735,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),(R Z5381 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2068,Z6362,Z2068,Z2068⟩,⟨(R u53 Z2820 53),(R Z7192 u75 75),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z663,(R (R (R Z4042 u62 62) u78 78) u126 126),Z663,Z663⟩,⟨Z1470,(R (R Z5707 u62 62) u126 126),Z1470,Z1470⟩,⟨Z2278,Z6610,Z2278,Z2278⟩,⟨(R u57 Z2954 57),(R Z7441 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,(R (R Z7701 u46 46) u95 95),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),(R (R Z5864 u62 62) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6850 u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z225,Z3585,Z225,Z225⟩,⟨Z1151,(R (R Z5113 u62 62) u126 126),Z1151,Z1151⟩,⟨(R Z1998 u47 47),(R Z6178 u75 75),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2716,Z7072,Z2716,Z2716⟩⟩,⟨⟨Z462,Z3789,Z462,Z462⟩,⟨Z1319,(R (R Z5417 u62 62) u126 126),Z1319,Z1319⟩,⟨(R u121 Z2125 121),(R Z6438 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2881 u64 64),(R (R Z7254 u47 47) u75 75),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u95 95),(R (R Z4305 u62 62) u126 126),(R (R u79 (R Z757 u75 75) 79) u95 95),(R (R u79 (R Z757 u75 75) 79) u95 95)⟩,⟨(R Z1521 u32 32),(R Z5756 u106 106),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2330,(R Z6676 u46 46),Z2330,Z2330⟩,⟨(R u121 Z3028 121),(R Z7475 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨Z88,Z3422,(R Z7755 u46 46),Z88⟩,⟨(R u117 Z1058 117),(R Z4843 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1863 68),Z5986,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2608,Z6895,Z2608,Z2608⟩⟩,⟨⟨(R Z302 u15 15),Z3639,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1183,(R (R Z5192 u62 62) u126 126),Z1183,Z1183⟩,⟨Z2023,Z6246,Z2023,Z2023⟩,⟨(R u117 Z2741 117),Z7108,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3833,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1376 91),Z5568,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2210 u47 47),Z6486,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2908,Z7296,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z845 65),Z4520,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5782 u106 106),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2430,Z6734,Z2430,Z2430⟩,⟨(R u128 Z3084 128),(R Z7522 u95 95),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3471,Z7797,(R u4 Z155 4)⟩,⟨Z1098,(R (R Z4862 u78 78) u106 106),Z1098,Z1098⟩,⟨(R u117 Z1917 117),Z6054,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2660,Z6953,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z345 4),Z3707,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1223 96),Z5294,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2046,Z6310,Z2046,Z2046⟩,⟨(R u53 Z2760 53),(R Z7140 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z619,Z3875,Z619,Z619⟩,⟨(R u91 Z1423 91),(R (R (R Z5670 u62 62) u106 106) u126 126),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2243,Z6550,Z2243,Z2243⟩,⟨(R u121 Z2934 121),(R Z7393 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z903,(R (R Z4614 u62 62) u126 126),Z903,Z903⟩,⟨Z1738,Z5813,Z1738,Z1738⟩,⟨Z2448,Z6769,Z2448,Z2448⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7586,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3321,(R Z7674 u46 46),(R u1 Z13 1)⟩,⟨Z970,(R (R Z4713 u62 62) u126 126),Z970,Z970⟩,⟨Z1802,Z5849,Z1802,Z1802⟩,⟨Z2495,(R Z6825 u46 46),Z2495,Z2495⟩⟩,⟨⟨(R u1 Z180 1),Z3540,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1124,(R Z4894 u78 78),Z1124,Z1124⟩,⟨Z1966,Z6138,Z1966,Z1966⟩,⟨Z2699,(R Z7048 u75 75),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z392 1),Z3741,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1290,Z5389,Z1290,Z1290⟩,⟨Z2077,Z6378,Z2077,Z2077⟩,⟨(R u117 Z2835 117),(R (R Z7199 u47 47) u75 75),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z676 u46 46),Z4143,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1479,Z5734,Z1479,Z1479⟩,⟨(R Z2292 u106 106),Z6630,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2974 121),Z7451,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R Z7724 u47 47),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R (R Z4789 u78 78) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),(R (R Z5869 u62 62) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2576,(R Z6860 u47 47),Z2576,Z2576⟩⟩,⟨⟨Z249,Z3593,Z249,Z249⟩,⟨Z1158,(R Z5148 u106 106),Z1158,Z1158⟩,⟨Z2004,(R Z6202 u75 75),Z2004,Z2004⟩,⟨(R u53 Z2725 53),(R Z7079 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3800,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1328,(R (R Z5530 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2140,Z6454,Z2140,Z2140⟩,⟨Z2891,(R Z7265 u75 75),Z2891,Z2891⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4413 u62 62) u126 126),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R Z1551 u78 78) u126 126),(R (R (R Z5766 u62 62) u106 106) u126 126),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2344,(R (R Z6690 u46 46) u47 47),Z2344,Z2344⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7481,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3428,(R Z7760 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4847 u62 62) u78 78) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),Z6002,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2613,(R Z6910 u75 75),Z2613,Z2613⟩⟩,⟨⟨(R u79 Z315 79),Z3647,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1198,(R (R Z5256 u62 62) u126 126),Z1198,Z1198⟩,⟨Z2027,Z6266,Z2027,Z2027⟩,⟨(R u117 Z2745 117),(R Z7119 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3840,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 (R Z1391 u75 75) 91),(R (R Z5579 u62 62) u126 126),(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩,⟨Z2220,Z6510,Z2220,Z2220⟩,⟨(R u57 Z2918 57),(R Z7316 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z859,(R (R Z4547 u62 62) u126 126),Z859,Z859⟩,⟨(R u65 Z1689 65),(R (R (R Z5786 u62 62) u106 106) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2436 79),Z6738,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u128 Z3090 128),(R Z7528 u47 47),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3489,Z7810,(R u68 Z161 68)⟩,⟨Z1103,(R (R (R (R Z4866 u62 62) u78 78) u106 106) u126 126),Z1103,Z1103⟩,⟨Z1928,Z6074,Z1928,Z1928⟩,⟨Z2666,(R Z6978 u46 46),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z352 4),Z3713,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1231,(R (R Z5310 u62 62) u126 126),Z1231,Z1231⟩,⟨Z2053,Z6322,Z2053,Z2053⟩,⟨(R u117 Z2783 117),Z7150,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u79 Z637 79),Z3883,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5685 u62 62) u126 126),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2249,(R Z6557 u47 47),Z2249,Z2249⟩,⟨(R u121 Z2938 121),Z7406,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z913,(R (R Z4642 u62 62) u126 126),Z913,Z913⟩,⟨(R Z1760 u106 106),Z5819,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6782,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7634 u95 95),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R Z7679 u47 47),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R (R Z4721 u62 62) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,Z5854,Z1813,Z1813⟩,⟨(R u128 Z2499 128),Z6833,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3548,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1128,(R (R (R Z4899 u62 62) u78 78) u126 126),Z1128,Z1128⟩,⟨Z1971,(R Z6153 u46 46),Z1971,Z1971⟩,⟨Z2704,Z7056,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z422 65),Z3760,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,Z5404,Z1300,Z1300⟩,⟨Z2081,(R Z6390 u47 47),Z2081,Z2081⟩,⟨(R u117 Z2845 117),(R (R Z7224 u47 47) u75 75),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4181 u62 62) u126 126),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R Z1497 u95 95),Z5744,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6646,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z2999,(R (R Z7458 u47 47) u95 95),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3388,(R Z7733 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4815 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),Z5954,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2598,(R Z6874 u46 46),Z2598,Z2598⟩⟩,⟨⟨Z264,Z3603,Z264,Z264⟩,⟨Z1174,(R (R Z5163 u62 62) u126 126),Z1174,Z1174⟩,⟨Z2010,(R (R Z6218 u46 46) u75 75),Z2010,Z2010⟩,⟨(R u53 Z2731 53),(R Z7086 u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3823,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1334,(R Z5544 u106 106),Z1334,Z1334⟩,⟨(R Z2158 u46 46),Z6462,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2898,(R (R Z7275 u47 47) u75 75),Z2898,Z2898⟩⟩,⟨⟨(R Z784 u32 32),(R Z4474 u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1643 96),(R Z5774 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2376,(R Z6702 u47 47),Z2376,Z2376⟩,⟨Z3052,Z7501,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3445,(R Z7774 u95 95),(R u4 Z144 4)⟩,⟨Z1076,(R Z4852 u78 78),Z1076,Z1076⟩,⟨(R u117 Z1900 117),(R Z6018 u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2639,Z6922,Z2639,Z2639⟩⟩,⟨⟨(R u79 Z322 79),Z3672,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R Z1208 u32 32),(R Z5268 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2032,(R Z6280 u46 46),Z2032,Z2032⟩,⟨(R u117 Z2750 117),Z7126,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3858,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1409,Z5656,Z1409,Z1409⟩,⟨Z2232,Z6526,Z2232,Z2232⟩,⟨(R u57 Z2926 57),(R Z7349 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z885,(R (R (R Z4583 u62 62) u106 106) u126 126),Z885,Z885⟩,⟨(R u65 Z1700 65),Z5797,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2440 79),(R Z6745 u47 47),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u128 Z3095 128),(R Z7554 u47 47),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3498,(R (R Z7827 u46 46) u47 47),(R u68 Z165 68)⟩,⟨Z1110,(R Z4873 u78 78),Z1110,Z1110⟩,⟨(R Z1946 u46 46),(R Z6088 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2671,(R Z6997 u46 46),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z365 68),Z3721,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1254 57),Z5356,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2058,(R Z6336 u46 46),Z2058,Z2058⟩,⟨Z2806,(R Z7163 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z641 79),Z3907,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 Z1433 96),Z5694,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2259,(R Z6570 u95 95),Z2259,Z2259⟩,⟨(R u121 Z2942 121),Z7428,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z917,(R (R Z4665 u62 62) u126 126),Z917,Z917⟩,⟨(R Z1764 u106 106),Z5829,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u128 Z2483 128),(R Z6789 u46 46),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨(R Z3237 u47 47),Z7644,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R u96 Z3300 96) 128),(R Z7649 u47 47),(R u1 Z5 1)⟩,⟨(R u91 Z945 91),Z4676,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1788,(R (R Z5837 u62 62) u126 126),Z1788,Z1788⟩,⟨(R u128 Z2488 128),Z6800,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u68 Z170 68),Z3527,(R Z7838 u46 46),(R u68 Z170 68)⟩,⟨Z1117,(R Z4884 u78 78),Z1117,Z1117⟩,⟨Z1957,Z6110,Z1957,Z1957⟩,⟨Z2690,(R Z7024 u47 47),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z373 68),Z3730,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5375 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2065,Z6354,Z2065,Z2065⟩,⟨(R u53 Z2817 53),(R (R Z7184 u46 46) u75 75),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z657,Z3971,Z657,Z657⟩,⟨Z1453,(R (R Z5703 u62 62) u126 126),Z1453,Z1453⟩,⟨Z2274,(R Z6594 u95 95),Z2274,Z2274⟩,⟨(R u57 Z2948 57),Z7438,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3357,(R Z7693 u46 46),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R (R Z4732 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,(R (R Z5860 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6844 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3581,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1137,(R (R Z5071 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1976,Z6162,Z1976,Z1976⟩,⟨Z2713,Z7068,Z2713,Z2713⟩⟩,⟨⟨Z453,Z3780,Z453,Z453⟩,⟨Z1311,Z5412,Z1311,Z1311⟩,⟨(R u57 Z2095 57),Z6426,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2859,(R (R Z7245 u47 47) u75 75),Z2859,Z2859⟩⟩,⟨⟨(R (R u79 (R Z754 u75 75) 79) u95 95),(R (R Z4245 u62 62) u126 126),(R (R u79 (R Z754 u75 75) 79) u95 95),(R (R u79 (R Z754 u75 75) 79) u95 95)⟩,⟨Z1506,(R (R Z5752 u62 62) u126 126),Z1506,Z1506⟩,⟨Z2323,Z6666,Z2323,Z2323⟩,⟨(R u57 Z3011 57),Z7468,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3417,(R Z7739 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4838 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),Z5974,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2605,Z6888,Z2605,Z2605⟩⟩,⟨⟨(R Z279 u78 78),Z3633,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1180 u95 95),(R (R Z5185 u62 62) u126 126),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2018,Z6234,Z2018,Z2018⟩,⟨(R u117 Z2738 117),Z7093,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3830,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1339,(R (R Z5557 u62 62) u126 126),Z1339,Z1339⟩,⟨Z2189,(R Z6478 u46 46),Z2189,Z2189⟩,⟨(R u128 Z2903 128),(R (R Z7288 u46 46) u75 75),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4505 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1649 96),(R Z5779 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z6727 u46 46),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R Z3075 u64 64),Z7516,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3456,(R (R Z7788 u47 47) u95 95),(R u4 Z152 4)⟩,⟨Z1090,(R (R (R Z4857 u62 62) u78 78) u126 126),Z1090,Z1090⟩,⟨(R u117 Z1911 117),Z6042,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2657,(R Z6942 u46 46),Z2657,Z2657⟩⟩,⟨⟨(R u4 Z339 4),Z3691,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1217 96),Z5282,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2040,Z6302,Z2040,Z2040⟩,⟨(R u53 Z2756 53),(R Z7134 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z595 u75 75),Z3863,(R Z595 u75 75),(R Z595 u75 75)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5666 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2240 u75 75),Z6545,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u121 Z2931 121),(R Z7388 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z897,Z4609,Z897,Z897⟩,⟨Z1734,(R (R Z5805 u62 62) u126 126),Z1734,Z1734⟩,⟨(R u79 Z2445 79),Z6764,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7568,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R Z3311 u126 126) 128),Z7662,(R u1 Z10 1)⟩,⟨(R u91 Z958 91),(R (R Z4701 u62 62) u126 126),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1796,Z5843,Z1796,Z1796⟩,⟨(R u128 Z2492 128),Z6819,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u68 Z174 68),Z3533,(R (R Z7849 u46 46) u47 47),(R u68 Z174 68)⟩,⟨Z1121,(R Z4890 u78 78),Z1121,Z1121⟩,⟨Z1963,Z6129,Z1963,Z1963⟩,⟨Z2696,(R Z7038 u75 75),Z2696,Z2696⟩⟩,⟨⟨Z384,Z3737,Z384,Z384⟩,⟨(R u121 Z1280 121),Z5382,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2070,Z6370,Z2070,Z2070⟩,⟨(R u53 Z2821 53),(R Z7195 u75 75),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z664,(R (R (R Z4043 u62 62) u78 78) u126 126),Z664,Z664⟩,⟨Z1471,(R (R (R Z5715 u62 62) u106 106) u126 126),Z1471,Z1471⟩,⟨(R Z2289 u106 106),(R Z6614 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2955 57),(R Z7444 u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R Z7719 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z4767 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),(R (R Z5866 u62 62) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6852 u46 46) u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z228,Z3586,Z228,Z228⟩,⟨Z1154,Z5114,Z1154,Z1154⟩,⟨(R Z2001 u47 47),(R Z6182 u75 75),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2717,(R Z7073 u95 95),Z2717,Z2717⟩⟩,⟨⟨Z464,Z3793,Z464,Z464⟩,⟨Z1320,Z5521,Z1320,Z1320⟩,⟨(R u121 Z2126 121),Z6442,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2883 u64 64),(R Z7255 u75 75),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z758,(R (R Z4306 u62 62) u126 126),Z758,Z758⟩,⟨(R u96 Z1527 96),(R Z5758 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2334,(R Z6678 u47 47),Z2334,Z2334⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7476 u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3424,(R Z7756 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4844 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),Z5989,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2609,(R Z6897 u46 46),Z2609,Z2609⟩⟩,⟨⟨(R Z303 u15 15),Z3641,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1186,Z5199,Z1186,Z1186⟩,⟨Z2024,Z6253,Z2024,Z2024⟩,⟨(R u117 Z2742 117),Z7112,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3835,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u95 95),(R (R Z5570 u62 62) u126 126),(R (R u91 (R Z1388 u75 75) 91) u95 95),(R (R u91 (R Z1388 u75 75) 91) u95 95)⟩,⟨(R Z2212 u47 47),Z6493,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2914 57),Z7297,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4539,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5783 u106 106),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u79 Z2431 79),Z6735,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3086,Z7525,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3472,Z7801,(R u4 Z157 4)⟩,⟨Z1099,(R (R Z4863 u78 78) u106 106),Z1099,Z1099⟩,⟨Z1919,Z6058,Z1919,Z1919⟩,⟨Z2661,(R Z6967 u46 46),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z346 4),Z3708,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1224,(R (R Z5296 u62 62) u126 126),Z1224,Z1224⟩,⟨Z2047,(R Z6313 u95 95),Z2047,Z2047⟩,⟨(R u53 Z2763 53),(R (R Z7141 u46 46) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z621 u15 15),Z3880,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u91 Z1424 91),Z5675,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2245,(R Z6553 u46 46),Z2245,Z2245⟩,⟨(R u121 Z2935 121),Z7399,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z905,(R (R Z4615 u62 62) u126 126),Z905,Z905⟩,⟨Z1739,(R (R Z5814 u62 62) u126 126),Z1739,Z1739⟩,⟨Z2454,(R Z6770 u95 95),Z2454,Z2454⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7601 u46 46) u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3331,(R Z7675 u47 47),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R (R Z4714 u62 62) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,(R (R Z5850 u62 62) u126 126),Z1803,Z1803⟩,⟨(R u128 Z2496 128),(R Z6826 u47 47),(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u1 Z182 1),Z3545,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1125,(R Z4895 u78 78),Z1125,Z1125⟩,⟨Z1968,Z6142,Z1968,Z1968⟩,⟨Z2700,(R (R Z7049 u46 46) u75 75),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z398 1),Z3756,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1291,(R (R Z5395 u62 62) u126 126),Z1291,Z1291⟩,⟨Z2078,Z6379,Z2078,Z2078⟩,⟨(R u117 Z2836 117),(R (R Z7211 u46 46) u75 75),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z677 u46 46),Z4167,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1481,(R (R Z5736 u62 62) u126 126),Z1481,Z1481⟩,⟨Z2293,Z6634,Z2293,Z2293⟩,⟨(R u121 Z2976 121),(R Z7455 u95 95),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3384,Z7725,(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z4792 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),(R (R Z5871 u62 62) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2581,Z6861,Z2581,Z2581⟩⟩,⟨⟨Z250,Z3594,Z250,Z250⟩,⟨Z1161,(R Z5154 u106 106),Z1161,Z1161⟩,⟨Z2005,(R Z6206 u75 75),Z2005,Z2005⟩,⟨(R u53 Z2726 53),Z7080,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3801,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1329,Z5535,Z1329,Z1329⟩,⟨Z2151,Z6455,Z2151,Z2151⟩,⟨(R u128 Z2893 128),(R (R Z7268 u46 46) u75 75),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4414 u62 62) u126 126),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1568,(R Z5768 u106 106),Z1568,Z1568⟩,⟨Z2345,(R (R Z6692 u46 46) u47 47),Z2345,Z2345⟩,⟨(R u121 Z3039 121),(R (R Z7483 u46 46) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3430,(R (R Z7763 u46 46) u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4848 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),Z6006,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2623,(R Z6911 u75 75),Z2623,Z2623⟩⟩,⟨⟨(R u79 Z316 79),Z3649,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R Z1203 u32 32),Z5264,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2028,Z6270,Z2028,Z2028⟩,⟨(R u117 Z2747 117),Z7122,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3841,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u95 95),(R (R Z5582 u62 62) u126 126),(R (R u91 (R Z1392 u75 75) 91) u95 95),(R (R u91 (R Z1392 u75 75) 91) u95 95)⟩,⟨Z2221,Z6514,Z2221,Z2221⟩,⟨(R u57 Z2920 57),(R Z7323 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z864,(R Z4579 u106 106),Z864,Z864⟩,⟨(R u65 Z1692 65),(R Z5787 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2437 79),(R Z6739 u95 95),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3092,Z7529,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3491,(R (R Z7812 u46 46) u47 47),(R u68 Z162 68)⟩,⟨Z1104,(R Z4869 u78 78),Z1104,Z1104⟩,⟨Z1931,Z6078,Z1931,Z1931⟩,⟨Z2667,Z6982,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z353 4),Z3716,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1235,(R (R Z5312 u62 62) u126 126),Z1235,Z1235⟩,⟨Z2055,Z6326,Z2055,Z2055⟩,⟨(R u117 Z2785 117),(R Z7154 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z638 79),Z3884,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u91 Z1429 91),Z5686,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2253,(R Z6558 u47 47),Z2253,Z2253⟩,⟨(R u121 Z2939 121),(R Z7407 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z914,(R (R Z4643 u62 62) u126 126),Z914,Z914⟩,⟨Z1761,(R (R Z5821 u62 62) u126 126),Z1761,Z1761⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6783,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3233 u64 64),(R Z7639 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,Z7680,(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R (R Z4722 u62 62) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,(R (R Z5855 u62 62) u126 126),Z1814,Z1814⟩,⟨(R u128 Z2500 128),(R Z6835 u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3550,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1129,(R (R (R Z4901 u62 62) u78 78) u126 126),Z1129,Z1129⟩,⟨Z1972,(R Z6154 u46 46),Z1972,Z1972⟩,⟨Z2705,Z7057,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z430 65),Z3762,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1302,Z5405,Z1302,Z1302⟩,⟨Z2082,Z6394,Z2082,Z2082⟩,⟨(R u117 Z2846 117),(R Z7228 u75 75),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4182 u62 62) u126 126),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1498,(R (R Z5745 u62 62) u126 126),Z1498,Z1498⟩,⟨(R (R Z2318 u46 46) u47 47),Z6654,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u57 Z3000 57),(R Z7459 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3390,(R Z7734 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1018,(R (R Z4816 u78 78) u106 106),Z1018,Z1018⟩,⟨(R u68 Z1851 68),Z5958,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2599,(R Z6875 u47 47),Z2599,Z2599⟩⟩,⟨⟨Z270,Z3611,Z270,Z270⟩,⟨(R Z1176 u95 95),(R (R Z5170 u62 62) u126 126),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2011,(R (R Z6220 u46 46) u75 75),Z2011,Z2011⟩,⟨(R u53 Z2732 53),Z7087,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3826,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1335,(R (R (R Z5549 u62 62) u106 106) u126 126),Z1335,Z1335⟩,⟨(R Z2159 u46 46),Z6469,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u128 Z2899 128),(R (R Z7279 u46 46) u75 75),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4486,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1644 96),(R Z5775 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6716,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3062,Z7502,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3446,(R (R Z7783 u46 46) u95 95),(R u4 Z145 4)⟩,⟨Z1079,(R Z4853 u78 78),Z1079,Z1079⟩,⟨(R u117 Z1903 117),Z6022,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2646,(R Z6923 u95 95),Z2646,Z2646⟩⟩,⟨⟨(R u79 Z327 79),Z3675,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u96 Z1210 96),(R Z5272 u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2033,(R Z6282 u47 47),Z2033,Z2033⟩,⟨(R u117 Z2751 117),(R Z7128 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3859,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1410,Z5659,Z1410,Z1410⟩,⟨Z2236,(R Z6533 u95 95),Z2236,Z2236⟩,⟨(R u57 Z2927 57),(R Z7358 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z887,Z4596,Z887,Z887⟩,⟨Z1706,Z5798,Z1706,Z1706⟩,⟨Z2441,Z6746,Z2441,Z2441⟩,⟨(R u128 Z3096 128),(R Z7557 u46 46),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3500,(R Z7833 u46 46),(R u68 Z166 68)⟩,⟨Z1113,(R (R (R Z4874 u62 62) u78 78) u126 126),Z1113,Z1113⟩,⟨(R Z1948 u46 46),(R Z6090 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2677,(R Z6998 u47 47),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z366 68),Z3725,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5360,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2059,(R Z6337 u47 47),Z2059,Z2059⟩,⟨(R u53 Z2807 53),(R Z7164 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z650 u78 78),Z3911,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1438 96),Z5695,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2264,(R Z6578 u95 95),Z2264,Z2264⟩,⟨(R u121 Z2943 121),Z7429,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4666 u62 62) u126 126),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1765,(R (R Z5830 u62 62) u126 126),Z1765,Z1765⟩,⟨Z2484,(R Z6790 u47 47),Z2484,Z2484⟩,⟨(R u128 Z3243 128),Z7645,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R u96 Z3308 96) 128),Z7650,(R u1 Z7 1)⟩,⟨(R u91 Z948 91),Z4679,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1789,Z5838,Z1789,Z1789⟩,⟨Z2489,Z6801,Z2489,Z2489⟩⟩,⟨⟨(R u68 Z171 68),Z3528,(R (R Z7843 u46 46) u47 47),(R u68 Z171 68)⟩,⟨Z1118,(R Z4885 u78 78),Z1118,Z1118⟩,⟨Z1959,Z6114,Z1959,Z1959⟩,⟨Z2692,(R Z7027 u46 46),Z2692,Z2692⟩⟩,⟨⟨(R u68 Z377 68),Z3732,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5379 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2066,Z6358,Z2066,Z2066⟩,⟨(R u53 Z2818 53),(R (R Z7185 u47 47) u75 75),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z658,(R Z4035 u78 78),Z658,Z658⟩,⟨Z1458,Z5704,Z1458,Z1458⟩,⟨Z2275,Z6602,Z2275,Z2275⟩,⟨(R u57 Z2949 57),Z7439,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3359,(R Z7694 u47 47),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z4752 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z5861,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6845 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3582,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1143,(R (R Z5086 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1977,(R Z6170 u75 75),Z1977,Z1977⟩,⟨Z2714,Z7070,Z2714,Z2714⟩⟩,⟨⟨Z459,Z3784,Z459,Z459⟩,⟨Z1313,(R (R Z5413 u62 62) u126 126),Z1313,Z1313⟩,⟨(R u121 Z2121 121),Z6430,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,(R Z7251 u75 75),Z2878,Z2878⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R (R Z4246 u62 62) u126 126),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1508,(R Z5754 u106 106),Z1508,Z1508⟩,⟨Z2325,(R Z6673 u46 46),Z2325,Z2325⟩,⟨(R u57 Z3013 57),(R Z7470 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3418,Z7742,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4839 u78 78) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1860 68),Z5978,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2606,Z6891,Z2606,Z2606⟩⟩,⟨⟨(R Z280 u78 78),Z3635,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1181 u95 95),(R (R Z5188 u62 62) u126 126),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2021,Z6238,Z2021,Z2021⟩,⟨(R u117 Z2739 117),(R Z7098 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3831,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1340,Z5559,Z1340,Z1340⟩,⟨Z2191,(R Z6480 u46 46),Z2191,Z2191⟩,⟨Z2904,(R (R Z7290 u47 47) u75 75),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4506 u62 62) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5780 u106 106),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2428,Z6732,Z2428,Z2428⟩,⟨(R Z3078 u64 64),(R Z7518 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3469,(R Z7789 u95 95),(R u4 Z153 4)⟩,⟨Z1093,(R (R Z4859 u78 78) u106 106),Z1093,Z1093⟩,⟨(R u117 Z1913 117),Z6046,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2658,(R Z6943 u47 47),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z340 4),Z3692,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1219 96),(R (R Z5283 u62 62) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2042,Z6306,Z2042,Z2042⟩,⟨(R u53 Z2757 53),Z7135,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,⟨(R Z1420 u32 32),(R Z5667 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2241 u75 75),Z6546,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u121 Z2932 121),Z7390,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z899,Z4612,Z899,Z899⟩,⟨Z1735,(R (R Z5809 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u79 Z2446 79),Z6767,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7574 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3317,Z7667,(R u1 Z11 1)⟩,⟨(R u91 Z961 91),(R (R Z4702 u62 62) u126 126),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1797,(R (R Z5845 u62 62) u126 126),Z1797,Z1797⟩,⟨Z2493,Z6821,Z2493,Z2493⟩⟩,⟨⟨Z175,Z3534,Z175,Z175⟩,⟨Z1122,(R Z4891 u78 78),Z1122,Z1122⟩,⟨Z1964,Z6130,Z1964,Z1964⟩,⟨Z2697,(R Z7042 u75 75),Z2697,Z2697⟩⟩,⟨⟨Z387,Z3738,Z387,Z387⟩,⟨Z1288,Z5387,Z1288,Z1288⟩,⟨Z2071,Z6374,Z2071,Z2071⟩,⟨(R u53 Z2822 53),(R Z7197 u75 75),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z666,(R (R (R Z4044 u62 62) u78 78) u126 126),Z666,Z666⟩,⟨Z1472,(R (R Z5723 u62 62) u126 126),Z1472,Z1472⟩,⟨(R Z2290 u106 106),(R Z6618 u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2956 57),(R Z7449 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,(R Z7720 u47 47),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4782 u62 62) u78 78) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z5867,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6854 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z242,Z3589,Z242,Z242⟩,⟨Z1155,(R (R Z5136 u62 62) u126 126),Z1155,Z1155⟩,⟨(R Z2002 u47 47),(R Z6186 u75 75),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2718,Z7077,Z2718,Z2718⟩⟩,⟨⟨Z469,Z3795,Z469,Z469⟩,⟨Z1325,Z5525,Z1325,Z1325⟩,⟨(R u121 Z2128 121),Z6450,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2884 u64 64),(R (R (R Z7261 u46 46) u75 75) u95 95),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z771,(R (R Z4307 u62 62) u126 126),Z771,Z771⟩,⟨(R u96 Z1528 96),(R (R (R Z5759 u62 62) u106 106) u126 126),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2336,Z6682,Z2336,Z2336⟩,⟨(R u121 Z3036 121),(R Z7479 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3425,Z7757,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4845 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1865,Z5990,Z1865,Z1865⟩,⟨Z2610,(R Z6902 u75 75),Z2610,Z2610⟩⟩,⟨⟨Z304,Z3642,Z304,Z304⟩,⟨Z1192,(R (R Z5206 u62 62) u126 126),Z1192,Z1192⟩,⟨Z2025,Z6254,Z2025,Z2025⟩,⟨(R u117 Z2743 117),(R Z7114 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3837,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5572,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2216,Z6494,Z2216,Z2216⟩,⟨(R u57 Z2916 57),(R Z7298 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4545 u62 62) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,Z6736,Z2432,Z2432⟩,⟨Z3088,Z7526,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3475,Z7803,(R u4 Z158 4)⟩,⟨Z1100,(R (R Z4864 u78 78) u106 106),Z1100,Z1100⟩,⟨Z1924,Z6061,Z1924,Z1924⟩,⟨Z2663,Z6972,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z347 4),Z3710,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1226 96),(R (R Z5305 u62 62) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2050,(R Z6314 u95 95),Z2050,Z2050⟩,⟨(R u117 Z2780 117),(R Z7143 u95 95),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z624,Z3881,Z624,Z624⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5677,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2246,(R Z6554 u46 46),Z2246,Z2246⟩,⟨(R u121 Z2936 121),Z7400,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z908,(R (R Z4616 u62 62) u126 126),Z908,Z908⟩,⟨Z1744,Z5815,Z1744,Z1744⟩,⟨Z2472,(R Z6775 u46 46),Z2472,Z2472⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7627 u46 46) u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3333,Z7676,(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R (R Z4716 u62 62) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,Z5851,Z1805,Z1805⟩,⟨(R u128 Z2497 128),Z6829,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u1 Z186 1),Z3546,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1126,(R (R (R Z4896 u62 62) u78 78) u126 126),Z1126,Z1126⟩,⟨Z1969,Z6146,Z1969,Z1969⟩,⟨Z2701,(R (R Z7050 u47 47) u75 75),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z418 65),Z3758,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,(R (R Z5401 u62 62) u126 126),Z1296,Z1296⟩,⟨Z2079,Z6382,Z2079,Z2079⟩,⟨(R u117 Z2843 117),(R (R Z7212 u47 47) u75 75),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z678 u46 46),Z4171,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1495 u95 95),Z5740,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2294 u106 106),(R Z6638 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2981 121),(R Z7456 u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R (R Z7727 u46 46) u47 47),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4797 u62 62) u78 78) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),(R (R Z5872 u62 62) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2582,(R Z6865 u46 46),Z2582,Z2582⟩⟩,⟨⟨Z251,Z3595,Z251,Z251⟩,⟨Z1162,(R (R (R Z5155 u62 62) u106 106) u126 126),Z1162,Z1162⟩,⟨Z2007,(R Z6210 u75 75),Z2007,Z2007⟩,⟨(R u53 Z2728 53),Z7083,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3803,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1330,Z5538,Z1330,Z1330⟩,⟨Z2152,Z6456,Z2152,Z2152⟩,⟨(R u128 Z2894 128),(R (R Z7269 u47 47) u75 75),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4415 u62 62) u126 126),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z5769 u106 106),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2346,(R Z6694 u46 46),Z2346,Z2346⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7484 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3441,(R Z7764 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4849 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),Z6010,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2634,(R (R Z6914 u47 47) u75 75),Z2634,Z2634⟩⟩,⟨⟨Z317,Z3651,Z317,Z317⟩,⟨(R Z1206 u32 32),(R (R Z5266 u62 62) u126 126),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2029,Z6274,Z2029,Z2029⟩,⟨(R u117 Z2748 117),Z7123,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3843,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u95 95),(R (R Z5584 u62 62) u126 126),(R (R u91 (R Z1393 u75 75) 91) u95 95),(R (R u91 (R Z1393 u75 75) 91) u95 95)⟩,⟨Z2223,(R Z6518 u46 46),Z2223,Z2223⟩,⟨(R u57 Z2921 57),Z7333,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z879,(R (R (R Z4581 u62 62) u106 106) u126 126),Z879,Z879⟩,⟨(R u65 Z1694 65),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2438,Z6740,Z2438,Z2438⟩,⟨Z3093,(R Z7533 u95 95),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3493,(R Z7819 u46 46),(R u68 Z163 68)⟩,⟨Z1105,(R Z4870 u78 78),Z1105,Z1105⟩,⟨Z1937,Z6082,Z1937,Z1937⟩,⟨Z2668,(R Z6988 u46 46),Z2668,Z2668⟩⟩,⟨⟨Z358,Z3718,Z358,Z358⟩,⟨(R u57 Z1242 57),Z5331,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2056,Z6330,Z2056,Z2056⟩,⟨(R u117 Z2786 117),(R Z7159 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z639 79),Z3885,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1431 96),(R (R Z5691 u62 62) u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2254,Z6561,Z2254,Z2254⟩,⟨(R u121 Z2940 121),(R Z7419 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z915,Z4658,Z915,Z915⟩,⟨(R Z1762 u106 106),Z5823,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6784 u95 95),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7641,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,(R (R Z7682 u46 46) u47 47),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R Z4729 u62 62) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z5856,Z1815,Z1815⟩,⟨Z2502,(R Z6839 u95 95),Z2502,Z2502⟩⟩,⟨⟨(R u65 Z208 65),Z3563,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1132,(R Z4902 u78 78),Z1132,Z1132⟩,⟨Z1973,(R Z6156 u46 46),Z1973,Z1973⟩,⟨Z2706,Z7058,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z431 65),Z3763,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1303,Z5408,Z1303,Z1303⟩,⟨Z2083,Z6402,Z2083,Z2083⟩,⟨(R u117 Z2847 117),(R (R Z7234 u46 46) u75 75),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z746 79),Z4187,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1499 u95 95),Z5746,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6658 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u57 Z3001 57),Z7461,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3397,(R Z7735 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z4818 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1853 68),(R Z5962 u75 75),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2600,Z6876,Z2600,Z2600⟩⟩,⟨⟨(R Z275 u78 78),Z3613,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1177 u95 95),Z5171,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2012,(R (R Z6222 u47 47) u75 75),Z2012,Z2012⟩,⟨(R u53 Z2735 53),Z7089,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3827,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1336,(R Z5550 u106 106),Z1336,Z1336⟩,⟨Z2160,Z6470,Z2160,Z2160⟩,⟨(R u128 Z2900 128),(R (R Z7280 u47 47) u75 75),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u79 Z791 79),Z4490,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5776 u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z6719,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨Z3072,(R Z7508 u46 46),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3451,(R (R Z7784 u47 47) u95 95),(R u4 Z146 4)⟩,⟨Z1082,(R Z4854 u78 78),Z1082,Z1082⟩,⟨(R u117 Z1905 117),Z6030,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2647,Z6933,Z2647,Z2647⟩⟩,⟨⟨Z330,Z3677,Z330,Z330⟩,⟨Z1212,(R Z5274 u106 106),Z1212,Z1212⟩,⟨Z2035,Z6286,Z2035,Z2035⟩,⟨(R u117 Z2752 117),Z7131,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3860,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5661 u62 62) u126 126),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2237 u75 75),Z6537,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u57 Z2928 57),Z7360,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z888,Z4600,Z888,Z888⟩,⟨Z1712,(R (R Z5800 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u79 Z2442 79),(R Z6754 u75 75),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R u128 Z3097 128),(R (R Z7561 u46 46) u47 47),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3501,(R Z7834 u47 47),(R u68 Z167 68)⟩,⟨Z1114,(R Z4875 u78 78),Z1114,Z1114⟩,⟨(R Z1950 u46 46),Z6094,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2681,(R (R Z7005 u46 46) u95 95),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z367 68),Z3726,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R (R Z5361 u62 62) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2060,(R Z6338 u47 47),Z2060,Z2060⟩,⟨(R u53 Z2808 53),Z7165,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z653,Z3919,Z653,Z653⟩,⟨(R u96 Z1439 96),(R (R Z5696 u62 62) u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2266,(R Z6581 u95 95),Z2266,Z2266⟩,⟨(R u121 Z2944 121),(R Z7430 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z940,(R (R Z4667 u62 62) u126 126),Z940,Z940⟩,⟨Z1770,(R (R Z5833 u62 62) u126 126),Z1770,Z1770⟩,⟨Z2485,Z6791,Z2485,Z2485⟩,⟨(R Z3263 u95 95),Z7646,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R u96 Z3309 96) 128),(R Z7655 u95 95),(R u1 Z8 1)⟩,⟨(R u91 Z952 91),(R (R Z4686 u62 62) u126 126),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1790,Z5839,Z1790,Z1790⟩,⟨(R u128 Z2490 128),(R Z6802 u46 46),(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u68 Z172 68),Z3530,(R Z7844 u46 46),(R u68 Z172 68)⟩,⟨Z1119,(R (R (R Z4887 u62 62) u78 78) u126 126),Z1119,Z1119⟩,⟨Z1961,Z6118,Z1961,Z1961⟩,⟨Z2693,(R Z7028 u47 47),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z378 68),Z3733,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5380 u62 62) u106 106) u126 126),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2067,Z6361,Z2067,Z2067⟩,⟨(R u53 Z2819 53),(R Z7191 u75 75),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z660,(R (R (R Z4041 u62 62) u78 78) u126 126),Z660,Z660⟩,⟨Z1469,(R (R Z5705 u62 62) u126 126),Z1469,Z1469⟩,⟨Z2276,Z6606,Z2276,Z2276⟩,⟨(R u57 Z2950 57),(R Z7440 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3372,Z7695,(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z4763 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),(R (R Z5862 u62 62) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6846,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3583,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1146,Z5106,Z1146,Z1146⟩,⟨Z1984,(R Z6174 u75 75),Z1984,Z1984⟩,⟨Z2715,Z7071,Z2715,Z2715⟩⟩,⟨⟨Z461,Z3787,Z461,Z461⟩,⟨Z1316,(R (R Z5415 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u121 Z2123 121),(R Z6434 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2880 u64 64),(R (R Z7253 u46 46) u75 75),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R u79 (R Z756 u75 75) 79) u95 95),(R (R Z4247 u62 62) u126 126),(R (R u79 (R Z756 u75 75) 79) u95 95),(R (R u79 (R Z756 u75 75) 79) u95 95)⟩,⟨Z1517,(R Z5755 u106 106),Z1517,Z1517⟩,⟨Z2328,(R Z6674 u46 46),Z2328,Z2328⟩,⟨(R u121 Z3027 121),Z7472,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3420,(R Z7750 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4842 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),Z5982,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2607,(R Z6892 u95 95),Z2607,Z2607⟩⟩,⟨⟨Z281,Z3637,Z281,Z281⟩,⟨Z1182,(R (R Z5190 u62 62) u126 126),Z1182,Z1182⟩,⟨Z2022,Z6242,Z2022,Z2022⟩,⟨(R u117 Z2740 117),Z7107,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3832,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1369 91),(R (R Z5564 u62 62) u126 126),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2198,(R Z6482 u47 47),Z2198,Z2198⟩,⟨(R u128 Z2905 128),Z7295,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4507 u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2429,Z6733,Z2429,Z2429⟩,⟨(R u128 Z3083 128),Z7520,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3470,(R (R (R Z7791 u46 46) u47 47) u95 95),(R u4 Z154 4)⟩,⟨Z1095,(R (R Z4861 u78 78) u106 106),Z1095,Z1095⟩,⟨(R u117 Z1914 117),Z6050,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2659,Z6949,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z341 4),Z3696,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1222 96),(R (R Z5290 u62 62) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2044,Z6309,Z2044,Z2044⟩,⟨(R u53 Z2759 53),(R Z7139 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z609,Z3868,Z609,Z609⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5669 u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2242,Z6549,Z2242,Z2242⟩,⟨(R u121 Z2933 121),(R (R Z7392 u46 46) u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z901,(R (R Z4613 u62 62) u126 126),Z901,Z901⟩,⟨Z1736,(R (R Z5812 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u79 Z2447 79),Z6768,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7576,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,Z7673,(R u1 Z12 1)⟩,⟨Z966,(R (R Z4703 u62 62) u126 126),Z966,Z966⟩,⟨Z1799,(R (R Z5848 u62 62) u126 126),Z1799,Z1799⟩,⟨(R u128 Z2494 128),Z6823,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u1 Z176 1),Z3536,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1123,(R (R (R Z4892 u62 62) u78 78) u126 126),Z1123,Z1123⟩,⟨Z1965,(R Z6133 u95 95),Z1965,Z1965⟩,⟨Z2698,(R Z7043 u75 75),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z389 1),Z3739,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1289,(R (R Z5388 u62 62) u126 126),Z1289,Z1289⟩,⟨Z2072,Z6377,Z2072,Z2072⟩,⟨(R u117 Z2833 117),(R (R Z7198 u46 46) u75 75),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z669,Z4142,Z669,Z669⟩,⟨Z1473,(R (R Z5730 u62 62) u126 126),Z1473,Z1473⟩,⟨(R Z2291 u106 106),Z6622,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z2972 u62 62),(R Z7450 u47 47),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R Z7723 u46 46),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R Z4788 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),(R (R Z5868 u62 62) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2560,Z6857,Z2560,Z2560⟩⟩,⟨⟨Z248,Z3591,Z248,Z248⟩,⟨Z1156,(R (R Z5146 u62 62) u126 126),Z1156,Z1156⟩,⟨(R Z2003 u47 47),(R Z6193 u75 75),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2724 53),(R Z7078 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3799,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1326,Z5528,Z1326,Z1326⟩,⟨Z2138,Z6453,Z2138,Z2138⟩,⟨(R u128 Z2890 128),(R (R (R Z7262 u47 47) u75 75) u95 95),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z773,Z4407,Z773,Z773⟩,⟨(R u96 Z1537 96),(R Z5760 u106 106),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2342,(R (R Z6689 u46 46) u47 47),Z2342,Z2342⟩,⟨(R u121 Z3037 121),(R Z7480 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3427,(R Z7759 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4846 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨Z2611,(R Z6907 u75 75),Z2611,Z2611⟩⟩,⟨⟨(R Z306 u15 15),Z3644,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1195,(R (R Z5233 u62 62) u126 126),Z1195,Z1195⟩,⟨Z2026,Z6262,Z2026,Z2026⟩,⟨(R u117 Z2744 117),Z7118,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3839,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u95 95),(R (R Z5575 u62 62) u126 126),(R (R u91 (R Z1390 u75 75) 91) u95 95),(R (R u91 (R Z1390 u75 75) 91) u95 95)⟩,⟨Z2217,Z6502,Z2217,Z2217⟩,⟨(R u57 Z2917 57),(R Z7303 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4546 u62 62) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),(R Z5785 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u79 Z2434 79),Z6737,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u128 Z3089 128),(R Z7527 u46 46),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3488,Z7806,(R u68 Z160 68)⟩,⟨Z1101,(R (R Z4865 u78 78) u106 106),Z1101,Z1101⟩,⟨Z1925,Z6070,Z1925,Z1925⟩,⟨Z2665,Z6976,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z351 4),Z3712,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1228 96),(R (R Z5308 u62 62) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2052,Z6318,Z2052,Z2052⟩,⟨(R u117 Z2782 117),Z7145,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z625 u15 15),Z3882,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5678 u62 62) u126 126),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2248,(R Z6556 u46 46),Z2248,Z2248⟩,⟨(R u121 Z2937 121),Z7401,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z911,(R (R Z4641 u62 62) u126 126),Z911,Z911⟩,⟨Z1750,(R (R Z5816 u62 62) u126 126),Z1750,Z1750⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6781,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3211,Z7633,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,(R Z7678 u46 46),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),Z4719,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,(R (R Z5852 u62 62) u126 126),Z1808,Z1808⟩,⟨Z2498,(R Z6830 u95 95),Z2498,Z2498⟩⟩,⟨⟨(R u65 Z202 65),Z3547,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1127,(R Z4898 u78 78),Z1127,Z1127⟩,⟨Z1970,Z6150,Z1970,Z1970⟩,⟨Z2703,Z7053,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z421 65),Z3759,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,Z5403,Z1299,Z1299⟩,⟨Z2080,(R Z6386 u46 46),Z2080,Z2080⟩,⟨(R u117 Z2844 117),(R Z7220 u75 75),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z733 79),Z4175,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1496 u95 95),(R (R Z5741 u62 62) u126 126),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2295,(R Z6642 u47 47),Z2295,Z2295⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7457 u46 46) u95 95),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3386,(R Z7728 u46 46),Z35⟩,⟨(R u68 Z1015 68),(R Z4798 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z5914,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2585,(R Z6870 u46 46),Z2585,Z2585⟩⟩,⟨⟨Z254,Z3596,Z254,Z254⟩,⟨Z1167,Z5162,Z1167,Z1167⟩,⟨Z2008,(R Z6214 u75 75),Z2008,Z2008⟩,⟨(R u53 Z2729 53),Z7085,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3806,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1331,(R (R Z5540 u62 62) u126 126),Z1331,Z1331⟩,⟨(R Z2157 u46 46),Z6461,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2897,(R (R Z7274 u46 46) u75 75),Z2897,Z2897⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4416 u62 62) u126 126),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z5772 u62 62) u106 106) u126 126),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2347,(R Z6696 u46 46),Z2347,Z2347⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7486 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3443,(R Z7766 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,(R Z4850 u78 78),Z1070,Z1070⟩,⟨(R u53 Z1888 53),(R Z6014 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2635,Z6919,Z2635,Z2635⟩⟩,⟨⟨(R u79 Z321 79),Z3671,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1207 u32 32),Z5267,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2030,(R Z6278 u46 46),Z2030,Z2030⟩,⟨(R u117 Z2749 117),(R Z7124 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3854,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,(R (R Z5586 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2226,(R Z6520 u46 46),Z2226,Z2226⟩,⟨(R u57 Z2922 57),(R Z7339 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z882,(R (R (R Z4582 u62 62) u106 106) u126 126),Z882,Z882⟩,⟨(R u65 Z1698 65),(R (R Z5794 u62 62) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2439,(R Z6744 u46 46),Z2439,Z2439⟩,⟨Z3094,Z7552,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3495,(R Z7824 u47 47),(R u68 Z164 68)⟩,⟨Z1108,(R Z4871 u78 78),Z1108,Z1108⟩,⟨(R Z1945 u46 46),(R Z6086 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2670,(R Z6992 u95 95),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z361 68),Z3719,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1245 57),(R (R Z5338 u62 62) u126 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2057,(R Z6334 u46 46),Z2057,Z2057⟩,⟨(R u117 Z2789 117),(R Z7160 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z640 79),Z3886,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1432 96),Z5693,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2258,Z6562,Z2258,Z2258⟩,⟨(R u121 Z2941 121),Z7424,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z916,Z4659,Z916,Z916⟩,⟨(R Z1763 u106 106),(R (R Z5826 u62 62) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2481,Z6787,Z2481,Z2481⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7643 u95 95),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R Z7688 u95 95),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R (R Z4730 u62 62) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,(R (R Z5858 u62 62) u126 126),Z1816,Z1816⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6842,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3566,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1134,(R (R (R Z4903 u62 62) u78 78) u126 126),Z1134,Z1134⟩,⟨Z1974,(R Z6157 u47 47),Z1974,Z1974⟩,⟨Z2707,(R Z7059 u95 95),Z2707,Z2707⟩⟩,⟨⟨(R Z436 u75 75),Z3776,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1305,Z5409,Z1305,Z1305⟩,⟨(R u57 Z2086 57),Z6409,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2848 117),(R (R Z7235 u47 47) u75 75),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R u79 (R Z752 u75 75) 79) u95 95),Z4206,(R (R u79 (R Z752 u75 75) 79) u95 95),(R (R u79 (R Z752 u75 75) 79) u95 95)⟩,⟨Z1500,(R (R Z5748 u62 62) u126 126),Z1500,Z1500⟩,⟨(R Z2320 u46 46),(R Z6660 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 Z3002 57),(R Z7464 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3412,(R Z7736 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4819 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),Z5966,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2601,(R (R Z6878 u46 46) u47 47),Z2601,Z2601⟩⟩,⟨⟨(R Z276 u78 78),Z3620,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1178,(R (R Z5176 u62 62) u126 126),Z1178,Z1178⟩,⟨Z2013,(R (R Z6224 u47 47) u75 75),Z2013,Z2013⟩,⟨(R u53 Z2736 53),Z7090,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3828,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1337,Z5552,Z1337,Z1337⟩,⟨(R Z2161 u46 46),Z6471,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2901,(R (R Z7283 u46 46) u75 75),Z2901,Z2901⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4491,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R Z2398 u78 78) u126 126),Z6721,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R Z3073 u64 64),Z7510,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3454,(R Z7785 u95 95),(R u4 Z147 4)⟩,⟨Z1087,(R Z4855 u78 78),Z1087,Z1087⟩,⟨(R u117 Z1907 117),(R Z6034 u75 75),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2648,Z6934,Z2648,Z2648⟩⟩,⟨⟨Z334,Z3683,Z334,Z334⟩,⟨(R u96 Z1213 96),(R (R (R Z5275 u62 62) u106 106) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2036,Z6294,Z2036,Z2036⟩,⟨Z2753,Z7132,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z590 68),Z3861,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z5663 u106 106),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R Z2238 u75 75),Z6538,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u57 Z2929 57),(R (R Z7366 u46 46) u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z890,Z4604,Z890,Z890⟩,⟨Z1723,Z5802,Z1723,Z1723⟩,⟨(R u79 Z2443 79),(R (R Z6760 u46 46) u75 75),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3098,(R Z7562 u46 46),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3503,Z7835,(R u68 Z168 68)⟩,⟨Z1115,(R (R (R Z4881 u62 62) u78 78) u126 126),Z1115,Z1115⟩,⟨Z1952,(R Z6102 u75 75),Z1952,Z1952⟩,⟨Z2683,(R Z7018 u46 46),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z371 68),Z3727,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R (R Z5371 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2061,Z6342,Z2061,Z2061⟩,⟨(R u53 Z2809 53),(R (R Z7167 u46 46) u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z654,Z3959,Z654,Z654⟩,⟨Z1447,Z5699,Z1447,Z1447⟩,⟨Z2267,(R Z6582 u95 95),Z2267,Z2267⟩,⟨(R u121 Z2945 121),(R Z7431 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4668 u62 62) u126 126),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1782,Z5834,Z1782,Z1782⟩,⟨(R u128 Z2486 128),Z6794,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7647,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35664 ok35664)
