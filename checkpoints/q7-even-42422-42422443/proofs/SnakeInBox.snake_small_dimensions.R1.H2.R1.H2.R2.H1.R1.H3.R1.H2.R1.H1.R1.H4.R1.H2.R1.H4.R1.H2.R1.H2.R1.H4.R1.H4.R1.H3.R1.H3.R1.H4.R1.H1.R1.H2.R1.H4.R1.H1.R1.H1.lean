import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s37531 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260675) (lf 891816085010481200) (lf 90117)) (node (lf 12953329809) (lf 105562176782400) (lf 12953329809) (lf 12953329809)) (node (lf 4362543153) (lf 113263388508236) (lf 4362543153) (lf 4362543153)) (node (lf 121510733455565) (lf 1044959921408114758) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 1006739467) (lf 3522863) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350181) (lf 864777994169073694) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214723) (lf 1022398488668962828) (lf 5302214723) (lf 5302214723)) (node (lf 57731273498697) (lf 7969669057857863204878) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161207443) (lf 3195229) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 9298113870836938735660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131405532684431) (lf 1022405086409916438) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906709713) (lf 8117306064141126238228) (lf 15906709713) (lf 15906709713))) (node (node (lf 981886983952547978) (lf 1134993976576671774) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 33539064504365) (lf 136351522422836) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232775721031) (lf 103360737280048) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 999887084515098656) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597575) (lf 3293453) (lf 8560136028093227171896) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 13825531982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 9298122896727891165262) (lf 13624729795) (lf 13624729795)) (node (lf 52232909873183) (lf 6936615359831718608908) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 81000834017446539126980612) (lf 3391803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 7600977379558972555294) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 1022435872064864268) (lf 42336231399437) (lf 42336231399437)) (node (lf 909387) (lf 6936714440123032567822) (lf 909387) (lf 909387))) (node (node (lf 14295670933) (lf 3342697) (lf 14295670933) (lf 14295670933)) (node (lf 16577257623) (lf 1144013269854748718) (lf 16577257623) (lf 16577257623)) (node (lf 14027432081) (lf 1022408385615937568) (lf 14027432081) (lf 14027432081)) (node (lf 811059) (lf 8191345242015231868948) (lf 811059) (lf 811059))) (node (node (lf 14832607393) (lf 94567060504620) (lf 14832607393) (lf 14832607393)) (node (lf 139100906021037) (lf 9298077849736501100602) (lf 139100906021037) (lf 139100906021037)) (node (lf 135804250415255) (lf 127558583386160) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641238713) (lf 7674737335355692335136) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1613957) (lf 3293463) (lf 7969876248729490063420) (lf 1613957)) (node (lf 15503515811) (lf 1089636) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 138552693194836) (lf 1630279) (lf 1630279)) (node (lf 1004422578034032798) (lf 7969732107153134878732) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 81605370723245044590043142) (lf 3260743) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1466419) (lf 837764092583591980) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 1022420479036063758) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859755) (lf 7969840194643703595022) (lf 1859755) (lf 1859755))) (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 15435874350) (lf 12416622761) (lf 12416622761)) (node (lf 8043744303020015894674) (lf 1022439171941974048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 855766396733620246) (lf 1859763) (lf 1859763))) (node (node (lf 52231030431759) (lf 864790088797028359) (lf 52231030431759) (lf 52231030431759)) (node (lf 69823350956091) (lf 9298194943326812946490) (lf 69823350956091) (lf 69823350956091)) (node (lf 12691900403601495457816) (lf 891816086956720188) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2056411) (lf 7010609514903689986084) (lf 2056411) (lf 2056411)))) (node (node (node (lf 335897) (lf 3309861) (lf 8191345265104976052286) (lf 335897)) (node (lf 12416524453) (lf 138547391594596) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489704943750) (lf 15435874404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280612) (lf 8191237151226128269324) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288604689) (lf 3375445) (lf 3288604689) (lf 3288604689)) (node (lf 33538661720085) (lf 9297996777246626889772) (lf 33538661720085) (lf 33538661720085)) (node (lf 44535523106831) (lf 1022407285298987028) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484269) (lf 8117540248023215046670) (lf 16980484269) (lf 16980484269))) (node (node (lf 12416393365) (lf 3473791) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 105565196386356) (lf 1531963) (lf 1531963)) (node (lf 117112149942421) (lf 1044959919126413348) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114357) (lf 8191237156723686408214) (lf 16712114357) (lf 16712114357))) (node (node (lf 14966579343) (lf 102263641899066) (lf 14966579343) (lf 14966579343)) (node (lf 1144019871287689374) (lf 9298122889031309770816) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 12765696389844770185298) (lf 1022435875420307518) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 115457101795695841518534718) (lf 8560118003799113007142) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 999902477677985840) (lf 155659)) (node (lf 11208532131) (lf 1135012667535654919) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389089) (lf 9371900864724097204300) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853197) (lf 1022438076188426328) (lf 14832853197) (lf 14832853197))) (node (node (lf 1155211) (lf 3309873) (lf 1155211) (lf 1155211)) (node (lf 90673421238059478307651620) (lf 6862999530218191224862) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 1022407284762116108) (lf 13758980291) (lf 13758980291)) (node (lf 108807751456828358694338600) (lf 720654008926339086) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46730922074131) (lf 3318163) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819308723) (lf 11543543852) (lf 12819308723) (lf 12819308723)) (node (lf 8781650092566125297806) (lf 1022420479572934678) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15973843152) (lf 6936804515414115024916) (lf 15973843152) (lf 15973843152))) (node (node (lf 1810593) (lf 810742494416699399) (lf 1810593) (lf 1810593)) (node (lf 68723839311925) (lf 1144013269855141940) (lf 68723839311925) (lf 68723839311925)) (node (lf 52232641372183) (lf 138001460478000) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023639) (lf 7010609512704666730528) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335443) (lf 3244303) (lf 7674737348549831868472) (lf 1335443)) (node (lf 6641602578041397330052) (lf 14227767301) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 126457662455886) (lf 1613893) (lf 1613893)) (node (lf 69825364418591) (lf 8190993956846249820172) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 13758472331) (lf 3522875) (lf 13758472331) (lf 13758472331)) (node (lf 34637770711055) (lf 8043708244528061857822) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132727140365) (lf 1130525561656688652) (lf 51132727140365) (lf 51132727140365)) (node (lf 614443) (lf 846754799298150414) (lf 614443) (lf 614443))) (node (node (lf 47830836371475) (lf 3457387) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107986675349635222) (lf 1144016568389681198) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6107603027) (lf 846764697520144416) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 7010483406417541988374) (lf 2056437) (lf 2056437))) (node (node (lf 14832607373) (lf 1144008872412823596) (lf 14832607373) (lf 14832607373)) (node (lf 139101174472885) (lf 116560715481146) (lf 139101174472885) (lf 139101174472885)) (node (lf 135804653068487) (lf 1130507972423172152) (lf 135804653068487) (lf 135804653068487)) (node (lf 1121531563521933496) (lf 8191327234213792120864) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 319495) (lf 3490079) (lf 8191246184813662093372) (lf 319495)) (node (lf 3288670247) (lf 16643981317) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 14362116182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859683) (lf 972854491231944716) (lf 1859683) (lf 1859683))) (node (node (lf 7600770206283894702214) (lf 3440973) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170915) (lf 1144008871808188460) (lf 12148170915) (lf 12148170915)) (node (lf 130306155323533) (lf 1130511268139532302) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023323630321834) (lf 7969849201842958352398) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972893719) (lf 3219847) (lf 5972893719) (lf 5972893719)) (node (lf 12953526425) (lf 139646433263662) (lf 12953526425) (lf 12953526425)) (node (lf 51133264076821) (lf 124805575999524) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389599349) (lf 8191183113528157863958) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805829783) (lf 98964972798004) (lf 10805829783) (lf 10805829783)) (node (lf 34638576082975) (lf 918839883811356736) (lf 34638576082975) (lf 34638576082975)) (node (lf 136903762043093) (lf 972880880249536572) (lf 136903762043093) (lf 136903762043093)) (node (lf 8389566525) (lf 8191201135623248773156) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1106053) (lf 3227943) (lf 8191345268403510935620) (lf 1106053)) (node (lf 1400875) (lf 1135033558995271782) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 136354877866086) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 5534689832924518449166) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715087) (lf 3473751) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 8043645201829859950636) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644900102929465358) (lf 846758100450377748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 5903633724897170210836) (lf 7449927759) (lf 7449927759))) (node (node (lf 14564139161) (lf 3277185) (lf 14564139161) (lf 14564139161)) (node (lf 11585104750433446281258) (lf 9371864822732938641460) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 119311307415701) (lf 1130504672680280102) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 8191291199919214952470) (lf 2023543) (lf 2023543))) (node (node (lf 122608365592727) (lf 918839886025949248) (lf 122608365592727) (lf 122608365592727)) (node (lf 35738356228129) (lf 9371927879724791709760) (lf 35738356228129) (lf 35738356228129)) (node (lf 14967087323) (lf 1022435875822960708) (lf 14967087323) (lf 14967087323)) (node (lf 1148555360443678910) (lf 8117450189224807006246) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 990899676335603760) (lf 548883)) (node (lf 12013887651) (lf 1144019867529101376) (lf 12013887651) (lf 12013887651)) (node (lf 869299194305118368) (lf 13691027532) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16980353237) (lf 999920070199853148) (lf 16980353237) (lf 16980353237))) (node (node (lf 11476787339) (lf 3522869) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 9297996769550045495326) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698537163) (lf 1022418279878557708) (lf 14698537163) (lf 14698537163)) (node (lf 15638257833) (lf 7231844330904412749838) (lf 15638257833) (lf 15638257833))) (node (node (lf 10182981059645083369476) (lf 3457381) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16577454265) (lf 139649520484396) (lf 16577454265) (lf 16577454265)) (node (lf 1513254010252525640) (lf 1022435872735952918) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 958563) (lf 7231970434992514236436) (lf 958563) (lf 958563))) (node (node (lf 1548429) (lf 864785690750451719) (lf 1548429) (lf 1548429)) (node (lf 106115557187765) (lf 7822284280641524072506) (lf 106115557187765) (lf 106115557187765)) (node (lf 103367511432038389123694614) (lf 138001997414448) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121032793) (lf 8191201133424225517600) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1089541) (lf 3227925) (lf 8560280143281303289912) (lf 1089541)) (node (lf 810742502202318980) (lf 1035944471454072916) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 97926090784102505085681668) (lf 9372062995410194464846) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099679) (lf 7231799293808627335180) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 13758734477) (lf 3178821) (lf 13758734477) (lf 13758734477)) (node (lf 35737416622125) (lf 117658348077086) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 1022405085873045518) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056429) (lf 6936804512115580141582) (lf 2056429) (lf 2056429))) (node (node (lf 10256777031044749778950) (lf 3482023) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 66524816023605) (lf 1144019866924613678) (lf 66524816023605) (lf 66524816023605)) (node (lf 14430150867) (lf 1130507970812559392) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 8560009908611962896406) (lf 2056439) (lf 2056439))) (node (node (lf 34636831121431) (lf 1089582) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685058221) (lf 9298140900131284402234) (lf 12685058221) (lf 12685058221)) (node (lf 8191327264458147414166) (lf 1022438074040942648) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121530463204868280) (lf 7010510435711887654948) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1368199) (lf 3244321) (lf 8117540273311982485564) (lf 1368199)) (node (lf 3825541157) (lf 16912449541) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768159698950) (lf 139652339056726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811043) (lf 7010609501709550452748) (lf 811043) (lf 811043))) (node (node (lf 1187857) (lf 3457359) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 7822230229749414133804) (lf 1466515) (lf 1466515)) (node (lf 8117504253868195217548) (lf 1022435872199081998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 7969876223440722624526) (lf 7315693613) (lf 7315693613))) (node (node (lf 3825475609) (lf 3441021) (lf 3825475609) (lf 3825475609)) (node (lf 106115288703145) (lf 102266661453876) (lf 106115288703145) (lf 106115288703145)) (node (lf 102762974726248130400632852) (lf 1130506871569350692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566565) (lf 7674692293861860409366) (lf 8389566565) (lf 8389566565))) (node (node (lf 105014166282391) (lf 1144013270459334708) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953575611) (lf 8486430120989594075200) (lf 12953575611) (lf 12953575611)) (node (lf 136354006221012) (lf 1022438074309378108) (lf 136354006221012) (lf 136354006221012)) (node (lf 114852565098911132447113276) (lf 8191246171619522560036) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1187973) (lf 3375405) (lf 8191327260602071187536) (lf 1187973)) (node (lf 11611234467) (lf 1144050653854679160) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 139654620758136) (lf 5973352521) (lf 5973352521)) (node (lf 135805324288199) (lf 7969660050658608447502) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14027071633) (lf 3277145) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447573) (lf 9298023798844391161900) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609573945547) (lf 1022425976996937748) (lf 122609573945547) (lf 122609573945547)) (node (lf 7449731119) (lf 6051252713483388846100) (lf 7449731119) (lf 7449731119))) (node (node (lf 1532063) (lf 139646903238663) (lf 1532063) (lf 1532063)) (node (lf 105015911276715) (lf 116560312827956) (lf 105015911276715) (lf 105015911276715)) (node (lf 134704470204565) (lf 1022424878693253158) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800679) (lf 738678303040503840) (lf 8523800679) (lf 8523800679))) (node (node (lf 10625612834976808763408) (lf 963875882433953856) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4362592289) (lf 138551351017536) (lf 4362592289) (lf 4362592289)) (node (lf 9224371956933029675210) (lf 1022439174357893188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523849793) (lf 8191327237512327004198) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 7674692312553558081592) (lf 1335429)) (node (lf 55528357437477) (lf 1135019265344110668) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294659) (lf 139651667968076) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938767) (lf 1044959923018727518) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1155085) (lf 3277113) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674252) (lf 8043645194133278556190) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8043708269824413548682) (lf 1022424876948422668) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007725) (lf 8117288046444081840142) (lf 1007725) (lf 1007725))) (node (node (lf 117110136283283) (lf 3424615) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819259543) (lf 9372080991117006307372) (lf 12819259543) (lf 12819259543)) (node (lf 1513254010118275088) (lf 1130525562327777302) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 974947) (lf 8191201126827155750932) (lf 974947) (lf 974947))) (node (node (lf 12684894357) (lf 11543814188) (lf 12684894357) (lf 12684894357)) (node (lf 103916399665325) (lf 864793389747929146) (lf 103916399665325) (lf 103916399665325)) (node (lf 135804653084887) (lf 124809334456368) (lf 135804653084887) (lf 135804653084887)) (node (lf 113643491687329514818043960) (lf 7305793446681575456800) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 565253) (lf 3162391) (lf 7969849227131725791292) (lf 565253)) (node (lf 88859811084653856798556166) (lf 1144031962157006934) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112163408068740) (lf 119860995244116) (lf 112163408068740) (lf 112163408068740)) (node (lf 122609976598687) (lf 8191075021639542636556) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 43433863667727) (lf 3293509) (lf 43433863667727) (lf 43433863667727)) (node (lf 91880723694654925561987088) (lf 136350046027806) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510062301387) (lf 124804099604494) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056431) (lf 8117396132835138928654) (lf 2056431) (lf 2056431))) (node (node (lf 14429659287) (lf 3473779) (lf 14429659287) (lf 14429659287)) (node (lf 11511308765289616048152) (lf 14227767342) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14698602707) (lf 1022431475360464928) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 6936723451720333836310) (lf 2056419) (lf 2056419))) (node (node (lf 52231030448159) (lf 138547525812270) (lf 52231030448159) (lf 52231030448159)) (node (lf 9298023808194401697964) (lf 138550948364346) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076798001593970114710) (lf 1044959920468590648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 999889283538354212) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598023) (lf 3178789) (lf 8191237178713918963774) (lf 598023)) (node (lf 7046897705) (lf 17046683653) (lf 7046897705) (lf 7046897705)) (node (lf 963883583311200390) (lf 136354072559706) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 59930430971973) (lf 8191201122429109239820) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 5435957263) (lf 3244369) (lf 5435957263) (lf 5435957263)) (node (lf 33538661834789) (lf 9297969755648862617644) (lf 33538661834789) (lf 33538661834789)) (node (lf 8707854109071898083468) (lf 1130525561790906382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2072813) (lf 8117459183229922230286) (lf 2072813) (lf 2072813))) (node (node (lf 10805780631) (lf 3359103) (lf 10805780631) (lf 10805780631)) (node (lf 136901614280857) (lf 7527136372163099492404) (lf 136901614280857) (lf 136901614280857)) (node (lf 121510599237843) (lf 1022425978070679588) (lf 121510599237843) (lf 121510599237843)) (node (lf 7852564533) (lf 8560136009401529499670) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546511) (lf 954865384510095418) (lf 10671546511) (lf 10671546511)) (node (lf 140200686117023) (lf 116561118134336) (lf 140200686117023) (lf 140200686117023)) (node (lf 136354006204568) (lf 1044959920737026108) (lf 136354006204568) (lf 136354006204568)) (node (lf 1139548160517701820) (lf 828753594659766310) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1384593) (lf 3408175) (lf 1384593) (lf 1384593)) (node (lf 12550758539) (lf 6641602572536254922782) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 1144052852273938532) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266394278) (lf 6789077437138304417806) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10134659219) (lf 3440987) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 113261241024556) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609573945487) (lf 1022438071625023508) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718439) (lf 8191075026037589147668) (lf 17114718439) (lf 17114718439))) (node (node (lf 1532043) (lf 927828393717252126) (lf 1532043) (lf 1532043)) (node (lf 1548349) (lf 9298140896832749518900) (lf 1548349) (lf 1548349)) (node (lf 9002984002601856041108) (lf 1130525563401519142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130791) (lf 828750296124882976) (lf 16712130791) (lf 16712130791))) (node (node (lf 10625612834976808763408) (lf 12885991488) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738221944865) (lf 9298194946625347829824) (lf 35738221944865) (lf 35738221944865)) (node (lf 68725718605901) (lf 1022438074980466758) (lf 68725718605901) (lf 68725718605901)) (node (lf 211114555015232) (lf 990893079265738800) (lf 211114555015232) (lf 211114555015232)))))) (node (node (node (node (node (lf 90119) (lf 3293443) (lf 936852081955274800) (lf 90119)) (node (lf 864779649745617040) (lf 1116998269630611520) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4362543137) (lf 9371873843126332932172) (lf 4362543137) (lf 4362543137)) (node (lf 139103053766869) (lf 1022435876628267088) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 2885787659) (lf 3211569) (lf 2885787659) (lf 2885787659)) (node (lf 26941055082509) (lf 10603577374) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107553867) (lf 1022399588180606988) (lf 6107553867) (lf 6107553867)) (node (lf 66527500738633) (lf 8117243010447808053262) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1466515) (lf 3244381) (lf 1466515) (lf 1466515)) (node (lf 9002839869819446395028) (lf 117659287601196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8781650092566125297862) (lf 1022407285433204758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130857723298000) (lf 8191093040436098662420) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1319061) (lf 1144001175697211422) (lf 1319061) (lf 1319061)) (node (lf 68723570860085) (lf 138550545711156) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232775720983) (lf 124807186710576) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089207) (lf 6936804522011184791584) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1204363) (lf 3326221) (lf 7231979461982978293816) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 1135020364855738446) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 119860592590926) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451359) (lf 7231763265011608305676) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 9887797121270128132100) (lf 3440955) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637904994319) (lf 112160789856286) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132458688525) (lf 1130522263121756172) (lf 51132458688525) (lf 51132458688525)) (node (lf 909355) (lf 7969732108252646506510) (lf 909355) (lf 909355))) (node (node (lf 7822230218758660702340) (lf 3359083) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855785096216887446) (lf 864793387331960878) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 114912791199888) (lf 124805307564064) (lf 114912791199888) (lf 114912791199888)) (node (lf 679987) (lf 720658406972850198) (lf 679987) (lf 679987))) (node (node (lf 12684796045) (lf 1035922481221517356) (lf 12684796045) (lf 12684796045)) (node (lf 16980091067) (lf 9371864826031473524794) (lf 16980091067) (lf 16980091067)) (node (lf 122609976631495) (lf 846777891659677752) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641107641) (lf 8117459193125526880288) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1105927) (lf 3326231) (lf 8117450201319434911804) (lf 1105927)) (node (lf 1035920284480454790) (lf 1106020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 47834058006599) (lf 139652204838996) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144036915530088606) (lf 8191093036038052151308) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 113810124972175) (lf 3293511) (lf 113810124972175) (lf 113810124972175)) (node (lf 3959857203) (lf 864785690750468140) (lf 3959857203) (lf 3959857203)) (node (lf 114912724033677) (lf 855762001170251790) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056395) (lf 8191201123528620867598) (lf 2056395) (lf 2056395))) (node (node (lf 1677910037) (lf 3424633) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 16643981358) (lf 12416622745) (lf 12416622745)) (node (lf 1744981) (lf 1130525562998865952) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 999881586956959766) (lf 1728691) (lf 1728691))) (node (node (lf 10551960982613844549654) (lf 864790093561856052) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 35738356146207) (lf 9372080998813587701818) (lf 35738356146207) (lf 35738356146207)) (node (lf 103972048106303450790821912) (lf 1022425979681292348) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056379) (lf 7674692301558441803812) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598041) (lf 3326245) (lf 8117459212916736180292) (lf 598041)) (node (lf 15637749925) (lf 138547525812324) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 16643981412) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076771388835266596) (lf 8191246158425383026700) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5436088337) (lf 3424597) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 9371783753541599313964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232238784527) (lf 1022408384810631188) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906480301) (lf 8191327224318187470862) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563877013) (lf 3506559) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 9298023803242437673012) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510599237829) (lf 124805710217254) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980549845) (lf 8117459187627968741398) (lf 16980549845) (lf 16980549845))) (node (node (lf 14966841503) (lf 1135009369605242938) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 9371909865326282195008) (lf 1581121) (lf 1581121)) (node (lf 12765696389844770185290) (lf 1130525565012131902) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 140204310257855) (lf 7674692302657953431590) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 990896377800671280) (lf 286731)) (node (lf 11476967587) (lf 1135012668274344000) (lf 11476967587) (lf 11476967587)) (node (lf 106115557171361) (lf 117661435084876) (lf 106115557171361) (lf 106115557171361)) (node (lf 16980353243) (lf 1130524467245318232) (lf 16980353243) (lf 16980353243))) (node (node (lf 11476770955) (lf 3375413) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 98966650126366) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 1022408384273760268) (lf 14698520779) (lf 14698520779)) (node (lf 13282196222757367775272) (lf 6789122473134578204686) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10182836929063844724740) (lf 3514795) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416606359) (lf 126455380754476) (lf 12416606359) (lf 12416606359)) (node (lf 8781650092566125265038) (lf 1130506870629826582) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15973810384) (lf 7674674278363839266836) (lf 15973810384) (lf 15973810384))) (node (node (lf 1220749) (lf 810742499986800684) (lf 1220749) (lf 1220749)) (node (lf 68723839311917) (lf 9298194940028278063156) (lf 68723839311917) (lf 68723839311917)) (node (lf 103367511432038939215151174) (lf 124807723647024) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 7674692299359418548256) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597587) (lf 3293455) (lf 8191246182614638837816) (lf 1597587)) (node (lf 774711505958748292) (lf 14228168788) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 46734412161093) (lf 136353267253326) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825364353055) (lf 6051198665889813790732) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 112711552835723) (lf 3244349) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 113260301500446) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132458639373) (lf 1044959917515800588) (lf 51132458639373) (lf 51132458639373)) (node (lf 109412288176133264657432618) (lf 855761998687109134) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10256524826167014998022) (lf 3506539) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1107989974287171734) (lf 12885426222) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 5704933395) (lf 1022420480244023328) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 7969714098252183502870) (lf 2007267) (lf 2007267))) (node (node (lf 990895282853150860) (lf 98965106622510) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12953559213) (lf 9298113878533520130106) (lf 12953559213) (lf 12953559213)) (node (lf 122609976533143) (lf 1022424879901212728) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521802424) (lf 8191345248612301635616) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 581639) (lf 3522847) (lf 7969930291925018607676) (lf 581639)) (node (lf 3825541159) (lf 16644087928) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 126458199326806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827491) (lf 990868890009862156) (lf 827491) (lf 827491))) (node (node (lf 927820697673220230) (lf 3457357) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12148170899) (lf 6862999537914772619308) (lf 12148170899) (lf 12148170899)) (node (lf 121509793800333) (lf 1022425976594284558) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 8117423154432903200782) (lf 1941613) (lf 1941613))) (node (node (lf 2214797333) (lf 3375485) (lf 2214797333) (lf 2214797333)) (node (lf 16711688377) (lf 1144050653250650158) (lf 16711688377) (lf 16711688377)) (node (lf 48933972254741) (lf 1022418281489170468) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131109) (lf 7010609507207108591638) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805829775) (lf 98965107015732) (lf 10805829775) (lf 10805829775)) (node (lf 69823216705583) (lf 9298077853035035983936) (lf 69823216705583) (lf 69823216705583)) (node (lf 119311441764505) (lf 1022435875286089788) (lf 119311441764505) (lf 119311441764505)) (node (lf 8389501021) (lf 7231979450987862016036) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1187975) (lf 3260711) (lf 8117504250012521594950) (lf 1187975)) (node (lf 3154485291) (lf 1144040758115811430) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 138553901154406) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798886) (lf 5903624714399380570126) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14026940559) (lf 3178841) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 105564659515436) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364644900102929432590) (lf 1022420479438716948) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927727) (lf 6789077440436839301140) (lf 7449927727) (lf 7449927727))) (node (node (lf 7969822190145161576596) (lf 3309953) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11585104751532957909034) (lf 113261777895476) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 134704738771093) (lf 846767996055027750) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523817079) (lf 8191327228716233981974) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140627843072142) (lf 918839882200645639) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592313) (lf 12885721152) (lf 4362592313) (lf 4362592313)) (node (lf 14832853195) (lf 1130522266879852612) (lf 14832853195) (lf 14832853195)) (node (lf 1148555360443547838) (lf 8191237165519779430438) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 999907975236206640) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 954875280114745420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115624304800) (lf 126457528238156) (lf 106115624304800) (lf 106115624304800)) (node (lf 16980353229) (lf 1022439175968505948) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624270987) (lf 3178809) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 9371783745845017919518) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 846753702403866636) (lf 13893197963) (lf 13893197963)) (node (lf 16712016041) (lf 7305631307199385174030) (lf 16712016041) (lf 16712016041))) (node (node (lf 10182981059645284720644) (lf 3506533) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416508055) (lf 1144008871808630828) (lf 12416508055) (lf 12416508055)) (node (lf 12396576851988690042896) (lf 1022438071759241238) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958547) (lf 7674692292762348781588) (lf 958547) (lf 958547))) (node (node (lf 1810573) (lf 864785695515344940) (lf 1810573) (lf 1810573)) (node (lf 106115557187757) (lf 7896071256936496496698) (lf 106115557187757) (lf 106115557187757)) (node (lf 122610110882003) (lf 124808529051696) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121032761) (lf 7231979448788838760480) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 106501) (lf 3277077) (lf 7231979464182001549372) (lf 106501)) (node (lf 1368103) (lf 1144030862511161428) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 9372081009808703979598) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612367) (lf 8191029985643268849676) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 7527046280383705464964) (lf 3195205) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 119857371365406) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939107644646129676) (lf 1130491476929937422) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941707) (lf 7305739393590442262542) (lf 1941707) (lf 1941707))) (node (node (lf 10268893331) (lf 3359091) (lf 10268893331) (lf 10268893331)) (node (lf 66524279119913) (lf 13690830894) (lf 66524279119913) (lf 66524279119913)) (node (lf 14698586323) (lf 1022424878290599968) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 6789140491931134230550) (lf 2023651) (lf 2023651))) (node (node (lf 52229017165847) (lf 1105966) (lf 52229017165847) (lf 52229017165847)) (node (lf 139100905971885) (lf 12483067962) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076798002144061571222) (lf 1130524465097834552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 846766893926055972) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1630343) (lf 3277089) (lf 8191327249606954909756) (lf 1630343)) (node (lf 7046766629) (lf 16912523388) (lf 7046766629) (lf 7046766629)) (node (lf 118211393151171) (lf 9372081014206750490710) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892579) (lf 7674692288364302270476) (lf 1892579) (lf 1892579))) (node (node (lf 1140973581) (lf 3490127) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 8043591158634331406380) (lf 12550824099) (lf 12550824099)) (node (lf 8707800064226900869260) (lf 1130522263255973902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 8117450176030667472910) (lf 8389501005) (lf 8389501005))) (node (node (lf 5972959257) (lf 3473789) (lf 5972959257) (lf 5972959257)) (node (lf 106115288703129) (lf 837768493448773684) (lf 106115288703129) (lf 106115288703129)) (node (lf 102762974708232082422267924) (lf 1022421580024102948) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566549) (lf 7969840199041750106134) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606352326807) (lf 864793391962521658) (lf 122606352326807) (lf 122606352326807)) (node (lf 140200686117051) (lf 9150512907644345892928) (lf 140200686117051) (lf 140200686117051)) (node (lf 119311374647448) (lf 999902478013808700) (lf 119311374647448) (lf 119311374647448)) (node (lf 1139548161054703836) (lf 8191291207615796346916) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1253509) (lf 3440941) (lf 8191345275000580702288) (lf 1253509)) (node (lf 12550774955) (lf 1144052852743716988) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 139654889193596) (lf 7047094345) (lf 7047094345)) (node (lf 128108608413863) (lf 8191020979543525720078) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 936836693155233932) (lf 3342681) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101716973625493) (lf 9371810775139363586092) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609573945543) (lf 1022431474555158548) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958119) (lf 720657307461222420) (lf 1958119) (lf 1958119))) (node (node (lf 1794207) (lf 810734803405406238) (lf 1794207) (lf 1794207)) (node (lf 12819325107) (lf 954862083760619572) (lf 12819325107) (lf 12819325107)) (node (lf 9003002018649834406084) (lf 1022431475763118118) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800663) (lf 6789140497428692369440) (lf 8523800663) (lf 8523800663))) (node (node (lf 1297054836638023696) (lf 981890277923356679) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 35738222010417) (lf 139650862661696) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810525) (lf 1130525565414785092) (lf 1810525) (lf 1810525)) (node (lf 8523817025) (lf 8191345251910836518950) (lf 8523817025) (lf 8523817025))))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 7969840217733447778360) (lf 1138823)) (node (lf 55528894308389) (lf 1144026464464650316) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 9372081008709192351820) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451415) (lf 5903597691702104670220) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 42334217707533) (lf 3309881) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 105563719991326) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1130511268005314572) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 8191075022739054264334) (lf 893003) (lf 893003))) (node (node (lf 12147957909) (lf 3457383) (lf 12147957909) (lf 12147957909)) (node (lf 12013854871) (lf 837768490630152238) (lf 12013854871) (lf 12013854871)) (node (lf 14027448525) (lf 1044959918186889238) (lf 14027448525) (lf 14027448525)) (node (lf 974931) (lf 8191210134026410508308) (lf 974931) (lf 974931))) (node (node (lf 14832378005) (lf 11543085063) (lf 14832378005) (lf 14832378005)) (node (lf 12685107381) (lf 9298023806540972556346) (lf 12685107381) (lf 12685107381)) (node (lf 122610110881943) (lf 138003473989680) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905775456473) (lf 7674728328156437577760) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1155205) (lf 3211543) (lf 8117423179721670639676) (lf 1155205)) (node (lf 10847144904496058220550) (lf 14630469639) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 116561454579844) (lf 14227898452) (lf 116561454579844) (lf 116561454579844)) (node (lf 140202699579551) (lf 6936714439023520940044) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 81604190059559036492267526) (lf 3342661) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11215841098488869093392) (lf 138549069316126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912724082829) (lf 1022418280012775438) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 8191183109130111352846) (lf 1958091) (lf 1958091))) (node (node (lf 14429642899) (lf 3506547) (lf 14429642899) (lf 14429642899)) (node (lf 11511308769138242289688) (lf 14362001454) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 14430134467) (lf 1022435873407041568) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 8191102048734865047574) (lf 2056403) (lf 2056403))) (node (node (lf 34636696838159) (lf 139646903238702) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 139650460008506) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 855787289937690684) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 6936804524210208047140) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598021) (lf 3195173) (lf 8191246185913173721150) (lf 598021)) (node (lf 11342766245) (lf 17046741118) (lf 11342766245) (lf 11342766245)) (node (lf 1035941177349128326) (lf 138553095848026) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 59930430971941) (lf 7231979437793722482700) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 2214731789) (lf 3260753) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 9371756731943835041836) (lf 33538930286629) (lf 33538930286629)) (node (lf 1695823) (lf 1044959917650018318) (lf 1695823) (lf 1695823)) (node (lf 1941709) (lf 8191246159524894654478) (lf 1941709) (lf 1941709))) (node (node (lf 12416393367) (lf 3383707) (lf 12416393367) (lf 12416393367)) (node (lf 136902151184553) (lf 7600923348458071916596) (lf 136902151184553) (lf 136902151184553)) (node (lf 119311307530437) (lf 1022435873675477028) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852433461) (lf 8117423158830949711894) (lf 7852433461) (lf 7852433461))) (node (node (lf 12819095703) (lf 12483338298) (lf 12819095703) (lf 12819095703)) (node (lf 17114325179) (lf 9298113881832055013440) (lf 17114325179) (lf 17114325179)) (node (lf 1794139) (lf 1022424880303865918) (lf 1794139) (lf 1794139)) (node (lf 9335178535360133824700) (lf 999890383049981990) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1384601) (lf 3440943) (lf 1384601) (lf 1384601)) (node (lf 837764100167843978) (lf 6862963501421172195358) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5167996995) (lf 138001326563388) (lf 5167996995) (lf 5167996995)) (node (lf 9076870067985174806694) (lf 6936651389728249266190) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220755) (lf 3473755) (lf 1220755) (lf 1220755)) (node (lf 134702322458773) (lf 9371873825534146887724) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609439695047) (lf 1022439171136667668) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040911055) (lf 7010501419716539875348) (lf 16040911055) (lf 16040911055))) (node (node (lf 1794187) (lf 981871589245796382) (lf 1794187) (lf 1794187)) (node (lf 35738222026805) (lf 9371927873127721943092) (lf 35738222026805) (lf 35738222026805)) (node (lf 9003002017000365523092) (lf 1044959919260631078) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130775) (lf 846764694902800416) (lf 16712130775) (lf 16712130775))) (node (node (lf 1297071879269580816) (lf 12885426183) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 4362575921) (lf 9371981922920320254016) (lf 4362575921) (lf 4362575921)) (node (lf 68725718556749) (lf 1130524466037358662) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162371) (lf 999900278654697520) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 972880879511109680) (lf 155655)) (node (lf 1335331) (lf 1116998269764829248) (lf 1335331) (lf 1335331)) (node (lf 4362477601) (lf 7896161338824648720460) (lf 4362477601) (lf 4362477601)) (node (lf 14832853205) (lf 1022438075651555408) (lf 14832853205) (lf 14832853205))) (node (node (lf 5033287691) (lf 3244337) (lf 5033287691) (lf 5033287691)) (node (lf 33538393350157) (lf 1134993975837835294) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302214667) (lf 1022405085738827788) (lf 5302214667) (lf 5302214667)) (node (lf 66527500738601) (lf 8191029986742780477454) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1728659) (lf 3277149) (lf 1728659) (lf 1728659)) (node (lf 9002857884217955877012) (lf 119858310889516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191291231262545068174) (lf 124804636475414) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15973843176) (lf 8191102047635353419796) (lf 15973843176) (lf 15973843176))) (node (node (lf 1319053) (lf 94566925844524) (lf 1319053) (lf 1319053)) (node (lf 68723570860077) (lf 139650057355316) (lf 68723570860077) (lf 68723570860077)) (node (lf 48934106488855) (lf 138001326243888) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 8117396142730743578656) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335435) (lf 3162383) (lf 8191210153817619808312) (lf 1335435)) (node (lf 99517413499043) (lf 1144027564110495822) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 9298140911126400680014) (lf 14161633475) (lf 14161633475)) (node (lf 69825364418639) (lf 7969633027961332547596) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 9887797121270329483268) (lf 3473723) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 61026184060943) (lf 9371864810638310735902) (lf 61026184060943) (lf 61026184060943)) (node (lf 51132727140421) (lf 1022438071088152588) (lf 51132727140421) (lf 51132727140421)) (node (lf 811083) (lf 8191093037137563779086) (lf 811083) (lf 811083))) (node (node (lf 1237015) (lf 3391851) (lf 1237015) (lf 1237015)) (node (lf 1107989974287270054) (lf 12482723886) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1728595) (lf 137999447097376) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 6789122477532624715798) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832279693) (lf 1135001673023848492) (lf 14832279693) (lf 14832279693)) (node (lf 106115557138605) (lf 113262180548666) (lf 106115557138605) (lf 106115557138605)) (node (lf 122609976631447) (lf 1022420481854636088) (lf 122609976631447) (lf 122609976631447)) (node (lf 136904835801273) (lf 8191246169420499304480) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 122887) (lf 3359007) (lf 8191237177614407335996) (lf 122887)) (node (lf 1384489) (lf 15436128358) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 119861129461846) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144036915530023070) (lf 8191102043237306908684) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 113810124955787) (lf 3342663) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482931) (lf 11543101484) (lf 1482931) (lf 1482931)) (node (lf 130306960662733) (lf 1130507969604599822) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056363) (lf 7305766415188206534670) (lf 2056363) (lf 2056363))) (node (node (lf 2214797335) (lf 3449251) (lf 2214797335) (lf 2214797335)) (node (lf 16711622837) (lf 16912449582) (lf 16711622837) (lf 16711622837)) (node (lf 51132995625029) (lf 1044959918857977888) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056518695862450) (lf 6936804516513626652694) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10551960982613844549646) (lf 12080685108) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 69823350956079) (lf 7600977398250670227520) (lf 69823350956079) (lf 69823350956079)) (node (lf 12691900403601495359512) (lf 936852083230507068) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072701) (lf 7969840206738331500580) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598057) (lf 3162407) (lf 8117504248913009967172) (lf 598057)) (node (lf 15637881001) (lf 139646903238756) (lf 15637881001) (lf 15637881001)) (node (lf 5436416071) (lf 16912449636) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 8191291194421656813580) (lf 1892455) (lf 1892455))) (node (node (lf 5436219409) (lf 3490133) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 7527136367765052981292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232104501263) (lf 124804502257684) (lf 52232104501263) (lf 52232104501263)) (node (lf 1957999) (lf 8191345238716696985614) (lf 1957999) (lf 1957999))) (node (node (lf 12416458905) (lf 3539327) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751533025091634) (lf 9371810779537410097204) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 121510599237781) (lf 137999849750566) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980549813) (lf 8191246163922941165590) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014031999119) (lf 1135009369739460666) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592317) (lf 119859653066816) (lf 4362592317) (lf 4362592317)) (node (lf 12765696388745191374922) (lf 1022425980218163268) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 140203773386943) (lf 8191201136722760400934) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 548875) (lf 3178761) (lf 999903577189630000) (lf 548875)) (node (lf 12013838499) (lf 1144019867394883648) (lf 12013838499) (lf 12013838499)) (node (lf 869299194305118368) (lf 119860458373196) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 139103053717709) (lf 1022439175700070488) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 13624254603) (lf 3424565) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 7084387480700872769566) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 124803965386764) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757233557544) (lf 6936696425724523053070) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10182981044251920580612) (lf 3375461) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819308711) (lf 136350985551916) (lf 12819308711) (lf 12819308711)) (node (lf 8781650092016033906830) (lf 1022424877619511318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15839592656) (lf 8117396136133673811988) (lf 15839592656) (lf 15839592656))) (node (node (lf 1548437) (lf 837764097616855084) (lf 1548437) (lf 1548437)) (node (lf 68723570810925) (lf 9372080995515052818484) (lf 68723570810925) (lf 68723570810925)) (node (lf 103367511432038939215151126) (lf 138001863180336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147497) (lf 7969840204539308245024) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1597603) (lf 3178773) (lf 8191291218610912624696) (lf 1597603)) (node (lf 810740302977712260) (lf 14227767303) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 55530505183301) (lf 138552290541646) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245099727) (lf 6936642381429482881036) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 11611021453) (lf 3350935) (lf 11611021453) (lf 11611021453)) (node (lf 91277957943850287122169870) (lf 927828391368441886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947140) (lf 1022398488803180558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958125) (lf 972855590743572494) (lf 1958125) (lf 1958125))) (node (node (lf 84023517438318590189256710) (lf 3539307) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107989973884518550) (lf 1116998268757737518) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6107619411) (lf 1130506871300915232) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 8117288050842128351254) (lf 2007251) (lf 2007251))) (node (node (lf 1302559) (lf 105562042269742) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 117660227125306) (lf 139101174472877) (lf 139101174472877)) (node (lf 135804116066455) (lf 1022425979412856888) (lf 135804116066455) (lf 135804116066455)) (node (lf 9187586568371679461560) (lf 8560289137286418513952) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1171591) (lf 3178785) (lf 8117504244514963456060) (lf 1171591)) (node (lf 7046766631) (lf 16643981319) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 136353804124246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 999876089398820876) (lf 843875) (lf 843875))) (node (node (lf 927828394321764486) (lf 3490125) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1532083) (lf 7084360466799689891884) (lf 1532083) (lf 1532083)) (node (lf 130305886822541) (lf 1130512367651176462) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501029) (lf 8191210130727875624974) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825410069) (lf 3391869) (lf 3825410069) (lf 3825410069)) (node (lf 16711622825) (lf 1144052852273938478) (lf 16711622825) (lf 16711622825)) (node (lf 51132995510293) (lf 846766896543399972) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131093) (lf 7231970436092025864214) (lf 8121131093) (lf 8121131093))) (node (node (lf 14966595743) (lf 1135006071204577332) (lf 14966595743) (lf 14966595743)) (node (lf 69823216705567) (lf 9371864829330008408128) (lf 69823216705567) (lf 69823216705567)) (node (lf 136903762043033) (lf 1130522266342981692) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389500989) (lf 8117423166527531106340) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1253511) (lf 3309863) (lf 8191327255104513048646) (lf 1253511)) (node (lf 3959791659) (lf 1135043454465704056) (lf 3959791659) (lf 3959791659)) (node (lf 5973286981) (lf 139653412798566) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 6936642382528994508814) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805715085) (lf 3211609) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 864785693166534700) (lf 99517816152213) (lf 99517816152213)) (node (lf 100949364644899552838074382) (lf 1022424877485293588) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 6936651393026784149524) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302675) (lf 112159112134663) (lf 1302675) (lf 1302675)) (node (lf 12819341499) (lf 9298086853637220974644) (lf 12819341499) (lf 12819341499)) (node (lf 121510330671253) (lf 1022421580158320678) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 8191345243114743496726) (lf 8121147495) (lf 8121147495))) (node (node (lf 1318945) (lf 954868683044978752) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 126456722931776) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070931) (lf 1022438074846249028) (lf 14967070931) (lf 14967070931)) (node (lf 9408965512754617893054) (lf 8191246172719034187814) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 999920069864292400) (lf 1138821)) (node (lf 1351717) (lf 13691297868) (lf 1351717) (lf 1351717)) (node (lf 106115624272032) (lf 136353133035596) (lf 106115624272032) (lf 106115624272032)) (node (lf 1135028616763703500) (lf 1130525567025397852) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 1400971) (lf 3211577) (lf 1400971) (lf 1400971)) (node (lf 1062952877763674276) (lf 7527136360068471586846) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14698504387) (lf 1022420478901846028) (lf 14698504387) (lf 14698504387)) (node (lf 136355080093864) (lf 7674566188674247294990) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 12147925139) (lf 3539301) (lf 12147925139) (lf 12147925139)) (node (lf 16577405079) (lf 9298194935630231552044) (lf 16577405079) (lf 16577405079)) (node (lf 1513254010252525584) (lf 1130524462816133142) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 958515) (lf 7969840197942238478356) (lf 958515) (lf 958515))) (node (node (lf 1810621) (lf 918828887084204039) (lf 1810621) (lf 1810621)) (node (lf 12953559227) (lf 8043645209526441345082) (lf 12953559227) (lf 12953559227)) (node (lf 119311441748119) (lf 124809065988144) (lf 119311441748119) (lf 119311441748119)) (node (lf 8120901689) (lf 8117423164328507850784) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 172037) (lf 3293461) (lf 7305766440476973973564) (lf 172037)) (node (lf 56628003266595) (lf 14362402902) (lf 56628003266595) (lf 56628003266595)) (node (lf 97926681115941660810297348) (lf 117661971955796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699612319) (lf 720652909414711308) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 10604019742) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344827939109294114897932) (lf 1022407284896333838) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941675) (lf 7674674275065304383502) (lf 1941675) (lf 1941675))) (node (node (lf 10671562903) (lf 3391859) (lf 10671562903) (lf 10671562903)) (node (lf 66524279119897) (lf 13825065006) (lf 66524279119897) (lf 66524279119897)) (node (lf 14295916739) (lf 1130511269347491872) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 6936714444521079078934) (lf 2023635) (lf 2023635))) (node (node (lf 34636831121423) (lf 126452897726510) (lf 34636831121423) (lf 34636831121423)) (node (lf 16980091061) (lf 126456320278586) (lf 16980091061) (lf 16980091061)) (node (lf 9076770979996205891734) (lf 1022439173552586808) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 855774093315014692) (lf 1024123) (lf 1024123)))) (node (node (node (lf 204807) (lf 3293473) (lf 8560262131081817030716) (lf 204807)) (node (lf 3825606697) (lf 16912449543) (lf 3825606697) (lf 3825606697)) (node (lf 127007486173379) (lf 14630551642) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859779) (lf 7969840193544191967244) (lf 1859779) (lf 1859779))) (node (node (lf 2214731791) (lf 3178833) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 98967589650476) (lf 12550824083) (lf 12550824083)) (node (lf 8707854109071898132620) (lf 1022438071222370318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 8191237152325639897102) (lf 8389500973) (lf 8389500973))) (node (node (lf 5973155865) (lf 3506557) (lf 5973155865) (lf 5973155865)) (node (lf 136902151184565) (lf 9297996781644673400884) (lf 136902151184565) (lf 136902151184565)) (node (lf 102762974726246480931749908) (lf 1022424878559035428) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566517) (lf 8117414151631694954518) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606352326799) (lf 864793387331960839) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575583) (lf 9298086860234290741312) (lf 12953575583) (lf 12953575583)) (node (lf 1117012018962530456) (lf 1022439173821022268) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 1139548161054703804) (lf 8191327236412815376420) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1384581) (lf 3457325) (lf 8191345279398627213400) (lf 1384581)) (node (lf 11611234443) (lf 1144052852273938439) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 1135033558256894052) (lf 7047159881) (lf 7047159881)) (node (lf 131407143297191) (lf 5903633721598635327502) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 112161729380396) (lf 134702591025317) (lf 134702591025317)) (node (lf 131405666967751) (lf 1022435872601735188) (lf 131405666967751) (lf 131405666967751)) (node (lf 2089199) (lf 6789122476433113088020) (lf 2089199) (lf 2089199))) (node (node (lf 1532051) (lf 864777994168942599) (lf 1532051) (lf 1532051)) (node (lf 12819325099) (lf 117659824472116) (lf 12819325099) (lf 12819325099)) (node (lf 8117540287063797563540) (lf 1022435873809694758) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986798679) (lf 6936714450018637217824) (lf 7986798679) (lf 7986798679))) (node (node (lf 1297071879269629976) (lf 981890280943468608) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 35738222010401) (lf 1135012667535949888) (lf 35738222010401) (lf 35738222010401)) (node (lf 51133398294605) (lf 1044959921273897028) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389599297) (lf 846777889042399280) (lf 8389599297) (lf 8389599297))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 8117414170323392626744) (lf 1204359)) (node (lf 55528894341157) (lf 1144026464598868044) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 116562057658446) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938719) (lf 6051171644292049518604) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 9887652990688889487364) (lf 3326265) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062952877763625100) (lf 9298023791147809767454) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388921925) (lf 1022425976460066828) (lf 44535388921925) (lf 44535388921925)) (node (lf 892971) (lf 8560009904213916385294) (lf 892971) (lf 892971))) (node (node (lf 14295441557) (lf 3211625) (lf 14295441557) (lf 14295441557)) (node (lf 12819161239) (lf 12080021550) (lf 12819161239) (lf 12819161239)) (node (lf 114912858316945) (lf 1022407286104293408) (lf 114912858316945) (lf 114912858316945)) (node (lf 974899) (lf 8191246162823429537812) (lf 974899) (lf 974899))) (node (node (lf 12684894349) (lf 11543830572) (lf 12684894349) (lf 12684894349)) (node (lf 139100906021045) (lf 9371810782835944980538) (lf 139100906021045) (lf 139100906021045)) (node (lf 135804250415303) (lf 124809468690480) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456441) (lf 8117450185926272122912) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1220741) (lf 3227927) (lf 8191210156016643063868) (lf 1220741)) (node (lf 10847144907794660253702) (lf 14630838362) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 954875284410613892) (lf 126458065109076) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140202699514015) (lf 7010501415318493364236) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 81605370651179753903570950) (lf 3162439) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11215908654132681310224) (lf 139648580960286) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 112713566560397) (lf 1130504671069667342) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 7010609502809062080526) (lf 1958059) (lf 1958059))) (node (node (lf 14429708439) (lf 3539315) (lf 14429708439) (lf 14429708439)) (node (lf 94300641436780481642561560) (lf 14630469678) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14430134419) (lf 1022438072430329888) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 828744798566744086) (lf 2056371) (lf 2056371))) (node (node (lf 52228882882575) (lf 139647037456430) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738356244527) (lf 1135009369001066554) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526426882133) (lf 882808887701962812) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072827) (lf 7674674287159932289060) (lf 2072827) (lf 2072827)))) (node (node (node (lf 204817) (lf 3227941) (lf 8191291221909447508030) (lf 204817)) (node (lf 12416524455) (lf 17046683655) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575395639430) (lf 139652607492186) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731139018789) (lf 8117423153333391573004) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473613) (lf 3293521) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 7084387488397454164012) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523139655) (lf 1022399588717477908) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941677) (lf 8117504219226196017166) (lf 1941677) (lf 1941677))) (node (node (lf 14563877015) (lf 3408255) (lf 14563877015) (lf 14563877015)) (node (lf 136902151184537) (lf 7822284277342989189172) (lf 136902151184537) (lf 136902151184537)) (node (lf 119311307530389) (lf 1130522264732368932) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980582645) (lf 8191210135125922136086) (lf 16980582645) (lf 16980582645))) (node (node (lf 14966579351) (lf 12483354682) (lf 14966579351) (lf 14966579351)) (node (lf 140200551866527) (lf 9371900858127027437632) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909905995) (lf 1022425979815510078) (lf 52232909905995) (lf 52232909905995)) (node (lf 2089087) (lf 1044926379994775590) (lf 2089087) (lf 2089087)))) (node (node (node (lf 756688309946728580) (lf 3457327) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 1417261) (lf 94568603549726) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 1022395190134030348) (lf 6107537483) (lf 6107537483)) (node (lf 1908841) (lf 7010438366023221690382) (lf 1908841) (lf 1908841))) (node (node (lf 1237139) (lf 3490139) (lf 1237139) (lf 1237139)) (node (lf 6936804533563976614036) (lf 7896161321232462676012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 113813078204559) (lf 1130525562193559572) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 7231862348601457147924) (lf 17114718415) (lf 17114718415))) (node (node (lf 1794235) (lf 10604306462) (lf 1794235) (lf 1794235)) (node (lf 35738222026797) (lf 12080414772) (lf 35738222026797) (lf 35738222026797)) (node (lf 9003002018649834291348) (lf 124806918242352) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2040055) (lf 855771894291759136) (lf 2040055) (lf 2040055))) (node (node (lf 12953329823) (lf 12886007872) (lf 12953329823) (lf 12953329823)) (node (lf 4362575905) (lf 9372062987713613070400) (lf 4362575905) (lf 4362575905)) (node (lf 1567303803656110156) (lf 1022439174492110918) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3195139) (lf 1044936275599491120) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 548871) (lf 3514795) (lf 990895278289027120) (lf 548871)) (node (lf 2617548835) (lf 1135012668140126272) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421857) (lf 116561923440716) (lf 106115691421857) (lf 106115691421857)) (node (lf 139103053766861) (lf 1044959922079203408) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 9597722763) (lf 3260721) (lf 9597722763) (lf 9597722763)) (node (lf 33538124849165) (lf 1144001175226794014) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 1130491476795719692) (lf 13893214411) (lf 13893214411)) (node (lf 13282128667113555558440) (lf 8559964868217642598414) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220629) (lf 3342685) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 9371927868729675431980) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8781587041621250719886) (lf 846759199962005526) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 130857723298000) (lf 828743699055116308) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1548449) (lf 810742499852582956) (lf 1548449) (lf 1548449)) (node (lf 35738221977645) (lf 1135006070466183220) (lf 35738221977645) (lf 35738221977645)) (node (lf 65426915254295) (lf 124807320944688) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023655) (lf 8191183119025716002848) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597579) (lf 3211535) (lf 8117450199120411656248) (lf 1597579)) (node (lf 99517413531813) (lf 981901275925528660) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 13825245262) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232641437727) (lf 8117206980551277395980) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 11610988683) (lf 3506491) (lf 11610988683) (lf 11610988683)) (node (lf 34637770743847) (lf 7822347315643144585246) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388872717) (lf 1022439170599796748) (lf 44535388872717) (lf 44535388872717)) (node (lf 811051) (lf 828740400520232974) (lf 811051) (lf 811051))) (node (node (lf 47830836387863) (lf 3441003) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974287270038) (lf 1135009369000722478) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 5839167571) (lf 1022418281220735008) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 6936696430122569564182) (lf 2023669) (lf 2023669))) (node (node (lf 14832607381) (lf 1144008872278605868) (lf 14832607381) (lf 14832607381)) (node (lf 12953559221) (lf 9371873833230728282170) (lf 12953559221) (lf 12953559221)) (node (lf 118211661586583) (lf 1130506872911527992) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521933528) (lf 8191291205416773091360) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 188423) (lf 3408159) (lf 7969885255928744820796) (lf 188423)) (node (lf 2751782949) (lf 15436144742) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 9298140915524447191126) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144036915261587614) (lf 846753699786522636) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 711647915559436422) (lf 3375437) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12550840499) (lf 1135001672419229740) (lf 12550840499) (lf 12550840499)) (node (lf 121510062301325) (lf 1022424877082640398) (lf 121510062301325) (lf 121510062301325)) (node (lf 1663147) (lf 7674701296663068655630) (lf 1663147) (lf 1663147))) (node (node (lf 3825410071) (lf 3187075) (lf 3825410071) (lf 3825410071)) (node (lf 12953526441) (lf 17046683694) (lf 12953526441) (lf 12953526441)) (node (lf 51133264076869) (lf 1022408385884373028) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007157) (lf 8117396137233185439766) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777367054) (lf 12080701492) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956063) (lf 112163071557696) (lf 69823350956063) (lf 69823350956063)) (node (lf 12691900403601361141784) (lf 1022431477239513148) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 8389566557) (lf 8117414159328276348964) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 79791760605869320014184452) (lf 3211559) (lf 8191291225207982391364) (lf 79791760605869320014184452)) (node (lf 1044936279962468516) (lf 139647037456484) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5973286983) (lf 17046683748) (lf 5973286983) (lf 5973286983)) (node (lf 57731273252903) (lf 8191345237617185357836) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9731956877) (lf 3424599) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 7896071249239915102252) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 100949364644900102929465414) (lf 1022418280415428628) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735143) (lf 8560289127390813863950) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563942553) (lf 3178881) (lf 14563942553) (lf 14563942553)) (node (lf 11585104751533025091626) (lf 112162266251316) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 134704738771141) (lf 1022418281623388198) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443416757) (lf 8117504223624242528278) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606218043535) (lf 1144016568860000314) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738356228145) (lf 9298140903429819285568) (lf 35738356228145) (lf 35738356228145)) (node (lf 12765696389844703002698) (lf 1022431477776384068) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1148555360443678942) (lf 8191210143922015158310) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 286739) (lf 3211529) (lf 972885277557686320) (lf 286739)) (node (lf 11476983971) (lf 1144019866924613639) (lf 11476983971) (lf 11476983971)) (node (lf 106115624304824) (lf 9371927886321861476428) (lf 106115624304824) (lf 106115624304824)) (node (lf 14832804045) (lf 1044959922616074328) (lf 14832804045) (lf 14832804045))) (node (node (lf 1171595) (lf 3473717) (lf 1171595) (lf 1171595)) (node (lf 95119232770189) (lf 102265185058846) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198019) (lf 137998104920076) (lf 13893198019) (lf 13893198019)) (node (lf 16712016103) (lf 7010483402019495477262) (lf 16712016103) (lf 16712016103))) (node (node (lf 83418980840614172431630340) (lf 3424613) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819308695) (lf 138550008840236) (lf 12819308695) (lf 12819308695)) (node (lf 1712209) (lf 1022425977131155478) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 7010609506107596963860) (lf 974965) (lf 974965))) (node (node (lf 1810581) (lf 864785695381127212) (lf 1810581) (lf 1810581)) (node (lf 11658630518499585720364) (lf 7527136375461634375738) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 103367511432038939215052822) (lf 124807857881136) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440295481) (lf 8117414157129253093408) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 8191345261806441168952) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 14228185172) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55531042086981) (lf 139651802185806) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699612375) (lf 6936651388628737638412) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 13758505101) (lf 3547567) (lf 13758505101) (lf 13758505101)) (node (lf 91277957943849737030778894) (lf 116558836432926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827885064449117683724) (lf 1022399588314824718) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941731) (lf 999877188910448654) (lf 1941731) (lf 1941731))) (node (node (lf 10256777027746147745798) (lf 3285391) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515577) (lf 1135012667535654958) (lf 1515577) (lf 1515577)) (node (lf 6107586579) (lf 1022421579755667488) (lf 6107586579) (lf 6107586579)) (node (lf 2007219) (lf 8191075027137100775446) (lf 2007219) (lf 2007219))) (node (node (lf 18144022421519) (lf 105562176487470) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980123837) (lf 119859250413626) (lf 16980123837) (lf 16980123837)) (node (lf 9076798002144061571270) (lf 1022435875017654328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531562716496056) (lf 6936723459416915230756) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1237127) (lf 3211553) (lf 8191291220809935880252) (lf 1237127)) (node (lf 3288670245) (lf 16644104312) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 138552827412566) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811075) (lf 6936804511016068513804) (lf 811075) (lf 811075))) (node (node (lf 927828394254614662) (lf 3440975) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466531) (lf 7527082324569524437036) (lf 1466531) (lf 1466531)) (node (lf 8707854109071898132676) (lf 972855591482097678) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 7674728318260832927758) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893717) (lf 3416479) (lf 5972893717) (lf 5972893717)) (node (lf 16711622809) (lf 7084387492795500675124) (lf 16711622809) (lf 16711622809)) (node (lf 102762974726248130400632900) (lf 1022420480512458788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131061) (lf 7305757412386998288406) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521357582479) (lf 1144013270325116980) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216607263) (lf 113262583201856) (lf 69823216607263) (lf 69823216607263)) (node (lf 136903762026649) (lf 990895278759051324) (lf 136903762026649) (lf 136903762026649)) (node (lf 8389369917) (lf 8191210142822503530532) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1384583) (lf 3326247) (lf 8191345269503022563398) (lf 1384583)) (node (lf 3959808043) (lf 1135043454599921784) (lf 3959808043) (lf 3959808043)) (node (lf 7047028805) (lf 138555109113976) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777095) (lf 7010429358823966933006) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14026940557) (lf 3227993) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 8486367059599694495788) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912858300615) (lf 1130511268542185492) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735087) (lf 8191029990041315360788) (lf 8523735087) (lf 8523735087))) (node (node (lf 1302667) (lf 1105925) (lf 1302667) (lf 1302667)) (node (lf 12685107371) (lf 9371873829932193398836) (lf 12685107371) (lf 12685107371)) (node (lf 134705007206549) (lf 1130507971215212582) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147479) (lf 8560289131788860375062) (lf 8121147479) (lf 8121147479))) (node (node (lf 35736342749201) (lf 954868679756480519) (lf 35736342749201) (lf 35736342749201)) (node (lf 4362592305) (lf 136352327729216) (lf 4362592305) (lf 4362592305)) (node (lf 14967070923) (lf 1130524465903140932) (lf 14967070923) (lf 14967070923)) (node (lf 8523849849) (lf 8191291208715307974694) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 7305757431078695960632) (lf 1204357)) (node (lf 55528357404707) (lf 13691314252) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115490054304) (lf 138552156323916) (lf 106115490054304) (lf 106115490054304)) (node (lf 1826911) (lf 1044959922884509788) (lf 1826911) (lf 1826911))) (node (node (lf 1663115) (lf 3227961) (lf 1663115) (lf 1663115)) (node (lf 1062944631225090188) (lf 7822284265248361283614) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698504331) (lf 1022421578413490188) (lf 14698504331) (lf 14698504331)) (node (lf 893027) (lf 7969714093854136991758) (lf 893027) (lf 893027))) (node (node (lf 14295408787) (lf 3408231) (lf 14295408787) (lf 14295408787)) (node (lf 12819259559) (lf 9371981911925203976236) (lf 12819259559) (lf 12819259559)) (node (lf 1513254010252492816) (lf 1022439171270885398) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1007735) (lf 8117414150532183326740) (lf 1007735) (lf 1007735))) (node (node (lf 10805747853) (lf 954857687928700972) (lf 10805747853) (lf 10805747853)) (node (lf 139101174472891) (lf 105565599039546) (lf 139101174472891) (lf 139101174472891)) (node (lf 122610110881991) (lf 138003205521456) (lf 122610110881991) (lf 122610110881991)) (node (lf 66527500640313) (lf 8191210140623480274976) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 303109) (lf 3326229) (lf 7674701321951836094524) (lf 303109)) (node (lf 10846892702916925472774) (lf 1135024762902249558) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 117111747289283) (lf 9371909876321398472788) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699579599) (lf 8117288045344570212364) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 43432789811215) (lf 3260741) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416605737) (lf 126454441230366) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724082885) (lf 1130494775464869902) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958115) (lf 7969822180245194080270) (lf 1958115) (lf 1958115))) (node (node (lf 118208171548823) (lf 3424627) (lf 118208171548823) (lf 118208171548823)) (node (lf 11511056563710483300376) (lf 1144027563506122798) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14295916691) (lf 1022425977802244128) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 8191093041535610290198) (lf 2023603) (lf 2023603))) (node (node (lf 52229017165839) (lf 138547391594542) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980091053) (lf 136351925076026) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061472918) (lf 1130525564609478712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 972867685371478052) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335879) (lf 3326241) (lf 8191345264005464424508) (lf 335879)) (node (lf 7046832169) (lf 16912539772) (lf 7046832169) (lf 7046832169)) (node (lf 127008023109831) (lf 126458467762266) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859747) (lf 8117414146134136815628) (lf 1859747) (lf 1859747))) (node (node (lf 3288473615) (lf 3211601) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 810742497637990444) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 1130524462279262222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 7969885230639977381902) (lf 7315497005) (lf 7315497005))) (node (node (lf 10268893333) (lf 3539325) (lf 10268893333) (lf 10268893333)) (node (lf 136901614280873) (lf 9371783757939645825076) (lf 136901614280873) (lf 136901614280873)) (node (lf 102762974726248130400518164) (lf 1130511269615927332) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852564565) (lf 8191201127926667378710) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365609119) (lf 864793392096739386) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114341567) (lf 9371873836529263165504) (lf 17114341567) (lf 17114341567)) (node (lf 136354006220952) (lf 1044938474623098940) (lf 136354006220952) (lf 136354006220952)) (node (lf 1139548161054572732) (lf 8560280132286187012132) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1253521) (lf 3522861) (lf 1253521) (lf 1253521)) (node (lf 12550758563) (lf 1144052852877934716) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 1144040757645852772) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 675618012652552206) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 9371864818334892130348) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912858267791) (lf 1130522263658627092) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958095) (lf 6936696429023057936404) (lf 1958095) (lf 1958095))) (node (node (lf 1794195) (lf 864777998933950494) (lf 1794195) (lf 1794195)) (node (lf 9224227824150620029098) (lf 119858847760436) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003002018649834406036) (lf 1022438072832983078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114800375) (lf 6789149504627947126816) (lf 17114800375) (lf 17114800375))) (node (node (lf 1297071879269629968) (lf 12885426181) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 4362575929) (lf 1144019866924908608) (lf 4362575929) (lf 4362575929)) (node (lf 68725718605909) (lf 1022435875957178438) (lf 68725718605909) (lf 68725718605909)) (node (lf 211114689232960) (lf 972878680487821360) (lf 211114689232960) (lf 211114689232960))))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 8191201146618365050936) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 981897977524863054) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 117661569302606) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451407) (lf 639588116121894924) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9887797105876965343236) (lf 3359035) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941189349391) (lf 9371810767442782191646) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132458688581) (lf 1022431474018287628) (lf 51132458688581) (lf 51132458688581)) (node (lf 909411) (lf 738668407435853838) (lf 909411) (lf 909411))) (node (node (lf 117110136316053) (lf 3309929) (lf 117110136316053) (lf 117110136316053)) (node (lf 16577454231) (lf 1135006070465789998) (lf 16577454231) (lf 16577454231)) (node (lf 14027448465) (lf 1130493677161185312) (lf 14027448465) (lf 14027448465)) (node (lf 811091) (lf 8191291198819703324692) (lf 811091) (lf 811091))) (node (node (lf 14832377997) (lf 94564711235591) (lf 14832377997) (lf 14832377997)) (node (lf 12685107373) (lf 112162668904506) (lf 12685107373) (lf 12685107373)) (node (lf 119311441649815) (lf 138003608223792) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 8191237162221244547104) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1351813) (lf 3277079) (lf 8560145037491505184828) (lf 1351813)) (node (lf 15503532199) (lf 1135026961925505114) (lf 15503532199) (lf 15503532199)) (node (lf 116561924366468) (lf 136353669906516) (lf 116561924366468) (lf 116561924366468)) (node (lf 1144036915530088654) (lf 7674584201973245181964) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 81605370723237347941498886) (lf 3211591) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11215908654132547092496) (lf 810742494416715820) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 121510062301381) (lf 846754801915494414) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859787) (lf 7674692289463813898254) (lf 1859787) (lf 1859787))) (node (node (lf 7895918115861830975622) (lf 3252619) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 819246) (lf 12953526453) (lf 12953526453)) (node (lf 14698569923) (lf 1130524463487221792) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 846759197344661526) (lf 1859795) (lf 1859795))) (node (node (lf 52231030431767) (lf 837768495663366196) (lf 52231030431767) (lf 52231030431767)) (node (lf 35738356244511) (lf 1144016568390025274) (lf 35738356244511) (lf 35738356244511)) (node (lf 12691760790363645214744) (lf 1022424880169648188) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089211) (lf 8117396144929766834212) (lf 2089211) (lf 2089211)))) (node (node (node (lf 598033) (lf 3260709) (lf 8191327250706466537534) (lf 598033)) (node (lf 15637749927) (lf 17046757502) (lf 15637749927) (lf 15637749927)) (node (lf 1035945575865442438) (lf 9372081016405773746266) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 107598678076773038304280644) (lf 8191210129628363997196) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5435957261) (lf 3342673) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 102266124582956) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232238784583) (lf 1022405086275698708) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484301) (lf 8191291195521168441358) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805780629) (lf 3441023) (lf 10805780629) (lf 10805780629)) (node (lf 9150449853405299277976) (lf 8043645206227906461748) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 121510330785941) (lf 1022438072698765348) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114389) (lf 7674728322658879438870) (lf 16712114389) (lf 16712114389))) (node (node (lf 12819095695) (lf 102263507681338) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 117660629778496) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825608357357961290) (lf 972881979761164350) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523604031) (lf 8191183122324250886182) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1138699) (lf 3506479) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 837756396002197534) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996939) (lf 1130481581190922252) (lf 5167996939) (lf 5167996939)) (node (lf 66527500755045) (lf 7305586271203111387150) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013723795) (lf 3539291) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 116559775957036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609439662223) (lf 1044959918052671508) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040927441) (lf 7674584206371291693076) (lf 16040927441) (lf 16040927441))) (node (node (lf 14698373279) (lf 1035914784774340638) (lf 14698373279) (lf 14698373279)) (node (lf 68723839311931) (lf 126455917625396) (lf 68723839311931) (lf 68723839311931)) (node (lf 1761367) (lf 138001057775664) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 990879885126139936) (lf 17114783975) (lf 17114783975))) (node (node (lf 12953329817) (lf 105562042564672) (lf 12953329817) (lf 12953329817)) (node (lf 35737953509409) (lf 9372081002112122585152) (lf 35737953509409) (lf 35737953509409)) (node (lf 1567320846287667276) (lf 1130525565549002822) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3227907) (lf 855787287454646320) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p37531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f6e016824291af235c5e5c94910352e1e6d984031a7d298e5ed8bcb085e17d46f749f5888e37fa4f0c13d0651277e35c870493af27e43f88a5a93930e141c18986935f1fc452f45dd8f7e28443b886e70f8227d43e189d70f6626bc1e5826f068a270c1c182c306c6229445188a9126225144578929126e259435587250bba1f821aed17106b92686078807c86bb45d44d08da706ba10046c2435da2ea0d7439487310f521a4c35c870921fe27224e5c1ed082d27265308a6317ea272c03e49a1a2ea0d7439487310f521a4c4ef89c913420e0c63249df87f60fdc6bf49c98d721f0c5cc89e113be2e1a4d0c73d0d8a1ae439489c9060200f44d08a6317ea2e1e03e8709139703c420b49a1807a1b141c289a114022bb48bf807c934300f44e589a100fa2b5e100841693971b1420b8197053127264e58b8713920e1403e8ad722ff02b414c435da2ea31943df835d18cd45de6c284051a590d763f8917706ba2faa8bbc7310e521eac0b3841717d545d63e087bf0e621ca463291710f5645d48bf85cd02ce173c8c0917718aa312461d861b0bee350c69f863f0a3618528c1c3bb0829460635c8708a2ff45c463286b90e1243fe39487310f521a3c34987bf22ce45e4078841521fe319a8bec047107604b28bad17118ca1efc8ba8c6703da1ca439887a90d1e1a4c3d583790d721c2420a83bb22fa43fe1dd87c10f661f0c5d98c611482290c62a86e70ee201f428f8521184e304430f84830da617e43f0895d129e43fc1378b3ea2fb1f043d987c30b9a173c5d98c55189230ec2fb88fca2f7057419351799482290c03e51778f7e319a8bacc650f7e459a8b9c405057e22240fd890910a945c663287bf0696459e8b38c66a2df0d141dc516d8b8e204e033881311e145a68b48810a2d711c40a985c70a3223bc8b4c93f11b1217649f885c94cf2994533807ca2cf1fc45f5516581d601f247ec7730c3614b42f088fd1216229c4b183670d461f82610c61f1841458e136838506cd45863de861120fd15f61b3915d0bcd15d62ba872d0af9457e211841b0ae5457645488af11fd456e3df877f0df21fa2301c7c10c0545663de87630c221f4a89dd13b0fd1239e4a288e6a0ef14cc83b51579216234a8aac8af1151246e498891aa2031aac88088a4a2a71bc405c915185620ab28a7c4570ced4536854894aa16f1eec1df914b06ca1aa485b514b877e420a882c64d220945262238668a28f1b643ea51458a36141a87fc8f7124a43fa8a1c8532283204c033513f90a244f649f88969137242444d480b901621c289dc73706ed44e649486aaa26f1bd43f351358dba44ce2489122a263111c76d494d81723b0a402c805129944be39787430aed44ae371912aa25b09cc1cf912b81620a6247ac95b11e944a63b186110fad449e1d187c30dbe184c3ec51258a6a14dc01745b78f860f743f645b18b6e1cd42d851238dee1b22890c493091e00ba336c64d0cd9447e3c087e6a23b194c32b8242a1ff177c38f86aa896312c487f88c70e3e248e40589230d55446e3e886ab1296256c4914807900e23f288cc0b10535445e4a788f6a22b1234244802ea14f429c47b5113812e1094082802ea223441c4af510f8caa195c017510d92a6232e49888caa21714a42fa85de91031e2409e83269013202444042ab8f6e09ac15551098da21aaa883c9451231422684486aaa20b111c33648e9923624c447450fb8d7a1ae41e8837685570f1415887e121f60aaa881c6ab11f6440649889288c071d8c30187d2a1ff177c25888f512b6231a87ec8f512b6252a43ec93110f943ee43e893112c143e607c8122a1ef0f9c19b50f58676019c44c8813925e204a879c41b08b50c1e01f825b041208b217ec2fd0e5e0c1a878c82f21df252442750ed81b607c2875c2c706ed43a63c4813ea1cf0b1419345998b2616643a250e5820a156c2f68540a1c700f40b0807ca1c3194c33a86c8a1bf082411550dd84c61a5286dc3010ece10ea86cc0530842121c22c50d780a209c412150d58caa10e2869d0cb0d921f040c050d1a1a211942318f9aa1a33e842358f98a19f13ec2108458a19b0dd4107827aa0f741ec22f845d09e6106c267507b89f641ea865c7c304e61b22864c169218d000600580010502087a863c05104ba01f2862c25507e60cda861c5ef0d91430624586c8a17b093c00580010502087c85e82b88b53252444145a38b52168c3a250bf80a601f285ec88310b7252442d48bd928e22f2450c8a1129e211a38ac7b52176178c1b288f50e2a202c4a587d0a1771ed444f88a71016201c4a588fd0bc2178c389869b0fa142e61e480b9038942de39185e4a16b09cc0c9829a86b70d6c1ae807ca1671d4c3db87730a4e42c685787d11296202c44f893306c61a9c39250af8d2e1a743928363215b24dc4a288a2a15701dc2e950a992b6227a853c80512b9429637083ad0531423632587590da24232851c2c70609428647a8529085e202c470854ea13f1e243a2509d86aa0c0284dc1ff2133089c03e50978f8214e431684910be142564ae9093929e2282848c2c306c5423e325908d843a198a845c6ab12ba42264a78924a10f1ee429485f70bbd421620d875f0875420e3dc836692b3256c4ac508182420c0283fc7630fb541f64038962a0f7108423050798f061fb283bc6030be1) (ReplayFast.packedGroup 6 0x32cc0408cc9085215e40d38121053234b4118828507f6347c04e824f0b53206c2d482be9993349401987510d9a192c3d986c51a6a197c21c890f005a25144a887d106f20a141fd8299013a08ac40d8d1f1292093c44182be996f150c3a886cd0c961f043df87b3196e197c487894512a21f441fe8cc919b207ec428893f11de17042e3857f08ce18fc22f8bdb97b637fa66cccc907fa00cc3e087c319a6365c6f58081050a10e404e80270056206c0c08949035a213c0fc4cc982a6052c6f5856d19ed32de2a1873b0d8a1f0c39484290af2069c0908299196e33240a98d971b9a0a1456a8cd787062b7a666cadb07062b8a664c03303f6213c4288949127e206c4778cbd19a6365c040809d050a373265ec46d0b8d32de1fe91769953019c04e8b879796203a442c85103f5110e34786930f821e2c3d2844301a203bc07880eb0a3e148444285c9087e18546548c2517ea2e1c6cd8db319ae34fc12a81b7112f05440fc889710a132a62cd8ca90b2e2fd46fd4ca997ea012c5c38def1a2a366c6d9803908c6051c614c25521e9309670a8bf598fe3322442c0d100d61f043df863f08be2f6c6548bf51b6e367c6ff8d4319b200cc0408255009605444428d19035e30a41508c251af130a615e80bb111224244154c258096090c01690f50872118c6f94885910a0a8c1508de3063a35e2442c25501a20af44428897927e225c19d44438f4a1a3c349873d0e62110c2e78c2500f9110e36687c10886185421f878b185201f40a085cd02ce057465e8cb719931f04662cc390bf6303265ecc7f196f37bc68a8d9b1b6634fc0708cb7008e2e1c12a8039048600b487a845d08c637ea65bc73d0e620ca263fc5f90bee301a614c73d0e623092221c73d0e62146c2218c25809e0144194492581ee04b2221c7c10f7e1e2c03e81410b9a059c0ae81630c7e117c5ed8db71b3e350c68c8cfd1bfe30945fa8925082a105c1dd8442984b315c61184471889110e1bc8035008e038412a8bdb0f86110c60f8c29088a43d2221c0350906110c61a8bad0bee1c52221c047088643d25edc7bf17b630866108c2f0c323142610c61b0c3e307a5edc7c10f7e298e62e89f59846189462249cd97e62f9430d8bde924b1f046db8d9f1a86346467e8dff04aa0384023803512ce385425f89251be5259e5f285f717b102164ef868f0d2619f41ae87c10f7e1cc435c87290e1227343d58a57010a298c5ed807d0b9a059c2e789670a3627d25edc7310e521eac3e087bf01e2147c29089670b9227d631f845f17ea27d45fc49678f8210fc30a8967170e2f0662d8c170bea3102531c7310e521eac61287bf0f862f0403e851f14c60f825e0c5cd1781298e30b873d0e761cc4610813d0b720ca45ed845a92cf1f04531408587c61cc439487ab14ae2d1404280eb00fa05042e6816702c6173c4b38bc18f821efc4b4cc7318b6186c62749678f82259c28d84f9087e185467e8df31c2a1534620496781d61f043df80cb019a148c31f807f010e06b424d8d9f1a8633f465480e1006a027c0f887f9a1de206a042c7310e521eac61287bf0f82295c3fc83e30f1602144b48bc100fa034407780f10a3e148463f82a11b3e18fc2e48597087e259a63fc0490f821efc3c58cb3197a336463f8151049618fc01985c90b2e10fc666892519912f0639e873102ba0ca24b4c7310e521eac3e086c30d72185c5e08c210a36147c286807d08ba059c2e7841b082e18540c8896897831f042e685c900fa03bc290843f0c2a25a65e082a11b3636344b48c8e978331fc66b8cc912d312ac60b4967809235fc6928d8d1b22092c0a88039124b118c87a47f98f821f0c12183d5054b009414fc0290301021639887290f561efc5e08d691aca32dc12a82a5053e31cc3e08c5b0f661e2c63580d7008a192c3b8866b122e24644a78945124a257c3f086230c3e1fe44b38969128e24bc4128887017a0afc0429108984b1cc439487ab17823624612841502ce03c403e804d00a233146b782a11371309639887290f562f046d48d8908022fc25e0c73d0e620eec5e08c2522f601f2612c3bb01e2105461249cd939a0d2c612c7bf0f8630945e18b27078a2e6a612cc2507960f045974c25969a0ef45ff4bc187761cf439889e5809e014419649cd8696277c347869306ba27941a789cc93cb2fc435c87090a3e03c44f289df0f4a1a3c349867d06ba192c3e087bf0f661cec39887c3184a43fc1a2830f04622f048b78bf50c7e35445e18b8d169a2c641bd82b11b0945be39d87310c2e16cc61050ff93ca1f0c8b749e593be1e9435c87090d1e1a4c1ae86c5069e2fc44e680ef053243fc14b49cd8f4a192c3e087bf0f661cec39887c300fa42fc0278a3f14ee279453485b50dce1dc451b861b0a5a0d143f089cd12be0b0c888c759126f251449b8724a1ff1f043df873b0e620bbc116802d003e01f4078851f184a116c18785b5184218fc5fa4a6394c62f9a6d3c93f11dd34c64a3882498a707cc623c8ef186724fc4284c259b1210146984bf597ea350a610c7c10f7e308462f8c330c32314a610cc251842311a612c61b0c4a30925fac4051b3d27d63e087bf17fe2f9c5ea8be10c3e27d25e0c7c307722c545fc8bc117ea2e2a6a8c7710dce16d42d9861708821f84888866897eb0dec10e8d5091d31dd42c588e90cd1)) (q (ReplayFast.packedGroup 6 0x273e69584051b0526164e7808512321ccc51989851419273e48c873314a602146c48cef14661fc44e74d8d807a00fc6758d4f05be36926c4ca5312321ccc0428a330fe20e245328d89073e26ec01f89a7043a0ac46a44d898d8200ec01f8d4f053608744d34919923235fa6c2c6f70e0935fe67789c4993709bc84849a38d1e1de43d94919923226166c28a529233021448c877d14b601cc038913713be075c101491994821df452982d700d2006401f8075010a24646ab824319360ee44c287dd1afe0e3410e8fb30fe23ebc4d689d307960a847e08ea103be0f824c2c6cd0c9600f401d8017002a00fc4c2838d043a3dd47d98405141a06ac89b89df0bd2263e0f18180930b006400a827b0f6a269c4c6898f130a268c37a837f04de0b0c1de86eb0d920d8c23b9100993728cc64d8d858fe227e26bfc7f1131d355e34786f30e09326e01f8a0d1376269c1c482b1043a3dc47d983f106da3ed2519c3db13bd24a6366864b0eaa1ed44dd89e704de0b0c1b1889f12b62434445894b0cc6198417182e70fa219f4197854d0f521d7c519491994a61b34325877d0eaa1ed401d8041010a326c4ef8919141a26b43778d5713a60e0c13782c307960d8c44f88a512b624c44a589290fa21aac2f9847709ae27a4251849f1cb535e6296861b0bc124663be89df1af235fc48c4d659aca40fa6bfc68f0fe229aa468c93111a135e61c4877d13be355c3f889bb13ce0ef448c867d1435359632e90329aaf0b34139839f06ed326e48c868f148a246433e83bb14a61b3432587550f6a00ec0208d65135a1bac64d89d3070609bc1618d5706c5359648c867d0776294c3be808507121fc464d8a1b226e1bd41ef8d5d1aca1b1c3848d6f80e200ec00b8015008206040ca863309ae148a6b2c6f51aca1b226b4cd690586276a6b4c9db136209bc1b14d65802e00542f781809abb00f401d8017002a06ac6a1c5e90301286e366864b0eaa1ed401d804113ce350c4dd826f05860d8c23b889f12b624344a5865f0fa217cc24f84d71435355e44f88a512b624c4486894b1252197c3e886ab0be6127c23b84d713d1350e4f389bb04de0b0c1b186eb220121ce10e8872893b1b3c3ac864b0f7609bc1618363113e22944ad8931121a24a432f86ab0942127464f4d3f85860b8a677c76119dd34d6299857a993700ec01f8c9a9a5b0b8c488c9111262223a692c355074e0bf2439c7590c961b44158826b070e1984144890f128a21ca68fc3ab0539345635e870899fb21f44524cf7a15a1c92677c03d007e0b141a2830299b308746a74cd3848e35ea664c03d007600c40208c991a6633b46fa808102961a046544cb780ea01a43298019048601c400a8041198e37d46b880cb0cce13dc6f24b8780ce2e1c0524cb386960f441924c9b84e60e7c14d4a318a0213dc3814a278a361c0a4efc6f50fd127661a583d50829246601d803f0e0a1af414b47b38de619e2361c63b226d1ae61a5877d0f510d7648c8945119d02160428a5306ba02143f887bf14b50d76042803b007e01044ef867d06ba1b1436182970d72135c2f98a5313321b3401e803f0e7a1ca4513830306aa27e235cc68f142a294c367803d007e010433e864b0f821efc3d9873d0e761f0c39487510d7227642bd85790be61e941818999144f1d4432587b3138a0e3410e87d117ea1982509c931122127664ec8997142628cc5188a27070a09b4373847d0bf2446a35cc7510d9a00f401d803f0082192c3d9873d0e5210bc2fd865f193633bc6ab890f128a25443e88379050e0b841828986810b1ae40428708904b01144a388250179328e46d892f10a607ea647c51703f2321e46d892f10a5204649f881100cd30ce46f81f3115a215a546c51722d2019a540ca8107962a32612c3a706012fd6487894512a12f6e0ad807c926b0f2c59548398fe22af2221c94710710bc64a789350e4902161ae808513be0bc42214add8e622b741c18acc8e630e141c68b4e8b8307cc619883c88871cc439484430f561d44366868f0d26192c2e048ef81c207ea464c0390a9632f408688ed105f252441745dd870642ca2e0c7bf0b82291c4d7834b0bb917061a7807c895f1fc45ec42f18e621ca41ae89df010a110c3d5850f0d1e1a4c33e87c10f1601ac06880ef01e203ac28f852105e210fc30a8bf51c1637bc6cd8d3f080a12bc217834b178d12be0a987c10f7e32f461c8c1d188623bc30f893f184a214432281ad03f10bc63c587310e521eac19787510d9a192c39d86c50f86150c64785f30f9e15dc2b98107085210e4879865f005a243c48889451262232444784af1a4a321c69682f1045a347c14b8cb2895f041c3e7832f0f861e2c65187f1095e2f1c5cf835517b62d9a257c7c10bf2308c2e08479095d328e3e087bf103731742fc8c188b83206c6cb81531946170240dc107065e1b143e1881b02a63734178822d052e3574659c28315aa2b7c5edc2c305c9206e01981fb109e21444a4893f103623bc2e08cd31b9a0204178809d045a0a0c6ae45c18f821efc2e085c70afe119c5ed4c8f8a861cec3948c8f1c1615cc6cd8d3f02a643cc2028dfb08ce171c651c8ef127e2212647c5430f821efc6598ca3191e321c0a9840503f6214449f88ef197a17042e38c9b0afe119c8798bdb8c7e2f6a659c73b0d8a1ca40198cb71a4a) (q (ReplayFast.packedGroup 6 0x4c602381308257011c095410f806a043a05dc045017502fe02280be817b011405e40c1808a030211cc049047108ee024823a846f012411b4113806a044a11ec0490479044601a8110821b00d4086444b8096112a226c04b08991126025844888a3012c228444f8096113a335c64d0cd5236e4ad8926908b256c4224013925e004a45bc92f116d21ae497886a90bf24bc42f481f925e207a443c92f110d230649788da916b24bc46047ff927e1ffa457c93f116921a649f8868907b24fc41e4831927e20c2448c8af112121de4578876909722bc42548e592162392466c90b119921264858848924324c489c490f928a250a446c9451119238e4a288e2920f251448748ad915a241a45dc8ad1175247e456892091e722b447948df915a237a462c8ad11892426484891e91132424444486d921221b2430c90910c124ce484896a8ffb25243fe490192922402459c94911651fee4a387fa90cb251c4324725927a1c92496c93b0e4924ae49c8724924f24cc39246ab925a1aaa40bc92b0d55205649386aa80cf205c033480f902a019a406c80f00cd200640680668027200400948039006004a3ffc7ff00251ff63fe8012a0ef10bc36787570966026414d903f842a198a454c8a9115e40ce4b287e09feb188c1e683650e461edc1b386a90e3a1a8c3f0894f92ba23de4a788f70bcd0d8e3dd836286d71eec1b543658f760d921b4c7bb06d11f463da87d08fc31edc3f045e38f72178a2f3c7b90bcd177e3dc85de8bc31ee42f045e58f721792330c64b0cc1198e32586628843014c2104d1f80a6347a7e5c6dd056524a63df892893bf1efc4ef47b38ca61eca4dfc51b137d127636d849c9f6b1b8c89640858f7a02127d7c7bd228d3c7e3df91369df71efc88f4e5b809e43a271ec2cd21f538563de907e9c171ef48944dff807a43e26fdc05321e537ce3e190ea9bdf014c8674deb84b6437a6e6c0952199090e028824288bb014c22e446180a6118222dc05308b51166029845888bf014c22f47eb8f7e1faa3f4c7bf0fd11f9e3df87e68fdb1efc3f64db78f7e41e2115c03f045517c63e085f09b671f0483b47d78f7a1f5a109c6570425109e32a84268197013406540cf809a033a33dc6530cf504fe027813e819b013406640c7809a031a064c04d019102ce01d80b2824700f409146798ca619e233bc6530ced08a601f8228846300fc118422d807e08b2117c03f045d10e60208438887b010421e443b808210ea21fc041087d0dde3e183768fb71ef43ed47d98f7a1f623eac7bd0fa91f4e3de87d294d71ed4535496d807e25b26d4c0512239367e02090d49b3701048424d97870a42ec8414d91879e18a452247fb8ff6004a6c6c7a90ebe174a6c4c0c70122024c3644d7f88ba195421187449adf1b0413c82770e8a14f629d853d005d23260a788c883d30c940f483289ad335a47c184011ef535a620184051fe9354e0d5808901653496373866a91a71edc37684e90fc241f44694d1f89de1086210845a99931cac39987a6996f1b44659c21d0511317e62d8623157529ae3dc87b718bd29963bd86f70ca61a3c8a74a458dd61dc43f04a1b8c96193463a49ff88063dfa4f6c75f0b9e1eaa4c2c34f130927a61a781390651279e3bd85b30e5a1eaa4e9c77b0ebe17243d547b18b9216c23d7c7af0e4e1ec24e4c15d02b61eaa4dfc6f7090e14224c6c75f0a661d124c2c34d00f9260e3be8693069a1ea24b6c06f003e08b248ccf1f1ce6138478e489f9d9a4174270905a893b1bdc28d870885671bdc28f8708826b1df41a78135064d01d674484011d1500c64ac890c8033127401e803f1a4a2714520849d0032261403a89b1010a24a424e803113b60f2c1e48983069607f420a403184d608743258a530daa1d5424e898d07c61ed401e803b006200fc020878b1c7a3bec7e589db0586326c44f895b121a21c4445894b1232198414482e30fa21aec12b846f056605342f984ab21ea135c4b6498594a6127400c8985131b00ec01f8379053a27244df838d1319261600c8075130a27124e7c14d21e92616520821d07761df436a87550f6a276c6b482c3113e256c4d189ad0ebe28aa405c80b113d01d601d803f1a3e2662034c72d0b2a1eaa00cc06900ea00640398984935b192c486888b0cc20b8c33e832f0f51268e3a886cd0c961ed4486888b1296198c173854d0fa1265e32989a2930b1df41a582cd07a232cc193911d04861a3c37986b90f5e19dc3af859f0ba524a63bb89de9233192c48686610cfa1c12447c88f10eb24c443a449d9afe261448c8a53010a12743aa87330f6a27fc4d689d30d9a0e0c49487d11296256c44f8c9b07760f2c4ef8a0c92531afc39f872b007a00ec02085f309ae15ec4f485fb13d912764d88a530712261448c87330ca6010401f8085093a277c3f88a6b13ce0ef46a98ddb14ca197450d449d94a61fc448c8a53071224a40c3849c92531adc39f86c10e5600f401d803f008236fc675829b1b1a1c146c187a5056215e46e5854b132d1276529838905ae261448c8085139e0ee413e8a410712273c1dd87330ca624a489b83df093a1bac522449d871212724b8c483210d127635b86bf007601046b781950e06136433e89db093a2852494c7330d6e194c01d804114d625c44948a1b043619f432e8703193234cc65b80db1991) (ReplayFast.packedGroup 6 0x130c94452b1811202ca957c0eb09ee032a956c0f702194aae3cd86950f0a175a954c2c50e894a9e106822ca54b03ec09152a380c6017c032821f10c220d441092a182164a7e004809ca53b008421d529380c6017c005800f25254a6e3d285d4a53319c434a5297862a0c2c3a2529588020cf2949c09d252348d4086410382061d12947c095005d4a3602f80650542020411c80a11796219a945c09101954a2620d8438a50f20ec942c82f02194a0e25f8438a503002404f527da4fa044a93fc22310b308ec4328858a4fb218441a527b840e08ea934c08124d149e65e58826a4ef1fbc5f8527580ee148a939c41b087949c6081802ea4df106c21d5269817a49a4413526d8b2e117c34785d6a4d7159c21d52699796027a933c08701ce0322932c7410e660ca2931c76702420c04182926184c208aa92fc77d06494976103823b0cca1a5292dc04100f949665b18af107022e6a92bcb5506fa2b6292ac0870165494e61e85f718ad494656f838b1771493e30d8c54a49b33dc49e524b86220c343d94efd806a00e401b8efc8a2b092411e45118a22017c28a524982ca080a46ec90911b92b766fb8d750cce383a346c80f12121a32156c26f05592b2e103821e8e632b74398837f07122b2a450c3c904de42e44508366a48f1f0c166909ea48b03a406652438df6090433d5241905e20ea91fc6fb0d9148f61e7923b8dde1f8291cc75323b144e63a99138a46f1b3c8f55235903e20ca919c2c306f60d92918c47d096547f63be91fca45f03f409f522d878648ae13591cea25b0d1489651c586fe0efc8e252298f060f6c3f4522784de420a912c6e10fa9488e1668744a32316ec8c851fd8ec247f2910c7670e89487e37083ad0fa9487616683d106ed486e37d878508ae19da90cc21d0eb2198290bc77b0f4d4856354836aa4270f441a58395082146e6090833f058a46e2908c71d0fc1483e1c1893ca25b0b14896520d87a20cfc1c88410a4170e4c8d252098eca1f52903c77707761fa28e1c3d3072e28ce8e18a330fa948163ae87aa8edb1db449b52038eca0ea43ea5201859e090a840c33f058a1d9c1d39080a3ff0f2484251fd868a1eaa8fdc3c904de23fc8aa836aa3f30d2c4e951f78d3a1f428fac2c5068a0bfa8f9c21d05c547c63af91ef86961eaa8f6c5290bc147ae2178662a3d30e6c6f951e7824246e28f2c4830de213b28f1d0a70bc5478689086c89013202435551df8f0a1d128ccc6fb2331477635285dea3a71d5436a91d2a3b706541bb51d58ef647528ecc6d30fa116362de858ca3af1b4c89d51d58ec20d543d551d3871a1f4283dc6f120f547463b381210af1473e05c86f1055922ae45588310215450e8a181f0a39b01ec2ec51cb85820dda84ec761213947263638298a38f120c05c86f109d1471685d836494671ab435a8a32a3871c9c39787e90d7a0dda8e0c211005d46fe3b381210aed46f621c8574a3771aa42f351b98ece0c028dbc2c706013dae7b581af1dc546d603b85d8a367122c8cb51b184da46be1618368a35b1b841db87daa3570df41368366a353149c2a751a782ce175a8d2c27306ed468e1638744a3430264259519f8122033a8cec2731be509e613b82792249466e1128294a333115c2814db39b661acc30151978dc602c426a51958eb624da8c9c42f0d9e23ec509865ea32319f43d3518f8a6615ca8c6c41b08b11d2e3a5852d0b7a45c28c5c5310ae5462621c8572a30f03f472d5185886222ec03351819af2141a8bdc7b7079a0b0c3f082f112b945de16c8660a2eb201c4965171885e433248bc08f018d23de241852d11ee245a8b7c24d102145ae89d85e2a2d30f344548ff4a2c708744d6514f811e033a8a4c80f11120af2856c6cf215943362fa90cd124d451e4ae9117124d44ee87e87d0a2731b543e851378ffa209a896c761060144a609784431001447e36f87d2a23b0ebc3ec511b8eee1f9a88cc601221714cc2f85109875e1f5a87fc65f0a9e23964728912a1f71b7c30387d2a1f303ac06650db8906436c84350f78dbe1f52879c6fd1df543be36f860d0fa543ae30986df0fb143a630987d2a1cb14b42fc90df88fa177a86dc8fb11a213a286ac529219f120c2ef50cd8a9e238c47c50b388fa178a858c80f11120afa857c5390be142b6217865ea1231b343e8508584de0daa83fc77720fb1bf43f348cf919e239c2c5507b84d62482282c6bb0a0941e620d845c8253049c09487fb1001249e23e8926935b1d644d64d518f6e3542258c7b909612e1e0198b868afb1eec2be4d978082436a6c8c7b5216136261368d969af301346c448e98c9a23a247ec7bb11f9349601f90de8d331a648574c9b81c645aa522c775229128ce3df913a85571bbc15549e984aa43da4c6c05320f525ae238851692b71edc6c849498c9a34924a3c7b7148925163bd89e88e630e2c39840698e6a01a24a1c7c1131924fe3df8a32927b1eec64d4925808e2492361c7bf0d8524ee36e829c92731edc6bc49318f76458a497c6e32231249e3dc910a8003093c000490b8b2643921b3c7bb06cd197e325865e821700d408546698c9a19a2110c0370441088e01b8222843f00dc10f4433807210ca218c039086110d601c8434814300cc05040a38066028a04ec0330139027e019809e814b00cc052412f808e04ba096c0470259)))) (q (q (ReplayFast.packedGroup 6 0x4d742df529b82d2174a942c1692535170e2e1928511d9510e08590f103e151062618522a87f037c253809ea87b052c0d9941ea8771e0431b93eaa87311942245437957a2aec3f78ab8a86b099403e543389f203329d9c5db0c81210644d8840a50f050c94393b2a863190432186fd0f061fa2a17c1c9245d50b60e580c6a8570204a14c0d30179509e979813ea84b0c6418f8744a847136c2895421909e07eaa0fc0f727a550762c48448a8370c441848744a833098c85f4db78dfa36daa0bc26506bd4b0e02592c2a82b005c00e807ca803005400d807c85eb0bd4174874483bb0774a0052a197964a82862c14d05ba4314a09d2eb02255046255809ea81f4bcc9ef540d81e2148aa05c41d08715026279859708b1501e02584192309217603282832526088442e885f103a20cc04e800902190bde6088c550bf23192175c12305d60bdc3a2540583664e6233cc41b20f2116437d8678a80703bc2618439004e1074059828f25b50236045808d0d9150062cd93f2a56b03dc95a53ff82ba166c2e953fd806a07ec4278851105e2044002810ca7f70aa405d535b84b64d6a9fcc1df122d028604084a701414fde36e8708a7eb1d8c3eb53f382ba48ba9f8c03b01da01f29f7c4630832112421893ed916622fa9f5c6fd0fd94b061bd83bd127943ce31b90f2998b0ecc9604bc1a7d633145e053eb98fe2f0227ec4fd0a021b229f4c1dd245d4f9e2c2812ca7cb01dc36d8522a7c700b422a8242a7c319cc2104c4783e6311c2df53df82ba166c09f45a58b4a040409f53dd8486009406353db89fe03329ecc5310b921d7c2bc53d78a464f5636d84d6a7a707cc878810ca7a313fc8c653cf807211b48a053cd8eca08b29e5c5851a3536969e58d8307fe36929e5c3f507f235f29e4c08f221d4f1e3608298a6eb0d149ba53c5809e014493253b5a76a352c6d282e119cd4f0e25380df01494f0616e814d02154efe0a193b381ee04aa9d8d3b11bea11ac7034cd3a766334c6b053bd906604329ddc0e72773021c06353b782c615942ec53b5a76a33ac16d8ce0a76b0b7416f8d4ea767094c1268d46a76311cc2378de6a75f2044406881d254320bc95053ad85e64dd26bdd3ad1b4209246bd53ad84ae09346b153ab82d217629d4ccf10b0a33729d3c921114a0da29d2c07900ee0d7a9d1c09d27431fe40f9539f8ca64e761328694a6eb195c9ba488ba152222a9cdc65d1a654e660a2812ca72f05a41af53958096011c68753938e661cfc32986550b6a16cc279845a8187030c28453918cae4e3e131822ca1ff1b3c21790fea71b34cc2a58d3aa717195421d90ef1b3d4e2632a856308754e1e484880ea70b194c32a859708b94e0e077870885770a8415d538184ca1c129b4c03d26d136e66dc83ff1b414dfe69e8db107fe36629bec0ef0a454dee39987410ca6195c03d816904860ca29bcc62515554dde3158c1ea6eb098411653738eb2197417149f58fba30844fa53719a4e347416f8cdea6df4db469384011a454db620184051af937f66fe8e0d0b0a345a9b5cc51088e30ba9b4c0fb0112443a9b3c72b0fa54d9647f915506c94d8e0bd8177005d4d8637e863d1b6d4d7e30d8bac9027204c2df535d916e23c26ffc1571bfd4d6e1048228a1df1d8c8775359859a1e1c193535785a609dc1bb53378eee4cda9aac0f108254d4e72c8fc9050640229a8c6db0a4203b426a534f81d2245a9a6c52d0bcd4d2e1ad807d0d261eba9a4c48b0be14d1e014822ca68b194c3c291d6a68715e42658576a6831b64910c39d2411475e29892208e1b43942fc91d68e171c34356870a948b1934522533f8eba3eba99ec1bb1d194cee0ac813ea67343f42f2533787a61fa299ac75d21f54cce22b87850b5d22164088884a6631df4911532f872e4872996c4290cbd4cae34786b8a4471f0c9115329874a0bfa993c0dd057202745e588829a7f0cc469f5325859a0dda991c4ad0a1e1c0a847c42f211d4c8637a8efaa63f1e442a7531d924224aa98dca1311f5244e32f84ad119a244a98cc26304614c5e3df878325514c561368362a6271e1c3a253118cc610a426b530f8aea15ec29885d6a61b059c985c0f104054c26165811506010a7614e8299044a09d401753078a6618148df53058e6a1eb2981c77d068a439a980c1630ba503fe07f815d027e165418c92f8a5ff1a4c00c807ca5fb2bfc58285f7161d4bee347845e81ff03fc08092f98f3e1e6c3a252f7855208da97ac2df043d48fe22e845921b248fa979c10101fe1d12978c1cf018d13660ae859f027d134626c86b309a130ce0718c330a254bbe08592ed866e4bae44d8834a58b118c20c810d258a10c2974c66704714b9e001809ea5cb06b406352e3898210e2970c66f0a02116a96fc6710b3a117296ec6b50d8e135296dc7010dfe1b2296cc2f302454b5e3d286948a17231442145058a0a142a96ac04b008e3d9215dc80f11120aea969c4311176208a968c07b0bad4b3e03b85d6a59b04ac0078236a233122c88c52cb8e4e1cd42bb52c98d5a1aec26a52c78c1e15da962c8bb106d4b0e2348810a4bf0b1492f52c18dc212ee3b287da865712ec26486c886470cac39b8322a57f053c07b8585025d4af62eb85d30ebe1de43a252bb8ab6159c3a252b9923624aa95bc0e7010e032a92ac0e724a94ad641e812ea567) (ReplayFast.packedGroup 6 0x38bc044808b04fa49f456544ef840a150c0148f4f08ce3d4c2ad85691dda17ac79a84691eb2018c032866f0f161e947a282df022620d444d84ee8cdf00a47a784651ea211a47ac806300be01946858d090d2a1bcc3808f3f0d920254337808b030a09f48b98f269107221c429466f80523d3c2348f591e7e3cd42338f530ad23bb42b3855b0a86342c6848e2f12760a0c94992a305be3d140b492ab24464aec108c21104f517ae0148f4f08d23d642328f5100c6017c0328d0b1a12500c1318e2f0bd61a5437987011e7e1b24105822b045a09f416b92a111060afc20083ef1e8a3d2c18882f48bd7119c7a984691eb2098c031805f00ca342c684878b0f4a4be47a2820d254e08ac16b827d25422254277c33d08023cfa102c0291e9e11a47ac84651ea2119c7a9805f1a163424102940304c610ec21f8e2f004200ac016849b097e08ac13e85eb014a207489e84ee8bd7059c078925a840b081421f44f58ef616e2102cf3500523d3c2328f510936130c25f843b005638bc0148f4f08d23d642338f5300c6017c0328205103a44f4277816703061764776878b0f4a3d1479f82df252913be2348f5908ce3d4c03180651e4e06ac0b181230bb20b5c3c587a51e8a100c19e4205840a0292014c0290a8649ba102c2831e7d046604f8823115a17f2045c0ef28b100a60148eed01164a22055c097292d022e20d808b1a12342c0558f5308ea3d6497184f501f6014c02084b70d920254017821124de15c42b087450ce2146c22d40ab8ad249ba014c1191c5e00a47ac84751ea6081404580ab1e6a0104031805f09de3c9c0b39289093617ac40e8831021a044c00782df1e8a431c79f8f3905062174340928d1cf6023ca1645eba8aa027c73d807f09ee072c06444ef823238bc0148f5908ea3d4c102841b011650247ab806300be13049e981f30012213c5e5809f09365234a4a84f71cf513060d681b71cf613dc06642058836022ca048f5701563cd4031805f01e203ac79f8f271cf60a0c0db8081274500a608c8107098238bc04580ab1e6a106c02980411a16342427a802925c61b2404a802f040a4a2425f8f3f05064a8c16f8f452926099492d816503551306045841b096e13bc04b9273292a12642f591bc8053106c04584f5023238bc0208d0b1a1200a4944849b238212dc26086c889eb19bc27a845aa383014c031928f1066207ca2a8e7b01d613dc9454119a566022e20d843908363d442388f5308e63d6493592df0082342c6848119097a133493792bb0206014c970923f0116470291fc6c9247e19bc2cb89bf08b504667a884711ea604642b1926ea5c3014c97086c9042202440174119823249ba9f0c2c9005d046605592dd1c5e126c7a884731eb211c47a98f350836014c6858d090ad23bb436d84d5247e121c9f085cb0b2e3ce47ab8207023209947a28f3f05be365e14192a2823338bc92d81191cf60204a2884e31046237c288411981d206aa055c41b00a601046858d09015604647a8847108e63d4c7ac843904c64b7c21d92bb0ad2158c1068d9725924b7411591150dc61b2208cd26f2512146c944918d1bf61e14a4c841b25c6014c0208d0b1a1212dc08c8f5908ea3d4c95d820d005e0b2c18387b28233106c029804104c619bc364820b005e08b408c8d96a933106c97180ab004a5264a4d82750531526e020918d1bf61e141158deb04c61ecaa4ccd0b1a1213d42779497812a1b22a4ad2730ad2158c291949381e206aa055c41b01563d44a45c4c3087102ae20d843b00a601046858d0908e211cc7a98f590ad210e413192df1b2e4aec106822b015600ba947c10d01ea4a3a02dc84f17962134698849b227a017c040809d04fa522c14180bb1e6a016ca068f2680b706b424d81b71eae016c7a684ab08c611b47aa8f4f1ea617a42cb864080b7018c02f805b00ca4a247a792c31eb2524621c8263291f00b4115548d8102018c02f81f3109a213c4288d31179644f404e80bb1e7e522e13e806300ca0a8c1508f4b1e720a0c1588f3526b60b5c18683371e89522627c948781d6148aa42c6f7090e1b6c36454838da611f42fc84ac934305644d0535da6ba10c2a40c78113bd468e3e191a2a8ff184c25d547da19651ee0bc8175221d46a62fd91a8a8f311e42565329858a4ca2a3bc72d0e6a1eaaa3ac5b10ef601a42d7440b84c2102c49d5473875e382a38bc7190e2e1aaaa38c7d70eba1d945c04c1f955618ec60f546f8d1e1ebaa36c2cd07a2482a6cdd10f1b36106c3a282d3005d41c616683d120e151ae32a843aa8cf519c0e254698a7218bc2f854679092258aa32c33f21cd41c61a58326a0db3b8c83884e120d9518e0e685f09f6708747d954618c6242baa2fc6350fd54a1e07b9286a8bb11ac20c84df28394ab60a192ac8b4b396c2d28744a8b7450447885c4a8b3130c0594841867221040954103820a040aa2bc4a928ab0204a28545381a6391a11ec2a904795146069809ea89f045c2ec428f851e1b22a1cc4df287151361038236a89723140335449a282214c0f9423d8cce08f294cc1670b2e4a62975d2eb06794af62908438a5334af422e442b8102017c5e5882f013e10ac0864d978046007400b8029005610ec892822d05961d9c6cb87450f3a4a62a23c50b089951163c38694a7e3059c9f853138052090c1689312a6bb)) (q (ReplayFast.packedGroup 6 0x4c4e236935c8857052c21552fb828a507a94cd3852531170e0a785c2a5eb118ca034841828e2102175c16105d54bbe0a593d2a5d3053497748f78c4223da6b7c7c31add35fe0298d7e885b11d421651a98ea646a211ec24d04794b8e6d49312a5c34d7c5d752d784ca4b5a8b4c62322d1433629490cca2e31d5c8b8528f8db24a3a412c14d1049268602789a0a5bf0cfc99452d982924f9a050c0d901414ace36e9380a557052c086526981a649a294fc24d25d14a5612892f4a4ef1fcc93b51f18efa47c24b5c0e512d54a4e1da947ea51b1abc9e3527983c24f6a936c15d26f549ae0b092d8a4bf0d1492f4a458dd22912921c787248525263b88948924b050c49246c38f021b0a485c41f121524fe3c1893e8d630f7c9b040858d6202126f5c03f1bd5488e0d781b31d7545ce1ed932485970b2c9f04f59914e201c2f24d3f8e9e34fa7a8d1731eb22ea41cf86cb18761b3c3668c071ea23102904c175222947169118bd89eb345cc3658f59251e49ac6204f59a4da2dc416192090c2e3d645ec85f324f231043698c070c1230e48e28aaf0fea1fc461f8c4324fb0f7c4945209a2e61b2c93e920916e149f6946927d187218243058c070da6310293ed28d0be63d645ec927d2466229c403869b0bca14b461a932118861fc462092798c2649e2946cf5917b245cc365929318864a3c9468c40a38f18848e352939eb22f648b986cb0fe23104947c3b70fb14a363fa8f1f0eee30fa945c7771e3d49f61de8b38a4f3301c3678c3aa4db45cc3659209a4d631041d99208a4d71b3461d523f8fea2f62911c7f5187d470630f85e2a2e72bfc3688c3a9eb330ec36586d10d9e1b3457f8c0718820eb47a8c6130fb13d3e8ae83689e9b429c3f04f39875e3eba717c209048537be3c3867a9b2f1fc46214d1f8872009c0594d0b88e203944004acb8ac215c43a2485d83b2245a41ac04702922042300c2070441167607584f903c20332264c6f70e0e13063598508885b096415fc1551021016e36e8706800f00e44578811000e10c2014c0291e9a118c7a7805308da3d4c2378f5908d63d4402f84c91c5e10b415f8eed007a063c0b18f5509563cfc02d807d0982097c26d84f71e7239ec150808128aa49e405f405b80523d342318f4f08da3d4c02d842d057e3bb40b185d70b2e3d5c2648e2f031e3d54255846b1ea2018c02f80f101d63c9c73d81b727425152260c05300fa4f5c3488d1e885b1324717805b00523d342368f5308c63d3c2358f5100c6017c2ec85d100ee059c2cb8f271eae130421690ed109a213c6988bcb0b3a148c24d9455013e39ec03f80ca8b3b00a47a684631e9e11ac7a8805f09b613dc73d8081017910b60148f4d08da3d4c02d85d902ce3c9c2028f3e857f016c0148f4d08c63d3c2368f5308de3d642358f5100c6017c6858d09057e00fc131842d109e18042eb90bf0a62165c2ce80f101d63cfc7ab8f271cf606dc0f883e307fe3d1417a93a48c0300a47a6846d1ea6018c02f816902ce3d1479386010cdf100c0f8442d8a861324717806300be2f2c417842d021a09f494f460180523d342368f5302ce3c9c2e580770992118c7a7846b1ea206b42608f5709e637bc29193d70c021902216c0291e9a11bc7ac82bf0a86018c417811305ae4c6215fc543099238bc0148f4d08da3d4c79a82bf02d23d1416f8f3f05064a4c95142bf9e7e1324717805b00523d342378f5900c6017c032828310ba4a4c951842d05ae0b7c0528f451042505c44483e3057d132602d80291e9a11b47a984631e9e11bc7ac846b1ea2018c02f803b01de13242ec866f217e150c7ab826304ca3cd47a2818b1dda2094417884f030a3c9c26081f2904b0b7c08944c980523d342358f5103263d54077805b08da3d4c2318f4f00c6017c0b4816302ce3d147768f270a9a132429193e51e7e126c1ff87d9082e2fbc5ec81fb24ee172c4278bf308be24043bf8f1f22b617f40f193b2899300a47a6846b1ea2064c7aa846d1ea6058c776854d02ce3c9c07784631e9e018c02f84db09e613dc7ab8e7b098207cc9e9884d0012209202dc83500523d342378f5908da3d4c2318f4f00a611ac7a884c900b639ec075852325f61c043098aca80b713240c98e2f00523d342378f5908da3d4c3d2846b1ea220d40c48f271e8a3cfc200806300be07ec427885100b62f2ca2a44c980523d342378f5908da3d4c3d28f4508d63d4441a8f3f08021e7c2318f4f00c6017c7aa87d7099238bc2558d9701e203ac7938e7b28aa1fe40fd4d97a7ae1c046ab8d1e8993014c077937d25f61324565c5cd25fd20d60148f4d08de3d642368f530f4a3d142318f4f08d63d44031805f09b613cc27b8f571cf620d47938403036e07e44268d31017a00240408e2f03263d540c58eed0a9a4f4a41ac83503123d5241ac0291e9a11ac7a884631e9e060c77684f71cf613cc7ab907f09b6017c2a688351596061471784ab24d12b2e311861d18864f64628483580523d342358f5108c63d3c0c18eed0a9a13dc73d81851c5e12ac2fe9455103e2412337c4f324d917ae20282be89df10140fd44b7880607ea102c6ad0d7a0a52014c0291e9e11947a88205096e502a102c0291e9e11a47ac84651ea2119c7a9806300ca08142a185690ab63bb42f58f3509de099412f8f451e723cfc16f82071b2e) (q (ReplayFast.packedGroup 6 0x1bd4a8f8609077e3adc1b0848b0db61efc3c19511128243ec3ec928f0e5652ee860809504f6064401691978876135a4a0c76f077e1eec5c18b45185a0cc416182f104de4b0437880b910f2250445182af0f3252ec119867d0f6631aa75bcc4f251e54b274bc84b0f16150c37a951f0ba21fd436d9293189e16f437a86db252605cc55d860909161efc1f19511168a30b405c951d06fa2c3c8cb914f0a420fdc1fe8eb724923a5aa8ec6db25262d1455d8c2d01721bc413783bf294a0ec4587915110f2424c8d554a59b965484760484b909654743fa884b0db654a4a5286130fa64a3c39389df1e3e0eec0f1952aaa5b2dd462493d3160554ae5458ab527a629f2a94c7f510961b6c94994a5aa362aea425c84b294a06b43fa86db0dea54aca9486130fb21f4c94783a317661c9c56f8b51164a21cc78f867d144e1902a95c7f50db64a4ca94c93f1771212e1df94a50fea1b6c3a695290a52212ca9586130fb24a3c1bc952d093a549aa95c3bf0f762e0c6278b4505860dec919876f0c3a09bc45194bf0af9212e3fa86db252612741df884aaa531b6c62d92932a555296a949481077643cc3fa86db2a5e24fc3dc8bb9174a2c94309928f1766529456f552f98b62ebc30983a30fb154b629494a12a1a23fc136915524662b52a95cc5b0c264a3ca925529a9020eec87987f50db6212c94986130fb24a3c1bc95252a46229c40394a12a4f2dac57c93d3184d54965bb8b0527a63152425cc5b185a2d14294826f1095548ea699233163954868cf90c0aa3f18bc77d551d8dea48a43c19519151d546e3c1951987be277a178d0930f760dec16183bf0d4e0bc2a8bc3bf2465545654192c11515544e1de83bf150554460b98609296218cca5a89be9dc702e43138ee2a4572c949158ba4aa1f0efc1b354b18db6146ca584c1f983e2aac31b8ab0983f06b431e8c1ea94f146c24384d290975284310950d294e23fc1fc884b2171543624183bf0c4215f2904c51b090e465a497c3b104e651f449782252411486e60b8c4f18ca11f47d688fb1426232c83b8269168a1b3c32587b91f5a3cc447d86eb0de2284c635921b1859542e2178bb2aa131b4c6084ea7835e3a9aa83c167040553fe162811b06860c0290dd4eb243545f63fe814322f9205623e85f50a52192c367842f29fe2052a5ec529297945c62949170aa0b2e7c2fa8baeaa0711e4a664a87877a2a1aa80c48b09a953fe471854ea9fb254c21788cb095953ee32686e9090624823b6c64d0ed927863c489e08e771cec39f9484a9f31e246b754f790622362607c5fb0bee303aa7ac761058a0d1498183030236524aa79c7530f6a53c629394ba8d4f1a9c3908362a9df1df43b083450f5953b62fb91eca93317dca4c53058e5a4c12a75c67d215953a62179478a9cf1de433b54e588f22482a71c869047553863788920a9bf42a447a837f0bee42da33dc05100a619ea435c6c7052d08de11b886b107d53762fb94daa4570ac491554db8c42435281fc42f207e0bf2a6cc3c3239d235e46b8512a9af0f6c8ce54bb8c9a52ea8fac76123e915460838550a9ab138c75454d3877a09bc1b354d1a4d20a2aa67c6cf0cbd34fe471855492231b5c1bd874d043a10bc69f89110cc5533632686e91241532e6f582fca99314e43a254c78dd2248a918c5f52461223e136837b0512223c69f54c58bca530e3548366a98310ec2684f4f9e9e3eb2a5fc6a5126d52f67fb8faca9771dd449b54b9920e2052a16c2c92859440e13489209fef1eec47c88ff126e4554353836a9f5b17d47fb48f791ee2912798c5f508fa440a74ecfad1d3a06f4798542d84e250b214dc6b30d8e0a6aa5bc4830af9525ea4b8180a96b02bc05480c69eb314a42fa847d1eb2420aa59c1b71d5516363b7858ca963121c26a54aba9562a441de8a84a95f00ac0c054ad82060602a55c3bf07862c9a860c6db218152a62fa949ca94b192ca525103a2063fdaa53d1cf2942445c43c54a58da24f82a51c6d712413cae79581bd1d2d3cb67468f27037a3e4220ec41d09313a6674c8f2d037a3eaa7a4cf491eae06dc73d4f49836606bc7614e799cf23d22911c22705f93d267c38f25037a3a2a73cd2231e9206dc73c4e6b9dd23be40de8e6aa33b0e648ce54a18a52188424185e6a93f06dc73b44bd897a1334364549d8eae10bca4e8ff78a5211f42f24f079ff23fdc2a48f06a93b4c6c331549b82c6048a7d9c3871f65460635e86c10d8e460209fc15d027d526629485e4a92f009c2a0519b84e2466aa4ac15b027d524e07c813ea7c31bc4158826b27c1523610a947f8d9a1d443305467a8b24d8a24bc497005d516629f84950be1514624580b10dc6135aa16c2250425501ea0387430be1507e17e818b1275501e2f8872d0a7e0bfc1129362a7fb09bc9f3c95d21260daa9f0c48327b720248e753d98dba09cc14a53a78f764e9a9e9c37b043a4c544458d3ea78f0e1c158826b196d4ece91486bd22e54e8e3bb87e8a7431bbc31580b928ce1f829c0c6e3053145ae23e85f922d54dee3db86ef04de0f2c49088a511f60dac39185e4a6bb0e049ae531585860e0498a535f8eb222944518a13111a19843c982e2a6bb0b0c1368363114622343ac821d05c60cbc207525d848e4972094c04702514ad60a192b4a653052c9fe4d518c9a3542258c47d0961) (ReplayFast.packedGroup 6 0x1e24a9382f12a461d34a94920f0706229c8aa880712ae277c62e85f72a571f4434d9498aa535204a928b84aa4f277c5a35525867e0e9c207552397e654563c189dea9b3062484b53498c124d2281fc663042a24ea422c53918ce192c16289531426211481f8477092224843788c2ea07f17c4304818f207e3062422c94b108a254c43e87890c2e18b461780b90de20abc1198329024a071a24bd459092e17c2a63c6dd053152ae32694c68cdb1b9c33653db874e0cfc20853238c362ac2938d3ab0b6548b63049450a45742ec1985227a1520da2847c1ab011206024a0c78310130f5c4ef43318792489a178d22d05e21fd41988bb885e31e2c2a1908f0ba22024178874d0fe62504a998c51170a149c2de876f168e0b0c1bd87bb2582228c49b83b71b910cc617891030661250684782f106621e0ca2f94bb22061fd4404874d189e2aec29385bd1281423e19882f1211e440e37083b72205212e167927090130bc41d9953305e220241d9c7650dc20ecc3ea4809a4560cc442582f10f060ec40be945f297652ac99193db0fea0fec6328bb9157630b432586cf0f7609bc23c86f110125362a55c78b0a86174442587f5182e3194627843f085e16f482053db973e0dfc60b522b86620bc4915908ea6472c941bf8b44a457182c662508faa2654ca7a0c7810e89244636c87d285e3244442582f11e820e8c1da87f317762c4460c932317093d061789532921f4534498487b98e62aec3158c2c85e348b43a6951527b60bc456f8b0315aa1eec293876f05862b1496088a3126e1e663258b0885e30cc49ed878b0a8654542e8878328be52ec7a094ab0a4e16f43b787990dea0bc23cccf4110f6228c48793150f320ac458e490f9e8248ac5474799914621eca95826d2a4e4c54a6c8b1c85e3150c42583e312220ee436c843f1e82548c3a68907121e403c17884010f321c12807c6d71766423c5a842f18e9a54ac1369527201e10bc5be8b3f05e221e48e75523973e2d9c9e98c10a95754b45d653db92220ed49ed8911076a1e0c1bc833110961fd4a2f94bb182e2ee45a28c2d29562aec36b87bb04da0ac423c86f1239e21e484986a7211154760ca85f0aa2b0cc4a89c62f2641544643e94d8a8d351a435d951ea927256443853db8fea2c3a488c911245b05f419849118fe624427acc765255124464258f5918322eeca998b110db2319c3ea89110eca2e127accf590662488636c91038c161f627acc7f50662212c3c5854324a2305c5dc8b0f0dea1eec36b826d2a3e174462785bd1b92517c3c194ab15762d14a5d82b1185a11e437893da9e83544ca8e4eab865e10bc3a6890711c647ac85682150f2e0bf408385568cef055ca4943318fe60cc21d0cf7d1e8206bc755433186621d347ac922d18ba54cc2fa86d92442544458883a10cee319c88190b4aa231b5c9108b8518ce08748f5891510ee4f1c5a35505842a5272916c93f066134fe158922c8cef2e142fa852910961d3433b8c67085e1b3c7d6949d11f20b8469f5103842a1b3ca4e4f598662212c7ac87f50746305a7acc84b18324ecc198c7f3066131164658a130c961b3c88190768f1b18a4622433190963d641988c1917761e341da8b85076e2c44991c91118cd1e3662e85290f72212c60c874d18ce10bc36786d90faa1d945c282c30f1a492e9608b468f1b192c45288a3142624dc3c6865e8cef30642a18c67085e10fc82143319eb20cc44258b9f175e54143a687830ced1e6633e879886630cc47ac884b076a0de43c1951b1e3e277c30b83bb24965454aa3952316ce2ccc452887518220edc9e38af4a4971e0c4ef83bb076a0edca9243319eb2212c3a695110e4e0cc4a828baf173e19de5d986cf085e11f437a86d91e3e185c49388fb1426232c99190ac86631d9439387bb10961d3437a8f1f13be54a46068b7718aa2cf4198837b0586192c96088a522aa284c856867d0f1a1e4433f872518ae149c33b924b188a165c80d5547877e3eb48ae9522aa5314a437a86d91e3e277c3ec8617077617cc2f0952911f60dec50988cb16ce2df4856847d085e1b3c991c67d26455456a8a8aa3114e201c4935529aa4645742f055119f5e3d6290dc64b19ed3d6690d953306f23d6290dd5331eb2494436e85430f06212c5e0874d1e3e185c3fa8c1718b631943a5921aa4a354a49284f598f06544442587f5182e316c5dc8b4504de3d62aa1c61f21a9181e30387daaa7f1bbc5a247b38f0e1eca9bcc25b04854dde9bb862926f14dde9bb8ab0aa731bbca9c488f958a2cfc10e86d10cc5212e42591272a7d212ea9f86df1096550c3f98bbb170a184c3ec8c67076e2c449e986d1043a0fbc4475545a14e433aaa1ce972a7d550629090c6aa7f212ca99553d878a2c92a9ad5352a7a18ac3118c22aa7b31743108c2eaa7707ac04780caaa731bb459a5537aa6e2e0c1c38b0eaa6f0e241c58ad4aa6b2af4559861f155554ce1f192770fea31caa98c3c12a5f0ef45a3552986fe0df4587551d964a0f0c54754bb8c6641f2a2fc78325270f7ca2f50fb8c761faa74bc6df2525212e74b85430dea212c24587f50db61efc3048eb721f61f64947872b074652ea75bc17d17713a5e42587f50c1205cc74b8eb7157643ec94787272a5654461dd89de9d6f3a5c42586090a861bd4a8f87f50e9a0efc75b85270b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1463385f30c16184c62e8c190d9e527410a821d162254a40cf893a90f725042c6c2f117e61e0ca8c855305e21d3454d95150776464c595858d17be149c3b7887b17ca1eec36c91030eda2bac5b08beb262a0b0c90d487b8ede149c178874d0c3a21141618b611d2e2f1c3a5c74b17d521163dd91ff1fee228ca5f85e68edb1d941da87d48b1b0bc459587830aa616345f2862f1e3d16361788a9b0dea1b648798bcf294223ec46887090a1e471a2a9c76d108a31cc1788bf1199e2d1437783d515760f445dc876b0e9a154c5c1858d189e149c3148ad722f516363b682f117e2333c1e88bb90aa62e0c1618b4504de0f5455d83bb11ca2114639876b0f16150c3c485390b1a0c3c93886171a4916361788bf10b1a425ca6c8195082d16361618b4504de31cc55d876b10f5154e3b682f117e2333c5a2884518e60f5455d83bb11ca1dac3a6878b0a860cfc1d38d890ba2313c29385bd0c5248f44b0895f1426238c473858d024a105c1008ddf0dee127460b85530dba1c14a758c648aa70e9c19f82c50aa6041ca6583010e4e0ca22a9c553085e31926efcc4f15762d146168647019a3b8a6c4c3a7067e31cc5a28abb082e07b4a6c93a11859333e472876d1d6e23940b9876d108a31cc3b5874d0f16150c55d83cd199e2e0c6c485d1189e149c2de86291bbe54fc8bd4d898eda23941788bf11b12536484b819508253a8e81e8f891c4b06dc75e4d898eda2114639876b199e2e0c5a2826f05862aec1e6887b90f634969f3923c999f1db4178952517e123963b6884518e61dac1788bf118b623941ea8cce91cb1db44228c730ed623945dc8c5b18e605c4667cabb18be2d1491e895d222e249ca508c17093a30b2472c76d05e22fc44228c730ed654945c1874d18b614a447281fd2a522c3c16187b7168a0f2c98a88a3126e2b5e3258c6491cb0b0c62d8abb18be0f347fb85e70d421a948bd484585e21db44a08bf08edb362495a87ef199e0bc45f983d5157a2d1c1e88bbb07761ed43a6876d18a2149c3b78845170a0b0c907954f114521163f78b47157a1db462885bd0f16150c2e882f117e61d3419f83a7108a306456b86f71a4a0e1458886dd0e0a319c33e842f215a23948d44d258da617ec1788bf3067e31442de878b0a8617443a6901b0fa225447558c6695af314455e8b47185e191c7718ad7019921161d3833f0fde296c52f848b0c1221141c28b112412191ca034845874e1e2c2e8849d18a22af461786470c4e414a3b6c7ef0f6a1d344228b8507060b0c90788a51146229c8aa887d1092255c8ec85390afe09bc178874d0c124d2484b8617185e228437880b9239e0abc0e380e1049205140fd884d08862194097800f0a561db411d484584de1fbc52f82f117e61ed43a6833f074e319c32586cd108a34943e883851622105c0ff82011c4a306421794d9185e11e4738890d118e468481f4e718de211e44914e258c12507ca28822724b5349629c85f30bf61f3c84b8c19185e4d2430b89cb1141333e1dd82f10e9a1e2c2a1878328be52ec1eb91930dea547c2e88bdf0a4e16f43b78ccf1a4a2d82667ca9b16562f3c05c87c10f6a0e0c161920f1b22228c2fd8937178e1924a908cce9a4b2f7c2938a9b16562f3c05c85431a4a38945e386d308f239c457586dd0e122fac21f90f9085e3b42738c7b5070a44e46c889530e4241ea712c7c10c123824a908ee09a4b2f7c54d8b2b179e02e43e085fb0f9e2f1ca5286db07622bac384870521f23ab4a918e710a9a3b448c684c31dae3894223828317da3a8c3488d251bdd548e17c81a31d460a0c71252b59b121fbc95a951502fa2eea95ac7ef1b120bc4a91951502e64ad4628876f0b7a149c3c585430ba22af43da874d168e0f246ef9525170a0b0c67b920ea56b0bc43a68abd168e0f2495a90970be60624a948b11121f0e144879138a56b2af45a383c904de150c6179525170a0e0c90788a5114e455443e884912ae473c9ed92b523b330642fd91d8a56b02e41e485390afe4d2430b8177229e22840e38123028a038473781fb256a21429edc34903fe10526c4c7ef05e24f6c6c4919317e60f445dd519387ae0f6c5cb4d8987761fbc178874d1b122fcc62e83d5168e09bca9383850f9a2c4436e8c670c96553437b849d0e0a306433e91931f59553662e87b52a6a30bca76952ba9c223eaa93c5f72106229c8aa880712ae54aa6c4c3bb0f6a0bc43a6878307ae2cac5f2826f0a5217dc78f861729da362447d88f911fe2bac47191550dba0d9c1b587cd0e422faca708bcf0c6e2f7c2de874b0a9e2f1c21480b1294d538624194e0a7b71fbc9ed952702e254545dd552785e21fbca91878b0a86549c3c1878918ba2af46288643177617442de861d28da0e54a9290532a5b2c441c68b84aa4f54b44ef8c5d177617dca368b112a4a2e148e9894b11ea53747d68c2f093a30629edc2f10fde548c3da874d2a4e55340fe951518ba3144a9485290bee1dbc58893db070a44e45c289510586553e49b864b18cd55363c585432a4e17443f7954918ba2af462886430b7a187482f954b87922d1aaa4c7832a8f1fa43f586fd0c81549e17887ef2a461e24a9381fd027a519487d8c5d170a17dc1c182c32a522c4413691d3244e252aa94c3ab0825549e3c487ef2a5a54a41e49526aa5b277c55e55298fde) (ReplayFast.packedGroup 6 0x9fc2595387a70e1a2aacdc927263648daaccc609212d565e24886330be11eb63bd87acab2b10dc9165593875644aaac8c573033615e28bfc6dd22fd52b605594acab1f03f4ac6c08f0301562e31a928aa1d31d74874558987b224a2ac3c75d1e7156161078328ab07059c03e55818a6217242d952cd907a21a4966557f810202eaabec40507e24032a99d53318de1fc4638557b8db255e63ae87d28f471e8c2ca8744aaef0e8c7055575890e146c267557382421d9c1825571873604843b391b6aadf14b430c90ceaa9f1b44243851b0dee553aab6c5f30af555ae23e8920aad30e0c1bf8b649eb31ef47ac51eb8eae47aa860c7c12181501e3b99406a36718248d952378eae48da336c7710cd9529e36d94a6a15b1d5c85652198da248626cdc0531b35559e0fe840caacb1b6c3824e158c220edc3708e148d2f14a42fb81f70fa21a5c34d893711f2421aab1c3ab1631558628d8502aabf0ebc875555d87022c62aadcbe90bee17d45ff8e971799556637a93f687531d941d487d6a3bb44ac35e91dca3f70e9c8fd487fa2ae21fa87dc78107b243eaaabc26f06c5528e3c294a280b719f4287805a8537062c14d5215a126445c90a555590624ab2aa9c6f70a0d55463738920911f1bb4447554f8e0e133c33e932ca3c31bdc8f05215a42a179aaa6c209271d539636994e4aa8b192c3679522aa4b10e42bd55238f761bbc1378920a66718e49995147a28e1f82a90d45f0c3e5512a8cc4290af52c7e56383b1163d53ae8aa8965114e201c296861b0fc21a842f34d25a2aa2594451852d0c36349449b54bd8fde3102a52c6d922b1528e22b85b8a8bf1bb430f87e0a8a310bc2879478a80f1bb431287e0a7cf1acc35d8704a447060c911807ca79b0bcc0d54cc38172330a997c0a9091a135298fc0b90c563b3298ec48b0c12501a95ac0b923c94ace24885f0a4e309bc8a64ee18ca63b82910d0a91279464e00e9192a43721340fa51fba256426e35e909aa3bf1b7438251dd8db60eac84d91a90e0945361b1914d0fa1476652f90a78fde295a84dc6dd27ee0eac0588521214e24ec84d8416a35302c4895893b234309c49c75199a4161cdc4ef519380da048a853c35306a201f42908708a01f02e475e4ee38bb216d2770c53923bd27de30589f69daf098410292b283ef25444a5893711ea47720fac1f500ba07da6efcddf177104de09b85d89da3499c2ce84d49d5709bc7384ddf8fde2eea692c69f0fc128ce0fe952891cb0e8c51948db8f7609b4447c4792945222e3688816910343cc5e74815858633da3a6c3c91279181e6f583288b1b1b7c3034553858609b410e836911160b9a19ac67d0a1e1c2a178c3350b1a1dac3db85530e9a205429482f111b6192c47285f30c26349416b8ddf085e1b3c44788db0d9e11f432587b7164a1bbc4408a8f03fa0f54a948adf04d652e48074ddf973e05c45998aa30c4648f485385e0911f4cbca3682691f5a3cc447d86ef1426223a692c6130c961edc79c876516a22d9c99786cf04d22c743778f3091cb154c4fb82f091b70ebc6c48613176630440b88b3f156a22067d68623100e258c91e42f1902a16343b582f10aa60cd45cb817115362cac311923d12ba445c4939127178d205619a855305e220541d792210aa60cd41788815075e2ebc1e88d890312104a40acbe50d0705f45cb440b87aa220219ac74d0aa616343b588e5066a102c69286131bbe3aac32585f30a520ebc3db8815058624dc46d88a3121a23843418b3323fe2a8c75bc1fd1d5b0f5420948158aa623943a6858d0ed6102c69286131bbe3aac5b38b1d0d9e11f432587b70e9a1bbc137881512461e4448690ac9d572df46088eab07962cfa755c2c32979377e2a988e5066a34b61d787651f5d3496472855313ee0cd265bc6e10fb11d2e368874a91cb154c30588e513ef0ebc6c4492ba6be0da2472c5530c16163417886d917d612ec5b087d9076e2bac368874b079a22460b98a9a89770ed425d440b8aa60cd41d7858d0e9a1b646c4876d0c262ddc62a8c0d05861b3c20583bb167a09bc3a58b0510f62434854836a90f71b3c8f590ad042a19f410287048e970b0c1c09315043a4d7a205c3af18aa1b643b68b771b123ebc3a5935d160a54a4207819f081624ec852827127991d2e1e58b3c8d0710bc98f90ac866b0bc45f2852913f627dc2c685530e9a0cd434146858f6e1a12341c2f117ca154c3418613178e163443d889117be186c3a5489185e22d8416185530d06184c5e3847d0be614a42c6876b0f6e1d345f5864b0d9e10bc49589371426232c47c9237215a12cc25689272a86085410e867f0132143c30b8bcf15d62fb414d919890f7154c392c6d90ed91a1632686e726391a0e2a982f10db214a44fd89f70b1a1d3443d833586f20edc1da8aeb16c22fac161826d0ed61edc32586d1043a24ac3928a1310ea22448aa9219196e0a3417183630d0a1a0c06e83350796452243dc7d90aa516362a9874d0b1a21ec47283d502e207f45dd83af0db23624a9492030822184c5888c67170a0cbc60c86d1043a0e041618d2d23d5239643d85530b1a0ebc55e88e507a22eec5a38d25244231726c4c6d90fb134961d786d90fb2480c3098b8518320b0c8fd8fac91cb21ec2a988e50b19333e854890c95af0b1419f832491cb0ebc36c92030fb2)) (q (ReplayFast.packedGroup 6 0xa6c5c08fb5182a1b3c3ac838902fa31648b593218c2e4c84ada4425aa662fba1cec089005d0a6e14d94d718e10a6e1ce8a4f0dba0e64525956102fa31648ce83bb058e042413987c302e205e40ba947d1572443c311842518564784112829b2145109660a8c5908fa042426d86ed0932107421287450ed21f848a3895d187e445c090956d0bc50e7637a86f318e231a40be817118b20e74a368beeaac31b745278a4b125d0e7637387711572188c08483c72ac21f845db895d222e568c1ce87d70c1b17cc8f685e3187e11f43068c14ab471f74a9955618dce0f1c3b886230fc2257488b916906f20df41bf8b0d18de385487b8c3f124e3052a64c7c1299132de1d68cb691531c8c38d83cb11524212a6ec3cd0c561f828dcc37906fe0e0c5f791b91701532e30b923d16855196a2d9461aa362ae2a2dc3c9168551461e58b42a83f1b7c1bc875b07460edc5db8b0d262a0b0c368821d114a228c4538a13111a201caa7866305ce30ac2a690d49a4b4c541618d24a6f7042401f803d0605488e16295a2a3cb19043f3509b87ae5192820cf150a9a41023b3c4872ac112ce3dd909a8213042417884b28ecb0f0c9f044b389661d9c3b281090fea25045ec509b8c42426624195ab114a23ec84c91fe8ecb1d943b38c40a1331c8c2f35077890642e442391172126179c39190849d571ed4a6e4c8f8172536c31091e495af1eec7554a858d5a140a4e5c20b04f506a626781a909a512ce3b384b3021223761788c4291b3072c922488f8d9e5142404c3cb15091d8637b85028b6f0a3406e82888aaf054c0718c8e8a57321c28b44b382120bc425944b588a6140a259c7650ece31043f7810888f741840da8ee4826f18e409b42fb87920d9a145c48b0c125182084c5b70ec2042463841c58c4252d2084c1090ec2071424e8c2a838b1d845a1876110120bec14595ad08f62c345f786ed09662edc1c2826d067e1cbc1e594070fc2313438e95a306c62ae445380b910920e9c4e581c489671d844048ad717dd11ee3b081090e5a185c30f934918b10a2e3b0810910122fbc1d28a4b149e1b6c145909b05310a2e058810884ff4dec5a141098ec204244048bef111e292c527868b040207fc19f9099283d0426ad687610ece30fc60a85fb10122fbc91186cd0e8e2c3408494cb0fa1085e0be8c5882131d845868767187e488c60a842f2b5a17ec36687b50c96254c50988cb246e42b4ad0821904fe12cc23e8c5920ee1d843b392230c9656b43da86cd12a630fc60a85fb085e2c34509923704fe30ac85688cb2b420864259847d18b211ec23f8217042a25444718875111e20245f78a49149a1d1c084809b0516041c19f82fc85171d844048bef149229343b38c3f0e8e155c2aa84750a4e516c626815502a6536419f8f82821312d4145847301ca145c54688d90ffe14ac0848554911f1d8440483a717dd1a2e19f84168967232c49084ad09661b9c23980df0d16237428b427f919611e413f888eab431aa413f544384d64222949c3cd06cd0bee3b0880917de292c5278767187e25744029093244656b43668747074e4a4c3e895b70bf6316460a817d05f62edc0b98b0d15720f3449852938ec220245f78a4b149e1d9cad69293288647ec58694cb870a2b5c5db544398b230fc4ae91171f5a3052949d5ad0ec220245f783a70ece30fc4b08a1324461d1c9498c1520ee2c3436e887aa0ef0e1483b52938ec220245f783a71496293cad6817d05f62edc1c28b0c901316dc3b087652a6516dead687610e4e16dcadc880906fe31649498ab9077e3c7ca5d861718562d0c05c86f129a6228445284052b4141de0be8bb68b6f1d843b38c3f299656ec404944309061d9c3b095ad2b6e1bd491186cd0f6a192c3a38727149e292c5db85b7210e52d447d83790716284c46594e1161a09a436e892f20ee30522dbc6170c4216dc55c55bb9012510c3b387612b5a56dc91186cd0f6a192c3a3837f0fa2254cad58b4290131d845f78727101156ae13794e0a88756ac3b08ab92b761c9ca2155bb8ec230aaad5d5ab0ec243cc61555abab5656e429487612b6a1d9cad695b724461b343a385e1100e25543e8837f12822fbaadcc7610e4e277c1ed8bb6ab6f17dc61f55b58c3a3132a5ac9710bee44ea7fbcff70bcd529e8ae94a09ce3146c24386f7137e140ca5a926f294d13a634a870a866b1b3c37787b70c9602e423c8e710c56205c4869157215a0cd427455b38a5210bc2fa8554a4bb21b492e42058dba08143844d659aca3f02908c7b70dda11e449088a512c248441b1538788fa17d429486cf085e1edc325959b124e45c447d88f91426232c49088e3215a12cc25686e70aaa094c23980df029e4e1a906c85f11312b5e393920d067e0f440c18ad6ab631bf4ad7c3d70fd154aea5d8c58a9bb54aca6e54cb8ec22d0a56bd4cb15ad56b63b2876118dd56ae3b38761187d56a630e90e485f702c4396872b0e521c9c17d82f51275528e2fd90ad17ea1f42a21c63d20f94cce0a59442a4471d8463182f10ece30ea17dc609074e02c491181ab05f624ea911c3a703fe08049114137a66604dca5151e591f623448f255a78c2e4d22ad2c3d913bd532e1c8946d2995568e19f840a9e9b03a406349398c363d3449c55a190fa0ab2acfc75f0f5556765de91711741436e05c90da84ff) (q (ReplayFast.packedGroup 6 0x1c5e389827f170207f480583bb2a511c4e5868941042e2edc63894510e2617e460a87c72b6e17cc63886d5042e2edc38b931521022e0238bc217176e09b4452915512ca34b461584830dda1c5ca2f4d2d94261b6caa78c628e2731c410b8bb70816201c85a8c2b0e2611f47e047138daa0e1413685e50bc61c4c39187df2299331638f87110e321c846c8427f9a5a331460a847d0da617e41ec8c710816201c10b8bb70bca1c7c13f4d2d842e2edc5a1903f182a11f41ec8c7118c655144a98d2c998b085c5db837f070a0e0c5f78b0d207e2e021ecc217176e33141bf838517de0f645864cc58bf211f420588071e62331455c4f318bf21b4c10b8bb71e621f444a590a921ee1c8c2968c4d0c761e043f58b430776555a87bc5f908fa102c40385df0c2e43dc626878107be1faa87bc40b100e55bc3588c2a87b343dc55c85f90816201c1ec8c2b2ade43ec62643d987b24d8287bc47d0816201c7d68c3f1c2a31bc2fc8cc5ab52178c62686170c421e0483e8c2a8b9706b481f85cb18b247045a145cba45a46cc214860902120ec487b8c6f18c61d440588217176e2fbc1bf9199198a048498381ab234e172c98551c182120ec487b8c6f18c61d44366864b042e2edc1e4826f096630ac81f8bef06fe549c61f860f241140fe5278a4b23f533166318cc518de0ec4adb8c590f9e05cc55c86cd0162470481f88a4a383085c5db8b4305f709bc17d519998c61b3405883b10fa2254c81fca13207d44fe56b8b42a01f194c34a500b96863ade1d58a4f14963adc36991dd18293ade1d5894118e2085c5db920f22aa25944ab875507061f448058eb71571402e2f9900b1856482460a85f90bf6316461f8533212e124462685f10ee6532a805c6ef042e2edc13783ab149e292c31594dd0e3247749088c149f9b10bc6314eaba27e07ea736c62b0c5230ac84b8c4c9cbb1b3463145a592a6284c90c440b9cba31bc2058bef0b4a229c10b8bb707662e049608b429cbb102c5f78217176e229c1bf8e5d0f8a54cca3283669cbb085c5db826f168534b63678751198717e43e8488b8c961eec136888a88172d0c4b188a7042e2edc4a08c710dde0f2c6618c59210a085c5db82c10e3a0b0c3f08b810c36188c19f8c4d08162ae2661c217176e250463883cb114e330c5869315170234b44988c6e9987085c5db894118e20f2c377896319861c7416187e117020cfc1d28417081e0f5455c862b0c5230aca6c8c4c9987085c5db894118e20f2c453908494670f5451945a5961a2d0c4538217176e0df4a694425842e2edc1df836f8d622ae214dc2630455085e14d821686a33bb40d78e6c85d3453c807429b86a20e8c637839b17021d541bc829b161a1b542128c710b4a05c455c8e5d22d630541b78a4b149e05d40bc910f05d22fbc3dc91990f865214615914f1686330c9f04e5da8fa1e04ada435185362c342d282e923322fbc1a88b431c170ac47ff4a4d9d7a3e240d78f4a8b4b10941ed8c70870f3ac40d78f4486a30a6c586838707162e049a08c6e85d30ba460a842518e2470c63783d3149e292c0ba8179072a4d5c0178a4d0b4a39740c78e0b07a60e549ab829b02120b1c182830106a208aa72ed19905362c3481d8285201529369ab8a4f149617ccadb9125086e29342bd81211c1529360848e0a8b4b0e548e18c6f07a6466414d8b0d0b4a29341c68b81058e3f3472e818b1d553f3616383951e1f063c755c33f0601293681d81931ca116961e9872713bd0ba62128c71238631bc1e985db23320a6c58687c3149e292c24d85f902e205d40bc83951572443c7558a4d030a064c0599255081a402c7ca903b00ee3b2c14081b7035e0e347e690611eb62e0417481090b493aae2128c7107a6470c63785f9072a292c527817502f2443c8cc829b161a3c3c81d838d170204248f48eab0d7a1cd43f44f0f85362c3404d842518e20f4c2ed91c318de17e41ca93571496293c0ba8179221e11f424d83e3233206240c786150a864494787838d1d5604245c04f0f9f123c3c0a581fb109e20bc089810d23a614bc99c4eab85362c341c69317170129361e9839526ae470c637919905362c345278a4b1cba394430a838d224a2e044a6c109262d1096212862323811096526842505362c346378a4b149e05d40bc910f02e23aac1ba8f31129a0e2c1e88bee9e631d44631494d85362c3463786d515721f742ed87c322d63054a428b43185619148a7894c884b1f741ca84249d5729346378eab058e382a755cb430dde0ddc1349357149a0a6c5868c6f0daa05c455c87b918c6192c7059263187e3aac7988c2b1f83127460a4e0b98c64d5c8cc829b161a2e04117838d043a3f02526c29b161a0e8c5268c63270e382c8758c3f2b3630529c3cc63043a51c2526d19905362c345268a490be6184c308949d182a30fc46386d718c61d5c217959b2b424e1aa4ec8f512b2178c2f086a10e361f828ccd199168544163749104a33346645f783c3238305c455c519982e22ae48cc8c71079e2d0a8ccc3bb23320e5499251998d7a48a285ac48323810a6e631839f053651b45f795330dc23ed460a86cf0faa1f643b185f3216a30fc10a949d042d0a6e14d83d3233151f630b862127d630aa14dcfb5182a1b3c14d8c6f02fa1b8470587d918b230fc2f9950521690a6e5f781711572) (ReplayFast.packedGroup 6 0x14c2dc40bda26e02f2387c5390f821d1477086a38caa116a345c75f248d19863fa80c48c1b0f349fe923c8c070f3c9d045b78efa250a173d0431e2e152c828428992ba424c4af888d12c221d450986d104da0b0c1c093150eb2087490c828905c616dc17383c10cc611bc12b89ce8bbb4b0440593c68b97530c38a45b3877e188483b848304de54342f383f92a2223ea29ec77329d5121619281db065112069f6844c884b14cc302959688171bf4286436f8c3614b4a75921506d6257435187e0866b1b64301423585861d548a642178ee618a43f041298eea4412062c0c518b2085c5db836f157214f40948c6f0c164a3c5868c630da208d419a8c1508160b0c3ac9315043a22944518a13111a47ac33182e7187e10a408387631a69102e0628c59025231bc3058b81076a51c219ac12918de031462c860b251e2c3463186d106de2ae429e8217176e1b7c8758e9709161c5c5c09315043a22940c88a13262108d61bc838128e104a611a8c4d025243cc2124129818a31640948605187e18241b78ab91856102c6388b43182a085c5db826f066a318a205c0c518b208d4a898c4c846b031462c81290c1230543028c3f0be60dbc55c853d046a30ac240840b0da61d4c10b8bb70fa2331489f894a88171b4c20588cd042e2edc1c28b0d1f9a51e42879558890330ac23c86d30ea6085c5db87bb18e2501c376896112ba20143e88379070a2c3436e8c4518c508d60628c590252181461f85f306de2ae429e8217176e08d4638848117020b0c2ee44818e262fbc1d3810902520b1478744258e262fbc0628c590252181461f85f306de2ae429e8217176e06540c4890f161a16cc3458b80846b03143c1952a82530dbc55c80c518b204a46388e6d046a04a43898c7116861bbc1b78ab9042e2edc137853d018a316420588490fc2251c38787190e3a1dcc6349085189a1bcc72e88a5212e548c509887d185611e405c90b9239e30540e382af028a038436d81fb0e0a2154631867d0d224974330423586de2ae45a18217176e09bc29e896112ba284c849920f12620d9c5c08b0d06f246e43e485cb0dba109461f412996860dbc55c853d018a316420588490c1a30ac05c9469189a189c0e380c518b218346158217176e2d0c205884906de2ae4a348c4d0c4e42e437880b904de14f40928235114a21f448d8129055d08d63c18217176e09bc907836717020dfc84d8bee825308cc378836f157202e410b8bb704de14f420591571492473c12480e110f631a42238a45046a13b42758485090211cc094487b8de20dbc55c80b9042e2edc137853d018a316420591570df2456c6f783d708822fbc27684eb22a611e42878b0d236630523ecc7710fc11a9639a85ed0fcd1836acb87352a5516ce389900b17dd14f610b945b176d124e37c8457848237ba1b7c0c502e6316213fc60b12210316062827f18de1a9461f840b100e3eb465941378a524652062c27f18de0314a528c3e818b0dbc638860d042e2edc5f783c104fe31bc3dd85430a5204dc06283b7076a2c345c0931505861d6c4518fc1126d03163068543026e0dbc638861f1856188c55c8617018a2fba212cc1510f6318a062c5290a861094626827f18de085c5db87bb149e292c3c4813d16860314634864d08ae16cc2ec926d1eb22e04161875b19ee4b0222bc27f18de1cb47d7413786de31c430f8c2b0c462ae430b8425189a293c525877118d2031622b92430df604dc29e8493018a1432306c217176e0dbc6388bef07821a943068c3e8d4b09fca528c6e8c1b09fc637840b100e249c60a86df1d2e184c5c087d9283e318a212c36f18e209fc637840b100e186c212860d161910961b78c710c3609fc637840b100e1a942128bee8d4b085c5db836f18e20f0413f8c6f0db21dcc3dd87170eda34945c04425884a30544939473187d109613f955f18dd0dbe13f8c6f0db20dba1d9c26f239e33f4841436f84fe31bc2128b0d1a5a085c5db87bb0816201c1d98b8105860dbc352847d0906305461590ef1d6e30fc5a18bef0a524b0445189370ed241f430b860d8c1a4a3a1b7c425161a09fc637840b100e0dbc6159099189a1b0c81f509984fe31bc20588072ade3cc62f9928e86df43cc1b78c4d0a5a102c40395b50bcd3ade13f8c6f243e1c9cad844259a5a09fc6378217176e09b42128bef24062e0416183811f823cc46158eb711460da2798c42517de09fc637840b100e3cc462690fb207f2ae4a508621187e18343b187d29e6309fc637840b100e55bc2f9911c9d6f085c5db87bb0dfa43cc626852d126e1da4ad74cb3aabe3052212c217176e09b41be8eb70d36120c61584250d622ae45a190831e620ac4452810910ea2e046598c629f83192c6314f3184fe31bc205880721e61f4cada860c9d6f09fc637840b100e546c55c93211d6e179c48885290ec630fa75bc27f18de102c40393210c1934b613f8c6f0e2f1db48ac8b810eb630fa1ecc0a909ad09fe13f8bef0e26518410b8bb704fe2fbc1df871307b230541bf87bb0816201c9908eb70be61f1c3e58717161a09b48d588a51a5a30aca86871f27c22d0a75bc37f217642da38bc217176e09fc5f7871307b230543dd840b100e17cc3e592091856120c31085e70e3e42645a147138f8a54ca13fc217176e1c4c13f8b810e2e2ae45a183c91d6d)))) (q (q (ReplayFast.packedGroup 6 0x456c6aa820725ee331c0f39401018d456e132803f00f9145628a91578492362a28ac0d1061e376c02488670ca620345fb8df5273a4dd43d28d551bd2081c23892f71bce03ac66344459ae20124433883b006a1ccc3a087390ca61cac686832d028603dc9df812f0afe362c12491b91be2470c8ab80d122b635fc4068cc71bca0a842228514a2af06b48ab91c1198e06bc69951c3828603dc097857f0e661d0439c86530e5605a46bf8de9257e37928adc7330e821ce4329872b01a203ac6bf915b1019455e0d691c11a660384406859d1bce49e48ab51c18812080a8dcc57f0ca619542c4845d1bc946669248d32a32b0124126880ca30701240238d71062634328adcde722af11946f24bf797ee11a48a9d09f1bc9454604086530caa50a426d84e508b637928a2cd7f1bc944fe0b7910e8fdb37c43f687df034d44de57686812161447e06a80e1197142d635b86af1b4a1c1284cc25f201d3d6635b86af0e1203c497f4ee1807a195c32a808f01f600ba5a4cb4918cd37be136914c935b42a44d64db9957240fa324c649178655745c64ccd999a34da6c1c46908ce383a667c6552505333669086671a892fde23784751bd12f769c68cde969b152c675434d8eae0d325a5cdef1b292d265068b10964321dc1464a0da432333c98a41a7834e274639586af0fa626f60ca87d493771adc3578705273e4dba4d4c6af0d6e1c0a0e8cc990952379a0d3c1d117e6069c81f887384ca194c1a586948c9333341c6838516ad0746439864914ee07440d386b70d5e40fc9c189a690e70f8c62c4649a07e1adc35786490e12069c0e8803b01de26bc4c24649a73e069a0e8c3e303a231621a6c6cd294507460e883e3034e42643579375069a0d141a7864910e609f41dc8ee1071637646a789a714ce08744e84873834e07449ba83450c920f8c36086af052e069c1a290990d5e26a41dc8b19134e1cc46ec464987c61adc36086af0c920a5c1dc8b190e62360c384840501e234aa324c3e304fa0ee4770838b223907460e880710c91206e40d8c7283a3069c84c81d110e626f415889ba937b194c9ce8da093772d343fa8b4a90e7069c84c9375068a0d3c43989bb137a2d245908ab91b7121ce0d3834f069a299c0d3834521321abc43982b113a2269c6d041d183a20e7c94649a7869e4bfa324c06b28f507464d489a728f5069e0e8936f1eb219240e88bf7278a1d043958a0d216a0c0c1d88121034e068c5798bdd1cda556c87d510584be090a85ac649141a3d640e88bf7278a42d436086af03220a5a85ad47b07712fde3a0872b05fe34b45fb90b517fd3c3e68e8d2705b634aa770cbff16322e345e1837d1dc2353a56dc07900f6080a564c079201d074632493c50e661adc3a086af0e1203c456d8ac9065205640e84ac98d5e1adc38287330ca61cac564825f02ce1eac34a4adba78a4412324d3c50e661d043248f0f080e2b6a787d11f1eb21b043a086af0e560bfc90e8295171a3c3c5e1511f8c924f14399874103fe447c5648324a23f19247ac86c10d5e101c14a8b110e561d0417f8b85276a0e340cb911d9a9e360c1418c94a20b1ccc3a08adb864e0c940ac8ac98d6e1abc32987090e0a03c412f92ff0d2919267ac9099082e2b2456d91050daa1ed41bc86b70c921abc3298395082a0eec1ea903f0e12397418e911d177e2ed4594821d243209ac3758d491a8e243448a890712460a8443b8951196a0a348e990f90946146c5cf511da62a2294509921918cd441656d84171592426463c9219121a42a41ca8bc323064c5256dcadb082d43ee6cc8d5f0506329258bc25104aa352256dc3a717092b2620b8ac907560e9c56d4b13885215e2564c417072a558c8c1841707561d543da841706f24f1484c86bf0c921abc3298b13134e2c5c57186cd15921bac907826f114a08d450989210be6197c7368429093e2c1c57b8483099e146c57d4f599eb240fc131900e9eb33d6485bc6b70d5e1c227acc03f278a1cac87b90b701e2059c7ac8ab90d7143de399872b0f5542de85b86570e561ae49c8829b21730e9420b50b7a6de2fca7acc03f278a1ccc3a080f102ce01f412d8f59064942d636086af052a34b45b28cd915e5427e32986550b3e117284dc56928d5426633e903f8d6e1abc3824cd9871a3362805c0410caa4af44c24fcd935e28427e0d39b1a393d660e883289e1f3b8458c83811a9d3b8663c821d163119ae3ba866a984b1d043958c249d6f00dc128888487b31afc35783d89cdb195c32a93629cbb369493242e385860e0c1714def99ca152c6c54db9843a35826d2c25f1b511a8e32986a29a6b36e46a24d2d9b4a34ac69383f31a4507460e882029a4b357c32e8dec996700249554c7181fa4f22637ccb9036e348a634c2dd05be3f1a631c8dd01893166a998bf2989b49dc0624c458d6a1af43824c3f81b630ae0a581f0982b0bc4a5e4bef85e22f625e2c47d09062f125dbc2f101892e063f88c40848300b4120845a89831ab4260468b8a621a2a536c7f30fe229b25a1c5c90f4d2c36425909e95731a4c03e4a498e4e1cb438949cfa0e63b94270906e92231e0429c87128817124420544878dee014c026848722891dfe37c877f0cf523363ae911e90f71a3ca73480b8daa510a402c03f283104662a48118821f043c00782228e2f09ac8a84713809e) (q (ReplayFast.packedGroup 6 0x261c08a87ed007a1cfc3958ded0ae639b425d40c7930e04543f686bf0e7e1abc39580c7131237b42b98acf0fb62f049c984ce8fdb1ccc39f8517809e014c2da4115930e145c32993850b363794686811500a235c44208d330fda29b46fa8667122625fa536c11500a201bc4c385170b361ccc3a086530d2a1e941944841801e060c67644bb807a1abc887812307b212ec5e04115930e145c2cd800f19da2b3c08a8121131629b208ac6af130e145c2cd8d0d018e1cac56787db1b7e26246f6800f19da058c01e86bf0cae19545e084cf07b2135c017819701de02c42ec80f5022a34cc03e822f0f1626143f682451aaa36ac16d8840959f003c0c68cec94db36fc39986c10e821abc6d58329060e362c14a8d5505020b6c56a49e5a4a631aa4c5c65325ae40fa4c3c517001e33b432989130cee261c6b8898b270a058c6f2926525ae37d43338a6d1312174c08b89e494db145c4c593851bca261c6b8800f19da244c33b816324ca194c96b8df50cce3434026806b12fe175c66381af069646624c5c00f19da244c33b8d0d007a37a44c58e6d00a6060c6f28d330b0a1fb455849e5801e33b4063803d221e0f646f686af0ca61cac3e98c57182617e46354987801e33b4489851700a226244c58163130d262e0078ced018e37b435f873f0d5e1cac2b9898b1a66065c0cc84d70fb62f024c5c72b0e7e003c67689130cee343406385731bd237b428b86af0ca61fb45578ab3156217d42c28aa3131a37924c4c00f19da00f473649878e661adc3218987061a1fa24c3c7330e5636a412f87a90bad244e28b800f19da00f4399874101f605bc0f189e5221d221e0b185d68fdb003c67681af0522331a2e2c6af26cd145e0078ced0a2e062c64c4517801e33b41488cc70d7e1cfc06385f11bda37c4357872b0132135c0c681831b7e1f6c6998bc1036e45440908d31251a54dc90d42bb828a07ca148c04d1dc1087e329865508b907462df82f10b89031e007818f19d9003e00780c71b5609546c5400f8fda379c0638dab029a003c68680f7043e3264148810b228a0742148c0c71b56195c16b82df05ba35546df8291045d087e0078d0d01ee011c3f68de7018e36ac0a680350cae037c0e8810b05ae0b7c6aa9391045e362c9d8827d080242c20e8c0f7008e379c0638dab029a00d43298655105a20cc221914108ca379422e857f025d003e3f68de7018e36ac0a68035009e221c28b88331226261c6638045101a2f2c42d82bb1aaa0b7c08580f5001e087c1ce8c9928aa0a1c0e891571b7d0e7632b865500760e7215dc7ed1bce244c01a8887018e36ac0a68987198e01144068bcb0a2e20cc02781070e82195c32a872b007e0aec16b8301021603d401780891932456ca2a42bb818e362c0228dab029a00d432b8307045e35c413e82ba930f013c4c38d55007e31c24c3c5171066362c3f68de71226221c02780c71b56053401a82df021600140078c71101a00ec42d8c990506087a489c0d101b2037c0718cc7193234cc04392f08a2f1fb46f39145006a1fb46f38887018e36ac0a691410096379446086530caa145c22d488788e211948a98de88fdb031c6d587ed1a66221c16e81871b7d221e3f68d33018e041c35f873f0e821abc32b86550e56221c64c89891aaa0c0c4898dbf251a0a1c4c5898703124d8c6f6857b09ae2b4c56885f5159d26263f68d33110e1b043578657131208bc0c382989313031c3a081070e560c04489c7ed2385221e6ed87ed8fda03846c547ed818e36ac20180c71b5605343f681fa90e700d4141809d2542262400592a310191fb60638dab029a194c4288853227a221c3f68d551b16095443982d7067a1e2c3c990dd1be921ce0638dab1b1609540a680350ca6195c32a9391045e0c1c6fa827d1ae24b0c15c8de50542116c27b8cc68fdb214489e847f829a094416f8336818f362c5368d330296031c23f88510fda21cc6fa447f87c623ba063cd8b14da34cc070814b216e143c0638bcb020e00d436086af080a2fdc2f98193032a2bbc64c829923722bb4052809d25421d6423f86cf12252fde39f86af0cae19543958ded0af61f4c4fe8bd913f22fc49b185f717c92bbe6c5825701c2460c36086af0ca6064c0ca8c991b7e0a648dc83f9226e2bba41ec4db08911fb66c5825714da34cc070814b230600d441e881117ee1fb28eec0e109dd473e12b92c294db362c85b80c71796041c35f873f0d5e1cac0c38185031236fc64c84d71bda15ec3ed828501ba02740408cc70b3a17c45e04a0394da280a8e1c1871a65145e26d8516a38312a405251b98cae09f414192611aa9456e0e89157832a37b28a2c0e51b15031e063825d84ba36a26edc1851a651fb668686530caa1fb46ed8f4d1bea11a46f2845b08ba13cc27b857f1be2331c0de89249e9b09943d2900e9bb71ccc3a087390ca61cac6f48467272645123f6c6531bce11c49d892d71bd111163f481a6818f35c439986b7088a0c3c6ed80c70fd9145607181f2818f0c3c6ed88670e7e1d0439c86530caa031c0a5814f1a6637a494c81d327be3794011851525ae37d228ac23d1e9a331a063c30f1bb6219c01a851522ae031c6fa8bf7232a456c1038d55007e46e466380d71b1546e60278c70a2b74bdc11d8cc70cce079c06684ff1bc9031e28a830f1bb6056c027886704ca) (ReplayFast.packedGroup 6 0x150c48980bf0ca60634946816f045e19dc2bf88251032209c4c548199082035402289f528aa207440c88111a62054c478830f062637846ba81b527f527d64208cab194232240a98ad0930f003c4d4946b0e7e1cac2bb91bf0caa10e448986c10cae261c4fa822f031a4e024fac0bf01aa194c007939320f2262c4c4939528d6150c489884113ea32ac6508c83193a32242c28ad184a6204a4fac00f1226210405f80d50caa10e424d9455103a209440849878ca6003c4d4939320f251ac39f872b0aee46fc2a18913017e195c148818d130e4a3411749ab81c2036c646498b9b0637dc23a8e009313054c0a28d10930f21049ca8cdb19a232d463e8caf199611d40a9825301b625ce2c2881291e3054c439c1511b5d210601b8033191120961228da919a5207e61e867f187514761788b70865b383c9e58e008183095497440bf817e003c060832d1961101e40f88f0865b42dc32a843901d60134020851b088a03320e7c26521c5030600780c1039e40fa15fc4f71bf5073e2038f4d2136367c48980f128d6150c399873f0d821d0435786530e5614748d3869521ba146c1228303052e0cb46fd81cf057e16e20e7c1cf019914767a680f12716059c35793c525fd0306007851d0d7e1cfc35786550e5651ac21c92c70c1e030228ed46b0e7e1cac66781830aed0cb66568c7d197632e465a814d104a0b7c06e923510e50afe0ea80cc8183065c26a40bf801e02fc060800f28d6003c19682bf0e7e1cac20381890aed10b6124828505424c9a203c6af0caa10e435f9389030a1352196c00f00821cfc3958ccf030615dc19681871cda262c4b9432d8a861cfc667872b0aee10b426d81670ca637ec399832d0c2e21042dc928b0bad0cb62a1873f199e1cac2bb842d01e2059c32a8439122614741968203035a073468b928719f50cb602887330e82101c196497380de1d0432b872b060208b49da89c6880f1adc36087410d5e195c39584070812559414c830105364ed44d581fd017225ca28ec73f0e5615dc0b3804100fa147422282028a3b1adc35783471cba1c12216c0f102ce010432b8655009e26840ee81c926c6061c1018941068e0af46ce8cfb1b6a43146ea42bd89b654d211ecc9d09ca329a060c65309b637ec69b84e109ca34e46a086550872126c4898c8528aa2074418946b0a86333c39f872b0182337c2bb92ad03ba3402060c91328d6333c84d8d3b024221a464280d30066195c0c6928d045e08f468e8d451b4a348c690824f0542513205fc00f00821cfc35786530cae195439580c1017e34dc0298dfb24de10e424d82bd199e244c279851d190a3504a2a9269037a070440e8d011a5e44f484f8d3b258e46fc187811d031a4a341178d2700fa34ac3ed95371e1e05541228336857b195421c926f0ca641e46fd8053016a1adc35f873f0e5614249c285ab1a020af49b49342857b126c2a186bf0d5e321426a94550ada2074aaa8cde817f003c32a842d122651ac21c849b106a3274069808128aa206469880bf103a20c493481ad0a8603c44c38d0f02b2060c67882bd0406377420484071b5a370c0a682dd0225261ea2a881d10624ab40c18cf0906b195421c8653104f146c6fd444582da44fa216c989001d036640f809c8183003c06c80c108590afe0cb819b130d030606086b70caa559421c42bd8e661adc1dd83cf08890446436882a8183030406980d7057e244c64640c18caa10e424d843b0e7e1b0435786570e56044440e882928aa0afc66780f11226323415480bf018206b415e83e30306061c2bb8299192a3d3414d93b5217a322215ec73f0e56080c0c181670aed0aa61508da51915044632a8439093604440d69269057e195421c86bf0e7e333c48994630a361ccc35b81c9039a329c3f38840822320c432a843b0a861cfc36086af0cae1cac154800901020afc66789130306061c2bb8c8105323d34088829b27690aa615486550872126c21d87330ca602fc415882711122f2c04f82bf01e2244c64682bd2492080c03d89ed0d290af61f182bd216a092464542bf830a327a154cda5055235cc1508d928553369448982a90066322c1508c8c85530aa40788da51062195421d8543008a358c1518d6d106a359c12a82bf1aea426c0b38ce30406209461293911a8d20d607889f4855303c402282a10552361c41a8d7d13eb102492448359062195421d854308721b0432b824b057e365484d816719ca080c41295930536352215fc467057d10b632a8d39199e244ca358439190a126c019808101a6027c40e88191a6202fc2168da51a420a84691442d9062150c0228d4508d208f469d909b19be4ab4680842d1a4e053412c8810885b0c4c69082a9061e34ba11ec46910d2011439f872b0b7610b42bb8d27275a347412988351a020c3c1898d2f047a348206cc00f01b227d469e8acf8caa10ec307843893eb27d40074a6d870a1f424fac50f131306140c4898681b311042878465001e17cc06c8185130f1afc357865509aa10e206cc98701b2321404084a911ae027a4c3c5f30d7e1adc05a850f0a0e1abc39581910fb630b40c887cf1a5525fe3ca80c492271954a454841834e1ccc39f86531bf616e44fa44bb9bfa12ec2c085831a1d12ee6fb85891a2104560ac942e818f013c07e839c801f003c676818f001e33b406380f902ae))) (q (ReplayFast.packedGroup 6 0x1abc395816d01ba081c11b9393043e363c6918d051b2a1614ac881d5033606846728b4b053203dc962809b15f9075600784290d7e1abc26b81d51b3108f647981d0846f05b406e80df1b25081e0b680dd01be364c0b680dd01a6034400784290d7e081c0b38cb9009a08dca0693d7047a36e400a80ca847b059c30785d8846f003c0b680dd01a632e40b78d8f08323414103816700be1ccc39f84db09f216e46ce85d30b12150c22493ef117e12ac4178d99255a1594672420782da03740438d2283ab12ac2a38c0482db021c642818302da327410f873f001e10a4395816d193a075465393850af2021c642800f08521ccc35f87410d5e1cac0c4818709ae32943ed8bc1212e1c3a0eacc8102da32746418087190a017400787330ca6195430b821f0afe116c83e94d9034e07542a681891949075664080f7001e10a439f872b255a20b4221812d0c4608dc61c416d9906003c20c8207190203dc0ea8589047a097463e81bd09ca05b212ec087269e321211ec5890c2e003c20c8441010e32140d6816d047a072c63e41d583aa327c0728c8c83ab329c0438c8504ba31f40ea80d12865097606b8c8c846f06242bd4207810e060c64241f9a88e24920b6c05d00be05b20b7c4f70d4505b60b6812c825708dc095416d907e22d4224408781c226ac04381931b31021e070911f1356013400780870a9a4da467240879356447c02685f30076021c887800f08521cfc395816d022e15ea0b6c0e11356447c0718d9301a205bc103816d03f1081e0d681b324ce13e46ce41f982de013401d8087221e03d40fc8d9d09f2032a0fcc1f5109a110c9cc857f0b12087c6c7416da23e26ac0f78aaf009a00ec043816d221d05be0638d04817f195c122824f045a357a007c0bf03f2052c01a800f1b3e126ca358543216e244c4d584ef057e05bc4278851040e32348e78c9c82df02fc00790b7122626ac0fc814b1b3e126ca35854303f605bc4178207255a32342df8c8307da0c3c64b416f817e07e40a5800f216e244c4d581f303f617ac12e840502dd0afe85b8835001d05be27780bf001e42dc48989ab03f2052c01a816f03da194c6b1919508d2363c9c282bf18de36722f5c0bf03f2052c00790b7122626ac0fd936d017d16fe05f8c8d07fe3242277c0bf001e42dc48989ab03f2052c0f684ef0bd616fc05f800f135607e40a58d9f093651ac2a1882f040e044c64882d705be4e4464445eb89de02fc00790b7122626ac0fc814b1b3e126ca35854303da32ac69a8207284113be05f800f02de42dc48989ab03f2052c6cf849b28d6150c7a68cab1b42081c42784ee840f2f2c4178cb3013d07e6007816f2136367c24d946b017e194c67280e1040e37ec83c9385213e136c2e48cfb19ba06cc0a285eb273e339c28d83ff19e607e464385108bd7003c32982071bf6367c35b86af144d081e007816f2712426c6cf849b017e33940708cf1040e33cc232851911be215c35786bf09aa17ac0fd8145018e33722f5c00f02de426c05f840519c9081e05f800f02de426c67280e11b3e126c32b89131902081c67f8f4d19ce05441ff81fb109e2f2c052827d05060a6c6704207801e05bc84d8ce50ca617ac673825d040e338c0758667195a0a845a045eb88d2003c0b7909b19ca095c4898c81006602fc02580e102a2101a103c469001e05bc84d8ce504ae244c64080bf009603846cf849b008205a41038cad009a45941308ce105062e1c0a28c7119b9081e007816f213605a402090c719c6199c6408ce51b3e126c3299455054220744da886900fa4a7c130820719c10ae6232914082df003c567816e85531fe4052429184ca496a0b7c00f0e7e1954395843b0aee062c0b7873f0caa003c21d91bf0e5615dc05f82a9052236540a99391001e1abc32a84390d7e13546a486c1052e17ac15c8a43138e08744ce45eb801e195421c80bf135610ec08b849b03da010432b93c5005e01fc04f8bcb0b7f213c9b781fa85230aa405f816f001e1abc32a84390d7e13544d5873f08761cac2bb81170936010432b8291009e00bc03f809f1796213c15c88f103da43dc4dd81fa8573402c9cf4291801e01040b7865508721cfc395843b0aee04748df93910d5e1afc26a82b9055202fc4d588410936150c3299393131241e41488d5b0506029441088890bd50ae658b824f0492352caa08d4685234e5414882831a060ae46ac4291a72a2e1c05284671796343c42781fb03e60fe40d78291031a3302154c0bf02de003c357865508721afc26a89ab0e7e10ec8df939110821cac2bb811d0a86194c6508c8d1912054c12782a92726320c83c8047193a0ae62338972855332349c88c89049e02fc0a989ab1082013c2df8c7d031a0aa464a83f9050207ec44182b88b7f02fc0a9800f191a26ac32980eb057e496c64e82650096119c648840787fe22120b7c0bf001e26a448989ab001e01044d489130e7e1caca358577022e261c0b786550cae013c017807f0872126c05f8653080e01840a988f119a232849d68313057e027c6ad8d7515ba207410394e2880f003c02089a912261cfc395946b0aee045c4c3816f0caa195c027802f00fe10e424d85430522111466d8cd118fa19dc23a809f0afe101c2df416f801e26a4a35873f0e5615dc08b86550cae01044c3804f005e01fc21c849b237e) (q (ReplayFast.packedGroup 6 0x251a3c2c7d314ad19ee3c2867a935b121c059490f8a6217242bb47b18eba01b4029804f0f611f4eabc87d30f631c9c39687631dc5163635686b30a0d02ce0598a5e887b153407b814325890cd6393872d0b69032e029804f0a721632059c0cb14421ec432380b3145e10f419a45b980a6013c2e4858d8ef616d219ac021087216342e480c50fde0cd452b458d8a72014c027918f0e4e16d221ec53900a6013c21e87890b6910f62e480c509161b6ca8084cf0ace06442c690a6816725f40108543176e16e4059843b09161b6c26740b38a86008450b843d0166295c2fd89b6816700842a1843d142e01b4035801b009a013c037875d22f210bc4da91ad0166243c0d78ecf0952388a487ce3109523d7a2dccbb70a8601b4035805300420134037890f266a285c21e9179085e16e41018f991f361384748490f92fa295c4d6890f0a86008450b843d136f26d42178a42936b014c02690651da61384831490fa36605f44ce89dd079a243a4d6c62b0bf6285c8d9817d133a27741c288a113651ec64be862b135a26d43d889c5136e02e44d949c59b66446452b8185030e285c3e78e590952413a4dac62b00d6014c00d804d009e26d476f8e8501c605144db85432232285c2548e29016606440c5817d1c2a3b0c48c89dd14ae4ab41bf8914936f01340278e8500a63b6c0368a2f176e13d451a85d30b0a41b227ac053009e14e427a49b580a6013c0d78f6509c23da24d8c1b503623a123d8c053009a0ea67d38e9b09c23e92065c64514be032c4be83a90fe21fcc52b957b149d0ea652f806d00d6007c03789fd147a28844d687b114ae32dc1d489b1133a08ac4e39179043a3f4a3d8c05300a2013402787ef0bee293c51789970f62291c4d98a35017244c24d8c06d00d6014c00f804d00de32dc1d4899d0456271c8bc821d1fa2138475249ad80a601344e749aba0263e941ff902a9353249c98d90ac934b0c643a2430382120c0a4cfd3a50405266662981d0932b054c0f9456f821215bc6ff4989858a26224c5c015286926263c491d688af1064231843485eb0bd49c7939d0de6115a4c3c26105e64d1c935497b89ee0322334c7c3058e4d122d7c7890b5e16d409e864486bb19a41ae84e6864f0c8c90083268aef1d7c2bb466f82a219ba4bcc77b0ebe2d0a491cc4d18b1245687881fa91e707249a748f1829204b2442c6e112760a64105822c90ef3a2c7bb82a11ef120d600a804f17b512363a985f722765262103c027091a465a00bc039094e11ac8c24015802e081c4fc80150fea005c67780c48acb1d541c1927080e31b1c269403b836a06ec791401985be3dc200bc9c5002e27e400c80150fea292a00ac01514a5006600b8015007601c453989b714c2281c49480190dba26942ee83db13c501ce98a821d135901c600b801500e601c44eb928b2a36006449f86dd0772080c6ae449f932e1a3c3be8929061a1ea201ec2c30d9a4d7c8ff40179282127a00ac017002a4cfa00bc0151f5e1d8c2b24015802e184400a803d002f159400ac3a3093e546c00b8015030209fe3ae827e89471d648f9403d8ec600f224fca5b007700ec24f87f3148226c406286d9267e1db41db83a3138a26642ee89da893f127c01dc03b14a5127e4fc9473075e4cfc2b2425d85c20b7c727403f8eba1f5201dc03b0f8a33bc12e403b906a00ec24f89b080771f1401d803f0dba006444284a1875624ea24fc9c513321bbc3db826b14820a361c686d30c960874146908d093e474c4a988750942248224fc49f09562c84355428d871a1b4c4868915120e248c43b8951051a128c8e944a189420a3243dc6f310f5235e1ca921c906b20d43e280190db6285245ac7530c3e52d2442c7ef110922261e5920e910b1f1450148838bee1d4c369913b124d210621785fb23a62fd484646df8dbe43a241fc7510e1920f63bc868f0f4d20d63e2825c904f152c834482587824c52103c2c5040d208630d870c9033011c8944041a6e6423201ec073007a0104987470f8c964442383c2851f7119d6369916a8bd73dcc1708f828b7f4d942f045b98eba44222b2cbb7145513f636a8dee89df1d7c3d344498eae43fa15fc78902120b14a64425d818a1fbc5294237a9be549c4a591f6840f0cfc9bd40cb8196188c3158a1e819725e430f897a8127188c51e4059a8aa138446b405581261b6c96a80cb040e3da40248f3b00b237ac79b80551c66129c4ca82831e85081e0248f3b00b2024c6f58f3700aa38cc96a870125123d0c7b78f61050619744cf40598dba024a02ac0930dba4b540228e85256e13dc7b480e7277206b426d9255093601540e58f2e80ab015402c8c3281974a247b04093840e0114742809301d601e40248f3b25aa346468b84fd0482090c33a80ca840f0114742809301d601e40248f3b25aa1af41078243019719cc383409380923cec96a8d19008a3a1404880930ce628c2049d2d500923cec68c80451d0a024468b84fd041e140427b824304be1c1a048c0cb004e024404990e108b507560b68b31077e2ca20b6c3cd078e2c8a04dcdff0aba15ac3a2405d810e026c02e81851a01017604d818b013600ec043805d00be003c0c2819319be34f407b854d021a20b445e8d2301ae03946588d39009a05bc2ce84451a6e350493384190b1220f204dc08700ba003c214873f0d82) (ReplayFast.packedGroup 6 0x1e363c68abd18a2187462e489f8ee245a215ec7dd09b60af4322889e9a2f013c02883229a231dc409b4d0f80a2097c03e4d0da236185c65847578eae42847d6420d841a08ba039c2c3070201ca682d03d05c23f3a4bcc67d12f133960f1864294e729cc6724d038c362c0a680c6b30d5a0134029850c99f72ddc30d8b7499e71d5c3ad8b888f1b33cc3c68ab299e7188c9914707a6a61c1c14082871c991c1e3838e4280830e040204cf184b20544755833c99df30f460e8c35187223dc5574ceda08a3c642a5905299cf1decac04ce59f860a0c7294c2185063952567cacf1d420a0c7104b1b8da2458a020c2c3141a4c5433e88a511461ebc509888d065e0102531cc2114c52b0630f8af880f701ec2e94a7b94f60f3c5604a8996360f3c5444ce3859208aa670c109068a1ea2203c255080d337613783cb06cd334e161837b06c5333e3a285730852003a410c3db1251205e162834506050e5e13983971b12064c852439984c6099418142a78c220a9c63985f30c2215641538399102e2eec1bf8821129642a49258b8523fa198240bc2a70c0a317440b8399054e149430785f318322eec5f986d308fa42045c2875507064ce43e84817854e18446394399902e0a9c30786110c0a17cc6398a5f1832317413c88d702e22fcc55e95a9100e2554410838907162e141cc8b10904331cc5308c66902f0a9c2988c50854f0a9c66985590a6203143f8881723e22f7a40bc55919a6031430282a70fe2205c8f88be4902f0a9c307855919a603143f8881723e22f1a40bc61b054e181429285590c2229ac40b8cd3018a1cb439a87f10f4e333c3aa87730cfa1b4c41090e506f20e341c188fb11f2284c66e8bb3161209cc36e8193053133768bb870e999f47c45b0481799a615648fe80c4854f334c302861114d6156429887350a4a1cb430782a68cd70b0c38742a78be603146278c5b182e334423e8ccf11f6201c48d87a70cfa258c3478a1b18ca31ac36786e70fb219ac40b82a71689334e302861114d614c43a185250c1e17cc3b587ef189e334493b8c5b182e333c23e880712c6337461686ed2a420eec6698b0f24162ee46508b4499bb258c23e8a5724ee1dac37b8cdd0a3e54fc3f083bb19c22c3c669c6d719a63192670c3ab0dba54a438281ff1316103a66ed3f7161e1b5c632953f19a7192c40b826b1689334630d8c5a999f316c86f8c1699971724062441f883e10ea663c26112751c0e36c86f50e05330607b93c099770524233858503a132e60728518996b50fc25392d29967188c2f04cb1935246448b84caf858a0bfa095c0350296038440040bb84924b3441480bb0012002c0954cad82c615a42e941d383a619da653c7f3018932861e5923a993b13dca434c998e460d922c5c77910f61a3c22087a70b76162a64bc34b03fa0f5420847d98dce1f62648c6170f063c7a646c121121d322e4df93bb2961322612d8e2e8187147c061423f847e1a443d94c878f7255aa641c3d31251320610081ff157123a634d85de8c4b1b9c223862511d131f63da852922ea25c2638c755104131be319907e919f00b410584bd0871139e3ba84470dd21864241852d119e139a00ac0151b71111600a844498b300548b24c53802a51ea626c0151cd92ae600a8ab8961b00545864c33802a560a612c01523c1301600a931c909700544254497802a125a5fbc01529f124be00a892e97eb0054a3349a1802a2682165c01505952fbe00a8d9a97b700549b14b87802a4d2a14ec015053909e600a8278969700546b74b43802a354a594c0152225261600a8984964700548904b21802a445258bc01522492bf600a910e95df00548644aed802a42fa017c015005d01f600a807c86b700541ad4973829225ca49cc6ef12712b7639b87aa95a301b41014acf850a0a0470e4a73850a0a0471f4a6d8e7e54640074a618ea2424239ec7bf1e810b5600a873d05aa0b4c13991e094b7130c21f455788e2155a3d1c77b0f451a5e3da86968573012c15c41378f7204da4cfc165133d0a363da828c8acb0b0c2b242bb81b60aea11ac3830469202e3da880a86df1dcc1b743b387920eca529c3c920ed293e36794e8896f054425b41c58ea6071249cc7731271292e3dc95aa938b1d4ca5a46c58d8a27120b6c3cf02d90b8e3aa82e294831b5453642bd8fba0af246ec7f311b922a637788a894631bb4a6e4a2b8eae56ca2a9c3810aa5289e36794a8802f050c00b497b81d625ea205c6330815287e069957e942b0424a7f4a07821246da501c109234527e608492de93eb042498442ff82120bfa182c10906090c0608483008b7314c42dc4055808e01520e5c1cb269d244631789108e531ca4395872d0e4e15ac17549e382c2058c3d7439387264f62422c3c91089276e0f08ed083ef1ee40fb46858ee21a124ebc7532a4d271635a91808ecb1ee43b249b78f6a53924dac3cf263d154e3ac8552935b1ee4a7049139226500a085c03925e9005e07b810a8007129c003881d013e000c0068016928f1e143e9c6731afd1e1608483068573038c15c4399802a0e64084812102f2428c11291248b1b1fcc5f740b3809a014c05985050b1a190c24895528cf71d743ed458d935a02cc84b8a5f009a014c2c685050c2e01b40278a3d142e1bdc33d85f90f0919ee33d8a4708fa25f44d983cf23c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5e2fa87569ebf188495a40c38dee030a79ec6d91aad3a9e123927a94a718845294e7783b2563a6d0c1431b41180612386008ecf1bdc3b3403d870600f21aec6e906b9016606f8058980b0ec46024bef8f862fba497c6e3125d12de89e8851096d0e867538f3c80770e8401d8e7703623a227a6c1b3036e3a0a23dc47b1f553d0e55d8ab30bee2aba0eacc190bf6310a0b6c1d502da0f241e18b9c9e834034a598f7c9e7714a42244f35945e295c2fb8a3c9e6703142c68c6292cf259c5f84f25858a181c40b4f2396723c4e59e85f716893c3e1ff8255112d3bfe3af87a8950b1e6c2ea486b9dfe21ac5424f0d8646343c35c4d039a062c42730ce6120e6399c25390689e173e1c1f98f909c6738cc7fd902507da3e1a780cc49249e319a77fc86b052e1af42814e659832303430d8c0a9cc33bfc73084a51cc93bfe25484ab20cd3bde0b8817d0c852e861c6838117410b6e78b8f0d05b63c0277acbaf0bf22ee276ec2fd04613a7607589169b73135c3638213164133f667e906a8f8f1f1c3e78edd0cbd2d666dc8b589b3b367474e4edd921a42a41b24dc38a5216fa6a5c4df1a95077e0ef914e9b4b12fc0d54d699ad2370a5f3cda517cd377623e848c9ad33774a4f8f4296b32d646b44cfd89ca3b723f2ccfd05590dce3df87e506e53bce0f0914e9de31cc492c43738e8a0dcca564eeba512502c2834def8fc637ba774cb45167a17e45994ee7882a061c2074ee38bda525a770caaf157617ec5514edf875606aa76dcbf1179e2f944e28bd88d2f1d4c34b4ed3977201cc6324da581c23692768c56309a52f263ae9224971f2bac1c68b6096b30ff41fb8f78953b285c52b85f914792a663f286c88faf1d743eb48458a5a211254bca97153a220c54c4ae596b22f245c78a0d15c93b3e12a91429d6f03a4a834e87836206d473d4e5d8a66565a6cecd9d1cba3a1a05dc14701753aae0ed93f29d4b09ec167958480e31ad40384e9f8bd2185274ad0091ef606cc79f44cf8d5e1afc2674e918d5e1afc26b42fd85fa0c02671cb211ab2387a17ecce305f93a2e83981b31ecd3a165e38bf10bf62f6273fc06d0ba539b6112802e9b53011c6d44e5d83663b9a729d4591be10aa615490ec9c9b05a42eb4e438a66516488c95249c7f0c1c1944e35929a4e926f2c6b3239120464088de49c6738cc1f383ff1f2d38ce80683e91f0138c613693a698ef192c3268c769c5f5054a00818095e31cc4a9b8bf085271cc41498bbd15c23ecc5cd42938e620dec1c08af0851f0a4c147486b8d6621aa715c7590cbe48844864e1f805e2c5c21345eb8bd63bc477a82db1ded386e70f8e1b1e260b7c7e140199de600647bc4e239f4e3a542728fa09c3f386c16e82db1dfd387616f8d829c373ef478582e1203136a60258da89bcb379477481471de9001e25580069bfb00d401b80331c5537d60d88f1a9be3009ca574def86e61d12129c25304a209647eb4a6d8e5629b26f6caa31bda2aca14fc29f04f537b62fc8aba891f1414247845c9bb713948144bd381c62f4a408c14b1bb50aee056807c801b06cc15d4007800e37b401c8811103a12aca08800d230936fe6df8bf09bdb207497340ab815600ba106c20d045e195c3a2433d84aa0b7419e42539f7e094c8184de990b6088a6f3cde71e660b847a245eb8bd60b7416f8f749bcf0b7416f8f349bcb05340a581431e493786235843497cf2f9c74480d31c6933863be8ce09bbb06bc0d98eae9bb705440a28eea922b052c48a4daf824236bc8f34dc39d123c8c0de8f8097cf036c06a8e1e97ab126ca2a48f797aa2fe447b8be69b7f2f1c2fc8be49b1f03bc6c74db987f635a26dac255067936ce20b8167040201f219ec14d28260cf26d7c2610609366e0288d9a9b570a0c0524da9808a39fa6d2c0d701ba386a6d0c0f7025d367e211857a92e7011c4b94d9d836e06bc7b74d9b859600bc10483049b2b06dc0d78eee9b2706bc7194d8fa802022a6c5c6570e8208ac1814915922a044a6c3c78b1245360e0a692ed022535fe36d957499f733ec5c24d758bae17642bf8543124a49049564d738f7e1f0432149a5813604244d24d7182120bb43a24d6f9ade35c412b82491fc135c66b78fd9049a3ff26b7c24b04b209547ee4d6d82a23ada285c15d15d9113e2c292d90a16113a6adcbb71872188c5574bf7859a2fda65ac47d0af902ee15080ba934b16544d240119192152c004801119692b3e5678ea91c3e0a1c74f400388d6000a6acc437005d2f4e06a8ebe97a323d485491bb21052f1608486530f0e4aa202dc447148a016c27546a182ca03c44c545e18a5a18742f045df8c4617dc3a98d590bbe201c4aa89630fa21f643658bed0f8a1f746ab89228bbf188c6ac85290bee1fbc3a990d50bbe1a6c35087d1129625643ec82171ab62f145e98bd11abb1b6c6ab4d5b8f8a2f7c5f687dd14ca248a6acc3cf165535562fb94ed21fa44e26a9c3ab15e931660268c589a971194a0e45738e5e1d0c2b9410f829a0b7c0874d49806a4eba6a3c0ef2881311e0a98c469a8303ac0268169131534de07e94949a6b038c0d984a905762134427844317964a04a024d33a5e64cea2e1c58501ee170a697c1670ba534ae29984910c0a17c2691ca8b151e29f45068ab49a07340c5824d219676186c59e4d1d8dae01ca68cc4710b8d) (ReplayFast.packedGroup 6 0x293c30f875b219915463ef8c2e89ab120c3dd875d2af60de41da83b70c262e145888c19058609b463386d729562c6a061c551018617245c085c91885030e0b985510b76030c26a894915821d5e3f88756958f30042178c26949f542c5cf4757982e1d5c6324949893a1fc4616488b85662ae226ac0c30aa217241bc85bb12922f0456086ed0c3e120c52795430d961b7440389c509aa31944458b0e92932524560c7f118b5252636d85cd0b92187c52785f31e6a17dc5338bb90db625244ae90931e264b046708b8294cf1b6c55c8521015e1222527c61f2a86201c4b189498fe2355c5dc8c6b07821f62342c3bd2aad030e14585cd129230bc24e877b06f21bdc31c80c30d0a1c1436e8d01077201f408483570f51030e06186b305651a163428a77157125261bc85bb18e62eec62e87530bee14a44a48a1b98321b4c3e8895111c6153c2178c6692931b6c6ab8c6d0c9a25224ecca610d9a292c4a9494998ce29843668953116b292c5a3481586ae01f23efc6f705662ae438245518aa21a5e0ca957a8aa322d414585c902e62f642dd837917e22f943a985f70a521a5c1d88aeb22722544471855110291a5e2948bf10bee1d4c5cb837907722d8436e82c31aae2fb43b886970fbe364245ac28b17e520563bd813d102922a607b8469103120561a28f248f331b344e2428b92820a2a391d09519411a663668b088d0b1a4c33e8ab914ce0d3450e44498c6213d2145c39507560e9cac385cd0b921dec2dd828b0e1619f43cf87a50d0a1c8c20a83bb08921a643cc8b7115fe2ea45068c3a8f330e541d583a706f21e6440a88a91aa5205636a826d102a17ec1a6823516f91a6660b8b83161e1b5c76940738da201ca224c379188631cc34c86e508922bdc454c34d16111c8e0d081fd01663202224ccf30daa09b427e82350e462da42248b888d0b1c2c36d849d0e121aec0d488b508760804057802713b23dc217dc1fd13b10a2e1ca83ab074e561c2e483790a1e0a2c17d8685115229943368bc112922dc457f8c07175230ec61e826d0dce0a324a4c79912922b545848b0b160a0b0c3258a610ee204dc4a849498f6e1b54136913912a62544465893112923154630847d0c9a55424a4c841085e520c5bb493196ce30446068c130586192c68848a98a1e0e541d583a70b9222a45b88aff180e30745d48c3b04da1bb414648a9872a0eac1d383790f3222a457c8d53161217ec527910d14c122a640a85fb2272254c4a588cb215222a45b58a4f16f922a64208889167d20565b38c11058608744d190a911122cca3cccb9f16a22b7c4208bb28d0b0bec145839507560e9cac385c90f32148c532866d161e561c5c18c5b182e31045dc8c6b05861d6c23e85290dae09b434248118dae11f429486848f330bec14583ab2b0e147c58785c90f6e0e541d39587185a2e0c60b8c411772319437684790dae10bc136864b297242323a3c6ed0dae09b498a921122aa1c6481944d5ab3a2ec217dc28b0a1e0eacac385c909aa19b46218c730dca0bec58846e58bf6306217dc3a70b92310c1bc913912a6232c17d8b6916de293c5c442fb87560e9c1ca85c918860de489c894b21520bec34ccba316ae2b8c4208bbe8cdb065484b44d58a1e0e541d5958706f22f047c38bbb1886135457b8b0716121b4c23e94fd14c113561d38c432b0e2f041bc826d2272254c4a588cb215246bc5b48b7b171210bca4142fb84da0de48d7428b872a0eac1d395870b9a17243bd878b06f21b6c24e85211aae13541458f4d0c12122c06686170b36165c0c8818d030e36a426b8be7085222d4ab286e508760084016835b00fa08bc3d48ee7102209141338dfd04660bec3a383bb0d3219b440a8b0b158a2b5453e87990ee222a48bd4815926222948aa8a1312ca1f645bf908d18c119b65da87d912c2284c48d89490cda11a43468b51211a2b7a34cc7b714361a645608ac7162a2b6466e88a90ee22052560c26d06ce22948aa8a1312ca1f645c5908d18e91a665708b55176a2ef43ec803121190bee34c8c43168e2eec5c28b11157a319c17d82c3043a42a44d148b5a53a2ae234cd587171a2c645e182c304da0da44528c791426423226ac6db1aae12741ca83ab074e561c1bc8a6b09aa1a647cc95650dca22d45d78b3d18722c1462b8b77079622243a986d50c9a1dc41618565114a228c509893718aa151484648b59f3622d457c8b0b15fe2b54560864d0ee21d4c1618c7c916b1b5413688b5187a307459c87710c3e3d941e589610fc122d62fb88b5166a2dac1e585649f372ea45d28adf0daa22d27cccab9148628845178a3d133a1b4445a46999aae561c6168b8318b631045878c6b17722d1424182c30eb614a4136877107961a6434244d5872a0eac1d384d507760d2c20a81fd17762d1c1e48abc89ab3e1c6218c5d168e2eec5c28b110bee13527c3d58718e5135636a85648913135424494c09d27138c26f8e929ef314e4a8e4f4d8a72122ca8e4e999d323d347b681af1dc907e623281f89eef03141788c069eeb0ebc30a4f738832118c2264f71819e03ca7b7cdeb07620c1a7b4c84f187d04b6426884f08862f2c940812c9e9330b455d8c73136a2d1216acc4d1781081e3a082d48007037c00140a98152081a02cc46500b13cb67a48f2c9ecf037c8e04dab81ba36aa7b2c7b929f5)) (q (ReplayFast.packedGroup 6 0x7dc4968c4f18b6248c3af8c1708fa3bdc4918c730c3614b45f88f9107e2162a474cc73189e316c30d87730a5a2fc4496849d0c7e30b47c8848307e223a2496c7cf189e316c5f88c730a5a33444968bc1182e11f449183e50ebe162e2f3877311f2201c47389630b161f64635492d989e31cc3b98cd118b614b45f883e5093a30b447ec48311d3253ca2f470f83c646722c3d1bf02421d0c29b853503560c140448e6c83ef07dc8fe892283ef2b8c3878dcf03ee13b45718dcf03ee41447c7840307e2407481d830f1eaa161c6278c5b11fa31ca2c3c7f115b231445c2852d0b0e0b0c3aa8d9083ef29ac5ef8be5172e2fcc5f88b61139a1dcc29682c30eaa24b40fb880711d21f42387cae312461c3c57b84ed89da2eea57bcaf7189e2e0c62d8c7305860f041b74af78fe22b646288b85103614b48b3952f00822c449048c2f168e120c1378a630af91c3e5358bdf17ca2e5c5f98bf116c214b43b982c322ce1c3c451888916552b8e4918ae1a3fa2a5a56cc7f118b92b5e9708bba952f2a5c54a8b9707062d8254bcbb917060dec5f84a9586fe0e245a84a7f95362a3c1bf8aba949f1fbc55d4a1b9d3606ec79749db8dba448a498c32b0e11236e37984e88e27003c25584a5193d16a6007842901623a4205fcca51b321c4c04e80bf0b51234e3fa8aba91973bd45cf488f8a462c849eb40ab854a37c407e80aa9117305462148799bea3bba3abc6f70a191c4e3898f7f01ba38da389c0e101b6392a129c25326b635ba26ac1630ad21762106c00f08de118c70041a9976e310201dca2f148610bc50b4015802a00ec0ca85c4802b172401d946b001e1afc39f86af0ef60de400a8a57145e1c4c52186170d9a10bc50b81a90a3628844e28a3d10f21edc30488ca802b234c01d8195189a17242e6877b06f213545e080150eae3c7c709820d034e317c1cf839b0fe21f7c5ec4757989a17242e6859b111d08363bd8f1f0ead0056007873f0e721abc32986550e560f8c43f83ab074e42d43d48db1041a00546bb8f591116357c06880491a7a116c6b684631bf1234e222803a89ab1adc357870509aa1c22465cc4d032201ac0598e910a45223e30b86b70d5e1c1438487a51eb2299ca44936f1782335454a8d13035e34f23abc03b034e1d5c527487f8f4a40fa43cc6311ef11f7e5758b61178e21045f547b78c5e4a2a35dd57d1f2d13b63f88bb886e7297c145c7f113f909fe3478ce080771dec01d827f06da277a13fc03b0ef61bd44ef928b0d86547c2c9827f0eba1b641b9427f80764a2c2c9877b13be1bd4a8f86c3051609fc382879f06e5135629092fe84ff4a2c2c986dd129a0ee201dc4d504fe00ec14585c91262310a01dc4d504fe00ea220d0950fb1030e1e083c514fd00ee26a80c30d7600ec33684ed0fbe1fc460b8abb185a18ac37683c708f21edc1cf8b0f0dae2d1405c826b1a7e110443c8c6b0c9a42223efc4d509da00ec33686bb01860de46398abd185e30643a986e50da61f444a9887d0e3a0e7c588471d9a7e2d1a276c4d5007619b435d80c306f21c7456083c70fe2305c5dc8c2d168a11e431586ed04de02e42208c6b0c9a48443678c648883265c43d823308820abc43f84ec8e3b135401d866d0d76030c1bc8c73157a30bc60c8bbb0ea61b9436983bf198a1f444a58ad7168d00ee26a817d00761aec26a80c31e9a185c2cb887b15821fc41e38bb918d61f644ae909324660afc5c1403b89aa05f424e8c2f01861b6c26a848b0d760a2c1bc8f4d0c2e166c30489db030e2eec55e83e1168e00ec20288a08d77135429c87c101860a2c2e4837917e62fc454d87530d763a145e3866d0da62f3c3e8847912a6232c38e8b97059a4be45f5888f0e151c761e68cc52a462caa35dc28b01862a6c5f984d506f212745e7862b0d061b6c1e686bb22aa25946ab87d917d91aee66e8b2a8d671acc35d870889ab030c14585c909aa1c743ef83a3149d1f7e26a83a30b920a2c06184d50e3a2b642e4828b0186135438e8379152e2b0431183c70fbe1fc46168a65093a31ac60b889f8dce1dc48a347df86f20a2c06185c90b9a135438e8a9715820f1c31184830fe2295c3ef85f31782299c36d8d570e1631ac287877111a602e478947df878e1fc429495210ee231ac43d8b450882323a38ecc4306f20e8c62e85bb0a5231cc55e87530bee1c74617849d14351c7631089c50d9a319a26ac0c3051617241bc84d50e3a293c36c8d57175230e4557889f18791c7626a80c3051617343bd83790b761d5c36c957b0be6355c38e8a3d11b61f7c61148db91b62f9238ecd570a522b8457183c70e3a548457b8ff522ba32ca57bc9dd0fbe2e9238ec6230e3a1dc46e18bb495c7355c547897d156e0f043b895210fbe2aaa570ca9b172e2fb444fc6e7113d1d5e3ab8ad998b625263f88be48eaf0de42dd8a9715b225243ab4ad995821fc45dc94a71fe92b063f88aba952f2fc42ef8a9a952b2a5c54a4551879a2e6a26ac5c9188617343bd8ac10db2135452f855089ab1b646ab8bbb18ba13546364ac181860a2c1bc8bf318e62eec55e8c5d046f1d4c2fb83bf046d293e2e4893197022f62061c1710d2e030a46dd57b0be61d741da83b70c26293c1e088db16ee31545828d1d1819236e37685292a86548447d88f90e321dc449888db1615293e5d78b51173e) (q (ReplayFast.packedGroup 6 0x4eec57189ca96431b34a8443498dee0d249fb452b87aa54a2056c0ad0a5618fc59094b117812cce5d78bb90bee2ea2590cef7015a14ac0d381ab024218fc32194b11013206c7748573964e1fbc64b80c48a571f042f6852b0ae60a1c3be84cc8ae714ac05681ab034e03ec0918161082d14ae05681730c8e52c405681ab02e605ec2f685ef01f620240d384130c8e1bdc0d5811d260e1f040d3852b082e1c2c38482650d6a2c841188573061a084c70f84ff01e62bb2590c571283520260568b210b0e069c4048416964f2ee45c18c7305860f2c4824b21815a2c82306cabb189e2ee45c18c73168a1dcc3064b21834e2c6e4da841696331df483840ad815a2c566728413034d2c065c187ef1709241662d836f189d22465c186c596ee17e45b340ad815a141a348c6c50d220e3466b46c597062d441c28ad48d232c3c1c08bb88cf341042a385491e21141e28381a68c932edc0d48ba9070a2bfa283c207099b031425ecbb71115081e1a5841683ab2a3c55d8383151502b60c58921018a05cc77b92cb0aea4c1c2a1864709b617bc3e085db1122069c1f186f7015a075424d80af099a12f421b85fd17b62414480820f1182213c48b86c50a22263433c86910cfa2bb40a082071f162f4c0fd42078c92141c3e78ddf161e31945068b82815b02c4056820725121b1257bcc4117520e0c5b8489181de22440d3428185023f14610900495c703bc1a34ae1868e1042548c1db01fa0f448474a89835a19dc74c4a7f828a07c2154c0db055129ee06d80d51c4d20260d580fb10110d4e1a9807c906320c40864a79879642124e6c6e31bca44ac26b827504e235624e5c6f7136a062c7758574936b1b7449d8299198e09c411649738dba37c421c8575031603ec14c8275030124862998576850f04249544281850239241438fb685030a141408e4091230d1c20b4809835649ac49d471d81de4ac2372c7530ea21d545b9469986961eba306c2c30c19181e36a8698811b1b2404689ca8693147c1ad8416868f0d241a3807c8a57105c0b986470a3e2d0c1a390e28a0f141c2958a89071a29ea295c383070a0f3453c45078a0e2a441e78b268a0f0f3440441d5835615d492a92890a0d069e29581d50e561cfc3a087390e66333c35787db0c0e314c0ea872b0e7e1d0439c8733199e1abc3ed81a7001e2b8c6e58dd10a8e2e02335c5a91781181e007842917ca2fc44e68bd90b1617dc6bf863f1c25162e5f58bd9085e2f1a295cc4d03ab07549fa852b0fae03143f98c628a572f643eb8bb689db1eec33543c1a37e048429a91bc86af0b141a291f50efa181a0fbcb0106fa2eaa0eac1f702fa075215ac75f231d075657b835709da07541ab82b507c254c481d42b583aa0d5c1f0892083ab2bdc1ab84ed06ae07540f7cac11579075615a81d506ae07dc0f787f116220efc8d588a510fa0f0438e8c2e878334ac621849d0dc907be1ab81d50a56313c6398b0f0c5207ba15ac35709da07542958357056a20e41ab83bf0a56075415a87f116220f847058b46856b185c58781ef84da162a0eac52b06ae07dc0ea8bf5004a09c410383e1019e07bc5dd8ba5151e26d459241ef83de2af41e09377207907be1df8ea283ab14ac1ab81f70f82185c32383e10922276c13482710bda162c3f88abd24122f6c330816d1f1207bc15a87f103a90ad681c85430ebe15dc8af8677031640d47a58e5108ce161401989731ffe0ad459d458b989e2ee46398abb168a1dcc391950e8a5707dc0b9835724a22a5c0fb8a7f0a56494436e919b17e914ae32386170f8217b408492090b0e162c29581a88b170dfc5d485fb173d14ae6278bb918e62d143b9860d05821df43a2435783ee0d5c295817317e62e5c54d83cd07c240ea295cbf1172e2a5c1c28aeb0b0e2f645708bb686af07dc1ab852b02e62fcc5ef8b9715360f3431483e1207914ae0fb86170a5622445758b9717e6248c1e6858b262a1f322c5cbdf0ee645544b2923d165514ae0fb835717e62e5c57b8a9b07c2191c2c583cd09b63e2481c903702a6038c238852b03f52c1e3f780c48b1707dc1ab8bf3172e1f0454d83e10c8e0f342c584f912463e2475e8e85035e17b42bb86771e952bde0b981f686af2fc45cb8a97070a2bac2c38bd91d0a2edc0b9920923660d5c3238c04902b0d6440a435786b20d5c49c4ad98d260d5c3d7494f9e163e0249cc52100f91a3612b868c925b3d4c0d78ec092430ff41f28f9491d309c4017458b8a36521435e93f6840f1f0489a41f78b1607dc1038ef720ae1f260b8878c840f162c0fb82070f92248c47483fd1dee3eaa474cbf115d60e343e6d1fd16c11f264e68d03071625a2103c7cd0b1607dc5358923040e298c31f8e111f560ff45ef8be517e62fc45e38bcf21ca14b43b987c911f2548449b83bb05824692103c6dd040e3f2c8d283bb11d20ff41fb89851f0923a65ef8be517e624e459547cd8b1607dc535849d14c618fc7d58e1120ae0ff45e78bdf17ca2fcc5f8956f09061bb43b9852d0f9a1f2447d88f92a42248449b83bb04d2472a2c5c58b11d2206c3f88dbe91d3162c49688e90f9612744a785430bee2b6476d494f91d224b424e863f20a63e44491878b0db6126c64d904f0a42253c5ef8bcf1aae2fb422f84472091253e7c889230806261480f48e9893a298a2c5c8e91782) (ReplayFast.packedGroup 6 0x306060901f07fe4022216c08108591026204899e8a0b1cac39f8b13001d13260828ee2897b00d40198e2c891f1cac3a0873f199d0976716825d1c7511860358ad0853f025414f444184c63b7221bc04f1309107637b850909921a3c24743f581e249221c9d18d21b24f521a9c68f22090af63be828683531df43d5872f0651069e162830081830fe41fa8ffa815f0b74060401f8036007c058827b065502b63d0879d0e8902966ca8e72811302940448c53088a1d04395873f0e721ccc66786af0fb6003c3c686431baa384c706866b16664bf42a383851881029662680899b120224052817d0f91029604481a702fa02b41f180af20ae3eac83a815303520d4c24d82bd0316399c06d81fb109e2f2c052828520290af682b8171035602c415e93bb072506a60b881a90cee048458c84cc83530b1c7d58171035642740d484cc86a741d47d5815302f205c41f18353031619dc7338f6d01b607ec42788511796369c65d906f0cee399c7d5905703aa0af454492af202a4a247458285278641a21c9ce99152211ea1a9c1ab20ae05c49dd946d057a104c5488e9883533c8483a815320ae0f8c2a193bb1dca035448a81fb05ba213c817882f1a6e4ab47b640af834e02bc0d4812106a50a3671c8d931c5106a60d380ad011205f40b880af031619dc146841d03524b7490e41a9834e02b4044817d02e202bc0c58677051a107429081a9157a3d0c527811d170e03120d4c08902e205e40d380ad02fa02bc0c58677051a1074a5880cf1e5a0e4c97e8b1903510e4e146808902e202bc33b80ad02f2069c0be818b083a52c40678f2d0882148436d8175023a2e1c062839309ae223c23b843726ad1106a968c72886f0eeca9c876b0fc2257488b87cf189e4d3462d441d87c6206c6f68891083a10dc1c690531f2239647ab8f2d02a6036c0d881fb207a214c9fc81df118203ac26d900912d6413a21bcc4f182e316c3b9852d08fa179c4038963247a3ba220ecb0f07832c142fc8af486673b347ae81af1f2d0a36057818b0112075613994c6815f02240b881a702fa02b41f181ab015e07548298f911e321524a36828d209e03bc38e84c30aea3d0c61a833315222b82199cf571e5a161406684f720910a360a980e308e224540fd9329109e21444178da7255a34647ab83331a6e407a057c089034e0b1c84e80c5097a02bc1e041d5835602240b8817d03aa0a3497e8437188231cc627877318b60af4791923d12ba445ca50841d185910de1c68b770bee2dc20d4cbb703520e345b8441d815a4eec4df8bc0851b02240ea81ab02f205d40d380ad0aea0a341c9c437005e09dc90e42bd957629f41c68a8a851b05c49dd81790aea022c0be881b1bda224477483cf25120f4428282bd1e920e3457c41d5835602240bc81a702fa02c45e0857503aa10746a3828d0aee0ad629a8438851b1f0c1c9828f0de6437438541d58aea02240d381ab02ea09cc3e183930dba309437b88ce81130ad414680890882069c05781d488830ad4044828d034e0f040eac1d508822eda044c28d034e0224057835388821332057d1bf02421d0c0d591e71b5e02bc1a94089851a022415a80ad034e0f045e090570c9211061aa8416851b022415a8691051a110456b8cfb1a060b0c1368369114a284c6818a631afe10a48468f008883022434882b5015a069c1f190571f2211040d681f510aa24cc23084cd0f161fdc2b98f2288c3069c1f180890d2202b47c88441035a07d44288da7109e2404829815320ae0a3424d82b514d6150c2ff85fd08c2141c0628cbd0b8e161c822846720f24122283c6911ba61d243f78c51177630bc5c2852d0ede120c16189371115118626d851b0aae413a220c0890d2202b482b82b5034e37c4288850725fa13347a18b3304da161c4f2846120924dac1e684412525161e1a5946e8a0f1a448a785071d862af461780b9168d141e283860c8a231274146c0890d220ad405681a70a222b5c67d8d03058609b41b4915512ae0a348e98968851b022415a81a7015a14446818e651036348456b826d19f62c9c377828d1e01144634890571036232c44882c31012415c4658bc11bda0f3448285078fde47c406241d5986a310c30d8c388113144415a80ad034e37c415281d50b0e022405886e3035602a407d802e81130b5c3c683e317823eac266878b06aa27d48178181211e5634044867914f62acc5518aaf156a33c44d441d5856a1e34056897303aa02c437181ab01f602a40c041d59782415c83a81d515ee141c33c908f1e4203f42a58f6d20d21614939906e92e70ad44b980b1035603ec4e6467981f6563454442b582e60ad2173c67905cd141e6278bad07062dd215ac507015a272c983910b09222c0488c82b515c60312580d37718a22af43138c2e856b502c15a4ae38d222b8c5dd8c7316222e146338b2104da0b0c495c21d12552b8e3f7860c9397442c88c94591bca062c8de40ad9b1202b2445c8f90bcd02b60568b148a233ab40d34349968e1fbc5a240ad8a0e05cc32384db0692069c0be80ad07c64c1c34890511f1e054c445849b0a3641340718ca30a21222e1a481a702fa4c1c0b980ad0c2e47c406286910c1a2c043a487ef177630645888abd168e0b0c369826d079245321a4c1a702e6191c1a480c5176e222c0d381730c8e4c1c20b9209136a)))) (q (q (ReplayFast.packedGroup 6 0x4e7c84c845b02aa031c06282f1187a307416a84190216111c04393131a750b566fb87951b590a6e39c803b091e00449cf85c5018a0b5401d8e090f2a36c214bc011273e105a0d0c011170e014c02786530fda28d433f832c82cb004456440c7818e358c12a8d668077063c01d86af0e5626f201dc189207e065401d80110ca6403c9ce807925a247343078011082e2e2c879892280771adc3578705032a141400887411712403c1808263276a1474008c01103061afc0b2800f08521abc0d0829709ae29b401d4297830a0042149c38509f90a060c28e9083430624008416582ca00440d0828102ce1ccc357872b0faa3d643d44165802242dc07886b70d5e05944c5870483430a0400a8011034206645368d2e85030a04664428f8d821abc14b90fb16110a0600890b70e661cac35087aa843f36646bb82a119a906860d0801083ef003c6a7865d1bb105864be89fd14ae1b0c4d7401182c21ccc3a0872b03ee0a04008821f05fe1ea432b83dc843f0584008821e850305840088d2d0d821abc0fb90b7098e0a6439987410cae1cac3ea87a9082e0a6c17f828e802321fc008421f9a5a1ccc36086af0e561f543d4841727220a5414741f78d6e1abc382821f02c21abc39587d500221e949b78417031e0a042e481f71b7e0a4c09093908527041c36087410d5e0bfc14a829283ef07dc0084293989a05f44ee8a011386154c4c9428f96c22fc45f58cd915d50a0600881610f4a4dbc20b858b001d07de69e81f71b31087e35786b70e0a058400887410f4a4dbc20b830127224ed45b04161831a06540b0800f085206447484161802200540ca8a6d1cfe1abcabc82d5032a366400880151a7a1adc35781610e0a07de00786530caa11746fc84630096021c3c580390f4a36c40a88c2882c334f42028d98824728d452b8a43147a20fc50b4011802243da063c24b049235f2008c01102c20d14091401183ee0a3c0fb801103561ccc39587a70d5e55e432b80c705264e4c140849d043e0ddc1eec5a905350dde06386c10e821abc18282950d2205f46298377073a12ec51a428f8e661cac3d386af2af2141400784290d7e064426b803b189a2f047048cf90a962f4c36086af052e43ec57f428199d621cc07b8d0883ef1abc0fb8195007d07de00887330e561e9c32b81930d821abc0ca82990536099433e850507ba1824290849d106a1a8c9c9834b0e820c1436086af053207dc6e582812a6e2baa0fbc505001e194c1478c53088a07dc5a68cee87bb003c32b865500762f6c30a439d8c820f7431f40118a0a003c2148bc50022133c1498bbd0e26301c2a3854d19e90a4e282800f007631343c586af03220e7433d80f517820a4c70443f98b8a2f02008c3f906aa561c282800f08521afc35781950326134c008928d00761cc6629869087f3141400784290d7e1abc0ca819309a62efc00883fd0b15048e07d87390246063c2474011978a1e2c0078dcb1b8e32540088cea8527232467c41f78e820c1436086af052a1cc4778925703ee0a4c1fc8bb090e71e2c0078dcb119233aa0aac15510e634ea5dfcbc50f16003c69d8d39177e337a5e9c65727220ec414d4bc5801e11ac2368e02977f00446424bbd8f16003c7048e0519f200446524bb1801e10a45ee4bab84c60bfa147c00f145e0a3c51a415582aa054c693428f8a964ea2046c28f0119207e06282f1103d0c8e8738caf06461e1c9bc467f818a290c33f8a4697171adc35785230e112e2635b86af273e1c125c3c06f201d2dee359955296ab35cc5aa4b6f874a248a5b4c7c121852a663e1837515312d5632191330c8d1b2637b86c909e21c22012c32326b2090a011c0250036008c13a8c2491a72a6c46980c49667031491f8c40846b1b4c11a4b27962a1e548104b158f261e4480d4387870e3e0a3b1d0ef0ec52c4e36d95008f8f1b343e34af78876122a3b1c76323112b8e12a824f1f752b8649d91a105310d261a480c491bf237c65c4a6b802a1eaa0f1c1e306ed09061208a6a95af130c9394ad1949622922dac77b28ee16d2548cb0f160e2c42544c01513cd29ee35a8d1489831bdc260870894f347640624a6b8ce644120a3c14d028e3bb2413cf21104e41d2527ccfd09be138c76c49ff9d26388a0f5c13d07aa07aa4fac283044127962e6807c93b3011c0228e7a92e725cc80d49cb818a0bc459c451d8a3a03124b9cf1505be3f121f5c97307d61004806499f829e3bb24b9d02507de3fea4b5c06f00da0d7c68b4969930a260c4f6807c92c701340298756929f0fc47c049358c9a1bac643471b84d6120c3dc89350e361c7c845945e926b120c3dc90cf2a4223ec38c907a922b1b5483d49058ebe2c5c998466f909a19ba480c2c50605205608488150f55236e3ba8527119f1eec161875b2499232e160914c9123192c4ec488f976e2f62445cc99298920263aa86748f93524c9e3479d8d9e38aa1aec44706b90dbe161836e891f1ccc24747498f8214cc5e245738a4e4ae2284c5730a111cfe46d87088ae715cca98953c8e470f2c391893c8dc71fc45cb46799942425453c46498d9a0ef42b240c18182253a306d09519b9171e20089fe8917122c9ea42138d8e084a2c3d3510db63b4205dc0d7017515ce5cb893517e5155e39b87a88a231cb439a87a88a132d1c5f983bd1775141e22e90791b3d) (q (ReplayFast.packedGroup 6 0x15f431d86170dc21e2c51989228dc31dac3c583610d221fbc5c18723069114ae2be86390c6218ec6178c7318ba2e1416183831b0e07f42958c6d0de6319c36686e1162209b449546e187564fdc20b89b501624df2295c1fd18e61b842958b108dc31ba432684830daa38c22bec78b0c76488c491452f8dc20edc01f8f3287670e8c99f4331876e4892157c62109061bc405c833104de0f241d98a53114a229c2be80e110fa2344424852f055e3d7c8e381c7049211940a28818826b0b148fe81350ba51fb63bd875f0a620f623edc3cd0c46227a2b9c64d0eea15cc52247d5802a103a398c52d17a10b26164873085770cfc19141118222287a14cc6dd04e60e7c9ec829904c60aea3d6c1772b2a09d613a88e88f47322492f471b99120ca2376c6ed0e351d161d5820687f31b741fc47418e822d7c1c58ad28e830e341c48ae8896b2c8c25a802e8e7b55a45ce838916ad1ce682f90590a963c6a399c38b13891cc611282fe8d530e6c503448d8ea60b0c1c187d1091a252c35492268e5718a43ec47138eea0d72007c00f16d11c160078a988047003c01146c9801e2d52360c00f0d911afe0078904803f003c00f40ad801e02b235bc00f28491abe0078d70857b003c15e46a3801e276a143c00f050d0236007808c8157003c055468b801e24c233dc00f284d19ae0078e348caf003c4d24655801e34ca329c00f13110bd600782f48bbf003c94b45c5801e1cf204dc00f01350afe00782be8b6f003c2db45c3801e2c322d4c00f0d15168e00794c88b33003c3d1458b801e52b22a9c00f1849154600790c08a33003c5654505801e521227ec00f1405135e007940e8207003c08144d3801e506a175c00f05d5133e00791d6898f003c4a644bb801e4cc207fc00f01fd123e00792da88e7003c97c444f801e4aea195c00f065511160078d78887b003c4a14431801e168a20cc00f0b310fe600790ca87bb003c86943d9801e1d121c9c67d065e1eb21bbc7f10bbd0cf6354848c865b003c8c3942685ab23dc5f0429b801e1efc6f74297879e2cb2147c249049e3ec2140c2c50651087e58a8b2720a908661e38550823f047c0b5420d9b3650b2052c0a51cd507de0fb8f2b036e06cc74041f79ed63ea20d1c8791df1068619f81a682df140c43586fb191105963978adc82ab11cc28c410f8c2e27fa085d4b1072502be1f980ae80b71ba402d40c786963c3205fc1531331027e0708f0e810f0fcc19e405d81c607ea021c467089d00ee128810e8023119c2e1400f802200ec021800f00da021c0d0800f8076313405f8043013e059c02e8011001e10a435f86af0bb229b40908199032e4a3462984d702dd02fe021809f02ce017401d8011001e1abc39585d914da04840cc8197251a1f6c62980bf09561a4464a40bf8076003c21486bf0d5e004404f804302ce1764536819709ae0664629872b0fb60484946810b04c62d9c57a8ba12239027e01d85c500ba00ec6268739091e010c007842905022f0202ec05d0086059c01d8011010f17640c18a6c80bb010c01d800f08520a0401d8739091e004432981550086060c01d8e0919f2053c0438ca50022003c01d8e0908da0172043c185008501769cf900f213236646d8824504c60374200829a80870044329808700a2014c5c38043199a291a021c0870022194c33f8011010e2e1c029820d009e01740288043009a003c01c8d1b19b605140d78d7b2891021e01d8011001e10a432b80c7017e027c2d483d915fa05945368087239a176466f810b045605a42a68d451b163f049b88b7282cb058ca2740878076027c063849b017e00443298a6d103e021c01d8011001e29b48e685d90216057467f8d1b0a9a50f421e8e19270a380204fc1a3017e027c0b2803b14da0484626867d03ee314c946816e83ef00ec0c68a6c8347195c32a803b017e027c0b28a6d022e00bc0908c4d0cfa068c0538c5302df195c117872b00761abc3ed869103ee0bda0b2c0110ca6207a04fc0bf018e00ec00786570caa05bc2a18a6d02ca35140438117024200bc03f8219195612ac04f881d10462f2c45788ad109e087c0438011018a17fc3fa81fa843f003c03181450862346c20c909f1c01086632b8655043200ba0b2c011018e00ec0b78a6d216e221c05f81650a4617144dd90971b7e063414b421980761abc39581a3014e1f6c3988dd882df02fc063803b002217448da91cd021605bc7038523212e0fe20b7c011001e12947bb40bf818e00ec10c8a6d02c605bc70b86570caa045c090802f00fe087c01d8657051e08bc9d6827d26fe02fa147c03b001e10a4692828e843f00ec357872b0346029c3ed87311ba105be01d8d3d010e004400780390852194c0b2810b1b324e74687824504c636c49bf8d7702a201240b790b122920a6c87d821f1afe4ada0b7c03b001e118c2358df91c0a4e140b7909f1d32335405d8d12853700ec6bb80491b32003c01c90b1229209f487d9255043d086601d80c70022194c8e6810b02ab207c70b410b8022403a063c03b0022194c39c848f103e031c39c803b091e003c01c86af0ca6385c6a28e0f010e11b42a38153187628b46268c3913a231045e0866b0bf24bf40aa94491026042c30e857f1c02263470c41558cae091410c822b1ac1031e39c803b091e004400784290ca6195414d849b1afe) (ReplayFast.packedGroup 6 0x4323ded29128ad1d8e04792ae8e8f13cc8c6472981f219dc18a830b0e5216541ec40238dba008a399c4a900b1138e3af877d12d1137e26f8ebb205a138481544df89c63acc26f8eb489c7138c6ed47318c1e2732392c6d50e651b862fd92388d5b249c47c88e32b360b8451545b5930a04e42da46ab8da61b943e840038a96000a2dfc5bf1e8518ee09085d08bcf1bf435295968bc7187442245bf8be651a22bec0c505e2016a297c9c90cf513363da8914896304245fb839124390ebe1de87e50d090e9e02d82f10af900fe02d83a305e20314ac38777151e2a6c01f83b5076e2a2c53e83a7077a2a0a1d3c2f1018a1d740398ab4807f0bc406286df15461d743bb87d7007e182c3568ab51a1a2aca1d1c2f1018a1d743bb8171074605f436f803f15662a8c3568d0d1569016e1988c4300b62ea41ed83311886016c5d488e5072f0cc4621805b17522084599805b17520cc4621839527650cc604c8aaf00b605c45d4409986622f645c0805b175205f461c86230132257488b839715fe0e9c603847d1e62178a1d3c05b224e2ea21cbc09912c221d402d8ba902fa30e41988bd916721bbc7a8826b1876192c64393c7180e3a5c5b8409980b62ea40be8c390c460262198cb39079e06b4377805b17520cc40be9587018a356c3b587e112c20e5c57f8c3b167209ac02d8ba902fa30e47a8864b190e557c60343978662016c1cb8ba8866331041988b71145e1fbc1d680c48663016c5d4817d1872188c6208b39079e1bbc3ee833117823ed457f84cd074e085c3ec8c35187a0f441a587d528dd0e9e59c826b0db63d444b08d57187a3d9424e8c1c8663188c59c83cf00b62ea4a4e894b23a651b457f409996720f3c91e87d90ed630f479e80c480b702641d78bd906fe0cc4621852f0dea1efc02d8b7102120d8425883a70f023beca8f8617187219d460386db0b150e9e04c83af074e1f1402d8b71166616be896930123f912c6198951b18850ebe198894118850e9e02d8b71074e0ebc04c833118861f1402d84b116e114be3a88c3a89630b143c186f50f7e04245178b332a3647f44c187e70d1e0d1400a84d7215601f419484af82c6322440b43af81321f141d78b3300b60e9c5b843af80b633845b84331813212bc517805b16e20cc41d6c3a706aa04248fe89831b650cc63ee80990f8a133204ccc4100b61c945b8405b80b60cc46218099155e07f41d68c41075e2ce41ea83cb187654a49ae8afe875b0cc43e284cd01322abc17d805a81330cc462185af186a18a43b9809918820e0c31d40998662310c2d78c350c520f341d68c3d0132179c57f43ad80b614bc4fb8c388133016c65b85f3075a0cc462182d71ea21bcc11f93f7167222144fb955f0a1e1bbc1378099187212c460345af8662310c1e681ad00b60b5c7a885af187a1bcc2df8c412b0e08fc59c86ef04de179c57f83ad196e4fdc44290eb0be6182c2878099180e30e46ad84b08bcf016cac380c50e9630ea2dfc5bf0b5e30f43798331188628a451687c5099a30543478a651876477c60e8aff051228c22dfc5af187a1bcc1988c4300b628bc3b580c5069608fcac3868f132e21ec532946f1882477c6f58b39183a00542cb89e507062bfc31580b91d86039c38345af8662310c3b882c30a5e30e459c85af183a18ac33c45af8662310c1e6805b1ea2425c4fb85f30aca3102297c33118861dc416186230cf22ce2198c94100b72f643dd8f5100b60cc436c8c430a5e2bfc412826d22aa16bcabc8f3d187a193437386df0c161aac603847d187116be02d83311e6514be02d83310a5d016e5ec837b05863d4462087f11666310c94586f50c2e30ec32585bf2a362ce44388aaf0b5e1a1413793c7183a229457f89ad0172234448d86dd1872355c3178c3d00b630d22dfc2c306f642a43428b3886632f64a8d8331018a2abc1df85bf183a179c61c8621090648cc45388070bc617cc61d93d3251e2bfa2f3cbd92a360cc455786e1114a21f406285bf183a2ce469f85e68dc30efc98a85e7a2062bfa2dfc74f058643cc61a876f21e630d43c194bb20fa2ce461c861710890cc655783bf06f60b0c3bb875d0662229c40386e1183a41fc87994bb0c2e30d461c852d0bce16fc23e85f3119a301a370caaf0eba0cc445287bb1ea21b7c60384791e7a30f4a66826f16710cc61df931506622bfa31dc723167118c63bd85a28b5f2f646cb8bd9155e0efc1bf91c50eee43cca5d8c3b186a30e43a8873112963d443e8849d18fd15f694580c48a3b2ea42fb8bae889311244be44318a3a031431c86310c76185c62e857d17e610c4370875d0e8e310c2988ccb0c22462c2d7841b0ec51d1e5c286df1832249c47f915524951b8631d857d08622e1431886390a3a31740628c730dc217cc2fb8c430a62332c3af918b0b5e20f46fd46e198e62fcc1bd8c5d185e1d1c5a344318c7618c431c851d0afa04f45f98c2f18ba03145a3843118e60dfc37087479122319a370c5f30bee32346214431858a0d1408487bd086210642da457d8c6218ec62e8639185e147406286172b0e31cc2be8c430bee25c440389552b0e31cc3a98a41162210461ea834b03fa0eac208457d8a3a14ae8fc80c48a3b14ac30b863b0c725294178878b188630742c6922307aa14740fe955f2a52301c57f89cb07020f2c3a3452b8a56))) (q (ReplayFast.packedGroup 6 0x111c76c80b91371067ea5280b300d6067c0b08522833f1bd4059860f0a3628f4521817302fa44642a887510d9a00844ee82690eee24a40cf843d07760dfc465419f92221dfc029804d009e24a44a081d71442291c4bb89f1088e3b647b181af1f4505862128a3c80df007c059806f02c2067c1aa8373294a28621b9c77f0166143c8778a6909ce121c511435586e643cc1aa4373981643bc51b419f833e0cae19585b914690cae41c8a3507ae52020cfc0b30a1e067c3bf8a2109ce291a0b0c50f00a628748778a790a3616e443d8a47144a139c51c406f803e297c059849b00d6148ca5280210b72176c3bb907f0c2e048c4a0893f00a22a5a010ca7914ae250441c401f8afa02cc0358053009a008494e801f0a4655ec52f840b20fe185c52b957b00a621ec5238a3d142e290c3338396803f4a740108a5f0dbe02cc3df877f0dea4a2c28d861700de0cac058801f04d228840b08a3d122239fc52b839713fa26741c5819103160b9a0b0ca570906291c3038f6511f6421c02d406f8166146c94589290dbe143c245806f06e60e7451e8a212516185c3bf816114ae291c1cb89b30dd2436a1b9c01d0036263a037c48b00da01ac0379589190638ba00fc7bf01664cdc00f402194be546c1d180210166176c30a84b9098a24a4945870510490086059806b003a008430586df0a4643cc73f854106e50e8e029804d0746102c51e43a3816601ac291860914790dce3df875d1046134c494435580d602cc29186db0746295a14ac77f0cfe0a2e3bb84ee84d707f401f419f890e285a059c8490166067c1358a570db21db4140896a84d702cc13589411a2e0d2c53c426ba94a561c2be419f816609aca8a828b06e61f1426d806b009e29e401f819f0b7211240fe81712a7626741cb8a3d13ba185c36a838513890a2ea8a82951f9a0a2c14ad51509b601ac027803f02e607f431f953a84d702cca8a83730f8a29e4a8a805310f6067c52389b301721ed4029804d14be267431583cf0fb21b541358ec51d8e258426e94cc81670a54059835507ae20e22c6c5f90e290d5605983d713fa26cc41f8a430eee01444e385dd2ab22672059c29506aa297c3f889fd1366067c4ce86d50b1a0f544ee83bb016617cc3be80510aca271a2c6c7f113fa013c58c419fa7ee1af436e819e86ab0a543e28a78852b1a5c14a83550e0652942c68a71194e28122c6c8dd0b1a2842381ca6f14161fcc53b43558e06295a14ac3d70d2e0ef434b8a78833f0eaca63829512da0d5485c81fd033e02ca34bca5705031a5c99f405180a2013c140484990922882333c42f00a601442fb89a920c6199c7f4486b84d624d2424c04d00a62dea41fc93f13b920e606287f513f91c0e037877f0d2a1c0a28bc5310a2d209600e801b1a850a061a2828090471ddc9024811949e273a3dbcaa915422a9c79d8aac8597042416583d88ea71d6ca78473d8dea154237cc6ef042d1b86855950686f71cf45e1837b17fd1ae639e8b8c8d6b1e141ec461189a61eaa2dfc5290b6507de0fb85471f3e3b540d78f60880f05441e9c0e1080d0ed6076820287471b7c8ac857c807f0e8c54783b307a64cfcabd8f3d076a0edc30886130c162adc5458a7d00b600fc5518ab305861d6c136881115790f4e1d983bda94a15f21d9c3a3151e0ecc54181ef077a2adc1e986b5153616fc545857d095f04243bb87bf12524a2c1a282c519c247f407f8419065212bc2e945bf95760dfc2be805b0586483c45194f315624a2c3db8c1f0b7e2ad44488ab28d6b07bc1eb81ef076624a42be43d3876615f40f783bb12510ef60f783b30afa1be49038a8307662aec1d18a8f07a62a8c77086d30aca0ef454543d3876635742be43bd83de0ecc2be8109093d07be1d18a8f15062aec1d9805b0afa2af41e581ef15160e0c44488a322aa255c4b286e115460ef46ae8ab6877b0e8c54782c315760ecc02d87530f7619343b887d9126e04dc30b852526922aca0f7c3b30afa25f40f783ad15350ece1d18a8f07662af454183cb157625f43f88a9b210250dc3af86b90cfa32043a28d2287672aec1d98ab50d9a250454d87830dea1efc54183bd1516131c3298533093a47921dec60f0c960e8c547897d258217744528a7d24122aac5258ab30f5a15421d9cabb156a1b341d18a8f12822a6c1bf87bb15462a0c1de826f07662a2c9608565114a17cc6f688d31cba1d7c24f8aab2a062ada1d9c7510f7e131c329853315622acc648870c874705e41d1897d07660e5446b86b504ee458435f8941286d0ece54d83d3076620840f743d3874655dc46943a380b620fc1d18abb12fa15f441c8ab50d9a4a2c30b86f507a62a6c3a988230eee05f44128ab3100e25543e8838907162a2c53e8109125e32c4551483f8afa0ecc55d817d1566016c41f884515463ed453e8d55093a54d2422c6d31bb920fe3e28839157a20fc54d884515160e34a368a7c908b15f43e28839157a20fc54d897d075920fe2be933f158120e655d8395153620e4410857c904b05f48f68ab287a715f41e98e3d2745208e0be8f4288c30bb43578519083d075e0eb8460903f46d400a90aa90330bcc9ad4813809245ba3f3c2dd25d6330232bc16327e6461c18c86568fcb058c33b80f91bfe396c2ca8286812303ac64e84f70db602423ebc0150bb1144e254851329ee) (q (ReplayFast.packedGroup 6 0x2740fe8b1a8823474c5c242e398e614a44a58b852152254444689531426192c366848d095a2bec7da80b1174e13b41718215166e4b042508bd685c73ed45d3947f05c61e3c6188b37258210445eb44ad92a62c447da88b5177512364a9864b185e120c2668b468437310c1bd821a876f184cabd8c6286f717cc2fb8c632af631ca10dcc43006e086c1408c6284372e142ed953523da201c4aa8cf318e61b343e891d307062eec7da8b10813b0dec35c40838bee123201bcc4309de00dc1db8c72806f00dc5c285290bea3eb4217875911f623e44038a1311c6255491b855505c21aaa01bc03709de138c5c28ba30436020c32c821b0eb20edc60d84ad100e255404e44ad843609cc3e1867d02e22a94a6d8c0327ce1a8a10dc5f70a19020e01b8ba30a5213bc5c287590106238447188f512a2086c1db809d1835086e34d85e481071d641db8c1b0d9a020c331890712a202763e8838928da2f32041c5290eb2155417083b7073e176c21f8615208500de27784e3170a1d642ed84f10cb613744a5803718120edc60d8c0f07061f4201bc4dd1296238446384e309e219745c2821b0cb600dc16184ef04fa1d6423e8517188614a42fa9231145613142a784ad01be0b8423a84f5101a2f2c04e80831e9d13d61db8a7489bb310c26e8c188027004c9de44f189e213bc5c2890d09ea48dc62145178bf20e0c35544f5981213d4286c3b7183513d61618383134513c65c284ef09e223d47d68c4289e3176c60483b718361b34607848c89df306402d8b11170a087451344eb8c3a4d32271cc4309c63062273c5a523a5138e856890d09bb23d47d644c58a5217d42178a2b029e153a14ec75f093e117c16782d1053912e629c817b00350c9e1a5877d010a1d7c4e9852f2656260c193404d8faa00543d2804d26aa1c2a25ac36102da2a1c24b40c382da030c24b44b1830a24ea1dbce15076e2f242be449782da2a0454f448ba4ea4c2a1ebc2c5021219dc33d831506010cb643d87790d1e042441e87a90b2e01ec855835915d90aee08487c311ae0f441eb8a1504ee0cb415d439794f60d7462242f185e20e5a098c1450b8204c2243d21316320d2c1e881150faa0a443d7438187021c8a23bd4d10e2d0b2e1ff8ece8037006c1654449803616d2205c01b0e610fe600d84e287af006c25843ad80360eb21d1c01b0f5909d600d827486e7006c25a429980360a621b2c01b10290d7600d86a086b7006c4f2435580361afa044c01b01110d1e00d8938866b006c1a340ab803602aa198c01b14cd0cae00d8db885b3006c70f429d8036338a14ac01b1b650a4600d8c808517006c14842798036262a0e7c01b039d081e00d89a683ef006c55c41eb8036170a0ebc01b1865058600d85528253006c42541238036125a065c01b17ed031e00d8bf4816f006c9f840b380362f6a04cc01b0539024e00d827880fb006c5a5406d80362ca2035c01b1309014e00d8b2280a3006c58b402f803600ba027c01b00f9013600d835a804307dc74c401f8dee1244286401d83663a3a00dc01b146a007c0108a3d0c3614b400e8129148e1b9c3268773016e561c52b804f16320d2c02889dd1a2e271c1ea875522f600fa010c0b7003a561c094801b003e295c51a8a4702e600fc314817d13ba0f343ec895d212601444e38889136500762be802128e602da00dc01d0036007c3ee87c5009a13d453c404d80a6013c00d85b1003e1fbc66587c514920e5c51e8f350a52013401f809300d6257488b9087219e11dc4b18a2080d7007c3ee87c514f204a452380b700da01ac02787d90776031a026c01b016e01340fe81ea803702cc2dd80b7003605840fe81ed003e1f7453c803f025216e452380990ee2032c3168a210c0626ca065c6170c8a28f42438a1722e2290a059c0b702c2007c3ee8053009e0cd453c877b23dd00760b08a56803702dc00f87dd02c229e400d80cb002a081a00dc01f0fba058453c85b9016604a400d851b0c8a3cd40b88a4713661dc451e89dd0796075a00dc01f0fba058400d85b914f1006e059812300d6148c278801b0c720074316818107f202dc1ca87c302c2007c3ee8e9f1686464c08482c70832475453c41d79442007ca9085290661067e30791be82c302dc3d88f388253014c43d412380d61bdc29140b793fa007c05b87f114ad02de00f8281194d01be0c594c680a31df4028401f803e01bc52f85bb024604a40b080b682471e0428b40b78efe291c32694a514ae02cc51a8775016e121c3588a17007e56a430e88fb11f2284c51a852d14ae1ee42ed8a4302461d44a3f8379126e085416082d92ae6271a0b0c5bb0cfa1e4414580c4816f1dfc52387750a1e28842418619016e0d72094c77f0b7602cc03594a50dea05842918a3d122205f42a8930704d2291c52b8a21146a27744e382c307060da4452891b148a02de33e829480df007c0378a5f033e52943bf85430166143c0358053009a25bc5238a3d14ae102c48881730f9e148c5108a35007e126c0be86e9088e1dd431385fd13ba290c01089030eee24a421e83bb05820d9445288a311a2246c47384eb025229142c780b70d02049c409419f8bb6067ca528a9c833f1dfc52380b30a1e43bc52b832b09ce121c510406f803e01bc52f94a500a601343bf819f14d228fc205891102e618145118a371302) (ReplayFast.packedGroup 6 0x1934325831306360c846d181010a8600ec0ab85191b7a11b421a88b9116222cc48488bd109e04ac6eb80070f0a0f64298867b128e06b46e0844d0b02374c0e981e71a5232fc06a8994800f018c6e483131b4604042a1864b0c9e0c6c1908c7b007614646de846d086a22e4484812b1bae22cc42788bb0072055c18e8dbb00c2353412880071a520fa468780d100ce07c402581b903ba37042d58dd2800f01840cd81971b9e324c00380d11a1d00ee080831d1b760c4c6d180631b92018467481a70076225448e812b1bae55346a682df13d23602095c64d0c961e5c12c84750d1100ee67485431b46192c417885b0076054a080c31d1b760c4c6d180631b920184326864b0202375c3cb825908ea1a2448f889d06760f9c6c041138c9e192c2a5843482030c746dd83131b460c8418d8c7b0ca2192c0808d8107ce044c1ec82870f0a37fc6a68ce908fe0b7c6f4889482270c8418d8c7b0e5a04ac1058d810202097c1898da3049a37140728112849b268469480e10227044c20f8dbc82573604080825f063a36ec1898da300c63724030864f0c9a15fc2d38dc10096119c22688c3117a226c4f482d71bfe33a401a812b1a1634a44d08dc484171f4c6e0411380c63724233804b00c2193c326864b00724f3c0338899118a22ec22684350b7a152c19c8ce905ae37fa080c57d0626368c105872d06421eac031c063022604046b583131b46069c1288153860e3532080c113020231ec1258247049a054c6d18d4d1bae1e242ca859f0616166417a4153849609346d192851bad044e080815d0ba6194432681131ad608ec43788c50c9e15fc2cd813d0b3e374c6e0943908a2371426d84e521f232fa089c1131a52045418e8dbb0626368c18d810100c6054c67441f58a9a07260c48dce82a716540ae8c7b1b020f9c0a98dd708e617620a9c03502ba10440a988c301a2226c027847f04b635320a9c59f1b82012c030841108d2512a089c31d1b76018c18981a71b46040467483e902a6044c2cd8dd3037230ac4268851117a44f423f8d4d08220722089c3e902ba077408985d483bb06b4917415381c23602089c78b112d04060318ce918f61944326854302a634a408085670ab6177c35b8da3034e36ec10583e91b060b7c6a68113047612b46b581c9aa9a375a089c865109a07746e981b903e904060a98d290a86018c67486510c9a192c6de8101062607246b583370476219c41788b32556115c07a84d91b8104066de81010226054c694854300c633a4328864d0c96368c10584810e4e1cbc2418d6b064a08ec43388b308ae37042cf8eaa89070c741838dbb1a9a0fa470e44819b7a040410581531a52150c63d86510c9a1adc6dd83e909420574030864b10ce2194459889308ae0cec6e0878b0b3e175a105cc7b049609446b58d4d06360c8435a41018202165409f81c91b46082c12a8d8084171654080813f0392156439a87430e5a054c694854300c633a401a80610c9e192c1058435116622ec41b92ab000a076440680d5197d082e23784631bae37042838673090907260d681531a52150c0318ce90ca2193c326864b061e0c4c6dd8d6b066e08ec4338869105e22cc41492ab086a002402f81d927f632fa089c54300c633a403086510c9e193432582d7034e0c4c6b58113105a20cc43288b70476019421a415398f6054c329811482a7150c0318ce900c231ec328864b0906375c6c081c91176054c6de85670ab6082c2ef86b71a9a2b8c6d18dbb05be088c90689e88393120c6eb854300c633a463d864b106e218c08a8595039236f42b3820b0bbe353401d8da2839303f40e484d91b8204542bf864f0c9a054c2318480890712342a184ad1b7a054c45888bd090512b663d86510c9a159c2ad85df1b460964250c23b1ad60c6c19083d8891b150c0318ce918f6192c433886f105e216c45988c502a636f42b3855b0bbe368c01d8d4d0416375c241c1150823193c326857f0b3e3704234844c84174e3c98c8263005a082c05b938108710cde1248d8082a70574327864b086a378422b846f1b8a37046eb80f10b3e07dc8d3406380c6054c04dc1831a51018e0318da302ba31ec122824b04a235ac6a6832101361abc027855d0b2a42aa0a9c0631b4603e40308c7b0ca2193c326864b02a637fc2a1856b0aba15a435b8dbd1b760fa404d8d6b0476219c43288b3109a10d422b805f1b8207c40d684d881370c6c190809a82a7057463d86510c9a054c432823b1ad60c8414381210b2a174a0a9c06305ae368c0308893066e05461ff8d8080c731ec394830f06160c4c18a813d0136497c31d406198f61944326806100c634a40a5815302a205146748dc91b46341c1858313062a026c6b5885906f50ede326864b0d0d0dee328864b06f5018e0318dc9029e0e421bdc2d705e60dea031c063076e341a1e4c19719250ede0a18391830633a21bdc2231a99018e0e480fd00c601840a08c7b0ca2193c326933b09b2396c2bf85951b820a1c22688c310da08ec6b583130636368c04d814d19d10aee1c882ba85c71de43478efe84371e1c16883d883fb1fe428a40d98a924ab2005c04704a20b7c6a48017254620cc00580d8813b0f24241862109661c7c38887190e423fda01bc037093a00dc1db803718860dec10d82e319e631cc36687d106f210445888fb50162))))) (q (q (q (ReplayFast.packedGroup 6 0x194432780bc80cf371423880071a0e038c0338ce90136374c2c181b301c1026e01a80391b7a001c68381011926026c07085851b8204442a1854924e6132c6e74111800e4bec68340e1800e341c49280e11085026e0038d07035a06bc0ad8cbf118a499c04d84ff1b8104060038d07006a040408881af197e02fc0704111800e341c07b8035008e0184328864f03e6213422187fb124a020405f8cbe8203018442b815b03e50386030823c80cf37142388067031e373c6c0818b192600cc25488df02b502fe01c8dbd000e341c2bf858527a23702033c0671b89026e327864d0b0a1132033c0e308e2019c04d80bf007236f40038d070b0a02869378dc0813700fc0f685bb007236f40038d070a8615b4623857f0b0a02246e0863d2319019e0718471000e341c6e98583017d00e601c8dc90c96193c050846d086a151c6e7812b031e33a201cc0a10c9e192c0338ce9007234a404d81f50869026e04d8dc5007234a40b380f1009e09140338ce908de118c0898dd71b82219c1ae880510b6368c0808d4c8073026c6e280390177001c05d8d068073019c6748039000e341c02380610c9604446d181691aea36043c587a501c2375c237868c8223019c67480071a0e04446e7854d250d04460a8864f0c9602840c98c930222126c219846f1bae036c0338ce9000e341c07b806126660aa416b82df04fa4c646a6411181b6026c6e280071a0e019c67480f7007204442318dc1193a360465f83ff08563da2088c0071a0e011c03082cb1b01026e327864b014211ac21984a71926019c6748de10a9a064c6e74067807204446eb846f013634a40038d07008e0184326864b1b02095c0708067123e1a1a04dc64b0c9e02840888dd708de10cc0cb8c930956026a088c163014200e4327864b022210d42a181a51b8a36040e88da303a634a407881cc83a7001c683804700c20f4a0e8c1a51b8a193c32580a1022210cc0b187a504f24edc0778dcf0956324a0d2c64b0c9e02840888433094e129464981a51b9d07360fb85d88223058c328864b00ca017c23584631b8a37046c080a31a52044c0788867100a216c6a6822105060f22051c0071a0e028c05dc1af036632fc2ce8dd28147028c65f8d4101d6368c0a988650cdd028e0b18d81000e341c05181cf1a1e368c05d8d6a8147194432680ef1926028c6b582a1022208e2051c51f0481028601c80071a0e22e4458886d1a62028469480a300ca11b4235846f08c637246e28dd71b8236040e68ce902a603ac0778cbf192606bc50f942b0542136c1208d6a839b110c0038d07008e194432780f7039a1fec0d681af00fe25ec65f41538ca219340b18d0f047635aa051c0a11a520744674815303a233a401c88bb014234a40ad80a31b9222cc42780071a0e011c0308067048a360412a8257049e368c6eb8d4d0f4a0bcc9cb83e314fd066e327864d0335074601c88bb014234a40ad88b10886073600393bf1a0d066e270844a82b7001c683804700c206c46dd8d8101c2019c12a82491b460c346b540a3814234a445d8837000e341c0518ce901ee152c955415381b603e60c58c928147028469488af120622cc476884f00c2028c0c7818b1b9e324c25580db03f617fc3fa8cbc8147151c0c78dce8143028c0508dc90a960e42050c8b910da044c457881d117622c401c80071a0e011c03086510c9e03e46e2815301a203a407680671b0232fc649833704aa093c05080811ad6368c6a6827d0ff6206407b8ce882a703e46e28167117221b408988b1117a00e40038d070c9e19340a98dc128ba112c6e984db09c207349228cbe82a722ec0038d07008e0184576824500ce03946c040f982ce22e443681130146150c45888bd1212193432580f1009e176469782450f1615fc3448f731bae03e46e041138c9a11b4235846f08c637246e28dd71b82059c07880f99a1e20146b58ea71a99028e45d8837000e341c0c192ad19d1026e0cd8dce80c703bc027403b80c20742003c0071ad60cdc6c0809b00760984328864d000e35ac11d8865109a028c6748035061e36ec02480631b9201846858dc5134220d469480ef01d60fb46498cbf036a30fa01dc6510c9a001c6b5823b10ce216c01d8dbd0136056c0318dc90c963534300827d01f211c423a8dc51bae09946c08d8f0506324a07cc6510c9a001c6b5823b0c96026c051886f123e21b46748035007636f40ad804900c63724030880f01a20a2c6eb87910d11028e01d8dbd01360c5418580071ad631ec328864d0c9603e428c8dff24d60b5c6a6824724fd00ee0038d6b014633a419b803a8147018c6e4846d000e35ac328864d022622e443683370475026e0038d6b00c63724328864d1b46092c11d88671166026c67480a31b7a04ae23681128147368c0038d6b04961944326823b10ce216c04d8ce9020235340d380631b9221bc48f812b1bae20bc5e5806126324e3c13e802d087610e42a1849b01620434649800901450406328864b05be088a04dc0631b92368c328864d000e35ac125823b10de247c0958dd710ca213463d803b1b7a03546ff85610ae21adc6dd809b00c20fa44778d8081ab32bc23082630efa511201dc6510c9a001c6b5823b10ce22cc432804900c63724030864f0c9600e42368801086a151c6e7819b034a34a406d8c92800f018c6e48c7b0c9e) (ReplayFast.packedGroup 6 0x148404040a7ab3e10fa051c7dd0185026e0ed8656810303b42c3407f8b9e013a033cb01066501960c78088804b4d5c01240618162102a02fc5c90f7e1fb4494830902c901763bd8a6a80b3040c0c04043889e10ea01dc5971a5d00e62d084ce8027012c2338406801b34bc0b387d6800f00ec01c80bb1a5202f40068dc900be33a40328dcf0a9200ec01c80bb1a5203c4021805d000e341c07b8059008e0184328864f0c9a0364009882d00fe020445e8cbf12f602fc0644065807600e405d81891a51010e0d68039800e341c02f8ce901ee00346e4805d11e220ec01c8dbd0076193403284db0086370420d84f31ba6028c64984c315ae064c8de40658c9e19440038d0700be33a407b8059008e1ff4417800d1b9200e46de803b1a8e324c06c80811b9e32fc25f9486801b017c01d809b001a019465f8067007236f46d294868137003403280e0801b00ec0328cbf001a37040038d0700be33a4327864d09b613e46e9858908a223144218925035a3a72032c00d1b82019c64980071a0e017c67480f700b200ec02386510c9e1934069808110061ff443688bf014e136c04d80e3089602ec6eb80651a5208ec0b380f11a1e35aa053c64f0ca2001c683805f19d203dc02c804700ce324c04087fd10764efc01d80071a0e016402f8ce901ee019c64980470c9e194404087ff103a02ec6948bd5281900360338c93000e341c02f8ce901ee016401d80391b7a011c328864f083650246e980a308b215fc0068cbf010206f48be400d814e00e46de841b00ce324c01d94091ba6028c22c857f01d6148c24d800d035a43e2053c06701b6324a006c0071a0e0184096800d11b234a2051c0071a0e017c67480f700b200ec02384db09ee32fc0698081037a026a033c0071a0e017c67480f7007236f401d8061098603bc05185431a8e136c68f80a7021a019c4168dd7117a0354071c64f0c9a11a422540d5a5123702051c0391b7a296c01d4067807600e46de808b04fa03bc02f8ce9000e341c63d89131a9a019c42f8833002e0b7c6d180a182d209e2033c05f19d219443258601252a35ac5778da280bf00e46de803b00ce15a402f8a5b1925017e6c080e3007236f403385690076001c683805f1bae11a46e0841b24e6502424d8dd301422f2c0c1884f001a34a2050c03b28aa1d8c65f405f8142019c0b186510c96017c41580a3009e054c13188671a9a216c4fa405f81c6017c05080391b7a019c2b480590076001c68380470ca2193c436886102a603c40758d29197e02ec04080d5109a028c41487ff01ea526c1bd8da307fe29fa051c06701c6017c050803b01e234a40518dc1017603ac65f80391b7a31eca158a1f09ca0a8c1508dd31b7635ac65684d50b260c5c23940d5807600e46de80a100ce21b40a980eb197e0204430856900b2001c683804718f6194432787fb01ea526c1bd80d481c702840338059007236f401d80071a0e011c030864f0c9a038c45e88651b020374407890901ce375c0a980f11a52028c6e081010899039e05083b681c7028402c80071a0e011c030880101b703746c040a1807236f403385691b0209541278da3130e3532033cdc900ba00ec0038d070316324c0c18d290176036c098405d8afe00ec01c8dbd000e341c2c185851ba61d1c6e04059806a00cc07c8ce88077371402c8d2901c600e46de80071a0e0184327805d01ce374c01d8ce901ee4bbc0f98543109a22f46a580a08077371402c8d2901ce374c0338c93007236f401d8dc9000e341c0c78dcf1a6a04062bf8cac81cf04040f0803f00bb0164694803b1b9200e46de80071a0e1c6434f87110e3e06c40d98d8100ba373c2b184050afa016c073878b0a9e2154470893312b21f843fb40e780b234a403091dc80bb016469480071a0e360401d8dc9007236f40d98dd31216019c6498dc500c212a402e8ce90ad203eca4d91dd021200ec6e480391b7a15a40b18dc500b234a40718c7b109e214c5e588c11b5605546a68dd705da1abc20c8a8480bb01646948c931b8a12a407180071a0e0184202805d109e214c5e5882f11823d9c6d5801702aa09f46a682d72632375a033c101011e039c9728dc500b234a401c8dbd0202062c67480071a0e03dc07192ef0a86019c0504101997e040467480071a0e03dc02c8d29197e06bc6e280e3007236f4030851525de21342a188bd014211940cd410180b234a40038d07035e3714030818b031e324c6e781fd28ad019e6e280591a52018428a884d117a193c326846500ce112a05fc4db08a23702033c4db256d016605e803b1b9200e46de80590ac6373c2a180071a0e060c67480f71b8a01843de806680b300ec6e480590afe34ba02cc0071a0e00e46de818319d2371402c80bf0141038646c8cbe817f193c32681f880b306246e78059000e341c6e981bd00cf072c65f4059807637246e2864f0c9a34bc0c285971926370406f84a908ca01642268cbf117a236446a94228077001c68380671a5200ec07b83908077019c69481011b8a11c40038d07008e194432780bf022232fc01d88eb01c21fea088cdc500ce34a40c18ce900c2061446c8c9309b6072406f84710a92144a080c03500660f2467440bf80ce34a46e280bf197e06246e78061030633a42a487bd017902fe0038d070b0602fc6e940e1810202f60c28c928137)) (q (ReplayFast.packedGroup 6 0x30e15f83d681230dfc061406f807201bc079807714f603bc04880e3023d024604d9341012103ce04d857d058e00e438580f7013603cc01c870b27ee1bcc34a40f3807201bc49f82c70e1603dc53d8df30d66042408086f30cd21c24044804f0db6064c07a80f3021a0c14a4880fe821b00e416381090f86157c1ec86710ec2077a080c039013613a207fc2a70af103de03c80ff073101be03780f681ff013c0e78baa81ef03dc04d82c700721c2c3e18301060a0e640b4804f259e4d1486e40f781360b1c07b93ab060103de0b185d8813747f401c8a7b1be61c2c3e187a5140e046c14c809b06ad03d62f481710c8500e607b9341007203d207cc7c301d6035207bc171057500e63c187c302120b1c1ec8039012645ca01cc0390af903d601c892281df37cc1878157140d00e601c80ad86b2046c503403980722b6405640e7a0ae40541f9902e815b00e416381090f8602b43bd807d0c620f6429d83470f8605e490b848f03ee147c24c40ad868a02b49458039140e039c078806481cf00e40fb87ae815b013c16381090f86147c06d85ed07b202b43bb82ff0c8e078c38782770455036e31f839d125102b616381090f860f640568777188a078c323403980de44b4163806f060205a41828261009e147c07780f118b205c408487c30bb2175c20c803901b63ebc0ea817d2a6a50dc7968d69051a0a14548406f82c601bc09085d881b7036c2ec406f81ce09cc03740e782e21f0c09087e506ad038e1a08343009d038601f888f018a0384a8d8bf281c3529493b40db8a62171206cc17b0eee10f43178e5d0539035e14b8bfc817f07040df8e82817b05b425a8a92815741840de8eca815331a47df82e1203902960c281d4812f415c79082dd205d013607b804c812b39ac6ca8e6903660292048c2f101890136455838e80870b3c1ec403b87de253a018c2c30ea500a6483888d24321e4c25140218fd618f4aa3400d8212134c0d3400b803e0eec0068487075a0bec01080291282561c01f8691170a2c745a8800b002a2dd430686f8803f008417d834b082a01341938d2e801b0bec010808506961df4ac380310cfa1c2c9f38eff0a2200fc0058015001a174c00f815d0f661bcc43d8d572aca02449f284f32a3a3dd45e08e98803f0d2c3be80310cfa3bfc02d83ad090e0bec01080292b0e1a4401f80bd27ce1c2c4a08d2f0ba642ac03d815d13c608c4194824327ba00b421d845d1dfa00ec0218bb915be2ecc00f88410db62e7a021c15d1b521e2c0218ac5167e2d0459d82890e55010e49e86ef003e45549f289650eae085c30b87d9189500ee5dd8c5118ee31b446d8b468063121c0149587007600c46328bb9141a2c3a01dc2fb007e0084042834b0d1e1ecc11f86f310f60b8c38582952aca024440f800d0a46142c2798d9c8063008417d848706961df401882911dfe0034005403180622c9459f8a0d158900c620b8015128200c4907915512ca00fc01d86f9169100ee5818a0d189100c64a08bb5007e2b7c5d98bbb175a4864018895a804f11e4389402186961ebc148841706f210541dd82fb1282121c3a286930cfa47c4a3b946f075a1df4ac3805b0076010c5c28b5117062dfc013826f093a1b6c4eb8021017e191c3048d5102720cc2021c05b00862c246338bb318ca3184303856501061dc42fd80bf0702569c608404380b6192c0218adf16162c3c58887710c0e159446785451c55010e02d804124322ee45da8bbb121a0d342738959173e1474ad387d880772c9459f8ac500822c72013cb6716fa0d345c140218696007ca3b800b090e0bec0108a8928ea04e409d8aed0566116c21080272a3a0602010c34b003e47c4a3b8029075a08c400584872b0e0bec4a0803b00ee0acc010922f054a090c0d4402182f64d24067843f245e06541d9805b1602008201dc34b0f5e47c4a3b8165082a002c243958700520bec042894103ee03540c8818d032a05ac729831d0266016c21d845d065600ec14f82a50f1a02ac5e0816120d21bfc4088ac68077048c109951c803f00a41d682310696105400584872b0e0bec3be808512820f8c3c585bb002a00ec02180770282173c0b180d5032206545f38dfd01ae394c21d845d1b5202541948243054a2bdc00f852303de35a473c825518520cec25b90d0812b021416782d1017a04a4063867d012a025c0548161091e2f044088e990f6d035e04286430d9217b40bd8c45042211ca06ac0cd0dee1112021c1911282121c17d8015009e0acc323834b0efa174c77f875f010a06348a7819501e6390c37f858a8077057407f8d8c80530eac005c48706961df41d680852b0e1e2c20b82910e16311434c93e71dfe02f4288800b00521a4489586a326f900a6a6386908017105c0c48295048a105c69793e70e16103c1ea83e300523a7414a841727ce31142078185298e03540c183d5054a37c4117804304ce4f5418e8bc1200e3c5c80e8e571eaa3f1c0a68283001500a62bf85f129b2060c0e5818527fe00eca0689d9093600a406ac0d501ae514a06acea901ba3882014c4bd00523c247a29021202e050c4544029897a051c19d90f51126225401484431796368409792811c59034e7f1900305423afa064c53f084d030e369847d0b1902fe5828baf16ee010462a40bd8e5e155a001c14f000502ee3e084b88103) (q (ReplayFast.packedGroup 6 0x12428084d90096015c1bc819505460e7c51d81d3133627ec6aa805b259602bc9f58a5c815f1fc40e94057811e03f40ec935706e602ba025c0fd0cee06349ab83728093015400180fd11e639dc024804b1fda0c4c4d5805700a64d5c10482a31fa20634025902b1e3a1aa416f89c080af012c02a81d900923fb4809800311e60c4c4d580051cee140c35e86fb277632240b78e6311ae3f441418990800b01540ec8e9c800705f424880c3215e015402b8049009634acacc818f032600141898fed1e0a391427b859f24e63fbc0018ff0800b02ec24880c300aa53647bc81d9000a50ec719840d13aa25d41e68a0e8177030c248805529b23de400280490096416c7f3903d0b5a114c18980bb081a088a061c05503b20154057d22f00ee2172001c0031fd500160be805503ca02bc33b8049063a3c141878fdf000a015c07b80c31fca0a8411183e325d103de02a81e5015e0c7c24887c12a3a1cb433d807710ba0152057c49100aa0c3c8578049063203dc18e856f1fbe3c147ed800500923de40578fe4854b08340e742a3872a39da150cf0505ba3f92054c0a9200e3c5c6da901c853f002c8d340cb81964c9214ec3c102910a56078829485334d5c0bc835481bb0fc406e429781ba0fc414b80dd07de3dea14bc3e501bb037414b83fd1ffd08be03783e3045e06ca14bc40501bb3df41fd8f8880030374142803300010a5607484c08523401c200901c851b171c7c284051ff101960c180648483251412084488517548c4b08ca0847f08fc06240ab81563d6a143c24b03b90a067b6906103623eaa12fc1b303b616fc0cb41438fe2001ca8d8b10800f050c003825e827704ec037805b15be0efc4eb86070679097e09d806f0f06016c78f86170c0e220c4e28af5093a2be211cc00702871fc45884007807e01bc09d8007050e1fd458180c50c3a4a2c3208b090ea21c3424e8af482772c1409d800782fa19846379515158a198456f826f007e0eec3c1806f07c62be405c86f10dea01a456a816d0c0e2c2496085650586001c45285f3075e284c4db813108022bd421e956504be0d3c198413b82e62c12052c039225a0d14ab887c3057a063c0c5823880df0a040a1813b07160de43f8806f014a2c42140c143071208363f88b84828704ec1bc93b2800320340a1885b000104ee3f8820d06fe2eea09ac2bf026a04ea061c7c1142a030a106c38b06fe2b7c1408a95041a15f4144d28b065a12ba106c20d050f017c330420d952a04cc3304051824214d429b820d00a10a063fa927d018909e60be81668493092415c426784420312132c3d5074a0cfcab34263809e27e2130c3cf0daa1f3c376425f9d6249145ac425b8a5a52da0fcc1f9171e077212cc6d50ec9095e1cd806e84a31d543a88b52849f1f34062409b8736026a126d28b14c5092e5f58b6109ce2baa0b2c1650365091e5e38c190fe20682102c17d044504ae3be812a80c724ec1028ed700c500760de801c8117062c0458574848b30bc0cd87f1179d08fe5c287ef039d08f6361815484770bbc9e64239883e1342117c37f02c904be0978966843304bc10c422b825e0b52113c12f069108960978af0844704bc54b4221825e377a10bc12f1b7d084e0978f22842304bc774420b825e206a103c12f19a107f6097820683f704bc58f41f9825e54da0fac12f05ed07ce0978bc083e304bc97e41ef825e317a0f6c12f18c9079e0978a0883c704bc59741e1825e2db20eec12f17e1076e0978c5a83a704bc52a41d1825e29420e7c12f170507360978bf8839704bc63541c9825e31ca0d9c12f1771069e0978c4e834b04bc5cd41a1825e305a0cdc12f1859065e0978b44832304bc5f04181825e2ffa0b6c12f077105ae0978b7882d304bc5b14167825e18520a4c12f161d050e06e8ca88207412c82884a91ca902360468f5302863c52046c149133d01b6173805a809f04cc036808d009e04bc0d08922809f0894027806d0d7a023417986770646040c03790b907c1040e0cb94c6809f023411381030342059c0af804f27ed059e081833f011a105a081c06d025e04cc49140998f0e069c33b83e121cd0236097806d02662dba036c7bf0212131ca6b83b10f06089403681030dba026429f8df080db1bd43df86dd00da0232099c345026604840b382f90b5d059e1a283b1195d05960978b0f06fa2fc2054c0a905b5038e0d584c901c505863be89ed03ee04aa0aec12f18e6056e0978629189d055e097869082ab04bc491415395a21a120a8c37d04da452a0a6c6d710d500ee01d86ba825701ac77f40bd82ba04aa051c0a30179051e3cf84d682670ec40d340698f06277ca8d87bf0212131c162834523fa04cc24f80690aba1c6c181413b8efa1f0408482bf0a5e4c0a099c1092a36127c25741318f06277c78f94690bce1d44366872f059e0c2424f87a908be02cc2f7867d265a0322097c281077904b609e8ce6825304a42db404382f617b4021827a82571df433d40698efa0c3c29780690d6d048e0ef8d68823f1df4308411b879a0dba089c76f0a5a52fc275410d8ede0432088ccf706d104363a782c30bc5040680c84e1202d03fe09091d1054e15d2027c0f1009d03de3c485a281eb3d0407a81c103723a2207aceaf036a3e02079ceb9205e06f47a340ef82d21e942eb4065831a0192071c0fb05d5) (ReplayFast.packedGroup 6 0x9e2b98ba4804b002437a951f0ba231bc8558523004a1a3c385402580121bd4a8f90ab0ba231bc291843f0f7e117c04c870b0d4a11cc16780b280131e0c37a81b900563c7c3178635001218140be817702f6009439e80d9020a25040b681ab00f209ec167820f06524f7c01340799c9a009e0458a7a804b18140048f1f0c6600ac05f8025004e55646a38ede804f06e40be80bf0852009410280270dea277c8ef83bb0cfa031403c81cf03da06840d9879d032d01e659087f5172e2d845958e2b17d5009e0dc86f51e3e00ac00485ef0c6a009436e817702f60f7413486330c0a05f431780bf231a10a430b8921087a21ec9fb91df0f4a0b04287867d12520eec1028605004e0d9c45280c700f1009e5cf8ba5175a009c5da40c79426246c04681450eb2533c0d0408d98c231245228c2680f32d445be8b61039e1f1c14640258dea06e401580090c0a3c7c05f8635007e18cc3178533011a06ac5a19267087201e403b948f245e2504102818f018e24843d28024818f19ac012cb59004a2d82046c1b902fa023205fcf1f0c6600ac30285750c5e14cc2bd875f001206e4967852325a205f439f86dd168602364a0816c80133c7c31a862f00561814004894112423adc017d30d030e0202004c6f50fd23c7c31a81b90dea1024317817d02f60454004873d020a3a92004c1871e3e18bc08a81850c6623640be8635037210240158605234e176c067820103fe148caac870b2632343c0ab808d017e00bc00480c6819f18142ed8adb09160814046802f237a00b411680c70252002480c40c792e6040c5b340098252393c78480df001100ae0c181b9084a18140b9811d007e05ec0c68941040a034c063862f27d2033c30280d3018e17bc317811d27d206e40c18425031a2504102817b02e6062c01f81170a6606ec8a7802a837715ac2b482d90bae127c22f402b92821efc0158129070e06ec184866b282e14649eb870a83771d7c08f4129865e1e54acf80c481a71bd44a0951f0251033e06780d2825306e410285330c0a060c0c681730cee06ec016817b031600fc08e8425037a04a40df8459282e175c2498b59070e2f7c5f68bcf018a111c3ca9046837f1bd438595650872221c062821f0cd64f5a094c02d025106f60b98425229d06ee2f78f1e837314cc26341b5880a0e820d8d0790a061d9ca054181a5121d8208cc6170f1a4acc580401d83020072004c549095204642fe80091062240a00ec01d1cfa06dc7944101807e1e3432180ef83620cca05bc35b27e502a6054946d02a902a6139839f22e5021e0cb80b903350206385879b0f3e1a3c349878b01de19f43598a7b2a0e34bc0c180b7010206242a1850722fe554c17e8441010e4a2c4948641077605f421e8205062e02fc05480f7159e06d40808e470e6640020dacae516c212a412e410188020ac40808b3481530a4405440878a86191c5808e430e0e0a7480a902f20ae021c7904067835a2c043238067036326c450d4067835a191c033406182ee01820a5c14b039d06be5888b070291068e28f8311066a01ac83e815483270a9c0b340d3949a3a1c0c940bfa006034c70d8a73157d02ae05580bf1dca06ec7b64193a67a3c9a0c7d5650e16477c38e4181803a06e40e08e7482df002c6ab8bec82d7002c5ef414b841a2d820a3c6c10c8905162db8605026104461d8912c820b0e8c2a840fd8da6330a07dc7f1168d03de0a4823915d503ae3a0816a81af06b48048f3f1d2a06f410180e91d51032e3cd81468193187c47e4091877e0242061c5cd089102ee36281ce803b06fc00e405187620142057c29f0dc102b61cd80ac81470f3c37c4099892a0322047d0bb06ce1a742e540838fbe0772038c6db0d1501861d5806080af01bc11b404d868a0262025c7bb0a5a0442024d00329aa4022019c04900663b0c0da903c80933e2474681c11f21011e3868883186d00ce0dc8e24805f40744bf9050805724b47c64017802e3cb2012c5eb070e0d4416f8de7035e3a8200bce7905ba0252002cc23174a020c5b5400384be066a000c0011bc61f0c0154001a776001448b807900ee03ac01f914f0826000499280250d7a015a000cdb7011e075414b935706c2000c00b82d7021237cc16386bd0d8e015c281804700020bcc0d18033068a032c06b804900962cc40c08be30daa05f40ba823b17d200bc2f985e108aa106c47d8bfb00e221ac5e6404b879e1fbc0f1404995860f3c57940339cbe3e5c8068f5d02960a140264001808e0b5c14b83050e0e03ec5618af3005e0dcc1e793e308362b9c72f900d20ba3d747e79059024e0a3c2358000802f36dc04781d5052e4d5c114835f0e0e4c941aa8ac315e62b3435e92a5079e015c68281a2800b00fc002802b002e104c024402ba29e36dc20980a2802f4c0c48b80791d3a453c04793bb201a397c82e8033002e5634695857c802f3e5c7ae814502120b5c01580fb020a086c0f581a325c6117400b8fe720b609244194049800a088c023cf57207a06c47c84005a29e217473b829700ee48bc15f943b0826088c24b903c8007015400181d9229d000e0018055016a076473b88f3000a0eec187836d01820f4402389f312ea079c0e38847222e53b44f79571138201244c88fb513d617e4859404983ce0e34404849d13d50016002805503b2000c07e808f1cee)))) (q (q (ReplayFast.packedGroup 6 0x85c14e82b10421003601780410a36147c006806b00ee01fc2e9816306da2d0a03fc02f0082147c3af898300fd01de01780412516146c03b4041805e01ac028928b093a02643c6803b0082398403bc16703261d7c0214041a4aa130201dc6f7251221ec0d8400d805e4c3401d8643015e3adc3af800d16f61174211829a807700bc14a9506805f01ac0b8807701b600bc0ef836d0f861d7c05e803f0076095c0fc8f2c80774c34040402f80ee036c0b887c30ebe02f401f803b005e007201dc17100ee1f0c3af80bd01b60934035919f11b243e48f4870b0076010433e8217050d01de0b88097125242ac05793f300ed025e0b8807b215602dc0b8803f01b602bc85580cd06da3cb412b817529360934945806b02460fec94d8b2b002e05a45b28acd01d609845ad4077819a0402036cbf303ba2f7c5b08c7117c901ae139839f22fe02a40ba86dd0f8601dc0b882cd10423ed406a80ef01fe038c0f9827900d6025ca8380c306b61a4c2888d850a4601b2061c03f0d9204fc74c40978dba45fc0779477018604643648065012e40bc41383f716b901ae0548273073e45fc03540c38f5e07dc09c80c30482279c27d86a281c7038c36e80a904e60e7c8bf817101de3ed441087c303e609e40a3905681ff1b740548fb504e60e7c8bf843f01df05840fe812a81c705c47da8099007e02a441080e318ba18740778845039103be62885a900b5038e01f862317ca1fc401340df9a56066a06cc1cf19a606ca069c15b007d033e02b8bba8197338433e948d23e9031e04e8b2a817f2d842fc8755101203f430b894b11ea42a444583bb1b6d02ee30e8bde816716a410c40a78c5a34aa050c0ff024253bc1a294911201026604c83e3048e0264a8d800e8133028404c8c18814325045e3409983421f74123808d80162c1a045c173007d020e132826280f31f240514077813602a203ac3ab082d01b6239870a80a350c41ed8642809f0d14162813305920d4c4f0404389760f82020c03f003a12748a74031845e2bac0ee8385172d00b646b839507a2103c1cb8412804f07bc0e440238a923b22009c0132091006e162804f076255ca007c01b001d00863078c8a801f006437e92290366003c00c802707c61e0ca5d90f30dfa48a401083bb20fa185c3df803f018a076c0d381970a5a04340e784c7032e09bc0118165196a12740d0402380460142013c00f0af9006600780c50fea009c0048019007e076c0cd84c70a4a16cc0cb4027801200fc00c87bb06c2003c1f180c50446006c0ed81cf03360744a8b82c30e9e228c453880702260abc0cb40198032006e0078660803324fc0d9400f801e0024945864112520eec30b803f00d2208402f801b0032066c12f805a80331b9403780090dea016c00c805704261f2c6118b7718aa1bc405c82c3258217741d788a30276100444691df05ca19f42a68e2a80374a2c30b8009036601bc5d98baf00b61e645d2400f80124a2c03488210c2e003c0d98251093a006c5cf40259f960fe200dc06f0cea2eba007c82100d224a41dd928b0c2e002401f83e30446003c7e583f900b6006424e81f28033006c01282c31b862cf432481da801f0f8c111892907764a2c31b861700121ddc01f816d093a00640f9800f0036009405780410286052200cc03f0ebe03dc00c801b00e6009658e81cf24562dda00dcb3f03da48ac62a4019817601cc0fa400f8012059c0f9800f080a401a007c00902ce07cc7c7400d8d1e21ec279870a8013250401385ed098e00242be8929001a009c3f1817d044618d42f6800f0036061c2f481850c5e045400481830bde00643df87af004a123c6e681a8804b2c4c053806c80371efc1fa92490cd624a438587a109a500360078027030e061436e81830bda1bd43df91df001a2b82007c17d004e17a42f785ed0c6618bc00c80090dea1efc0bd802506f2063402189290eee0eec00d816d0dba477c0078d570d2609a41388243023e1cbc3d08329024a00b45cb836711461eec3c5805b049e05ac0188bec805b009c2f48019001200b4201805b080a3c1a016c6f5004e1b7400782690c663bcc31a8929077600fc30b81c300ea211c8498367164a02e45d24025801215f40048019004e18bc31a85e902fa1bd43df8777004a1ebc0c780e2804b05f43df80090032009c31786330bda17bc2f4817b0eee006c03b86f50d261a3c3d0845f004a10fc21d873d005a090c03c81ab016209ea03ccdff03510096111805b02f605dc04c82e71bfe062c0128af7091e01e203bc929004e17b400c87bf023d006e084832d06ca006c3d3845f00ee109c198843e80f34fdc0b68b590105010e004857c8057043c1d4401d803a03ba013c009074d009613a8ea480331bd40129565004a1cf400486f52a3e17443bb892925161efc3cf801906e217b41ec401980121bd4a8f85d100f62504ac590ab2a0e009494587bf019602843cf81f702c61a3c33e8c6f12521cf48cf82690db600fc1dd86170eee0a2411186090d4a010c239827d0162435c16092a715c200ac03c8027120e441c04581b30f76023400c84030369006643b88a1080200640f0408d82d207343a98190811731bc37a951f02620232013c68f0cfa24a41dd88a306ce06cc5da82510f6a009c5d640798012016a015cb250f760dac451805b16822ceca79875303f5) (q (ReplayFast.packedGroup 6 0x1fc45ef811b0a7a2d8400e8ff480570014007805b0ebe1e3401f81c918ba2fcc5dd806f077e024404780990be61b6c04280ef0efa14849978058801f001401f800f039231740678bf2801f00fc007803b12920ddc00ec1330061003e002878d007e076c0d381b3043200d408d81cb039e14f402683791fe9000e002803f018a003c02d801d0056076c0ee8027005e00d40e58a65000500d60d981dd078e14a437387db0ee21f6404c916901922574018819b222e48242f98cb2805f0014015802703b600fc035809b029207740e78035039629940cd81ed0c9600ba01ac14903ba0f1c3ec896110ea065c9e381ec805700fc015803b00d607e401a403b807e088c01ac377129100ae01f809b12920ddc2fb86230fe20de45cb83cd17d6527448680ca803b001402d877b007e072462e8bf300ae01bc5dd87c300d6001c36a81c5185e006c08482c700fa141442280988037001400cc03718cd003e002803f018a1d7c2988ccb0b520064111800f1776072462e8b8517e60b0ca8b8755114a228c8aa8a13111a255c07e80990c1e4b1c8c58c67020e10a4366865f07260b9200cc531033e001409081110141003e002803f0b521d7c1118019001e02cc0ed81b3004e3fd48aa8965107a1f640e54019800a052a007c75f001e17cc8c58429007e16a43f88b9717d60f3416189790f8d003e01f85a91292188c3f88b97079a023a004c7f1036500160028009018a250400e40099282546c007857f0012006caa4400f803243cc00c87810f16003cad2823c801f00ac00c8005001e073c3c0853109fa042400481db036600fc0cd86f50f7e065c04e86cb0b1500ae4a0878b00321e043fa802b007e0014298800f00122d845f284fd172e43cc5e78035018d00ae0d695a501c1006601581a6801f0064007802b8fea25045ef400f80322504015800e806b1b345f5402b87061e043c58009047a1fd401589df007e2f9431083bb011e1f2c063400f928224fc007402b8fea2202007cb970d86003a00cc1a721e600644a081dc803b017c00e4005800a15f44a0801d0056077400cc6c3003100be3688765032d0016004857d251624a44a0801d0c2e0eec361800500d601a4007822317ca04bc0478b96800b15f44a0801d0d8600fc015892900b60024303806907b6003c1118005038a2f92015d28b0c6e0072010c02100161742010c02102e61744010849d03e6059c04c81ad215601ec3c5929b087e07b421790272022027c0eb8f9c8043008424e80988043126c2e8843f03da00ac00e803f03da057424d843f085e05f4010402b8ba202bc94d81b303ba10bc00e803f077e00bc201802a805f00fc1df801d07c2408a015c3e11f2500860b381f30c8641a200ec929003700241ed83df001e006c94580690c82127404c801d17ca077411180be803b4a2c30b8069001206945ca8b4f17262e64128870d044a1ab40128b9080370f7c00783db0012031401f83bb172e15f45f281dd16562f7c05d826f021a2d8400d80312456096c10b849d179d004e01f80db25161e34009801d249203b40748115031240547338ee50156061c82b842d061a3fca009c0f10025007606d928b0f16007410180d101d201943c6818920ea3c84817901520e63b9401a814f04aa11c402290f4803b036c945878d0f1605040ac815f00aa062483a8f21205e4054839803501ca11c4614401783e61b6c24440138002003492487af001a0004924820325161e343e1806b09160624009801702be02b437f931928ee0fac2bb81f1030e1c1c1ba8070802f061c073401380d60004006928b0f1a080c0c490f902be05640568141249200fc009867d0d1e08aca3b8577025e092a009c78b00d64c142bb812f015603cc7b68f2104a60db43f39056801b0004006801d25161e340108e710076005c02080130a4212fc21b8089005e0db4719812e80270074945878d001a00040108e710082463402d82450076005c33b906d005624642a4802f25161e3433b8919006a0004836806b032a34dc05284df03f2004c0244041801a016c00e928b00020084738803b002e19dc3c6803f00d60104017867723fa07e40ca8cec808317cc097821301120f0c1b687388077003400e800125160084738914e805f022401f836d229e11ea010c78d00b600fc04c816703e602241bc839b00da0a943ad836d20c20f1c62e8047039100764108642802f4a2c01f8001003a0db40328f2d00d644b40fc400d80021d7c00680db25160084021928b054e005a010c0210ebe12ea010c00d01b64a2c3af803f0f861cd48a7852f00cd00360008821001a008415380650ae900863af80650af100360108001001a2084321802f00ca1d7c9638577008205e401d40418d8e060201dc03b23b605d439b805317de1d8201dc27705a6476a017c0930e760ad2010c0011042190c3af80430042064c00bc36d01110036410800d0f1a190c28d851f0a8600fc000878b005e00ec6b481a306da019473c8017018236d404a403b861e0582017c78d0c8600fc03580f500820a640ca847a801b147c07c87010255000603587c3005e0034494817100ee1d7c05e86430f1a01440808e9d093a495404c803b1cc20654000407782e202bc0b8800d005e4fcc01f89290c861e3424e827903e60a02006c171001901469868eb708390036028800c8083) (ReplayFast.packedGroup 6 0xe0028003001e0d840048001001615f4062908102ae004416181af0052228c8d84011800a0004005857d210208fa001c0110002000c04140118002000c008800b011606b400992cf234e0cd403a401180220002009c005000605dc302800107560224032933b030a44bc96584b1136a38fa001c1730002000c008c00b0af9000e00191f90001000e00280a7007e003c00480c5057e000c0088b851622552c3a54011818a2c1c01f83cd0012073c3a581488007031400780090c96000403080990d9e00443b580130336000c23c828b032d004e5838011800a0024367803f001e1eec32581c9185e2e1423c8383168e09bc3a686f12201003e0068005000200b4133400d80160002004c001001600146338b0703d9001e00280270cf1000e0028617007e009c31580de800300140aa80050006001c5b0800f00021f040be82bd07c214cc09a4007800a000c5958bf3001e00fc0038bdf0146257484983cf03ba00049078682800f000415f800500062fcc595800f007e0f3c0ee800116c200245cb826f111245544b287ef018a001c36e800d179e566484b80990be608d2006c62b0fb205ba003c005000607745958bf316c200245cb82c30446003c1f08755007e0f3c0008aeb02da0a4c2f9909705d22f3a001c00102e600140068003000e1fc46364007800e001436e8d5702a9001e00280070ef20552003c0050002000c00887f102fa2eec0038c670bba2e1408483e1007e0f0c03780130afa21ec4cb868f0f4e49bc6f58d65002a53d2009c7490001004600280fb00050036002800301f600040b9800102fa004400283e10002000c037803f0786004c8a7800d01723af4002803f0006000403783c300260f848a7800d0172005c00d818d003215f402d8015004639ba006c0050019006e00283c31d9602e40064019800a0634000800300de00fc1f083c30026453c00b890f02a9005e0ca85e9031200ca009c00502fa536433683e101ba3e22008c0050002004428483c302fe00fa008c00102e600040be800500221934332800300de00041f087f118a22eec3ba80130afa016c29388cf170a1e8ca7a4013800a1f042998013170a0af43304013800a319c3fa85dd018a0094588401180061fc4002800f007e0f0c3238b010cca00046288c2f088e00440be83e08023117c82d400f82e60002006c7f1185d000e000817d000a003436e81550392065c1e286ef000206cc137800304460364452915510fa25946ab81cb0ee21f640b9803f07c2034c518800f03360ab4a6c866d080a3e22007c087036e53643368f88801b065c0008009036600140a48155001a0b140a585dd03d9003600281c90f8216dc02d81ed0bba073c15e82bf19c247f429281a7004219f434785bb033618940e5400982fa0002001c2bf026500060028155000a1e2c000800300120d84284800d03ba2f945f98b2b001e088c5b082c3127a1d54451915512ae259407e80990db605bc326877100261f62006c00500120d8428480030f16000400681db032e004400281c903961dc4326819706c21424002826f03920d84007822301b2052c45182c30e46004e09b8617025a016a007c13d001d004613781db06c21a3c532819b19c207b406c864b114a292c3658d56801b00143f88c5d000a003409e8c67006e003e084834519c201740278356801b10c40964009800a003400780091775003e3c58171000100363c5800f0001000e3c58001001a00143c5800100060d8400880130a121fc40ed81a7040e065c3b9852d19421bbc137872312c2257c4ae81cf10fa239c849836305821df4099834502920aac38b8233016a265c0f48329039604940a685910132111c4df819a80270d8401881330445004600283610a1207745ef8be516561dcc30d86ef0fc22574849888916c2007484981dd0d4e04cc57594c310150036006800f82e22e5a006c0030fe205c40d94003800a003400283610a120014001854303922fcc007814300de31742fb913918a2006c13f8c6d04da252c47a956f12a621f443a86d5035a2d1c158814d0dd611da007c00518ba150c099801880070014001806b1776016c0e48bf300de31740998b85058600946178c670c961b340a98b46801b05c45dd4003800a07245f9814300b605c45dd80050efa319c5a385dd170a04841628345225a205c7b7848480030014062803f00061e34321800f00d600040068a5d0392317452c8bf318a2050c0378011170a1d54386809918ce192c24e8b4704b230ba008c06f0f8600fc062839b015a00e41eb904f1eae414c06b80e508e2049c15b8a8d0e4a45b2006c003018a005c4a480c50006005c007806b007e004c0fc83770fe200140628003001e01ac02d80f70ebe07e40068adb00021f0c321878d16c201b404c860f17d608c410e8fc91faa06640ce8f032596042c32a8fd100223cda009c005002e003c00680010c860e6c056803904060ed4074841d0fe2004c2f982170db64b243844017800a003c006806b0c8600fc0ed81a703ba1dcc29683c7005600bc1cd80ad0072080c1da80e9083a066ca9085f3002d00be01f81a7039e052401781dc805705240ee81a7007e00ac0e7802f832e01e40f6402b868a55c2007c03f001e016c015802f03b6069c0ee81b30432046c0e7853d0266054407b402f805600fc4a486e3079a))) (q (ReplayFast.packedGroup 3 0x484081cf0586000c0ed81c9035a046c00381a70ed614aa007c05b0022003c002800121022e12008c00f000a00440008c5100262c440058005070600040018c5d14b20024366801507760f5401f8227055e159461785f32412082a00ac00500020eac062800927b6103c209822700c609ac10a803c80270e0c16180090d9a016c000821d23f203149af91b0802300141c182c300121d4402d80030c96003c62e8011162209b4025800900021da43b780c50ebe01cc1dd801e802300140018c5d0a5a0004008876f00160312008c00500020eac1c182d70012000c276895114c2082c05894c723523112007c08d0001) (q (ReplayFast.packedGroup 1 0x3406282210002000c0058bb680070014000805b001e072484081cf032e0f2c001803f04d60f540048001082a0d2c062874b2a520522001c005032e) (ReplayFast.packedGroup 0 0x600b40004003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37531 : (runProg 6 (evenMask 217) (s37531,get4 s37531 0) p37531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3927 := (m.poolC true [37] [1, 2] 1 0 (by decide))
  have Z3946 := (m.poolC true [47] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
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
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h77 h78 h87 h88 h91 h100 h112 h114 h120
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37531 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,(R Z7645 u88 88),(R u1 Z4 1)⟩,⟨(R u78 Z798 78),(R Z4448 u114 114),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u64 Z1624 64),(R (R Z5656 u48 48) u112 112),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2379,Z6646,Z2379,Z2379⟩⟩,⟨⟨(R u1 Z176 1),Z3543,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1087,(R Z4924 u87 87),Z1087,Z1087⟩,⟨(R u53 Z1883 53),Z5958,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2669,Z6912,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z428 65),Z3743,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1337,Z5155,Z1337,Z1337⟩,⟨Z2022,Z6174,Z2022,Z2022⟩,⟨(R u120 Z2897 120),Z7091,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u77 Z651 77),Z4116,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1505,(R (R Z5400 u48 48) u112 112),Z1505,Z1505⟩,⟨Z2194,(R Z6453 u88 88),Z2194,Z2194⟩,⟨(R u121 Z3037 121),(R Z7431 u88 88),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3378,Z7695,(R u65 Z27 65)⟩,⟨Z887,(R (R Z4528 u48 48) u112 112),Z887,Z887⟩,⟨(R u65 Z1698 65),Z5723,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2416,Z6721,Z2416,Z2416⟩⟩,⟨⟨Z251,Z3591,Z251,Z251⟩,⟨Z1135,Z4991,Z1135,Z1135⟩,⟨Z1931,Z6010,Z1931,Z1931⟩,⟨(R u53 Z2728 53),Z6949,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z485 78),Z3800,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u91 Z1387 91),(R Z5207 u87 87),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u120 Z2072 120),Z6298,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2927 57),Z7167,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4168 u114 114),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1535,Z5530,Z1535,Z1535⟩,⟨Z2225,(R Z6486 u88 88),Z2225,Z2225⟩,⟨Z3093,Z7468,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3428,Z7743,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z958 91),(R (R (R Z4650 u48 48) u112 112) u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1765,(R (R Z5772 u48 48) u112 112),Z1765,Z1765⟩,⟨(R Z2449 u112 112),Z6801,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z306,Z3647,Z306,Z306⟩,⟨Z1235,(R Z5059 u87 87),Z1235,Z1235⟩,⟨Z1962,Z6062,Z1962,Z1962⟩,⟨(R u117 Z2748 117),Z6996,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z546,Z3859,Z546,Z546⟩,⟨(R u91 Z1422 91),(R (R (R Z5293 u48 48) u87 87) u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2131,Z6338,Z2131,Z2131⟩,⟨(R u121 Z2943 121),(R Z7229 u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z725,Z4263,Z725,Z725⟩,⟨Z1557,Z5579,Z1557,Z1557⟩,⟨(R Z2265 u48 48),Z6541,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7522,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3495,Z7791,(R u4 Z155 4)⟩,⟨(R u68 Z1010 68),(R Z4686 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1817,(R (R (R Z5838 u48 48) u112 112) u114 114),Z1817,Z1817⟩,⟨Z2582,Z6860,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z351 4),Z3707,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1305,Z5113,Z1305,Z1305⟩,⟨Z1984,Z6114,Z1984,Z1984⟩,⟨(R u117 Z2788 117),Z7027,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3884,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R (R Z5345 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2171,Z6394,Z2171,Z2171⟩,⟨(R u121 Z2976 121),Z7269,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u77 Z746 77),(R Z4400 u114 114),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R Z1603 u87 87),Z5623,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R Z2318 u13 13),Z6582,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3237,Z7586,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3339,(R Z7649 u88 88),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4463,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1638,Z5671,Z1638,Z1638⟩,⟨(R u78 Z2383 78),Z6674,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3550,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1098,Z4938,Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z5974,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2690,(R Z6934 u88 88),Z2690,Z2690⟩⟩,⟨⟨Z444,Z3756,Z444,Z444⟩,⟨(R u91 Z1368 91),(R (R (R Z5172 u48 48) u112 112) u114 114),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2027,Z6194,Z2027,Z2027⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),Z7118,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u78 (R u77 Z682 77) 78),Z4127,(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨Z1513,(R Z5407 u114 114),Z1513,Z1513⟩,⟨Z2207,(R Z6460 u88 88),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7444,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,Z7712,(R u65 Z31 65)⟩,⟨Z911,(R (R Z4561 u48 48) u112 112),Z911,Z911⟩,⟨Z1712,(R (R Z5733 u48 48) u112 112),Z1712,Z1712⟩,⟨Z2420,Z6728,Z2420,Z2420⟩⟩,⟨⟨(R u78 Z263 78),Z3596,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1146,Z5004,Z1146,Z1146⟩,⟨Z1939,Z6020,Z1939,Z1939⟩,⟨(R u53 Z2735 53),(R Z6972 u88 88),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z506,Z3806,Z506,Z506⟩,⟨(R u91 Z1391 91),(R Z5234 u87 87),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 Z2089 57),Z6309,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2931 121),Z7193,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4188,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1539,(R (R Z5544 u48 48) u112 112),Z1539,Z1539⟩,⟨Z2232,Z6500,Z2232,Z2232⟩,⟨(R Z3100 u128 128),Z7480,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3465,Z7751,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4661 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,(R (R (R Z5796 u48 48) u112 112) u114 114),Z1787,Z1787⟩,⟨Z2507,(R Z6824 u88 88),Z2507,Z2507⟩⟩,⟨⟨Z329,Z3674,Z329,Z329⟩,⟨(R u121 Z1270 121),(R Z5072 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1966,Z6072,Z1966,Z1966⟩,⟨(R u117 Z2752 117),Z7004,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3868,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1426 91),(R (R Z5302 u87 87) u114 114),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2149,(R Z6354 u88 88),Z2149,Z2149⟩,⟨(R u57 Z2947 57),Z7245,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u77 Z732 77),(R Z4290 u114 114),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1567,(R Z5592 u114 114),Z1567,Z1567⟩,⟨Z2271,Z6549,Z2271,Z2271⟩,⟨(R u64 Z3171 64),Z7528,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3501,Z7812,(R u68 Z159 68)⟩,⟨Z1023,Z4704,Z1023,Z1023⟩,⟨(R u4 Z1828 4),(R (R Z5844 u48 48) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,Z6884,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z365 68),Z3721,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,Z5119,Z1316,Z1316⟩,⟨Z2001,Z6129,Z2001,Z2001⟩,⟨(R u53 Z2818 53),Z7038,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3890,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1472 u13 13),Z5362,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2177,Z6408,Z2177,Z2177⟩,⟨Z2999,Z7280,Z2999,Z2999⟩⟩,⟨⟨Z750,Z4422,Z750,Z750⟩,⟨Z1612,Z5631,Z1612,Z1612⟩,⟨(R u77 Z2325 77),Z6610,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨(R Z3259 u128 128),Z7608,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R Z7663 u88 88),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z4468,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1655 u128 128),(R (R (R Z5687 u48 48) u112 112) u114 114),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u78 Z2393 78),Z6689,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u65 Z213 65),Z3570,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1119,Z4977,Z1119,Z1119⟩,⟨(R u117 Z1911 117),Z5986,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2699 120),Z6938,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z465 u14 14),Z3780,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u91 Z1374 91),(R (R Z5177 u48 48) u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2051 u48 48) u56 56),Z6214,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u57 Z2916 57),Z7129,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 (R u77 Z686 77) 78),Z4139,(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨Z1527,Z5511,Z1527,Z1527⟩,⟨Z2215,(R Z6468 u88 88),Z2215,Z2215⟩,⟨(R u64 Z3069 64),Z7450,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨Z35,Z3415,Z7728,Z35⟩,⟨(R Z916 u114 114),Z4570,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1734,Z5751,Z1734,Z1734⟩,⟨Z2440,Z6756,Z2440,Z2440⟩⟩,⟨⟨(R u78 Z274 78),Z3632,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1184,(R (R Z5022 u48 48) u112 112),Z1184,Z1184⟩,⟨Z1948,Z6042,Z1948,Z1948⟩,⟨(R u117 Z2739 117),Z6982,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z518 u27 27),Z3830,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1407,(R Z5246 u87 87),Z1407,Z1407⟩,⟨(R u121 Z2112 121),Z6316,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2935 121),Z7200,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z711,(R (R (R Z4226 u48 48) u87 87) u112 112),Z711,Z711⟩,⟨(R u78 Z1543 78),Z5564,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2237,Z6518,Z2237,Z2237⟩,⟨(R Z3104 u128 128),Z7492,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3471,Z7759,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4665 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1791,(R (R Z5801 u48 48) u112 112),Z1791,Z1791⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6839,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z334,Z3684,Z334,Z334⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5078,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1972,Z6082,Z1972,Z1972⟩,⟨(R u53 Z2760 53),Z7011,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3876,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1431,(R (R Z5333 u48 48) u112 112),Z1431,Z1431⟩,⟨Z2159,Z6364,Z2159,Z2159⟩,⟨(R u57 Z2951 57),Z7251,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z737,Z4312,Z737,Z737⟩,⟨(R u91 Z1580 91),Z5603,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6554,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3183,Z7549,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3527,Z7834,(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),Z4728,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),(R (R Z5851 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2647,Z6896,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z378 68),Z3729,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1326,Z5125,Z1326,Z1326⟩,⟨Z2005,Z6142,Z2005,Z2005⟩,⟨(R u53 Z2822 53),Z7068,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 (R u77 Z628 77) 78),Z3971,(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨Z1484,(R (R Z5375 u48 48) u112 112),Z1484,Z1484⟩,⟨Z2182,Z6418,Z2182,Z2182⟩,⟨(R u57 Z3010 57),(R Z7399 u88 88),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z779 u14 14),Z4436,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u64 Z1616 64),(R (R Z5636 u48 48) u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2342,Z6618,Z2342,Z2342⟩,⟨(R u64 Z3268 64),Z7624,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,Z7691,(R u65 Z22 65)⟩,⟨Z877,Z4508,Z877,Z877⟩,⟨(R u1 Z1663 1),(R (R Z5692 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2412,Z6702,Z2412,Z2412⟩⟩,⟨⟨Z228,Z3585,Z228,Z228⟩,⟨(R Z1126 u88 88),Z4983,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1919,Z5998,Z1919,Z1919⟩,⟨(R u53 Z2723 53),Z6942,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z476,Z3787,Z476,Z476⟩,⟨(R u91 Z1379 91),Z5192,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6224,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2920 57),Z7134,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4162 u48 48) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1531,(R Z5515 u114 114),Z1531,Z1531⟩,⟨Z2221,(R Z6478 u88 88),Z2221,Z2221⟩,⟨Z3076,Z7461,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3422,Z7736,(R u4 (R u1 Z39 1) 4)⟩,⟨Z940,Z4620,Z940,Z940⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5761 u48 48) u112 112),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2445,Z6790,Z2445,Z2445⟩⟩,⟨⟨Z301,Z3639,Z301,Z301⟩,⟨Z1203,(R (R Z5039 u48 48) u112 112),Z1203,Z1203⟩,⟨Z1952,(R Z6054 u88 88),Z1952,Z1952⟩,⟨(R u117 Z2743 117),Z6988,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3839,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1418 u27 27),(R (R (R Z5270 u48 48) u87 87) u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u121 Z2121 121),Z6326,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),Z7217,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z715,(R Z4248 u87 87),Z715,Z715⟩,⟨Z1548,(R (R Z5570 u48 48) u112 112),Z1548,Z1548⟩,⟨Z2241,Z6526,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7509 u88 88),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3488,Z7773,(R u4 Z147 4)⟩,⟨(R u4 Z990 4),(R (R Z4669 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1813 u100 100),(R (R Z5820 u48 48) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2572,Z6845,Z2572,Z2572⟩⟩,⟨⟨(R u4 Z341 4),Z3691,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1293,Z5086,Z1293,Z1293⟩,⟨Z1976,Z6092,Z1976,Z1976⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7018,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z577 68),Z3880,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1436,Z5340,Z1436,Z1436⟩,⟨Z2163,Z6374,Z2163,Z2163⟩,⟨(R u57 Z2955 57),Z7255,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u77 Z742 77),Z4382,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1589,(R (R Z5610 u48 48) u112 112),Z1589,Z1589⟩,⟨(R (R Z2294 u100 100) u112 112),Z6562,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨(R Z3208 u128 128),(R Z7567 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3538,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),Z4905,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),(R Z5862 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2661,Z6906,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z415 65),Z3737,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,(R (R Z5141 u48 48) u112 112),Z1331,Z1331⟩,⟨Z2012,Z6154,Z2012,Z2012⟩,⟨(R u117 Z2843 117),Z7079,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z4080,(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨Z1500,Z5395,Z1500,Z1500⟩,⟨Z2186,Z6440,Z2186,Z2186⟩,⟨(R u121 Z3027 121),(R Z7423 u88 88),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z4442 u48 48) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1620,Z5645,Z1620,Z1620⟩,⟨Z2356,Z6638,Z2356,Z2356⟩,⟨(R u64 (R (R Z3290 u48 48) u56 56) 64),(R Z7639 u88 88),(R u64 (R (R Z3290 u48 48) u56 56) 64),(R u64 (R (R Z3290 u48 48) u56 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3325,(R Z7646 u88 88),(R u1 Z8 1)⟩,⟨(R Z809 u112 112),Z4458,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u64 Z1625 64),Z5662,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2380,Z6654,Z2380,Z2380⟩⟩,⟨⟨(R u1 Z181 1),Z3546,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1088,(R (R (R Z4930 u48 48) u87 87) u112 112),Z1088,Z1088⟩,⟨(R u53 Z1885 53),Z5962,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2680,Z6913,Z2680,Z2680⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3745,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1338,(R (R Z5158 u48 48) u112 112),Z1338,Z1338⟩,⟨Z2024,Z6178,Z2024,Z2024⟩,⟨(R (R u120 Z2906 120) u128 128),Z7092,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u78 (R u77 Z679 77) 78),Z4118,(R u78 (R u77 Z679 77) 78),(R u78 (R u77 Z679 77) 78)⟩,⟨Z1507,(R (R Z5401 u48 48) u112 112),Z1507,Z1507⟩,⟨Z2196,(R Z6454 u88 88),Z2196,Z2196⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7434,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3380,Z7697,(R u65 Z28 65)⟩,⟨Z888,Z4548,Z888,Z888⟩,⟨(R u65 Z1700 65),(R (R Z5725 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2417,Z6723,Z2417,Z2417⟩⟩,⟨⟨(R Z253 u14 14),Z3593,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1137,(R (R Z4995 u48 48) u112 112),Z1137,Z1137⟩,⟨Z1933,Z6012,Z1933,Z1933⟩,⟨(R u53 Z2729 53),Z6954,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z490,Z3801,Z490,Z490⟩,⟨(R u91 Z1388 91),(R Z5222 u87 87),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6302 u88 88),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z2928 57),(R Z7190 u88 88),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4170,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1536 78),Z5531,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2226,Z6493,Z2226,Z2226⟩,⟨Z3094,Z7470,Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z88,Z3430,Z7744,Z88⟩,⟨(R Z966 u87 87),(R (R (R Z4652 u48 48) u112 112) u114 114),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1770,(R (R Z5773 u48 48) u112 112),Z1770,Z1770⟩,⟨(R Z2450 u112 112),Z6803,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨Z316,Z3649,Z316,Z316⟩,⟨(R u57 Z1242 57),(R Z5060 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1963,Z6065,Z1963,Z1963⟩,⟨(R u117 Z2749 117),Z6998,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3860,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1423 91),(R (R (R Z5295 u48 48) u87 87) u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2136,Z6340,Z2136,Z2136⟩,⟨(R u121 Z2944 121),(R Z7235 u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z728 u13 13),Z4264,(R Z728 u13 13),(R Z728 u13 13)⟩,⟨Z1561,Z5586,Z1561,Z1561⟩,⟨Z2266,Z6542,Z2266,Z2266⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7525,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3496,Z7799,(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),(R Z4688 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5840 u48 48) u112 112) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2585,Z6866,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z352 4),Z3710,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1310,Z5114,Z1310,Z1310⟩,⟨Z1986,Z6118,Z1986,Z1986⟩,⟨(R u117 Z2789 117),Z7028,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3885,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1469,Z5350,Z1469,Z1469⟩,⟨Z2173,(R Z6402 u88 88),Z2173,Z2173⟩,⟨(R u121 Z2978 121),Z7274,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u77 Z747 77),Z4414,(R u77 Z747 77),(R u77 Z747 77)⟩,⟨Z1606,Z5624,Z1606,Z1606⟩,⟨(R Z2319 u13 13),Z6592,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3256,Z7591,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3341,(R Z7656 u88 88),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z4464,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1644,(R (R Z5673 u48 48) u112 112),Z1644,Z1644⟩,⟨(R u78 Z2384 78),Z6676,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u65 Z207 65),Z3563,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1100,(R (R Z4945 u48 48) u112 112),Z1100,Z1100⟩,⟨(R u117 Z1905 117),Z5978,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2691 u56 56),Z6935,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R Z461 u14 14),Z3763,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1370 91),(R (R Z5173 u48 48) u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2028,Z6196,Z2028,Z2028⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),Z7122,(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u78 (R u77 Z683 77) 78),Z4128,(R u78 (R u77 Z683 77) 78),(R u78 (R u77 Z683 77) 78)⟩,⟨Z1515,Z5410,Z1515,Z1515⟩,⟨Z2210,(R Z6462 u88 88),Z2210,Z2210⟩,⟨Z3052,Z7447,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,Z7715,(R u65 Z32 65)⟩,⟨(R Z913 u114 114),(R (R Z4562 u48 48) u112 112),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1723,(R (R Z5735 u48 48) u112 112),Z1723,Z1723⟩,⟨Z2421,Z6734,Z2421,Z2421⟩⟩,⟨⟨Z264,Z3601,Z264,Z264⟩,⟨Z1151,(R (R Z5005 u48 48) u112 112),Z1151,Z1151⟩,⟨Z1942,Z6022,Z1942,Z1942⟩,⟨(R u53 Z2736 53),(R Z6973 u88 88),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3808,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1392 91),(R (R (R Z5240 u48 48) u87 87) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2093 57),Z6310,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2932 121),Z7197,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4192 u87 87),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u78 Z1540 78),Z5549,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2233,Z6502,Z2233,Z2233⟩,⟨(R Z3101 u128 128),Z7483,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3467,Z7754,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4662 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,(R (R Z5797 u48 48) u112 112),Z1788,Z1788⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6825 u88 88),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z330 u87 87),Z3675,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 Z1271 121),Z5074,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1968,Z6074,Z1968,Z1968⟩,⟨Z2753,Z7005,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z557 4),Z3873,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1427 91),(R Z5311 u87 87),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2151,Z6358,Z2151,Z2151⟩,⟨(R u57 Z2948 57),Z7248,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u77 Z733 77),(R Z4292 u114 114),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1568,Z5596,Z1568,Z1568⟩,⟨Z2272,Z6550,Z2272,Z2272⟩,⟨(R u64 Z3172 64),Z7531,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3503,Z7819,(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),Z4706,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1831 4),(R (R Z5845 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2635,Z6886,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z367 68),Z3725,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1317,(R (R Z5120 u48 48) u112 112),Z1317,Z1317⟩,⟨Z2002,Z6130,Z2002,Z2002⟩,⟨(R u53 Z2819 53),Z7042,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z595,Z3891,Z595,Z595⟩,⟨(R Z1473 u13 13),(R (R Z5366 u48 48) u112 112),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2178,Z6409,Z2178,Z2178⟩,⟨(R u57 Z3000 57),Z7284,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z756,Z4423,Z756,Z756⟩,⟨(R u64 Z1613 64),(R (R (R Z5632 u48 48) u112 112) u114 114),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u77 Z2330 77),Z6612,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R Z3260 u128 128),Z7609,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,(R Z7670 u88 88),(R u1 Z18 1)⟩,⟨Z859,Z4474,Z859,Z859⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R Z5688 u48 48) u112 112),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u78 Z2394 78),Z6690,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u65 Z214 65),Z3581,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1121,Z4978,Z1121,Z1121⟩,⟨(R u117 Z1913 117),Z5989,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2710 120),Z6939,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R Z466 u14 14),Z3782,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u91 Z1375 91),(R Z5182 u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2052 u48 48),Z6218,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2917 57),Z7131,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 (R u77 Z687 77) 78),Z4140,(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨Z1528,Z5512,Z1528,Z1528⟩,⟨Z2216,(R Z6470 u88 88),Z2216,Z2216⟩,⟨(R u64 Z3070 64),Z7453,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3417,Z7733,(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,Z4586,Z917,Z917⟩,⟨Z1735,Z5752,Z1735,Z1735⟩,⟨Z2441,Z6761,Z2441,Z2441⟩⟩,⟨⟨Z277,Z3633,Z277,Z277⟩,⟨Z1185,(R (R Z5029 u48 48) u112 112),Z1185,Z1185⟩,⟨Z1949,Z6044,Z1949,Z1949⟩,⟨(R u117 Z2740 117),Z6985,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u91 Z522 91),Z3833,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1409,(R (R (R Z5251 u48 48) u87 87) u112 112),Z1409,Z1409⟩,⟨(R u121 Z2115 121),Z6318,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2936 121),Z7204,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z712,(R (R (R Z4228 u48 48) u87 87) u112 112),Z712,Z712⟩,⟨Z1544,(R (R (R Z5566 u48 48) u112 112) u114 114),Z1544,Z1544⟩,⟨Z2238,Z6520,Z2238,Z2238⟩,⟨Z3105,(R Z7502 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3472,Z7760,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4666 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1802,Z5816,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6842,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3686,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),Z5080,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1973,Z6084,Z1973,Z1973⟩,⟨(R u53 Z2761 53),Z7012,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3877,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1432,(R Z5334 u114 114),Z1432,Z1432⟩,⟨Z2160,Z6366,Z2160,Z2160⟩,⟨(R u57 Z2952 57),Z7252,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z738,Z4370,Z738,Z738⟩,⟨Z1583,Z5605,Z1583,Z1583⟩,⟨(R (R Z2290 u100 100) u112 112),Z6557,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨(R Z3205 u128 128),Z7554,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3530,Z7837,(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),Z4730,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),(R (R Z5852 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2649,Z6898,Z2649,Z2649⟩⟩,⟨⟨(R Z384 u88 88),Z3732,(R Z384 u88 88),(R Z384 u88 88)⟩,⟨Z1328,Z5126,Z1328,Z1328⟩,⟨Z2008,Z6146,Z2008,Z2008⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7070 u88 88),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u78 (R u77 Z629 77) 78),Z4060,(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨(R u77 Z1485 77),(R Z5376 u114 114),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2183,Z6426,Z2183,Z2183⟩,⟨(R u57 Z3011 57),Z7400,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4439,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1617,(R (R Z5637 u48 48) u112 112),Z1617,Z1617⟩,⟨Z2348,Z6620,Z2348,Z2348⟩,⟨(R u64 Z3271 64),Z7627,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,Z7692,(R u65 Z24 65)⟩,⟨Z879,Z4510,Z879,Z879⟩,⟨(R u65 Z1689 65),Z5707,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2413,Z6716,Z2413,Z2413⟩⟩,⟨⟨Z244,Z3586,Z244,Z244⟩,⟨Z1127,(R (R Z4984 u48 48) u112 112),Z1127,Z1127⟩,⟨Z1924,Z6000,Z1924,Z1924⟩,⟨(R u53 Z2724 53),Z6943,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3789,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1381 91),(R Z5194 u87 87),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u120 Z2059 120),Z6226,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2921 57),Z7142,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4163 u48 48) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1532 78),Z5519,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2222,(R Z6480 u88 88),Z2222,Z2222⟩,⟨Z3086,Z7462,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3424,Z7737,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z941 u27 27),(R (R Z4623 u48 48) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R (R Z5768 u48 48) u112 112) u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2446,Z6796,Z2446,Z2446⟩⟩,⟨⟨Z302,Z3641,Z302,Z302⟩,⟨(R Z1205 u56 56),(R (R Z5040 u48 48) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1954,Z6058,Z1954,Z1954⟩,⟨(R u117 Z2744 117),Z6989,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3840,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1419 u27 27),(R (R (R Z5278 u48 48) u87 87) u112 112),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R u121 Z2123 121),Z6330,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z7224,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z722,(R Z4250 u87 87),Z722,Z722⟩,⟨Z1553,(R (R Z5571 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2242,Z6533,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7512,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3489,Z7779,(R u4 Z151 4)⟩,⟨(R u68 Z999 68),(R (R Z4670 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1814 u100 100),(R (R Z5821 u48 48) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2573,Z6848,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z345 4),Z3692,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,Z5087,Z1299,Z1299⟩,⟨Z1977,Z6094,Z1977,Z1977⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7019,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z580 68),Z3881,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1438,Z5341,Z1438,Z1438⟩,⟨Z2164,Z6382,Z2164,Z2164⟩,⟨(R u57 Z2956 57),Z7261,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u77 Z743 77),(R (R Z4394 u48 48) u112 112),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u91 Z1592 91),Z5615,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2295,Z6570,Z2295,Z2295⟩,⟨Z3209,(R Z7575 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3539,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1070 u87 87),Z4907,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u53 Z1877 53),Z5914,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2665,Z6907,Z2665,Z2665⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3738,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1334,Z5147,Z1334,Z1334⟩,⟨Z2014,Z6158,Z2014,Z2014⟩,⟨(R u117 Z2844 117),Z7086,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z4092,(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨Z1501,Z5396,Z1501,Z1501⟩,⟨Z2187,Z6442,Z2187,Z2187⟩,⟨(R u121 Z3028 121),(R Z7424 u88 88),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z4443 u48 48) u112 112),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u64 Z1621 64),Z5646,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2365,Z6640,Z2365,Z2365⟩,⟨Z3317,(R Z7640 u88 88),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3331,(R Z7647 u88 88),(R u1 Z9 1)⟩,⟨Z811,Z4460,Z811,Z811⟩,⟨(R u64 Z1626 64),Z5663,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u78 Z2381 78),Z6658,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u1 Z188 1),Z3547,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1090,(R Z4935 u87 87),Z1090,Z1090⟩,⟨(R u53 Z1887 53),Z5970,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2681,Z6914,Z2681,Z2681⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z3746,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1339,(R (R Z5165 u48 48) u112 112),Z1339,Z1339⟩,⟨Z2025,(R Z6186 u88 88),Z2025,Z2025⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z7104,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R Z4122 u87 87),(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨Z1509,(R (R Z5402 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2198,(R Z6456 u88 88),Z2198,Z2198⟩,⟨(R u121 Z3039 121),Z7440,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,Z7702,(R u65 Z29 65)⟩,⟨Z895,Z4552,Z895,Z895⟩,⟨(R u65 Z1703 65),Z5730,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2418,Z6726,Z2418,Z2418⟩⟩,⟨⟨(R Z254 u14 14),Z3594,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1139,Z5001,Z1139,Z1139⟩,⟨Z1935,Z6014,Z1935,Z1935⟩,⟨(R u53 Z2731 53),Z6956,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z493,Z3803,Z493,Z493⟩,⟨(R u91 Z1389 91),(R (R (R Z5228 u48 48) u87 87) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2083,(R Z6304 u88 88),Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z7191,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4182,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1537,(R (R Z5535 u48 48) u112 112),Z1537,Z1537⟩,⟨Z2228,Z6494,Z2228,Z2228⟩,⟨Z3098,Z7471,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3460,Z7745,(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,(R (R Z4654 u48 48) u112 112),Z970,Z970⟩,⟨Z1773,(R (R Z5789 u48 48) u112 112),Z1773,Z1773⟩,⟨(R Z2451 u112 112),Z6815,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z322,Z3651,Z322,Z322⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5066 u48 48) u87 87) u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1964,Z6068,Z1964,Z1964⟩,⟨(R u117 Z2750 117),Z7002,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3861,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1424 91),(R (R (R Z5296 u48 48) u87 87) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2141,Z6342,Z2141,Z2141⟩,⟨(R u121 Z2945 121),Z7238,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z729 u13 13),(R (R Z4286 u48 48) u112 112),(R Z729 u13 13),(R Z729 u13 13)⟩,⟨Z1562,Z5587,Z1562,Z1562⟩,⟨(R Z2267 u48 48),Z6545,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3158,Z7526,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3498,Z7804,(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),(R Z4690 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1825 4),(R (R (R Z5841 u48 48) u112 112) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,Z6871,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z353 4),Z3713,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1311,Z5115,Z1311,Z1311⟩,⟨Z1995,(R Z6122 u88 88),Z1995,Z1995⟩,⟨Z2806,Z7031,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z589 68),Z3886,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1470 u13 13),Z5351,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2175,(R Z6404 u88 88),Z2175,Z2175⟩,⟨(R u121 Z2979 121),Z7275,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z748,Z4416,Z748,Z748⟩,⟨(R u64 Z1610 64),(R (R Z5625 u48 48) u112 112),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R Z2320 u13 13),Z6602,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3257,Z7594,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3351,(R Z7657 u88 88),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z4466,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1653 u88 88),(R (R Z5680 u48 48) u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2391,Z6678,Z2391,Z2391⟩⟩,⟨⟨(R u65 Z208 65),Z3566,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1101,Z4966,Z1101,Z1101⟩,⟨(R u117 Z1907 117),(R Z5982 u88 88),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2692 u56 56),Z6936,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z462 u14 14),Z3775,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1372 91),(R (R Z5175 u48 48) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2029,Z6202,Z2029,Z2029⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),Z7124,(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u78 (R u77 Z684 77) 78),Z4134,(R u78 (R u77 Z684 77) 78),(R u78 (R u77 Z684 77) 78)⟩,⟨Z1518,Z5417,Z1518,Z1518⟩,⟨Z2212,(R Z6464 u88 88),Z2212,Z2212⟩,⟨(R u64 Z3057 64),Z7448,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3412,Z7720,(R u65 Z33 65)⟩,⟨(R Z914 u114 114),(R (R Z4563 u48 48) u112 112),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1724,(R (R Z5736 u48 48) u112 112),Z1724,Z1724⟩,⟨Z2438,Z6738,Z2438,Z2438⟩⟩,⟨⟨(R u78 Z268 78),Z3613,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1153,(R Z5006 u114 114),Z1153,Z1153⟩,⟨Z1945,Z6030,Z1945,Z1945⟩,⟨(R u117 Z2737 117),(R Z6977 u88 88),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z515,Z3809,Z515,Z515⟩,⟨(R u91 Z1393 91),(R Z5244 u87 87),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2095 57),Z6312,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z7198,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z705,(R Z4202 u87 87),Z705,Z705⟩,⟨Z1541,(R (R Z5552 u48 48) u112 112),Z1541,Z1541⟩,⟨Z2235,Z6506,Z2235,Z2235⟩,⟨Z3102,Z7486,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3469,Z7755,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4663 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,(R (R Z5799 u48 48) u112 112),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6826 u88 88),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z332 u87 87),Z3677,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5075,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z1969,Z6076,Z1969,Z1969⟩,⟨(R u53 Z2758 53),Z7006,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3874,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1429 91),(R Z5312 u87 87),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2154,Z6361,Z2154,Z2154⟩,⟨(R u57 Z2949 57),Z7249,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u77 Z735 77),Z4308,(R u77 Z735 77),(R u77 Z735 77)⟩,⟨Z1569,Z5597,Z1569,Z1569⟩,⟨Z2278,Z6552,Z2278,Z2278⟩,⟨(R u64 Z3173 64),Z7535,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3505,Z7824,(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),Z4722,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1833 4),(R (R Z5846 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,Z6891,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z371 68),Z3726,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1322,(R Z5121 u114 114),Z1322,Z1322⟩,⟨Z2003,Z6138,Z2003,Z2003⟩,⟨(R u53 Z2820 53),Z7043,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 (R u77 Z626 77) 78),Z3927,(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨(R u77 Z1476 77),Z5371,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2180,Z6414,Z2180,Z2180⟩,⟨(R u57 Z3001 57),Z7287,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z758,Z4430,Z758,Z758⟩,⟨Z1614,(R (R Z5633 u48 48) u112 112),Z1614,Z1614⟩,⟨(R u77 Z2334 77),Z6614,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3263,Z7615,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R Z7682 u88 88),(R u65 Z20 65)⟩,⟨Z864,(R (R Z4486 u48 48) u112 112),Z864,Z864⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R Z5690 u48 48) u112 112),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R Z2395 u112 112),Z6692,(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3582,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R Z1124 u88 88),Z4979,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u117 Z1914 117),Z5990,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6940,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u78 Z472 78),Z3783,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1377 91),Z5185,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6220,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2918 57),Z7132,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 (R u77 Z688 77) 78),Z4143,(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,⟨(R u78 Z1529 78),Z5513,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2219,(R Z6474 u88 88),Z2219,Z2219⟩,⟨(R u64 Z3071 64),Z7457,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3418,Z7734,(R u4 (R u1 Z37 1) 4)⟩,⟨Z930,(R (R Z4596 u48 48) u112 112),Z930,Z930⟩,⟨Z1736,(R (R Z5754 u48 48) u112 112),Z1736,Z1736⟩,⟨Z2443,(R Z6781 u88 88),Z2443,Z2443⟩⟩,⟨⟨Z281,Z3635,Z281,Z281⟩,⟨Z1187,(R (R (R Z5036 u48 48) u112 112) u114 114),Z1187,Z1187⟩,⟨Z1950,Z6046,Z1950,Z1950⟩,⟨(R u117 Z2741 117),Z6986,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u91 Z525 91),Z3835,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1410,(R (R (R Z5261 u48 48) u87 87) u112 112),Z1410,Z1410⟩,⟨(R u121 Z2117 121),Z6320,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2937 121),Z7205,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z713,(R Z4236 u87 87),Z713,Z713⟩,⟨(R u78 Z1545 78),(R (R Z5567 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2239,Z6522,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7503 u88 88),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3473,Z7761,(R u4 Z145 4)⟩,⟨(R u4 Z987 4),(R (R Z4667 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1803,(R (R (R Z5817 u48 48) u112 112) u114 114),Z1803,Z1803⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6843,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3689,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R (R Z5081 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1974,Z6086,Z1974,Z1974⟩,⟨(R u53 Z2762 53),Z7013,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3878,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1433,Z5338,Z1433,Z1433⟩,⟨Z2161,Z6370,Z2161,Z2161⟩,⟨(R u57 Z2953 57),Z7253,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z740,Z4371,Z740,Z740⟩,⟨(R u91 Z1585 91),Z5606,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2292 u100 100),Z6558,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R Z3206 u128 128),Z7558,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3531,Z7843,(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),Z4731,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),(R Z5855 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2658,Z6902,Z2658,Z2658⟩⟩,⟨⟨Z387,Z3733,Z387,Z387⟩,⟨Z1329,(R (R Z5131 u48 48) u112 112),Z1329,Z1329⟩,⟨Z2009,Z6150,Z2009,Z2009⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7071,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),Z4071,(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u77 Z1487 77),(R (R Z5383 u48 48) u112 112),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2184,Z6430,Z2184,Z2184⟩,⟨(R u57 Z3013 57),Z7401,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z4440,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1618,(R Z5641 u114 114),Z1618,Z1618⟩,⟨Z2353,Z6622,Z2353,Z2353⟩,⟨(R u64 Z3277 64),(R Z7633 u88 88),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,Z7693,(R u65 Z25 65)⟩,⟨Z882,Z4512,Z882,Z882⟩,⟨(R u65 Z1692 65),(R (R Z5710 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2414,Z6717,Z2414,Z2414⟩⟩,⟨⟨(R Z249 u14 14),Z3587,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1128 u88 88),Z4989,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z1925,Z6002,Z1925,Z1925⟩,⟨(R u53 Z2725 53),Z6944,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z479 78),Z3794,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u91 Z1384 91),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2060,Z6294,Z2060,Z2060⟩,⟨(R u57 Z2922 57),Z7155,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4164 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1533,Z5520,Z1533,Z1533⟩,⟨Z2223,(R Z6482 u88 88),Z2223,Z2223⟩,⟨Z3087,Z7464,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3425,Z7738,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z942 u27 27),(R (R Z4624 u48 48) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1763 u114 114),(R (R Z5769 u48 48) u112 112),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2447,Z6797,Z2447,Z2447⟩⟩,⟨⟨Z303,Z3642,Z303,Z303⟩,⟨(R Z1207 u56 56),(R (R Z5041 u48 48) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z1957,Z6060,Z1957,Z1957⟩,⟨(R u117 Z2745 117),Z6992,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u91 Z538 91),Z3841,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1420,(R (R (R Z5285 u48 48) u87 87) u112 112),Z1420,Z1420⟩,⟨(R u121 Z2125 121),Z6334,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),(R Z7227 u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z723,(R Z4252 u87 87),Z723,Z723⟩,⟨Z1555,(R Z5575 u114 114),Z1555,Z1555⟩,⟨Z2245,Z6537,Z2245,Z2245⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7516,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3491,Z7784,(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R (R Z4671 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1815 u100 100),(R (R Z5822 u48 48) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2576,Z6852,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z346 4),Z3694,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,Z5102,Z1300,Z1300⟩,⟨Z1978,Z6102,Z1978,Z1978⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7023,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z581 68),Z3882,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1439,Z5342,Z1439,Z1439⟩,⟨Z2166,Z6384,Z2166,Z2166⟩,⟨(R u121 Z2973 121),Z7262,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u77 Z744 77),(R (R Z4396 u48 48) u112 112),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨Z1595,Z5616,Z1595,Z1595⟩,⟨Z2306,Z6574,Z2306,Z2306⟩,⟨Z3211,(R Z7576 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3540,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1076,(R (R Z4914 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u53 Z1879 53),Z5954,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2666,Z6908,Z2666,Z2666⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3739,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1335,Z5148,Z1335,Z1335⟩,⟨Z2016,Z6160,Z2016,Z2016⟩,⟨(R u117 Z2846 117),Z7087,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R (R Z4096 u48 48) u112 112),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨Z1502,(R (R (R Z5397 u48 48) u112 112) u114 114),Z1502,Z1502⟩,⟨Z2188,(R Z6450 u88 88),Z2188,Z2188⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7425 u88 88),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u78 Z787 78),(R (R Z4444 u48 48) u112 112),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u64 Z1622 64),Z5651,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6642,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3319,(R Z7641 u88 88),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3337,(R Z7648 u88 88),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),Z4462,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1635,(R (R Z5665 u48 48) u112 112),Z1635,Z1635⟩,⟨Z2382,Z6666,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z202 65),Z3548,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1093,(R Z4936 u87 87),Z1093,Z1093⟩,⟨(R u117 Z1900 117),Z5972,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2689 u56 56),Z6915,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z440,Z3749,Z440,Z440⟩,⟨Z1340,Z5171,Z1340,Z1340⟩,⟨Z2026,Z6193,Z2026,Z2026⟩,⟨(R u120 (R Z2908 u88 88) 120),(R Z7107 u88 88),(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R u78 (R u77 Z681 77) 78),Z4126,(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨Z1511,(R Z5406 u114 114),Z1511,Z1511⟩,⟨Z2199,(R Z6458 u88 88),Z2199,Z2199⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7441,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,Z7708,(R u65 Z30 65)⟩,⟨Z901,Z4558,Z901,Z901⟩,⟨Z1706,(R (R (R Z5732 u48 48) u112 112) u114 114),Z1706,Z1706⟩,⟨Z2419,Z6727,Z2419,Z2419⟩⟩,⟨⟨(R u78 Z262 78),Z3595,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1140,Z5002,Z1140,Z1140⟩,⟨Z1937,Z6018,Z1937,Z1937⟩,⟨(R u53 Z2732 53),(R Z6971 u88 88),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z500,Z3805,Z500,Z500⟩,⟨(R u91 Z1390 91),(R Z5233 u87 87),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u57 Z2086 57),Z6306,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),Z7192,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4186,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u78 Z1538 78),Z5541,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2230,Z6496,Z2230,Z2230⟩,⟨(R Z3099 u128 128),Z7476,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3462,Z7749,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4656 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,Z5794,Z1782,Z1782⟩,⟨(R Z2452 u112 112),(R Z6819 u88 88),(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R Z328 u87 87),Z3671,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1268 121),(R Z5071 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1965,Z6070,Z1965,Z1965⟩,⟨(R u117 Z2751 117),Z7003,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3866,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1425 91),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2147,Z6350,Z2147,Z2147⟩,⟨Z2946,Z7244,Z2946,Z2946⟩⟩,⟨⟨(R Z731 u13 13),(R (R Z4288 u48 48) u112 112),(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1563,(R (R Z5591 u48 48) u112 112),Z1563,Z1563⟩,⟨(R Z2268 u48 48),Z6546,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u64 Z3170 64),Z7527,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3500,Z7805,(R u4 Z158 4)⟩,⟨(R Z1018 u88 88),(R Z4692 u114 114),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u4 Z1827 4),(R (R (R Z5842 u48 48) u112 112) u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,Z6878,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z361 68),Z3719,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1313,Z5118,Z1313,Z1313⟩,⟨Z1998,Z6126,Z1998,Z1998⟩,⟨(R u53 Z2817 53),Z7034,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3887,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1471 u13 13),(R (R Z5356 u48 48) u112 112),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2176,Z6406,Z2176,Z2176⟩,⟨(R u121 Z2982 121),Z7279,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z749,Z4418,Z749,Z749⟩,⟨Z1611,Z5630,Z1611,Z1611⟩,⟨(R Z2321 u13 13),Z6606,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R Z3258 u128 128),Z7602,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R Z7662 u88 88),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4467,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5686,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u78 Z2392 78),Z6682,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3568,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1108,(R (R Z4972 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u117 Z1909 117),(R Z5984 u88 88),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2697 120),Z6937,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z464,Z3778,Z464,Z464⟩,⟨(R u91 Z1373 91),(R (R Z5176 u48 48) u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2030,Z6206,Z2030,Z2030⟩,⟨(R u57 Z2914 57),Z7128,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 (R u77 Z685 77) 78),Z4138,(R u78 (R u77 Z685 77) 78),(R u78 (R u77 Z685 77) 78)⟩,⟨(R Z1521 u14 14),Z5509,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2214,(R Z6466 u88 88),Z2214,Z2214⟩,⟨Z3061,Z7449,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,Z7727,(R u65 Z34 65)⟩,⟨(R Z915 u114 114),(R (R Z4564 u48 48) u112 112),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1729,(R (R Z5737 u48 48) u112 112),Z1729,Z1729⟩,⟨Z2439,Z6754,Z2439,Z2439⟩⟩,⟨⟨(R u78 Z269 78),Z3620,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1155,(R (R Z5014 u48 48) u112 112),Z1155,Z1155⟩,⟨Z1947,Z6034,Z1947,Z1947⟩,⟨(R u117 Z2738 117),(R Z6979 u88 88),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z517 u27 27),Z3823,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1394,(R Z5245 u87 87),Z1394,Z1394⟩,⟨(R u57 Z2102 57),Z6314,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2934 121),Z7199,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z710,(R Z4204 u87 87),Z710,Z710⟩,⟨(R u78 Z1542 78),(R (R Z5559 u48 48) u112 112),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2236,Z6514,Z2236,Z2236⟩,⟨(R Z3103 u128 128),Z7491,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3470,Z7756,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4664 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1790,(R (R Z5800 u48 48) u112 112),Z1790,Z1790⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6829,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z333 u87 87),Z3683,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5076,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z1971,Z6081,Z1971,Z1971⟩,⟨(R u53 Z2759 53),Z7010,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3875,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1430 91),Z5327,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2157,Z6362,Z2157,Z2157⟩,⟨(R u57 Z2950 57),Z7250,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z736,Z4310,Z736,Z736⟩,⟨Z1573,(R (R Z5601 u48 48) u112 112),Z1573,Z1573⟩,⟨Z2284,Z6553,Z2284,Z2284⟩,⟨(R u64 Z3174 64),Z7536,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3506,Z7827,(R u68 Z162 68)⟩,⟨(R u53 Z1038 53),Z4724,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1834 4),(R (R Z5850 u48 48) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2645,Z6892,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z373 68),Z3727,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,Z5122,Z1325,Z1325⟩,⟨Z2004,Z6140,Z2004,Z2004⟩,⟨(R u53 Z2821 53),Z7050,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 (R u77 Z627 77) 78),(R (R Z3946 u48 48) u112 112),(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨(R u77 Z1481 77),Z5372,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2181,Z6416,Z2181,Z2181⟩,⟨(R u57 Z3002 57),Z7290,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z766,Z4431,Z766,Z766⟩,⟨(R u64 Z1615 64),(R (R Z5635 u48 48) u112 112),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u77 Z2336 77),Z6616,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u64 Z3265 64),Z7620,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,Z7690,(R u65 Z21 65)⟩,⟨Z871,(R (R Z4488 u48 48) u112 112),Z871,Z871⟩,⟨(R (R Z1658 u88 88) u128 128),(R (R Z5691 u48 48) u112 112),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2401,Z6694,Z2401,Z2401⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3583,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R Z1125 u88 88),Z4981,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u117 Z1917 117),Z5994,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2722 53),Z6941,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z473 78),Z3786,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u91 Z1378 91),Z5186,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6222,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2919 57),Z7133,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4150,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1530,(R (R Z5514 u48 48) u112 112),Z1530,Z1530⟩,⟨Z2220,(R Z6476 u88 88),Z2220,Z2220⟩,⟨Z3072,Z7458,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3420,Z7735,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z938 u27 27),Z4616,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1743,Z5760,Z1743,Z1743⟩,⟨Z2444,Z6789,Z2444,Z2444⟩⟩,⟨⟨Z290,Z3637,Z290,Z290⟩,⟨Z1193,(R (R Z5037 u48 48) u112 112),Z1193,Z1193⟩,⟨Z1951,Z6052,Z1951,Z1951⟩,⟨(R u117 Z2742 117),Z6987,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z526,Z3837,Z526,Z526⟩,⟨(R Z1415 u27 27),(R Z5267 u87 87),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R u121 Z2119 121),Z6322,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2938 121),Z7212,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z714,(R Z4246 u87 87),Z714,Z714⟩,⟨(R u78 Z1546 78),(R (R Z5569 u48 48) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2240,Z6524,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7507 u88 88),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3475,Z7763,(R u4 Z146 4)⟩,⟨(R u4 Z989 4),(R (R Z4668 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1808,(R (R Z5818 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6844,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3690,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,(R Z5082 u114 114),Z1288,Z1288⟩,⟨Z1975,Z6088,Z1975,Z1975⟩,⟨(R u53 Z2763 53),Z7017,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3879,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1435,Z5339,Z1435,Z1435⟩,⟨Z2162,Z6372,Z2162,Z2162⟩,⟨(R u57 Z2954 57),Z7254,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z741,Z4372,Z741,Z741⟩,⟨(R u91 Z1586 91),Z5607,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2293 u100 100) u112 112),Z6561,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R Z3207 u128 128),Z7562,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3534,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),Z4732,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R Z5856 u114 114),Z1871,Z1871⟩,⟨Z2660,(R Z6905 u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z389 1),Z3735,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1330,Z5137,Z1330,Z1330⟩,⟨Z2010,Z6152,Z2010,Z2010⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7072,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z4072,(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨Z1495,(R (R Z5390 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2185,Z6434,Z2185,Z2185⟩,⟨(R u121 Z3026 121),Z7412,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z4441 u48 48) u112 112),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u64 Z1619 64),(R Z5642 u114 114),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2354,Z6634,Z2354,Z2354⟩,⟨(R u64 (R (R Z3289 u48 48) u56 56) 64),(R Z7638 u88 88),(R u64 (R (R Z3289 u48 48) u56 56) 64),(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,Z7694,(R u65 Z26 65)⟩,⟨Z885,Z4524,Z885,Z885⟩,⟨(R u65 Z1694 65),(R (R Z5718 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2415,(R Z6719 u88 88),Z2415,Z2415⟩⟩,⟨⟨(R Z250 u14 14),Z3589,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1132,Z4990,Z1132,Z1132⟩,⟨Z1929,Z6006,Z1929,Z1929⟩,⟨(R u53 Z2726 53),(R Z6947 u88 88),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z482,Z3799,Z482,Z482⟩,⟨(R u91 Z1386 91),(R Z5206 u87 87),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u120 Z2066 120),Z6296,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2926 57),Z7160,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4167 u114 114),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1534 78),(R (R Z5525 u48 48) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2224,(R Z6484 u88 88),Z2224,Z2224⟩,⟨Z3092,Z7465,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3427,Z7739,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z952 91),Z4644,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5771 u48 48) u112 112),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2448 u112 112),Z6800,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨Z304,Z3644,Z304,Z304⟩,⟨(R Z1208 u56 56),(R Z5057 u87 87),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z1961,Z6061,Z1961,Z1961⟩,⟨(R u117 Z2747 117),Z6995,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z541,Z3854,Z541,Z541⟩,⟨(R u91 Z1421 91),(R (R (R (R Z5292 u48 48) u87 87) u112 112) u114 114),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2126 121),Z6336,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2942 121),(R Z7228 u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z724,Z4258,Z724,Z724⟩,⟨Z1556,(R Z5576 u114 114),Z1556,Z1556⟩,⟨(R Z2264 u48 48),Z6538,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7518,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3493,Z7788,(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R (R Z4672 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1816 u100 100),Z5837,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2581,Z6853,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z347 4),Z3696,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,(R (R Z5108 u48 48) u112 112),Z1302,Z1302⟩,⟨Z1982,Z6110,Z1982,Z1982⟩,⟨(R u117 Z2787 117),Z7024,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3883,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1446,Z5344,Z1446,Z1446⟩,⟨Z2169,Z6386,Z2169,Z2169⟩,⟨(R u121 Z2975 121),Z7266,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u77 Z745 77),(R Z4398 u114 114),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u91 Z1598 91),(R (R Z5618 u48 48) u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2316,Z6581,Z2316,Z2316⟩,⟨(R u64 Z3221 64),Z7585,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨Z175,Z3542,Z175,Z175⟩,⟨Z1082,(R Z4923 u87 87),Z1082,Z1082⟩,⟨(R u53 Z1881 53),Z5956,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2668,Z6910,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z427 65),Z3741,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1336,(R (R Z5150 u48 48) u112 112),Z1336,Z1336⟩,⟨Z2021,Z6162,Z2021,Z2021⟩,⟨(R u120 Z2891 120),Z7089,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u77 Z641 77),Z4104,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1504,(R (R Z5398 u48 48) u112 112),Z1504,Z1504⟩,⟨Z2189,(R Z6452 u88 88),Z2189,Z2189⟩,⟨(R u121 Z3036 121),(R Z7430 u88 88),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z796 78),(R Z4446 u114 114),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1623,Z5652,Z1623,Z1623⟩,⟨(R (R Z2374 u14 14) u48 48),Z6644,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3321,(R Z7643 u88 88),Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37531 ok37531)
