import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s36081 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 1080981567239487574) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819243169) (lf 9372062977818008420398) (lf 12819243169) (lf 12819243169)) (node (lf 827491) (lf 6936714444521079078934) (lf 827491) (lf 827491))) (node (node (lf 1384601) (lf 3285391) (lf 1384601) (lf 1384601)) (node (lf 103915728511141) (lf 131948911968284) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893197963) (lf 9372026965513663807564) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 7969822190140798730272) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715087) (lf 11543830572) (lf 10805715087) (lf 10805715087)) (node (lf 16174686381) (lf 13825065014) (lf 16174686381) (lf 16174686381)) (node (lf 14832836757) (lf 6936723446222775697420) (lf 14832836757) (lf 14832836757)) (node (lf 8523817079) (lf 127554489745446) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 95666437914670) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 7896017206044386557996) (lf 12416622745) (lf 12416622745)) (node (lf 14832722075) (lf 9530114062) (lf 14832722075) (lf 14832722075)) (node (lf 1148553160883421374) (lf 127556100358206) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1138823) (lf 3162431) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 1135039056419192944) (lf 7046897705) (lf 7046897705)) (node (lf 13624729795) (lf 9298086853637220974644) (lf 13624729795) (lf 13624729795)) (node (lf 130857454583974) (lf 7305757412386998288406) (lf 130857454583974) (lf 130857454583974))) (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 1135020364117164060) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 990895278759051324) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 972865486348484640) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403111059) (lf 13825515598) (lf 10403111059) (lf 10403111059)) (node (lf 31339638579237) (lf 139650460008506) (lf 31339638579237) (lf 31339638579237)) (node (lf 65427317923927) (lf 882782498147827724) (lf 65427317923927) (lf 65427317923927)) (node (lf 13872496543863466164280) (lf 108863462883376) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51131384569883) (lf 1135006071070359604) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399648923) (lf 9150503889449974857772) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810637) (lf 84672327663636) (lf 1810637) (lf 1810637)) (node (lf 3260685) (lf 1044953867785797712) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155205) (lf 3211601) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 16107044892) (lf 3959808043) (lf 3959808043)) (node (lf 13893181639) (lf 1080987063388209206) (lf 13893181639) (lf 13893181639)) (node (lf 16712016041) (lf 6936696432321592819738) (lf 16712016041) (lf 16712016041))) (node (node (lf 112709673787531) (lf 95666437472263) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015240155279) (lf 117659287601196) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465358) (lf 6936642381429482881036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057856689) (lf 8560118002699601379364) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 47832447000599) (lf 16912523388) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 123159664394326) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 127552744914956) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 122058139484216) (lf 1024123) (lf 1024123))) (node (node (lf 1297054836503805968) (lf 139646903238710) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 33538661785629) (lf 810743597149618222) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025162959) (lf 792714903646765076) (lf 123710025162959) (lf 123710025162959)) (lf 3211543))) (node (node (node (lf 598033) (lf 3277151) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 837765192095219740) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047159881) (lf 9298167921729048674362) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 10335420442) (lf 1941707) (lf 1941707))) (node (node (lf 783705509597364358) (lf 98965106622492) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11215841098488869093392) (lf 136351119769646) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434513) (lf 6936669403027247153164) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023603) (lf 6936804525309719674918) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 94566926286892) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855654) (lf 138554572243056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384969) (lf 8117315068041846112270) (lf 14564384969) (lf 14564384969)) (node (lf 1139544861982818492) (lf 8117540273311982485564) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 801734203301724323) (lf 1117004866700378188) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1564735) (lf 8265060175009817395246) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 118757188632596) (lf 53332287299617) (lf 53332287299617)) (lf 3260709)))) (node (node (node (node (lf 155655) (lf 3473719) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 123154228609120) (lf 11745419427) (lf 11745419427)) (node (lf 12416589985) (lf 7600896326860307644468) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280644) (lf 7305658333195195957270) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 102261292744732) (lf 130304812916909) (lf 130304812916909)) (node (lf 42336231399437) (lf 1135020364117344334) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484301) (lf 8117414157129253093408) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879587985) (lf 12080685108) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 16107044918) (lf 1466419) (lf 1466419)) (node (lf 14832672917) (lf 7231916387398939181068) (lf 14832672917) (lf 14832672917)) (node (lf 8523800631) (lf 101166881374256) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627475) (lf 1135002772535476270) (lf 12550627475) (lf 12550627475)) (node (lf 16711622809) (lf 9297969755648862617644) (lf 16711622809) (lf 16711622809)) (node (lf 122060556288154) (lf 122055320911886) (lf 122060556288154) (lf 122060556288154)) (node (lf 3514795) (lf 1044942872669454404) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 1144050653720461432) (lf 15637749927) (lf 15637749927)) (node (lf 55530505183301) (lf 9298167918430513791028) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642341) (lf 103364159832086) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994343) (lf 1144037459110920220) (lf 34637904994343) (lf 34637904994343)) (node (lf 990904631520952460) (lf 811088) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1958095) (lf 120957017227296) (lf 1958095) (lf 1958095))) (node (node (lf 1220629) (lf 15033171973) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 13691027532) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641470487) (lf 107761535320076) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775456441) (lf 120958090969136) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537319477261) (lf 113258623778870) (lf 33537319477261) (lf 33537319477261)) (node (lf 855787295844221098) (lf 8265105209906579554348) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16980386013) (lf 720657309608706068) (lf 16980386013) (lf 16980386013)) (node (lf 3211535) (lf 14898937936) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122887) (lf 3162451) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 783720896249823260) (lf 11611234467) (lf 11611234467)) (node (lf 14430101703) (lf 1144046255204073526) (lf 14430101703) (lf 14430101703)) (node (lf 909421) (lf 7010510430214329516058) (lf 909421) (lf 909421))) (node (node (lf 918813498284261508) (lf 229381) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105872015) (lf 136350985551916) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606491791) (lf 8559955859918876213260) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507124990128) (lf 8117423166527531106340) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 84023517546404981246148614) (lf 17046683655) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 138552827412566) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108004270018969750) (lf 81373390077966) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727329235005) (lf 855787288662622268) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1297089471455625232) (lf 102263507681338) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 11658900734476825231388) (lf 1008901980485500974) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 140202699579599) (lf 7010591491709087449108) (lf 140202699579599) (lf 140202699579599)) (lf 3326231))) (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 1008901980485435420) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270277) (lf 9372026955618059157562) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 127553684439066) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 112159112134684) (lf 1187857) (lf 1187857)) (node (lf 11216124826914660876304) (lf 102266661453876) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750395921) (lf 6493974566855176880140) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121131109) (lf 7010609516003201613862) (lf 8121131109) (lf 8121131109))) (node (node (lf 5973155865) (lf 1135001673023848492) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (node (lf 136904298930391) (lf 8117360104038119899150) (lf 136904298930391) (lf 136904298930391)) (node (lf 14093884496544902529118) (lf 122058407919676) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 55528894341157) (lf 1144026464464650316) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216672815) (lf 8265069182209072152622) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944728738600452128) (lf 6125012669280108625942) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3260711)))) (node (node (node (node (lf 548875) (lf 3309881) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 1135030259721961479) (lf 3288670247) (lf 3288670247)) (node (lf 104466222547104) (lf 9371783757939645825076) (lf 104466222547104) (lf 104466222547104)) (node (lf 16577798343) (lf 6936768487716607623190) (lf 16577798343) (lf 16577798343))) (node (node (lf 5033271307) (lf 3424627) (lf 5033271307) (lf 5033271307)) (node (lf 130303739076749) (lf 1144016568389681180) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458639373) (lf 9298240000213807661152) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 8191210140623480274976) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 442375) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 112162668904506) (lf 3959873587) (lf 3959873587)) (node (lf 120960776175764) (lf 6936804511016068513804) (lf 120960776175764) (lf 120960776175764)) (node (lf 16712130775) (lf 8560136023695180660784) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888236557) (lf 918833288956182580) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665770) (lf 1144008871808253996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057741) (lf 7305586274501646270484) (lf 68725987057741) (lf 68725987057741)) (node (lf 3227913) (lf 120959433146436) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 12080021532) (lf 12416589993) (lf 12416589993)) (node (lf 13758931139) (lf 9298276004821570879540) (lf 13758931139) (lf 13758931139)) (node (lf 66527500738601) (lf 108861718052886) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 42333143932939) (lf 3539325) (lf 42333143932939) (lf 42333143932939)) (node (lf 34637770711055) (lf 1135043453861691420) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 639588118269378572) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 91270471270436) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182728842672787832836) (lf 819205) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916265447603) (lf 139651667968076) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804653084887) (lf 972854491232206860) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905641107641) (lf 7231970454783723536440) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129237020685) (lf 123154228576310) (lf 51129237020685) (lf 51129237020685)) (node (lf 855786745484361882) (lf 9298239971626505338924) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690001999) (lf 7010501419716539875348) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326223) (lf 127557845188696) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1171591) (lf 3211609) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 927836086473162780) (lf 12550791339) (lf 12550791339)) (node (lf 5436416071) (lf 7600977394952135344186) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 6936804518712649908250) (lf 909411) (lf 909411))) (node (node (lf 1171471) (lf 94566925828124) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 11677384750) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978770998050958) (lf 6124994649384040972300) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 958547) (lf 120957285662756) (lf 958547) (lf 958547))) (node (node (lf 117657945956486) (lf 810742499852582956) (lf 117657945956486) (lf 117657945956486)) (node (lf 9002857884217955877012) (lf 136354475212896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 82472901722126) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020088513050675216444) (lf 104466221613116) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 123156108083344) (lf 1135009369739460666) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916399665325) (lf 1144009971319881774) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690051153) (lf 8117414150532183326740) (lf 53332690051153) (lf 53332690051153)) (lf 3490077))) (node (node (node (lf 1646727) (lf 3391845) (lf 1646727) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 98959670804508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 9150512914241415659596) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 7969741125347505913888) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957263) (lf 9060515868) (lf 5435957263) (lf 5435957263)) (node (lf 132503030849709) (lf 123157382692916) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553310987325458780586000) (lf 8117288045344570212364) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852564533) (lf 855775194034716710) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877015) (lf 810743599364210734) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136297) (lf 783720899873718316) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711950553) (lf 7010609502809062080526) (lf 16711950553) (lf 16711950553)) (node (lf 115457101795695841518534718) (lf 999903577189777470) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517413499043) (lf 1080977169192976462) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 9298122879135705120814) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179297) (lf 6125039690877872898070) (lf 123710025179297) (lf 123710025179297)) (lf 3457325)))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 136347495727111) (lf 3825541157) (lf 3825541157)) (node (lf 4765294659) (lf 8855355988668131672116) (lf 4765294659) (lf 4765294659)) (node (lf 16040648871) (lf 828744800177422358) (lf 16040648871) (lf 16040648871))) (node (node (lf 9597722763) (lf 3408249) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 1080976068271767580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939107644646129676) (lf 1144046255204073572) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735119) (lf 107762877497376) (lf 8523735119) (lf 8523735119))) (node (node (lf 5570256915) (lf 12482723847) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 12483067962) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 8117414146134136815628) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 882802289357127728) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025429) (lf 98962757812231) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124557991190806554) (lf 9150422824656682041388) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1567305453124812828) (lf 6789095454835348815892) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 3490059) (lf 8191345269503022563398) (lf 3490059) (lf 3490059)))) (node (node (node (lf 106501) (lf 3457357) (lf 106501) (lf 106501)) (node (lf 3154485291) (lf 13825064988) (lf 3154485291) (lf 3154485291)) (node (lf 47834058006599) (lf 1135009369000722486) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712081641) (lf 122055857782806) (lf 16712081641) (lf 16712081641))) (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510375) (lf 11543167020) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232238784527) (lf 6051198665889813790732) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992464) (lf 6936804524210208047140) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925139) (lf 16107233392) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995733) (lf 131955220676686) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415255) (lf 118756651761676) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531563521802424) (lf 107764488110136) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85837127663780156267462668) (lf 131950455947318) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860085) (lf 6862999539014284247086) (lf 68723570860085) (lf 68723570860085)) (node (lf 1576312652513853518) (lf 90169885884436) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3277077))) (node (node (node (lf 139271) (lf 3178845) (lf 139271) (lf 139271)) (node (lf 6862972516324592599178) (lf 1116987273641295900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286981) (lf 8265069188806141919290) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 8117414153830718210074) (lf 811051) (lf 811051))) (node (node (lf 9961593105863934074886) (lf 95666571690012) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8781505959233624260750) (lf 117659421818926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 82472767504396) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 6936768496512700645414) (lf 811059) (lf 811059))) (node (node (lf 2214797335) (lf 837764097751072812) (lf 2214797335) (lf 2214797335)) (node (lf 65425170178103) (lf 16643981412) (lf 65425170178103) (lf 65425170178103)) (node (lf 12691900403601495359512) (lf 720654011073822734) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 139104597410012) (lf 8191246184813662093372) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 11476967587) (lf 1008918475643289676) (lf 11476967587) (lf 11476967587)) (node (lf 16980091061) (lf 837765194913890350) (lf 16980091061) (lf 16980091061)) (node (lf 53332689952801) (lf 104463537258516) (lf 53332689952801) (lf 53332689952801)) (lf 3277089))) (node (node (node (lf 1646725) (lf 3211625) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 98962757812252) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679563) (lf 9298167931624653324364) (lf 1679563) (lf 1679563)) (node (lf 7315693645) (lf 8117360113933724549152) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 138546786828293) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849681) (lf 138550545711156) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839151123) (lf 7231862344203410636812) (lf 5839151123) (lf 5839151123)) (node (lf 2072821) (lf 11140726822) (lf 2072821) (lf 2072821))) (node (node (lf 12416458905) (lf 837765197128482862) (lf 12416458905) (lf 12416458905)) (node (lf 94300641405253634983526424) (lf 810742494550982700) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136904298930377) (lf 8117423154432903200782) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204243271902) (lf 118760007204926) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 810740302977712260) (lf 1135020364855738446) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12819341489) (lf 1116988373153382446) (lf 12819341489) (lf 12819341489)) (node (lf 1013431976714764448) (lf 7969714098252183502870) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3211569))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 155653) (lf 155653)) (node (lf 10846892702916925472774) (lf 1117010364258517078) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12685090993) (lf 9372080992216517935150) (lf 12685090993) (lf 12685090993)) (node (lf 811075) (lf 90170020102166) (lf 811075) (lf 811075))) (node (node (lf 1646745) (lf 3375473) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 136347495350300) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663171) (lf 9298122896727891165262) (lf 1663171) (lf 1663171)) (node (lf 16980517101) (lf 101165807632416) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456911) (lf 11678031918) (lf 11879456911) (lf 11879456911)) (node (lf 16174686377) (lf 14362001462) (lf 16174686377) (lf 16174686377)) (node (lf 16443449541) (lf 7010510422517748121612) (lf 16443449541) (lf 16443449541)) (node (lf 8121147479) (lf 6936804530807277813808) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437539397651) (lf 95666572132398) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622837) (lf 8264952087519248678956) (lf 16711622837) (lf 16711622837)) (node (lf 14966939803) (lf 118756785979406) (lf 14966939803) (lf 14966939803)) (node (lf 3162371) (lf 108864805060676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3244351) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 1144046255673950320) (lf 11342766245) (lf 11342766245)) (node (lf 111063963566275) (lf 9298122882434240004148) (lf 111063963566275) (lf 111063963566275)) (node (lf 135255501095078) (lf 7969840199041750106134) (lf 135255501095078) (lf 135255501095078))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 1008923970718318620) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886822541) (lf 12617277500) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194319) (lf 990879885126402080) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 13825531982) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 113263388508236) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775720983) (lf 7969876222341210996748) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466033208) (lf 1044931877553176624) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18143888187405) (lf 102263507337270) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399583387) (lf 9298077842039919706156) (lf 103916399583387) (lf 103916399583387)) (node (lf 2072797) (lf 6493974571253223391252) (lf 2072797) (lf 2072797)) (node (lf 3293453) (lf 14496235600) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3244369) (lf 1220741) (lf 1220741)) (node (lf 3959775267) (lf 16643981340) (lf 3959775267) (lf 3959775267)) (node (lf 118211393151171) (lf 1135030259721961526) (lf 118211393151171) (lf 118211393151171)) (node (lf 136905372803273) (lf 720660608143589402) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112711552835723) (lf 9060139013) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221903) (lf 123156845821996) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439695047) (lf 7231790286609372577804) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507124990184) (lf 101166076067876) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 47832446984211) (lf 16912449543) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702591025317) (lf 14362116182) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568621101254) (lf 6124985643284297842702) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1040507) (lf 127555697705016) (lf 1040507) (lf 1040507))) (node (node (lf 10625756950164750401552) (lf 918836587491065914) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 68723570810925) (lf 9150395804158429397038) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967038159) (lf 8117360107336654782484) (lf 14967038159) (lf 14967038159)) (lf 3227927))) (node (node (node (lf 598041) (lf 3318163) (lf 598041) (lf 598041)) (node (lf 59927477755949) (lf 918829986595848220) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490512069) (lf 9371954898024021098554) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 118757591285786) (lf 1941675) (lf 1941675))) (node (node (lf 927820697673220230) (lf 8925921308) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 91882494582086001678942224) (lf 138550143057966) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53331750395977) (lf 693631313797922828) (lf 53331750395977) (lf 53331750395977)) (node (lf 16510779570) (lf 828753596270444582) (lf 16510779570) (lf 16510779570))) (node (node (lf 5972893717) (lf 1080958477495304236) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730989123407855638) (lf 139654083887216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885015) (lf 91268994875406) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 8191327249606954909756) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 1135019264605519877) (lf 1351717) (lf 1351717)) (node (lf 34638576148527) (lf 918829988206706734) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944728738600517712) (lf 120956211920916) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309861)))) (node (node (node (node (lf 548871) (lf 3211577) (lf 548871) (lf 548871)) (node (lf 783718705347707014) (lf 123154362826848) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 855787295642878112) (lf 8264979113515059462196) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 107598678076773038304280612) (lf 747680006884605974) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 1080966172666970140) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140421) (lf 9298239990318203011150) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484269) (lf 103364830920736) (lf 16980484269) (lf 16980484269))) (node (node (lf 792721505079378060) (lf 12080701492) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3691421747) (lf 16643981366) (lf 3691421747) (lf 3691421747)) (node (lf 16443482261) (lf 792710505600253964) (lf 16443482261) (lf 16443482261)) (node (lf 7986667575) (lf 7010609521500759752752) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 1144009971790233646) (lf 12550627467) (lf 12550627467)) (node (lf 1116994424494424216) (lf 9371756731943835041836) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14765605018) (lf 127552879132686) (lf 14765605018) (lf 14765605018)) (node (lf 3383707) (lf 13153992772) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 1144052852743716988) (lf 11879653541) (lf 11879653541)) (node (lf 11953832472922519257092) (lf 9371954894725486215220) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454227529) (lf 855766397941694486) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 138546787418140) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 5534662810227242549260) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958063) (lf 122056528871456) (lf 1958063) (lf 1958063))) (node (node (lf 29139004465171) (lf 15033475168) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 131955086458956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 891789697402585100) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775325369) (lf 122057602613296) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51129505521677) (lf 113258757996598) (lf 51129505521677) (lf 51129505521677)) (node (lf 855787295844221082) (lf 9298122878036193493036) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103322218701) (lf 8117288049742616723476) (lf 139103322218701) (lf 139103322218701)) (node (lf 3244303) (lf 15570108496) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3195219) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 94561624227868) (lf 12550774955) (lf 12550774955)) (node (lf 7896134315035445444742) (lf 1135043453861691446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893027) (lf 91269800181786) (lf 893027) (lf 893027))) (node (node (lf 7527046280383705464964) (lf 1089564) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458746023) (lf 138550008840236) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071978770998051014) (lf 81373255860236) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507124957360) (lf 104464611000356) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10256777044238889312262) (lf 17046757502) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002857885867424759972) (lf 139652339056726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553853078) (lf 6051207674188580175886) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68726792364093) (lf 7969849227131725791292) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756950164750401552) (lf 1080966174076698682) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685107381) (lf 1080959575597170734) (lf 12685107381) (lf 12685107381)) (node (lf 1144037465621446862) (lf 101165002326036) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3162395))) (node (node (node (lf 1187975) (lf 3490145) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 95664222879772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 9298276008120105762874) (lf 15638012101) (lf 15638012101)) (node (lf 130857723052202) (lf 738678305187987488) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1140973581) (lf 113258623778844) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526761) (lf 112162266251316) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843418129) (lf 6789122472035066576908) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131061) (lf 846767994779959334) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 1135001673158066220) (lf 10268893333) (lf 10268893333)) (node (lf 31339772813353) (lf 783720896786710572) (lf 31339772813353) (lf 31339772813353)) (node (lf 136903762043081) (lf 96766553096206) (lf 136903762043081) (lf 136903762043081)) (node (lf 14093884496544902529086) (lf 127555966140476) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88253503491431971867082756) (lf 963883578881130574) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1432179320012849198) (lf 927837187461464110) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 12986944727638820388896) (lf 7010456384819777716246) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3309863)))) (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 1144037459580928096) (lf 3825541159) (lf 3825541159)) (node (lf 104465954111648) (lf 7600977391653600460852) (lf 104465954111648) (lf 104465954111648)) (node (lf 16577798311) (lf 8191147084731138834454) (lf 16577798311) (lf 16577798311))) (node (node (lf 1812062219) (lf 3539315) (lf 1812062219) (lf 1812062219)) (node (lf 130304812884109) (lf 927853678659469340) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 9372026976508780085344) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523751535) (lf 104464342564896) (lf 8523751535) (lf 8523751535))) (node (node (lf 5570207763) (lf 1105974) (lf 5570207763) (lf 5570207763)) (node (lf 12550840499) (lf 113262180548666) (lf 12550840499) (lf 12550840499)) (node (lf 134155184308372) (lf 7231952416195958210572) (lf 134155184308372) (lf 134155184308372)) (node (lf 2089207) (lf 103365904662576) (lf 2089207) (lf 2089207))) (node (node (lf 33537319477275) (lf 927840488210939956) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 7527109346167288709164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555702301) (lf 82473304375316) (lf 53332555702301) (lf 53332555702301)) (node (lf 3260681) (lf 127556503011396) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 442396) (lf 15637815465) (lf 15637815465)) (node (lf 13758963909) (lf 9372080995515052818484) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642313) (lf 10066984982) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169894) (lf 1144052852273938460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523139599) (lf 78074720927756) (lf 44535523139599) (lf 44535523139599)) (node (lf 1974385) (lf 6789194542823244169252) (lf 1974385) (lf 1974385))) (node (node (lf 10182836929063844724740) (lf 1089636) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 117661569302606) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 990868890010124300) (lf 122610110881943) (lf 122610110881943)) (node (lf 136904835801273) (lf 103366441533496) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51131384569877) (lf 123154362794038) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 9298276000423524368428) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 7231862348601457147924) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178773) (lf 122060555403356) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1237127) (lf 3227993) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 1008900880973791260) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 8265060181606887161914) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 101165404979226) (lf 909387) (lf 909387))) (node (node (lf 9961448974183116652550) (lf 94567060045852) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 102266258800686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978770998018190) (lf 6936651388628737638412) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 958515) (lf 122056797306916) (lf 958515) (lf 958515))) (node (node (lf 117657878806662) (lf 94566925910060) (lf 117657878806662) (lf 117657878806662)) (node (lf 9002857885867424645268) (lf 138553498501216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882073) (lf 84671925010446) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020088513050138345532) (lf 107764756545596) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1335331) (lf 1144016568860000314) (lf 1335331) (lf 1335331)) (node (lf 139100906021045) (lf 7527109347266800336942) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051105) (lf 8560136008302017871892) (lf 53332690051105) (lf 53332690051105)) (lf 3178785))) (node (node (node (lf 1187973) (lf 3424613) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307602444) (lf 918833285130780700) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5167996995) (lf 9298086866831360507980) (lf 5167996995) (lf 5167996995)) (node (lf 7584194637) (lf 91270202834976) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 131950321729564) (lf 2214731789) (lf 2214731789)) (node (lf 11879702697) (lf 12080414772) (lf 11879702697) (lf 11879702697)) (node (lf 101553901350691461298454544) (lf 87970325725196) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980582645) (lf 8117423167627042734118) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805780629) (lf 810743599498428462) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136281) (lf 8855220876281263800364) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272217) (lf 846754800640425998) (lf 15101272217) (lf 15101272217)) (node (lf 140204310388959) (lf 12751339582) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 99517413531813) (lf 1080977169327194190) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866543) (lf 8855446057362144362542) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890961569) (lf 6789122477532624715798) (lf 123709890961569) (lf 123709890961569)) (lf 3522861)))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 138547391594596) (lf 7046766629) (lf 7046766629)) (node (lf 5570601027) (lf 8265069185507607035956) (lf 5570601027) (lf 5570601027)) (node (lf 16577519783) (lf 7969822184643240591382) (lf 16577519783) (lf 16577519783))) (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486540) (lf 1135019264605519900) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 9396051980) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735087) (lf 891800692518862880) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 12483354682) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 131953878499386) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721043) (lf 103363488743436) (lf 52232775721043) (lf 52232775721043)) (node (lf 66528305946681) (lf 7969876242132420296752) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51129237069845) (lf 1080962875541815348) (lf 51129237069845) (lf 51129237069845)) (node (lf 105016045559987) (lf 9297996777246626889772) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843421) (lf 6936669407425293664276) (lf 1843421) (lf 1843421)) (node (lf 3178765) (lf 120959567364166) (lf 3178765) (lf 3178765)))) (node (node (node (lf 172037) (lf 3408207) (lf 172037) (lf 172037)) (node (lf 3020251171) (lf 14362001436) (lf 3020251171) (lf 3020251171)) (node (lf 47834057990211) (lf 1144016568389681206) (lf 47834057990211) (lf 47834057990211)) (node (lf 16175145161) (lf 127553416003606) (lf 16175145161) (lf 16175145161))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 102266124582956) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232104501263) (lf 6124985642184786214924) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992432) (lf 7010591500505180471332) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12147957909) (lf 16644087928) (lf 12147957909) (lf 12147957909)) (node (lf 99517816152213) (lf 136353267253326) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 8191345237617185357836) (lf 135804653068487) (lf 135804653068487)) (node (lf 9187586568371679461560) (lf 12348686392) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1318945) (lf 136348368306230) (lf 1318945) (lf 1318945)) (node (lf 33539064438813) (lf 7527082325669036064814) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101321431) (lf 7010510426915794632724) (lf 15101321431) (lf 15101321431)) (lf 3293461))) (node (node (node (lf 204807) (lf 3342685) (lf 204807) (lf 204807)) (node (lf 1417261) (lf 1144008871808172060) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 8855364999165921312826) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 103364428267546) (lf 614443) (lf 614443))) (node (node (lf 96216999387275) (lf 98959536390149) (lf 96216999387275) (lf 96216999387275)) (node (lf 1450033) (lf 123156980039726) (lf 1450033) (lf 1450033)) (node (lf 44535523155985) (lf 5903651734897633214476) (lf 44535523155985) (lf 44535523155985)) (node (lf 111830139851395718072385586) (lf 8117360117232259432486) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410071) (lf 918828890909671468) (lf 3825410071) (lf 3825410071)) (node (lf 31339772698647) (lf 16912449636) (lf 31339772698647) (lf 31339772698647)) (node (lf 103972048137830297584074776) (lf 7969714093854136991758) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 139104597409980) (lf 108864268189756) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 12013838499) (lf 112159112331340) (lf 12013838499) (lf 12013838499)) (node (lf 16980091053) (lf 9150422825756193669166) (lf 16980091053) (lf 16980091053)) (node (lf 53332555800657) (lf 107762072190996) (lf 53332555800657) (lf 53332555800657)) (lf 3178789))) (node (node (node (lf 1253521) (lf 3359083) (lf 1253521) (lf 1253521)) (node (lf 103915460059301) (lf 1080962874132037660) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980235) (lf 9371954907919625748556) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 96767761055776) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 138547391594524) (lf 5436088337) (lf 5436088337)) (node (lf 11879686313) (lf 139650057355316) (lf 11879686313) (lf 11879686313)) (node (lf 1522263958621798418) (lf 7969732107153134878732) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 16980549813) (lf 118758396592166) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563942553) (lf 918829990421299246) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289750265880) (lf 6862999537914772619308) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9150593986187843141784) (lf 104463134605326) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 140204243271870) (lf 8560280146579838173246) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 810742502000967812) (lf 1144027563976278094) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819341473) (lf 1135002771931299886) (lf 12819341473) (lf 12819341473)) (node (lf 123709958095008) (lf 87970996813846) (lf 123709958095008) (lf 123709958095008)) (lf 3244337))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 548869) (lf 548869)) (node (lf 10846928731713944436742) (lf 1135024762768031830) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12685090977) (lf 837768490630168628) (lf 12685090977) (lf 12685090977)) (node (lf 811043) (lf 6936723451720333836310) (lf 811043) (lf 811043))) (node (node (lf 1646761) (lf 3408241) (lf 1646761) (lf 1646761)) (node (lf 130304007577765) (lf 138546787041308) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663115) (lf 9298167932724164952142) (lf 1663115) (lf 1663115)) (node (lf 16175177933) (lf 7010609512704666730528) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715085) (lf 11677319175) (lf 10805715085) (lf 10805715085)) (node (lf 16174686353) (lf 15033172022) (lf 16174686353) (lf 16174686353)) (node (lf 14564237461) (lf 91268860657676) (lf 14564237461) (lf 14564237461)) (node (lf 8121147447) (lf 7231952435987167510576) (lf 8121147447) (lf 8121147447))) (node (node (lf 1270030489893355530) (lf 1080959577006932014) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 136901614280857) (lf 810742497637990444) (lf 136901614280857) (lf 136901614280857)) (node (lf 14899970250) (lf 8191345238716696985614) (lf 14899970250) (lf 14899970250)) (node (lf 3195139) (lf 972885277557784644) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3309887) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 1135043454465704056) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 1008905279289163828) (lf 1613893) (lf 1613893)) (node (lf 135255903748262) (lf 8117414151631694954518) (lf 135255903748262) (lf 135255903748262))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994347) (lf 1080987063388209180) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306960629901) (lf 12751495230) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194287) (lf 10738073632) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 14362386518) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286613) (lf 117661435084876) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 8191237151226128269324) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643491687329514818043960) (lf 11811815472) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 33537319477269) (lf 112159112134710) (lf 33537319477269) (lf 33537319477269)) (node (lf 105015911276699) (lf 9371864818334892130348) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980353229) (lf 6789122476433113088020) (lf 16980353229) (lf 16980353229)) (node (lf 3326221) (lf 999920069864292432) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3260753) (lf 1351813) (lf 1351813)) (node (lf 3959775243) (lf 16912449564) (lf 3959775243) (lf 3959775243)) (node (lf 13893165251) (lf 1144037459110920246) (lf 13893165251) (lf 13893165251)) (node (lf 136905372803241) (lf 87971265249306) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112711552868493) (lf 131950321729543) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105904807) (lf 11543543852) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439694991) (lf 666609716033650700) (lf 122609439694991) (lf 122609439694991)) (node (lf 1085498367919587504) (lf 7010609514903689986084) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10256632912558071889926) (lf 16912539772) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103915996881045) (lf 131955757547606) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917878962077846) (lf 7010429358823966933006) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1007675) (lf 7231979464182001549372) (lf 1007675) (lf 1007675))) (node (node (lf 1297089471455658008) (lf 927843786745823290) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 68723570810909) (lf 9297969756748374245422) (lf 68723570810909) (lf 68723570810909)) (node (lf 17114587351) (lf 96766955749396) (lf 17114587351) (lf 17114587351)) (lf 3277079))) (node (node (node (lf 598057) (lf 3375457) (lf 598057) (lf 598057)) (node (lf 59926672416781) (lf 927837185984806940) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564270279) (lf 1135009369001066554) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 120956614574106) (lf 1958091) (lf 1958091))) (node (node (lf 927837190414786694) (lf 9060139036) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11216124826914795126800) (lf 139649654702126) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 8117261023746805940236) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007157) (lf 8560118003799113007142) (lf 2007157) (lf 2007157))) (node (node (lf 3825475609) (lf 1116987274514333740) (lf 3825475609) (lf 3825475609)) (node (lf 93696104703966975552176150) (lf 138555109113976) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384921) (lf 792711605111881742) (lf 14564384921) (lf 14564384921)) (node (lf 69826975096895) (lf 118759872987196) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 29140078338083) (lf 1135019265209892940) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216705591) (lf 9371864819434403758126) (lf 69823216705591) (lf 69823216705591)) (node (lf 106389051217826615441096736) (lf 122055723565076) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3162407)))) (node (node (node (node (lf 155659) (lf 3227961) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 1080987064797626464) (lf 1384489) (lf 1384489)) (node (lf 104466222612656) (lf 8855274923874838855732) (lf 104466222612656) (lf 104466222612656)) (node (lf 107598678076771388835266596) (lf 91269531746326) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812045835) (lf 3359091) (lf 1812045835) (lf 1812045835)) (node (lf 103915460010125) (lf 1116994970222805020) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 9372026966613175435342) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 855771895499833376) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 442373) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 16912449590) (lf 3959857203) (lf 3959857203)) (node (lf 16443285653) (lf 8560081960708442816524) (lf 16443285653) (lf 16443285653)) (node (lf 17114800375) (lf 846773492338098224) (lf 17114800375) (lf 17114800375))) (node (node (lf 102264984453258) (lf 98964972421172) (lf 102264984453258) (lf 102264984453258)) (node (lf 1531963) (lf 837764092583657516) (lf 1531963) (lf 1531963)) (node (lf 14899822746) (lf 5903633724897170210836) (lf 14899822746) (lf 14899822746)) (node (lf 3178761) (lf 8560262135479863541828) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 11543085084) (lf 12416524453) (lf 12416524453)) (node (lf 11953940559313576148996) (lf 1080962874132430900) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227497) (lf 8117423158830949711894) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 34637904994319) (lf 1135039055815114780) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062970472097464460) (lf 5903597691702104670220) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718415) (lf 127554087092256) (lf 17114718415) (lf 17114718415))) (node (node (lf 29139004497941) (lf 15033171975) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 136353133035596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 7969885229540465754124) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641238745) (lf 127555160834096) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51131384602653) (lf 117656670355510) (lf 51131384602653) (lf 51131384602653)) (node (lf 855787295844155546) (lf 9298167914032467279916) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16980353229) (lf 87970862596116) (lf 16980353229) (lf 16980353229)) (node (lf 3260687) (lf 120960775323736) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3424599) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 837764092583575580) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 1144050653250650166) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 8117360110635189665818) (lf 893003) (lf 893003))) (node (node (lf 918828891447050372) (lf 229383) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384938639) (lf 139649520484396) (lf 131403384938639) (lf 131403384938639)) (node (lf 999912930287337614) (lf 5682272791614206427148) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132506990739632) (lf 107763145932836) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 83573018345606) (lf 783720902088310828) (lf 83573018345606) (lf 83573018345606)) (node (lf 9002857885867424759956) (lf 15033204832) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 6124994650483552600078) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347548) (lf 8117423179721670639676) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15100813465) (lf 1116994971095728186) (lf 15100813465) (lf 15100813465)) (node (lf 12685107373) (lf 1116988373153005614) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 7010609506107596963860) (lf 1843297) (lf 1843297)) (lf 3195163))) (node (node (node (lf 1253511) (lf 3514795) (lf 1253511) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 1080959575597105180) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638143177) (lf 9372062984415078187066) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 90170691190816) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 117656670355484) (lf 2214731791) (lf 2214731791)) (node (lf 11879702701) (lf 113261777895476) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192777) (lf 6936696424625011425292) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566565) (lf 8117414160427787976742) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 1144008872278605868) (lf 10805780631) (lf 10805780631)) (node (lf 31339772813337) (lf 6862972516317008347180) (lf 31339772813337) (lf 31339772813337)) (node (lf 136903762043033) (lf 6936804512115580141582) (lf 136903762043033) (lf 136903762043033)) (node (lf 14093884496544902398014) (lf 108864402407486) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274378863047984037892) (lf 1008919575154917454) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 9298086850338686091310) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212121) (lf 7305604289999667413014) (lf 123710025212121) (lf 123710025212121)) (lf 3375405)))) (node (node (node (node (lf 548883) (lf 3391803) (lf 548883) (lf 548883)) (node (lf 7046766631) (lf 131950321729636) (lf 7046766631) (lf 7046766631)) (node (lf 103366442483872) (lf 8265060178308352278580) (lf 103366442483872) (lf 103366442483872)) (node (lf 15637995687) (lf 96767089967126) (lf 15637995687) (lf 15637995687))) (node (node (lf 5033287691) (lf 3252619) (lf 5033287691) (lf 5033287691)) (node (lf 6936768500368374268044) (lf 1008918473160097820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 9372081019704308629600) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584211023) (lf 882793493264105504) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812127763) (lf 12482723845) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 117660227125306) (lf 12148170915) (lf 12148170915)) (node (lf 134154915709076) (lf 101164465455116) (lf 134154915709076) (lf 134154915709076)) (node (lf 17114783959) (lf 8117423173124600873008) (lf 17114783959) (lf 17114783959))) (node (node (lf 51129505521691) (lf 963869285229969460) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550600218) (lf 8264979109117012951084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 5903651739295679725588) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293449) (lf 13288210502) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 12482723868) (lf 15637881001) (lf 15637881001)) (node (lf 918844288368394372) (lf 1008908577555300406) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642281) (lf 118757322850326) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42333143965709) (lf 3383707) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957880799342247591950) (lf 95669054717996) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 52232238784583) (lf 5682263784414951669772) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129856716849) (lf 8560081973902582349860) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182836931263069331460) (lf 1106020) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101716973740181) (lf 123159127523406) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 999876089399083020) (lf 135804250415303) (lf 135804250415303)) (node (lf 1121531563521933528) (lf 855785089639366712) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 51131384569869) (lf 8926298166) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504365) (lf 9372080991117006307372) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701903) (lf 738671708118220820) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195157) (lf 127558113624156) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1368199) (lf 3277145) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 94564711235612) (lf 12550758563) (lf 12550758563)) (node (lf 7047028807) (lf 8855355991966666555450) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 7010609509406131847194) (lf 909355) (lf 909355))) (node (node (lf 9961593089371192508422) (lf 95660598853637) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959783715651726) (lf 112161863598126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092016033906830) (lf 7010438364923710062604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974947) (lf 127554355527716) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 94567060127788) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 139653010145376) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769417) (lf 6493974567954688507918) (lf 66526963769417) (lf 66526963769417)) (node (lf 114852565098911132447113276) (lf 7969885255928744820796) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2617548835) (lf 927853682350473292) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021037) (lf 7896044228741662457902) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690018385) (lf 103364025614356) (lf 53332690018385) (lf 53332690018385)) (lf 3211553))) (node (node (node (lf 1253509) (lf 3457381) (lf 1253509) (lf 1253509)) (node (lf 97318390292645) (lf 963869282075574300) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 9371873843126332932172) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 792721500716531744) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 136348368306204) (lf 3288473613) (lf 3288473613)) (node (lf 11879702673) (lf 131953475846196) (lf 11879702673) (lf 11879702673)) (node (lf 101553901350691461164236816) (lf 6789140486433576091660) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2040053) (lf 104464745218086) (lf 2040053) (lf 2040053))) (node (node (lf 12416393365) (lf 95666437537838) (lf 12416393365) (lf 12416393365)) (node (lf 66524279119897) (lf 9150368781461153497132) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711885001) (lf 8117414147233648443406) (lf 16711885001) (lf 16711885001)) (node (lf 140204310257855) (lf 8117540274411494113342) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6641602578041397330052) (lf 1117005966212005966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650796044462) (lf 9150593962542034059310) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709958095064) (lf 7010483406417541988374) (lf 123709958095064) (lf 123709958095064)) (lf 3457327)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 139646903238756) (lf 3825606697) (lf 3825606697)) (node (lf 13356277955) (lf 927840485996347444) (lf 13356277955) (lf 13356277955)) (node (lf 135255904026822) (lf 101165136543766) (lf 135255904026822) (lf 135255904026822))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 1008919572671741980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 990874388038123542) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 7969885240535582031904) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 13691297868) (lf 10403094675) (lf 10403094675)) (node (lf 837768498751226002) (lf 136351925076026) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106587159) (lf 8117423153333391573004) (lf 48934106587159) (lf 48934106587159)) (node (lf 66527500640313) (lf 8560172052492199690288) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537051025421) (lf 1116991672560844852) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559979) (lf 9371783753541599313964) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305037) (lf 693635711844433940) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 122059079008326) (lf 3195149) (lf 3195149)))) (node (node (node (lf 303109) (lf 3457359) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 15033171996) (lf 3959791659) (lf 3959791659)) (node (lf 98530627489893313900199942) (lf 1144026463994478646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145129) (lf 6493974574551758274586) (lf 16175145129) (lf 16175145129))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155303) (lf 112161729380396) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465414) (lf 6493920523659648335884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510795824) (lf 7231952429390097743908) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 810731505810817156) (lf 16644104312) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 138552290541646) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 120955675049996) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531562716496056) (lf 118759604551736) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 53328528777241) (lf 138547391594550) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570860077) (lf 7896017207143898185774) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321423) (lf 747678907372978196) (lf 15101321423) (lf 15101321423)) (lf 3326229))) (node (node (node (lf 598023) (lf 3162463) (lf 598023) (lf 598023)) (node (lf 33538393350181) (lf 810743593928343580) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973352521) (lf 9298086856935755857978) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133264657432618) (lf 104463939911706) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113811198713999) (lf 98964972404764) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695688749) (lf 11677761582) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192783) (lf 6493947545257412608012) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023669) (lf 8560081975002093977638) (lf 2023669) (lf 2023669))) (node (node (lf 5972893719) (lf 927836090164428844) (lf 5972893719) (lf 5972893719)) (node (lf 34638307581975) (lf 17046683748) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987383320) (lf 87970459942926) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 139104597278908) (lf 990895278289190972) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 11476983971) (lf 112159246549068) (lf 11476983971) (lf 11476983971)) (node (lf 139100905971885) (lf 9297996778346138517550) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555800609) (lf 108861583835156) (lf 53332555800609) (lf 53332555800609)) (lf 3195173))) (node (node (node (lf 1384593) (lf 3391851) (lf 1384593) (lf 1384593)) (node (lf 95119232770189) (lf 1144013269854748700) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198019) (lf 1135019264605716556) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 6936804522011184791584) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436219409) (lf 139646903238684) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833321) (lf 12482723894) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832836805) (lf 8117306059743079727116) (lf 14832836805) (lf 14832836805)) (node (lf 2007221) (lf 120957419880486) (lf 2007221) (lf 2007221))) (node (node (lf 14564139161) (lf 963865986695086126) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 7527082324569524437036) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14967087307) (lf 107761669537806) (lf 14967087307) (lf 14967087307)) (node (lf 140204243140798) (lf 120959030493246) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 810742502202318980) (lf 1008923973201428566) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12819308721) (lf 9298239972726016966702) (lf 12819308721) (lf 12819308721)) (node (lf 123709958062240) (lf 6125057705276382412822) (lf 123709958062240) (lf 123709958062240)) (lf 3309873))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 1144031962022789206) (lf 11745435815) (lf 11745435815)) (node (lf 12685025441) (lf 1144013269854765108) (lf 12685025441) (lf 12685025441)) (node (lf 57731139018789) (lf 7231871356900223533078) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7379454317793767374980) (lf 3441009) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511117) (lf 1008908577555300380) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 9371954909019137376334) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 846764696245076000) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 11678048302) (lf 11879456909) (lf 11879456909)) (node (lf 8855234388183685070992) (lf 819254) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443449493) (lf 6789194529629104635916) (lf 16443449493) (lf 16443449493)) (node (lf 8523800663) (lf 8560118009296671146032) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270046982567772170) (lf 1116988374025961518) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 16711622825) (lf 8855247897879028072492) (lf 16711622825) (lf 16711622825)) (node (lf 14899970202) (lf 120955809267726) (lf 14899970202) (lf 14899970202)) (node (lf 3416479) (lf 999906875724660804) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 1135043454599921784) (lf 12416524455) (lf 12416524455)) (node (lf 55530505150531) (lf 8855446060660679245876) (lf 55530505150531) (lf 55530505150531)) (node (lf 1908841) (lf 8191201127926667378710) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349391) (lf 1135030259721961500) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472097464516) (lf 122052435230800) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2089199) (lf 118757993938976) (lf 2089199) (lf 2089199))) (node (node (lf 801725406134829203) (lf 14362402902) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 31339638464533) (lf 123158993305676) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 8560172032700990390284) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775456473) (lf 118759067680816) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129505521685) (lf 112159246352438) (lf 51129505521685) (lf 51129505521685)) (node (lf 105015911211163) (lf 9298086849239174463532) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 6936696429023057936404) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 14764703824) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3342673) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 17046683676) (lf 11745468587) (lf 11745468587)) (node (lf 14430036163) (lf 1135039055815114806) (lf 14430036163) (lf 14430036163)) (node (lf 1117024664621220008) (lf 90170288537626) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 774698310208405636) (lf 138547391594503) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105904783) (lf 131952938975276) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439662223) (lf 8117234002149041668108) (lf 122609439662223) (lf 122609439662223)) (node (lf 1085498367919587504) (lf 103365099356196) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10256777027746147745798) (lf 17046741118) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702322458773) (lf 136353804124246) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568621101206) (lf 666610815545278478) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2072701) (lf 7305766440476973973564) (lf 2072701) (lf 2072701))) (node (node (lf 1297089471455658000) (lf 963872583764852794) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 68723570745373) (lf 9371756733043346669614) (lf 68723570745373) (lf 68723570745373)) (node (lf 17114587343) (lf 6936804515414115024916) (lf 17114587343) (lf 17114587343)) (lf 3293463))) (node (node (node (lf 79791760605869320014184452) (lf 3408225) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 963865983540641820) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 9298239979323086733370) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 122056126218266) (lf 1958059) (lf 1958059))) (node (node (lf 927837190347636870) (lf 102263507337244) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11216124826914795094032) (lf 12080037940) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192781) (lf 84671790792716) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389599349) (lf 101166210285606) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972959257) (lf 1116987274648551468) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730988573316399126) (lf 139654620758136) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 7969786151448175050766) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826438225983) (lf 120958896275516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 29140078370853) (lf 1135019265344110668) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216705583) (lf 7896134300734210031662) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738600517664) (lf 127553281785876) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227943)))) (node (node (node (node (lf 286731) (lf 3277113) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 1135030259721961477) (lf 2751782949) (lf 2751782949)) (node (lf 104466222612640) (lf 9297996781644673400884) (lf 104466222612640) (lf 104466222612640)) (node (lf 16040927399) (lf 6789194535126662774806) (lf 16040927399) (lf 16040927399))) (node (node (lf 2885787659) (lf 3391859) (lf 2885787659) (lf 2885787659)) (node (lf 130304812884133) (lf 1135009369000722460) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132727140365) (lf 9298167937122211463254) (lf 51132727140365) (lf 51132727140365)) (node (lf 1135039063399170220) (lf 7969849211738563002400) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1543675923) (lf 1089590) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 17046683702) (lf 3557187603) (lf 3557187603)) (node (lf 134155184308420) (lf 96766418878476) (lf 134155184308420) (lf 134155184308420)) (node (lf 2040055) (lf 8117414165925346115632) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236565) (lf 837768495663366196) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638710399003) (lf 1135001672419295276) (lf 34638710399003) (lf 34638710399003)) (node (lf 1810525) (lf 6789077440436839301140) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 8191345268403510935620) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 11677319196) (lf 15637749925) (lf 15637749925)) (node (lf 11953940561512800755716) (lf 9298239976024551850036) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66527500738633) (lf 104463671476246) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 24740957888523) (lf 3506557) (lf 24740957888523) (lf 24740957888523)) (node (lf 34637770743823) (lf 1144046255204073500) (lf 34637770743823) (lf 34637770743823)) (node (lf 1062970472097415308) (lf 6493893502061884063756) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718383) (lf 6936723459416915230756) (lf 17114718383) (lf 17114718383))) (node (node (lf 83417800140907063963435012) (lf 15033491552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025196665124454420) (lf 138552156323916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881991) (lf 108861046964236) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905641238713) (lf 7010609525898806263864) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537050976269) (lf 117656804573238) (lf 33537050976269) (lf 33537050976269)) (node (lf 846779546229620890) (lf 9371954890327439704108) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1826911) (lf 6789140490831622602772) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 122060286967896) (lf 3293455) (lf 3293455)))) (node (node (node (lf 581639) (lf 3178841) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 918828887084204060) (lf 11745452195) (lf 11745452195)) (node (lf 4899528773) (lf 1144052852273938486) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 96767358402586) (lf 892971) (lf 892971))) (node (node (lf 918828891648401540) (lf 1105948) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7010555477762724118670) (lf 98967723868206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071970524325265550) (lf 6051207673089068548108) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974965) (lf 11006509092) (lf 974965) (lf 974965))) (node (node (lf 963853893275631750) (lf 783720902222528556) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002839869819446395028) (lf 131956428636256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 6493929531958414721038) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347516) (lf 8191210156016643063868) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15100813457) (lf 1135009369605242938) (lf 15100813457) (lf 15100813457)) (node (lf 16980091067) (lf 1135002771930923054) (lf 16980091067) (lf 16980091067)) (node (lf 53332690051161) (lf 846758099175309332) (lf 53332690051161) (lf 53332690051161)) (lf 3277083))) (node (node (node (lf 1384583) (lf 3375461) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 1135002771930857500) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 9372080998813587701818) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 7010510433512864399392) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473615) (lf 8926298140) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526737) (lf 117659824472116) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192721) (lf 720652911562194956) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389566517) (lf 103365233573926) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393367) (lf 1144008872412823596) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136309) (lf 7527055302971760164908) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272265) (lf 101164599672846) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544365527102) (lf 972881979022901310) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 95119098552483) (lf 113258623959118) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325179) (lf 963865984480493614) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212065) (lf 84672461881366) (lf 123710025212065) (lf 123710025212065)) (lf 3440941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 136348368306276) (lf 3288670245) (lf 3288670245)) (node (lf 1597507) (lf 918833286741590068) (lf 1597507) (lf 1597507)) (node (lf 16577847495) (lf 6936804516513626652694) (lf 16577847495) (lf 16577847495))) (node (node (lf 80396297311661228071944203) (lf 3375481) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8707709976289488486564) (lf 112156897542172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 1135039055815114852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584210991) (lf 7969876233336327274528) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570224147) (lf 12483338298) (lf 5570224147) (lf 5570224147)) (node (lf 12148170899) (lf 123157785346106) (lf 12148170899) (lf 12148170899)) (node (lf 134155184144532) (lf 7010609501709550452748) (lf 134155184144532) (lf 134155184144532)) (node (lf 2023639) (lf 104465416306736) (lf 2023639) (lf 2023639))) (node (node (lf 15944730714125) (lf 98964972798004) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178115550791936065562) (lf 8855274919476792344620) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718491165) (lf 6493947549655459119124) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326217) (lf 8117540278809540624454) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 13690830876) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 1116994970222805046) (lf 1630279) (lf 1630279)) (node (lf 13282196222757233557544) (lf 120956346138646) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 42334217707533) (lf 3408255) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 98967589650476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 5903624713299868942348) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 96768029491236) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876947) (lf 16107217008) (lf 10268876947) (lf 10268876947)) (node (lf 103915996995749) (lf 13825245262) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441649815) (lf 9395896332) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531563521933496) (lf 104465953177656) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85837127663781805736280076) (lf 131950321729590) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 810743594062610478) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418639) (lf 8560027921910960783380) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 127558247841886) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1630343) (lf 3342681) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 1080958476085461020) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 9371864826031473524794) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 846761397710192666) (lf 811083) (lf 811083))) (node (node (lf 81605370723237347941498886) (lf 95666437472284) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715618958) (lf 113261375242286) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412365) (lf 8191029985643268849676) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 6789194543922755797030) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 837764097616855084) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930775) (lf 16107044964) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691792317210438467608) (lf 6789122473134578204686) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 139104127525053) (lf 8117459208518689669180) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11208532131) (lf 963882479369502796) (lf 11208532131) (lf 11208532131)) (node (lf 12685058221) (lf 8264979110216524578862) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018337) (lf 8117423157731438084116) (lf 53332690018337) (lf 53332690018337)) (lf 3244321))) (node (node (node (lf 1384581) (lf 3178857) (lf 1384581) (lf 1384581)) (node (lf 103915728511147) (lf 1008905279020367900) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980291) (lf 8855446073854818779212) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 7969786161343779700768) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957261) (lf 136348502523932) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 136351522422836) (lf 16174686383) (lf 16174686383)) (node (lf 5839151171) (lf 6936714439023520940044) (lf 5839151171) (lf 5839151171)) (node (lf 16712114357) (lf 108862791794726) (lf 16712114357) (lf 16712114357))) (node (node (lf 14563877013) (lf 95666571755566) (lf 14563877013) (lf 14563877013)) (node (lf 11511025036863824265240) (lf 9371729710346070769708) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16711884953) (lf 103363622961166) (lf 16711884953) (lf 16711884953)) (node (lf 140203773386943) (lf 8191327250706466537534) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 774711505958748292) (lf 1135020364721520718) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12819341497) (lf 9371954891426951331886) (lf 12819341497) (lf 12819341497)) (node (lf 1013431976714764448) (lf 7305631311597431685142) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3178813) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 139647037456484) (lf 7046832169) (lf 7046832169)) (node (lf 13624713411) (lf 8855364995867386429492) (lf 13624713411) (lf 13624713411)) (node (lf 135255904026790) (lf 7010609507207108591638) (lf 135255904026790) (lf 135255904026790))) (node (node (lf 13624254603) (lf 3473785) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 1080977167783411740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849485) (lf 846777891659677752) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974511) (lf 108862389141536) (lf 1974511) (lf 1974511))) (node (node (lf 12013707411) (lf 13691314252) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 138550948364346) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 104463000387596) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543863466164312) (lf 107763951239216) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 51129237069837) (lf 1116991671687872519) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559963) (lf 8855355984270085161004) (lf 105016045559963) (lf 105016045559963)) (node (lf 16980386013) (lf 8117261028144852451348) (lf 16980386013) (lf 16980386013)) (node (lf 3244301) (lf 127556637229126) (lf 3244301) (lf 3244301)))) (node (node (node (lf 565253) (lf 3178833) (lf 565253) (lf 565253)) (node (lf 3020251147) (lf 819228) (lf 3020251147) (lf 3020251147)) (node (lf 12027664485213765386246) (lf 1135020364117164086) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16712016073) (lf 6789122479731647971354) (lf 16712016073) (lf 16712016073))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 113261241024556) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364581849158054887438) (lf 6789068428839538032652) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507192074417) (lf 828752496758816804) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 16912449541) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 139651802185806) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 122055186694156) (lf 135804653068439) (lf 135804653068439)) (node (lf 1121530463204868280) (lf 120958627840056) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 53328528777233) (lf 138547525812278) (lf 53328528777233) (lf 53328528777233)) (node (lf 68723570860061) (lf 8264952088618760306734) (lf 68723570860061) (lf 68723570860061)) (node (lf 17114603743) (lf 91269397528596) (lf 17114603743) (lf 17114603743)) (lf 3162391))) (node (node (node (lf 204817) (lf 3244383) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 95661135872028) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 8855446063959214129210) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 990876586591518746) (lf 1958125) (lf 1958125))) (node (node (lf 113811198697611) (lf 98959536390151) (lf 113811198697611) (lf 113811198697611)) (node (lf 62125695672361) (lf 131953073193006) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750412305) (lf 6789095450437302304780) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007219) (lf 96768163708966) (lf 2007219) (lf 2007219))) (node (node (lf 2214797333) (lf 963864887183458348) (lf 2214797333) (lf 2214797333)) (node (lf 65424633159703) (lf 136355548954736) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272279) (lf 90169483231246) (lf 15101272279) (lf 15101272279)) (node (lf 139104060407996) (lf 12617121852) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 12013854883) (lf 1080976069681348684) (lf 12013854883) (lf 12013854883)) (node (lf 1135011022429913260) (lf 7600977388355065577518) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332555735073) (lf 9932767252) (lf 53332555735073) (lf 53332555735073)) (lf 3227941))) (node (node (node (lf 1646737) (lf 3457387) (lf 1646737) (lf 1646737)) (node (lf 103915460059277) (lf 102258474139676) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695947) (lf 9298239989218691383372) (lf 1695947) (lf 1695947)) (node (lf 8389500973) (lf 828750297735561248) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 11543814188) (lf 9731956877) (lf 9731956877)) (node (lf 11879686289) (lf 13690830902) (lf 11879686289) (lf 11879686289)) (node (lf 16443482329) (lf 90169349013516) (lf 16443482329) (lf 16443482329)) (node (lf 2023543) (lf 122056931524646) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576596) (lf 1008901982968873006) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622761) (lf 7600869300864496861228) (lf 12416622761) (lf 12416622761)) (node (lf 14967087259) (lf 108861181181966) (lf 14967087259) (lf 14967087259)) (node (lf 140203706269886) (lf 122058542137406) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1368103) (lf 117656670470230) (lf 1368103) (lf 1368103)) (node (lf 12819308705) (lf 9372026949020989390894) (lf 12819308705) (lf 12819308705)) (node (lf 123709823844512) (lf 6789140491931134230550) (lf 123709823844512) (lf 123709823844512)) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p36081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10402384aea287010c02286f71fd1450635184d28ea31d043a84fcf84823f3a89fcdad032e33ca89ec6390e1e449213bc2770cd544ee89981ff22730b6c15951379b5a33cc0cb8e44a26b1a8c36451338c7244c634f86c4a0a707a475b48b38e9e414c459483d911620f2720d12f19da065c720512f831e068c67050afa15e204a88fc043008a447a896c31d0dc521d63a2824107c60e42401c32b10ea222c401512b808201141788247053144a633386c8a24f1fd440c4cc98d421dea661c0430082011c66486071985449634f861ea247010c02385150a2e15342c785e2a2431a9417b86c4a23f0e0c1a7511d8ac6150a3d3c88b10e9035602488a10f4e035288dc04901a944663ec81c889e713cc0e4884511021f623c8c8950f22019a3eec0670fba07aa88bc873113a22aa87fc16f010d156e0e490ff0ab5445642787bf91421efa447c8a9111e1b6a889c1c321fb43f43e1511190a21ed645187b4a21f1fe41744b9587722e52886cb8b07722e72885c4590ab944263eb81ca8f5f1ff443187aea20f043c0a3504b901a1fea3ced04b0f39201e44e8806a20b1bc4448c89d11221b6a881c7ab10a72254429510191421e9a87fc85321fb22543eb50fb87c6313a87cc8a30f3943de0bd8109010d2f3e1f283e7179d43d61de83b912a143ce3ce88a30f81282e5048a0b010d1f763ee878ea1e315743c9c0670f26215250fc853112a210a3efc7ab112a1f7a50eca1d143e021a877c17d010d43b61828303010d43ae35282d4a1d31074287508d8d5e4232873c7130d4e1dea863c74507ca21aa426d0c70ef520ee44e884c8cbb1a5426c865d107612f240ec8291039439617682d4a1c716fc2c2505f8e8a0f9482f48b39166204c3b5c7430ed61b5c1c850e1a002229286fc8a910cd437608180e2a1b71b7c18c850f086200d286cc6830eb5435e2c9868101723fe286ac6f90eb9434e2358086a1a311e42d0858aa113432c1d7858b063242227f7c75d0ebe1b7c7f747cb91421f2a867c7d9219b1e4c03350cb8cd2162a43ec7d7101b2254406483b90fa22a441d481190c620423c5c78b0fd9432634286c2a18f1b841d450c58d261da2861c1790715430635286c890ff21fc32e50bf8d421de285ec59f20b242ee330875ea1731a1c849c47f212542de35282d0a16b1c543bc508386320c6c841858ca16711e42c247878f0e229a858c4d90d7942be3c588a50e9d42b612883ed075942ae128866aa1531b7c28950a78a9a144a852c18b090a16323b7c7430edd428e12b818b075d428603f808303a1427e34c876ea13b1a843bf50378d4640da435c7090ed91e263c4886aa13704840a950998d261c243b44eff9dfe0d6c71c50978df2144a847c67f211e1da284ac69b0e861c241f4876aa1271a8c335447d890211f401a50918d52112438b8624a11f41943a9508d87e61dea43dc78b10f61972845c65d114a22d443d50898636421e2429082a10b02a40c49083890600d2840c47b08ee00d283fc3d50d160a5a83ec59b0b0d41ee38385b70ed120e64458838a0f316ac344875ea0ef19d426c84710172125a83ac6bb20e7229c4548884a0e33eec441506f8d1a40da836c69320d71d0c3b550699d2637640d18d1ea0cf094416a5065a0a622ca831c2410565418611c82dd05653f067e0865ca0bf0c441c8505d84820c441cc505b82e2053282cc59f0b09415e37c85a30eb11da63a18768a0ab16a437c8758a0a722d445247f591161fd2828c0550d56082a827c37b00ce203c3c9c8810f250d4e022822303ae07e21a4c3490dbe0d4a15ec055044a0af410540c780820a1c063504d8f6a412e45187d4a09303cc0e05047823e1b8a822c3130751410e35280cf018e1a1404f82530cd5410637085429d3b14c43714e9b9d363a742288ea09d37114c22e8e9aa07f010c0ba80868c331864335503d83ae07da81dc057084211d422544c389861084225503988c6129a81bc24b0cd540d635484750cd500060088001085540ce08e813ca06308741bb502f831a0e9c816c5830cd540ae08e8175027940a680880c9204f091c346902588f219aa811c53b0dc5408602b8467010d407e75686b71d49407638986e2a0370a348085019823a0d0409e5017a022032480ac68d052d404e1cf818ca0230104063500f87fe102478b47dd91461f72806c70d20171abc1f8877aa0130e1c1c48086a00f166c2b885f8a00b166c801c5bd1fb5135635884d4a00322d44094fff8e860c4438483991fae1daa7fecfe30bc53fee2d28fd29ff3135c7fbc471092d3fae3458fea9feb19a42c64ff384960f341d64fd18d023f427f8c68b07b60a6a7e6c6010de219ec7e64fef8cc60ea27f6c68b0df23fae1ed875a9fd30c4c1a84fe78f8622543d54fe587060d327f1cfbb10c93f86379875c9fbf07cc0434fdd8b863f6e23f85849fb3170c7e24fd388f2162a40ac6ef0cfe0f0c3a743958e863f4c3c588a5072a20543c388b70eda1dbc36786490e9d0e561c986d307293f5e45b8fd5915220527e9c743102622cc1c986d70ed93f4605c82709f9f0c341c84fcd83d218327e5c4d70bc50e561ca864f0e9d3f261b787229f8f1e9c450883e9f8b11fc2c64fc38e861a6c11c876b0cba22dc7e0c8a910f93efe373867d0e9d3ef618883969f7722d445947618df21d827dcc5a30b09) (ReplayFast.packedGroup 6 0xfbc911522d8d6219aa7ded0d10b42062c7de522b84960ea2914c3130dc5489e45b87870e99489633b86ed0e99488e125921aa4430274808521f83e20a5a897c479225d487645787d1036d486e1e59044a4333ee43309056a42f1c4c3538778a42b189c30e521387da4732908c3830e6d219e43388650f0e3eec907c74d0c921da2906c6270e6947be387844922f2158c8f7520b8c4e10dc30e52098b46143a903c5710e694816832874ea4071aac30e5201883a112a8a7c5912356135c8a788aea37b1d3c87083928b5716ac8de51ff8d4e1c4c232846d0c3947f635387130c4a1874114864681b7094c06d82d4a3f710d428751f9829a15228fbcea51d3e12dc6ae51f58452082a8f9c1df041547c68238335027947be37185490246475a8f6c3c50ea947ae215883100cd47a63748608a3cf22a426751e58866168428751e39d4e3a7c2928dfaa3c30da41a551df814203828eec6f50aea1ce28edc7871131476609091d782de05328eac14d0a8d474e0e79008a3a31ff43c751cf82ea04f28e6c2510751472e18e802b0319472605080e6a38f411c09e51c59d5a3a9c38e8e82a3871e3c3fe82e6a383169c2ff51bf82921efc3c251bd8d121d628ddc0a101c546e623a84caa36f1c343bc51b58ae21cf28d9c2f505e6021a8d7c479235d46c623f8fb8a35f16842c251ad87e21abc3bf51ab8b2246a633e874ca34f1c54805505988fe41628d2c6890eb5464e35690b4a2e71a242d68758a2b314bc2bd514f8f12178a897c59d0b09441e2cd8584a1b706ec209508f845607f2830c2ff05f6021a82ec12102990ba63c787fd05d1410e33b8754a053154438f501984820e6280bc10301c9404e11c885c899b19942664fff8d5a171c3bc4fcf8f061e123ffc6f10ffd3ef618d90da8cbb11c432e48b58e82423a454c0512325228e020904291430104814489d8082405a44dc3e51ffd22560d3917291270694897488d8e8a3f3a445c04b220d2226343915891031a1c8a7487f8d2e4182439c3e320b921ae3a1886a90e305d480c486d8136404a304c6010c1104be01d812e83db00f40f641eb807a07aa215c03f085510b601f842c817f00e405f40bb807202ea05ec039017905260258148828f012c0a3414b8096052a0a2c04b028904ce01d813281a7012406940d78092035a06cc04901b1080e0268202840b01341024201809a080209ac03b026910be01f842e826300ec09848638e8a3ef221fc04f087d10f6027843c8edb1d0c3b64845915221c23cbc8b50f2d20be440882e8fd322043f447e191021f823d0c8810f411eb644087ac906b2204422482d910220d2414c89510591f9e44a87e68f8722543e147b7912a1eda402c82910091fce41487f2812f21b404b47d190da1f4242ec88b10fd216e445888890af227444d4801913a2002425c89d10e5209e413885a9063209c4184849904e215a423c827108d20de4138836904b218c41247fd90c61ff23f5c8630fd51f8e43187e28f2b228c3ca40179146005a415c8a310551f3645187cc89f7228427d478391421e0a410c8a110b91f9645088208f3322843f246db91261b6a3cbc88d0db513ee42484fa8f2b212c27d40978f32025a033c79700cd1e3e3ca80668f1b1e3c03347858f1a019a00bc785002d427e3a1909e87231d141c843998e8a0e621c9c74507250e5e3a283968e9b1d043a647558e821d523a9c7410ea53efe3a08fbe8ee31d0c3b8460b8c02182a306c6010c19462e028918aa0b7014c82d511f8dee447a86ec05121b9468e3429134a343171c7ed519f84464142063c107018d41fe125907ea137014c84d507b8d3241ea261c057098540f6111903ca057010c8155033808640ca8cec09b2035082e02a820a8897015c22541f7808a07da066c0410199032602080c8827b010c09e40e780a2039a0a7c053029d054e029815282a3014c0a840e580a20392070c05101c1038e02880e28197010406540cf8082033a0a6c053029907d602281f483fb01140fe41f9808a07e20fdc04503f510d60238434902b1d0440a516f808a45ba895c68722550976130825d19fd466e2b885fea33311fc33547838f06005a8cbc70d232b1bd439b519381c2028c052c0a50cd5464676f8f019e021adc77c518f9e5a3c9c38e8f08a31b3a2c7af85e11ec9462e05280e2a313014402a82d2a30f2cf42db8b48a30b19ec0f4826aa307015c2a2518188e2135c260517f8dea15dc39c4c8f9af60aac77a4c83991e16d42d98c82991f32142db8c8ea2fb393c0c88d0ea2f7372c0c78e52a2f31c4437a91778ac61ce239fc7110a8d1cf639e86dd0e7d45d62328469084545ce0c781a319c945c637a86e2a2df01bc01281f8a2db1bd42ba8734a2d70e0c1a4516980d2459e17b90c0a15f1d0485751658086011c8ab51639f7621ba8b0c3e707c627028afc953129a0f8c4ab51578b1e145a86fc3e722ad229e86f88a6a2bb44a414c515b808201141d9915921ea263c1e18956a2b30c0414f51578d3622ce3a088b2a28f058482748138086011c8a3478b8f16204a8aac301226501a60348077003a082c89e51538dea145a3ffc60110de1ffc305832b0c4e0da439b51518dda19dc3a7c7410e9d453e180824b053145363868cc8a2973ae4700835b1d5d1fc644587f0a2933b1c6ea83271e65451e2b88510a28b)) (q (ReplayFast.packedGroup 6 0x1bb45ec83e517d61d4c2ca8a5e97d71bb45ec83bf145d2f9e338874d0b2a28ba5eacfbb0ed12ef637783b90e9d2dbe2bb86f514ce0f842b1854d0ce22fbc5ea8bbd16de16448d587530dda0ecc5179045078e092c5b84b6f96de1d4c2ca8a6296df0f841d98a2f208a0f1c1258b6e977b1a4c5de8bbb0e0e16cc7ef8fe30ed12f5653383e10dea15dc5f785630a9a19c43498a2f0b2a1d4c3a683b30d9e1bb42d08be70ed222f43c485e309ba2b3c5f58bd49fcb41c43b44bef8ce20c7c37788150e9a46ac2c7859514c64d44868851703160624023843111b2292401a83192495299e2b1854d0d262fbc5f3876f117a1e247ef8fe50b2a298c7f2859514ce45445354a679fca1654349856317de2f9c3b788bb0f4e299c2ba85770dea19c41d98749269a0c7c40a93510a2e011c21288d9149229ac830824b0d1a18340f18296a6a340cc868534d9fca16542b18a670aea15dc2e68a5d06264c527f2c54d0ac62fbc5f386930ede22f43c48fdf14ce19c43a9874d0bc61bb437784dd17c63f945f5c50517d611d453584a7078e1a345b84fe587662f545e04fdf89ce16442f14bef8ac6153433886930b1e1d3436786ed20d622f43c485a117c6139c2f185b317dd2f5637a83131fc9299e2b1854d0ce21a4c9a687530e9a1b3c37686ef20d622f43c48fdf26a2139c2f185b317aa0efc53353518b422f8a7efc69320d622f43c4854d17ce178c2738fdf077e2f625f3c5af0b6616d47ed8be69fbf29849a98fdf14c54d3633886930b2a16449a6935126a729841de8a48a6a3298c9a883b914c14d465308fdf8d2643440c083b30aea15dc7ef82371136297a7efc68d11b2235c52e906105360a5c0628fdea69b1d3c36786d320d622dc7ea934d14c14d3e8688b6ea69b0e4c0c090d114c54d2e83886b8a3e719048f98624a6931cb439386e2a68f067c97c41eb864e07aa9a2c44b20764ad29a1c16f0e621cac0a7934182461b8a99fc09901fe404406492ef01c24c7e23a86b1263d1ec641b87b0a67b1aac168533b831a49d4070530382e24c0a99cc10f026549e632f8665095512be93c8646895312bc33084a8893f129424f866aa66f0c6412a83aea66b05bc113838aa66703cc01c804b021e1e343da9331834604c2997d0f9017e096c0fe532d8222063c09847c988d61a1421a44d3906e1f22266c4cd09a54cae353878085c71e3c3fe82e28fb717847d741ed809a00f40ea82030f321f6c3c2862b03d94ca621588310f494c9e040857aa64b01ec2bd4013828a004c10053238dba144a990c65f0cca12b298fc68d25194c760bd857a9f6f1adc7db40d58126035298dc12120b54ba633892e8a63319843348296a62f086401e804b02b6433298ac57b26271bd4988c70f0dc54c3e28186e2a61b0494371530b821e04c2984c131256e222a983c1db03f11f8e19d813c868f08bc0179047068e07e23d1c22304150186031806100ca07ac3f187bb0f464c16097800d01754c0e29b814ea6031ccc1c552ffa55204c297ec111032e04c297dc09b01914be6045911b017a4bde87c87a8a5eb04bc95b814681af022c06b52f395b62b5c2da8ae4a5e306143e5879aa5df026407f80e28ed73eec800876a8db31b5436c92eda0d64bae7eb8390a5d341d43a6447d88fa4ad2973c15925b604543d587c3028d434e02390d2802b433403387c5106e052400a843ca5cb215c39052e38c9241aa970d1170c114b7e36b8390a5bb03bc0768e74a5b7024c88d52d981f603c46aa4f1b88ba115c78d4db3807600fc01e8db2a5af092433552d590ae22e2969c1d503d54b4614181f6a59f011c02084aaa59b1dbc965cfe30bd14b261e3867f0ea54b1e12583aca58b0f3c7f5824b0dbe0eba961d0650ea54b0618d83aea57f041406752bd82da054295dc10101c94ae609792b78f6a1f0295ac6a90cd54ace07f80cea5631a6c3b852af90020cb2846c663075d0fce1f98251211a1b841d852ad8dce1d42955c3ab075a1b84333877aa5531e843dc52a78e021db2923c3f3248d316e090814e98ab316c26b8c54a54b1c0494152a38dfa1b8a950c1e30c154a7e35487170892187294ec46d0c8d4a6e0f486f10c154a661dc888ca52f1a6c3b7524b879a48aa924c3ef079e4924925875aa52b04240e852938df60f643ad5291848e0a6a947c24705a94a36123866aa51707a419552078e1a481a944cc1909ae307a943c3a10dc54a163fd880d06f94a0e3a690650ed94a0638b86e2a4d31bbc33f9268a4ff19f463b527d8e1a1df293dc3ef07961dfc3339044a4f31c3c31252778e1e1bda93ac3ed24c549ce38886f6a3db1bbc8f652718e1a1bda937c67f078e09aa37bc6f707061ce2936c16b029949ae38b861ea4d30f0c3aa50138d3a404a933c6270c3d499627d8784a4c7094490d5261878a1bbc3a8525f82a6426c09183aaa4bb1e5c452525b81f6433e86781c0a4b3107428a52578dce46aa92ac6f71fc9494e334829aa4a30c441c9524f82e20542606cc0d185e0edc6334c0d878a0efc606524d80fa02040e8524b8cbe198c42652498dba1b7c3bd86670751491e35782511099491692283c507822ec2922cc2f078e2e1a921c1792483074403e838aa47f0e9c335523d80fe10d291dc4350a2148e6218850ea46f0c4c1a65235851e19aa919c16d029948c63da878ca45f) (q (ReplayFast.packedGroup 6 0x47aaa0cc33303f1505e354861ea82b0cfc8e7532d82be4cb2a09c33f2055504604e809f0cd5355e07d80f11aad4ec615880d28447088c9d8540f896e446aa06c2ab01a54f6e01d93daa81700ec0b1845d27b529e65448a7907722aaa05fc08b091a02faa04c5a921a9501e0b88c5aa80b03fc80854038082041404354018f9e1e8405e4833889e106421e842b105620ca3c0c6ad0f01464e2e4919285770aec161866aa7ff14940a3427384be02fa134c2690c9e09ca9fec46b0c8d4fee2f781d0a7f31e3c9fbc81106ed44460b181312222155a9fac4c523154fce263844aa7e3131c8dd53ef8ac64fb637a8514a613055c087819b26114fae95b8130800b20b4866800508794ece07c93b2a7d3069c9f3c1c3209a04c29f2c463098e480265ac09301a5224e4498cb5032633029f1c6fb03f14b9e07692e6a7c30c940b0812ea7bf055c9eec10f02894f6e86687b902614f6607f809901c14f5e022804105394f56866871d101e0df23eec1d50fb94f4e3c8878d0f3e4c163da9304a7a3008403580c8a79f1f140a34bbf8cde2efa88ac147222a155a9e6c0eb219901660b58058a7974404069479d8f3a070a9e4c7d30f7e05129e3c02901914f160ac8146a78700a409e53c1845e07e29dfc8dd11c2021a9dec8d711b2021a17ec2fd046a1b129ddc067106210ba9dacfd507254ece3c893b8a6874744170533586a60b428ebc6430d8528662db8b34933f1bc4303832a8f271a4c380906a8013012c0048d5080bb1e4c2ab405b8cbe198c16a4009809e01346bf8d630c2a186c02d80090e6a1cdc29b9342801300240268d63266a35bc0278d7f0c36016c9a086151b160d4c6af805d1b061c744cf93b313330c9c2a0c13d1a9101760268d63009e35fc30d805b26824c0a02dc04f1afe01346b186151b16186c00486df0dea4cd41a98d6f1abe016c6c1930f0a0e35f44cc8d4880b71bd450c871d1afa267c28683271a91016608d813c8013013c6bf80090dfa15049a0814d009e35fc37e80090a6e05b402c8d5c801301346b1804f1afe00248eb816f02e235bc6c186150e3a362a004c31f0012016c8eb813b00ba352442887b50265475e37e804d1ac6013c8eb8d7e80bb016c02e816d02e235746c193b50ab9286638e86071431266619386071331475e0a7861b2681156e23f84d080b3013c6bf8541268214646c193b5009a358c30a8d8b00b21c748eb8d6e80b3016402d805d0ab54ee63eb81c8a76f046c0b5814ea76b17846c053b382d605bc6a483271add4ec60eb81f4a2e71be48b94d01820e4042669cd0106ba334a9d7c31904aa0ea29d6c62523ea18725efc4e709ba2f7a7ded0d10b423ef2757c68d053938067628eaf06ba38027dec01f06261b7c7de84310a2e4eae0bb903297a71ba45e9536b8e1a4daa9d4c685020a12b29d3c10123bd4e961f7909ca7471b2c204873ca7431c248354bd597aa225a9cfc71724514e7637e9228a4e7158c939539b805e07e29ccc69f0c721b0a9cbc3cf27214a8e38b92a2a72b1eb43e753938d424daa9c8c68326dd4e3e90287688d9b43b4365c6cd0cbe1b2a532c69914c94e363419056a71705b40a753898e9a476e8ed871e8f2f0c2c3858796a70f1c543be5385805e082a0f6c21b03d94e0e38983ef26554e060b78150a6ff22b442d86b8a6fb0fbc93e50838b1a1214841537b88921c5c2a151098f2244229bcc6610b094dde31386b8a6eb18a438f53738646182a2d6c5ad0ec14dc604d83aca6df168c3b0536d8d5a4dae1f7877aa6d322e442b871ea6cf207445f906aa6cb16ec2c3536394ce182a9b0c5bb225d4d7e1f0921aa6bb41ac32a8390a6b71c849acc857110d4d5e38b861ca6ab1a8485a535390f61fb23bcc5bf0ef14d468e78738a69f11ac21a534d8e1a3ffa972c3d90eb94a86349867323c3139c35c4bf5847a0e425f3c68925252f0e31382db0d752efe34987010c524d2c8354b71852e0a7417f80c89307120c21a4973930619c456e91510dda0ecc1e383c5077e1d342c7859715a647844b9831316e24c4c5fa4b758862108a5b8cb7116ea2eee2b8927696e32b54125904507c20c4c37686710d2644bc2d7876f11761e9c57086fd0ae2143c212860d03c62f9a4b9cbbf12e625c45dd8bc30ae22dc28f0c6ed0ce21a4c3148acf0e020c4c37e8fdf20d61da41f085af208a19a42c24fdf917622e43d388570c161c840f191e097f31b841a54bef96de22ea5f5c5bb0a852f9e1c1834a930719c44c18a2f0b2a1d3437386ed17f12f8e97288b897b318a43058a670e412f4e314860894cf211444c4a618f4e4a8252fcfbb20d5260e4c191ab0dda2b7252ec7d70381260e33889830766299a4c1c98314be19c45e98a5d0b2a2f043a686ed17b1297637a88d911ae298453591e50b4243448a8850f0a264d4c1dc8431023a1a3452e8383027641845f180c50186021c01a81ef062a0d2a5f1c29f053607c4126803497a72f4c5318bc18b2a0efc3a949838ce2260c5f1874d0dda1bbc5e04be394be165453188d911ae2dc67de931296df216c35d49838ce2260c533c75322a21654535498394be19c41d98a2f0b2a0f1c3a686ed22860c4c37a8383069a0d2c09d8a6717c60c4c5b783a716e21a340f9898323ca021c83080c505352dbe1d7824b269d299e9258b7094bf299c3388b6f17ce) (ReplayFast.packedGroup 6 0xc548435543a92a1b8a290c521112155061048bc2aa7f117c3c8553d8d621342a9dc70f0c3954e636f86e10e7554de02a80570c491fa63348298840308043f487c4aa6b06040db55338e2a150a275c4eb01e61af432984968f3b023407981910f394ae695c8144a25b00c4019912caa634c340c6552f8cf61822a96c6952a4946663589198aa571ac426555298106020432355278cde18a435c4825904a1f1aa92c4d90d71499e3fa885b05661aec0ff9266aa471a9c389861eaa43093c10481e0aa3f01140208294aa3b07fc30f551b805a00c40c655198ce619bc63e551788ea12b2812c6852049545605c868104dd37466e88d1903463a22a89c68110b954460d781b11d11543e125831307a20eba858c6952161420e12883ac9feb3fd484183ae893b1274251866a97b319bc5ec550da8220322a85cb7101360a72a84c107019d370e32f8665094d368e2128bd29b2f370c6cb81a71b4539e634b86ba9c9b1c3c30f4e3d80ce211c2784da39b2e066c71e4d979b2e06546d14dc39cf2370c0c78e4caa0f015c2238034a3770b4416786b12375479e333866923cd5416054809b0959540e1d0858aa083410482d854aaa0300b407154ff9fea420c1d854fd81360332530c6290dd219bc5f7879305b622ec5308296a9f70c04a7cc6870d9120261b082b30fea2022a7bcecb04ce347a5fcc6dd17f1487e124921e97871aac1688bc30c3d53d61289044a9e74e040a8816b069953c623c8685247d53be33b86ed0c15421e18b90870b1953b62428034a9d7120c2c254e988f241baa73c03500ae52faa72c66f0c521e9c42d8bd309161ae2a71c6a30b7a1342a70c68729bf092c14b54dd8c52536e5f18792a9b31a0c66486dd0eb5535e11a864697df1a4c33787930c522fbaa6ac70d0ef552e64528655297144ee89d913ca9a7091c343866aa9a3119c22554cf8de218a4a6350378d0e11fc81b535385ba08e49a9826ea6b74d6c35d4a678cf61bc431494c714ce4a6a9b8c0cd013a4dc2a66c62907d2531c96a8792a9970f0c11c82dd102a46143f9c7f311614816902906aa9932ef4870929897eb0c341da8bf4a98f0dbc3828720a98b08d40fc51ef8dea47ba913c671244d52f633894bc800b114c00253e782be4f9aa34c46328d1506e227941aa3e71b848f9465d8ce619729b3c70926cd0dee0b4837aa2270454889546d8e0251b29f4c5d327d15036049940ca68f03ac9a3533382b24cca936c11b24d91b6632886d8a9830c44a6054bf8d4e52fa9d0c6932741515e078945684e703d4139540f81e2503a9ffc15d27fd02fe07880bea8eb120ca3a42fd8d0e0bf2998c15f26614be607592f883d708640f55419845a50629fec22f27f94c0611a9300a5a7083c9694bd38cde2f4a06bc0eb01ad4b4611592d0a5bb03c496e52d981fa4b6282cc5bd20b1222e0ab888a90e71d144394871808621c2a61c0ef05ce4f2c3fb54af81fe52baa02c099280900260248008a6571c4c99545ad8d1216b2900c4632401467e0eb919ea07b011481e536787ca4d9c82f54c1847a0f941c854bf8e264eb2913d2272741525618b9494a97b48149d0529185e24a42a5dc81d11621d42a5cd001072152de2e293548c93192432792eca1df08c487754b5845607d2a59c2330c8d21e64158878a963143437154af81324bbc35880e086f71c741bd40158e2e188a002c04f0a4a005400280030f8a0522a56c04b02ba1e42166c253059a0292a55c66109a152a635884cea94f04440b1819b026152960b48790a9471a1c36354a1807e20a43c8800b801610aaa4fc10728e1527608191dea937183ca0854998cbe199c14b54978152029c3355495862a00d2a49c03303ed1e8e0eb87a2a9231a8c23a86850cd5523e2c6948d831200d2a45c7151991497615d88a9820622a2249c471092541ce83986bca3db47b4185925ca77303b49dc54898a22143c37e9032a90f1a0c82a5451a5b60454a285325a2021efc88d800d02890b5e03f9324859f0b5c33382ce856f1a5c15b5485917e1dba928c8b71faa4942a41c31307964952a40c6390e7951aea3584a6a8ff22b43d3860ca8fb05b482e547b820246eaa3cc5c50b0951de17b90eaa8eb00b4018818d0b1551ce082947181364042a37c6850466434c253546d8dce4e3a44dc241113551ae346901109514f7608793dca617055c9855469a0464802a33c53d029d519624781b128c7022c07580bca8c309f4335545f8ba216e2a2ec03f08ae43323cec79d0179516e2328086a8b31aac33554578126503aa2ac4c725dd514e24384f0853f1f640e14295852a198c14f44d38292134c21f54519fce0512a27c17b28054c060be9300a89b065ca1f544b894203229e4d3c90381512608280c8a88f04bca22d04d0381510e0829010a88303dc24680bca87f023405e53e982be4fa2a1ec48b10651e0638a85c90f01444e0ac9113028d50ee0ad8221028a0dec9f5c8110f8d4f760ab93eb27b950e604580eb223550de232844aa86b1f540e553e9821e4fa2a19c48b085550c63ea81c8a85f026407f80c8a85b08bc810542b89e2210c41f8829220210ac008911aa8533f9c96d54279296251c04354258d5a1dfaa11c09b11390d0e00c8021010d0cce1a183330dc54c1687c9304a843124405e541f801a02f2a0ec13d0dea411aa0dc04f0832)))) (q (q (ReplayFast.packedGroup 6 0x575c45b8fd52b520e6454d8aa183024342507cc832bae22ec45b8fd52b5240145078aa0abaf320c1f2870520d61a648028b3caac30904a6e846f2b3955661de888eaa6b215c85354dd8e8a1a6c120885ca76b1bec3ae537b8dd20c441b781e917ea0ed4add8816a6eb1baca635059a5ae558245fc6790b2608f4ad483bb017241649b38819103a194c41c88bf092e1754863523187ca1e4c45d87a711721c1418887450c021ba45f794dd177e2f4c44880fd06e60dc4276841b23d53f262a88fc8a14f2f4c84384250a9a143a843c6e926e941663748705047a56a41dd80b926ce206440b865310721fc442b84991fa2181c38f4ff78ce6139c7fb85eb0cb657627fbc4e70bd606a424b4c1389ce304a642c5b5213d320e2d58c738b46435260fd4d307e930762348516970b04ec0434a118dd219e43054a0f8d32567c3008aaa8fd75264a7d46d9848e0a5a2d5c7eb0db20ecc44785ab17091b661d983e506221c1436c955910ae201c40092ed06de1baca63832d06560d8c1b08723042a15440ea82038f8e222a0eac1d50405206e2a885e28fd70e342d586d907661c1418883e50c92223c11e93670ca61a64a6088191072206c3e8881d117e431c3f585b30b5e27e623f858d26f62d223f5c5af04b617341d989f713f2320c8d78c7315420f7c2c980b92546125c84385d92a691b662d583b30e0a1fac4478c1d18520ecc1eb8bad154e06dea60881d117e431c2d7823d26ce1a64642881b0fa220643f888390d26194c5088a0f06220f9432492ed0db211fc8d7858f0b1a31e40c095d701723f440dc81b7092e126410b815f01f2115c8e14c1da00a1c141d985ab0fd6223c2cd8c1d170b2e1457c4c1d847a53049b3959d103a1a642428483117e30844fb89f9292a431c9519186982f02e43408ff6970f1c5c2a34b8587ae2b2a447c705111d2df69188132911f1b9c82f47eb8dd657b236cc47f2b39080e3f582028b570f941d986d90e0a0f6c1ec8b870dca1ba437585a316fa4164a4385ab2bd6307c60e8c17170a1a4c4474b8787661c141f283112ab2215c40093b50b461be45be836f065a1c8c09490a696fb0f641ed85a307ca1c148b990570cc21a0cace823d170e2e0c5c28b7d2bdf139c5df53b587661c141f2831107b217342cf90592bda415ca438661183e4ed42c555ed87661c141f283110db6556442b880710020dbca63832d0e460d8c087815708c2147488a55eb8eb21a0c61653b5916e06049da55e98302161a7e5c5b51f9544863439120abcf16d426e85e2983f1e4c8358699183d577e11e95deabaf08f4aeb95a897db1a6c5f6505f86220f94324874f20be570aaf2c5b71471578eaed8414abc3091c16955df8d264d9aaeec6610cca1b125e2c3b71789576e03e807b071557660c98398abaf1e2ca8a55d587762912ae9c68522cd0a1613a82850cd557460ce8cf297db1a645f655cf87ea1042ae6c68722cd572e05c83bb1a3557261fa840cab8f105415e840eab8b1a7c31053cb8d261a6459c489b8d36226a25fd29f162502c623884d920ee42c435c8497043e189c05a80b126ae0b8421b87f7279612faae1c6492409417e45286552002417aae0c2410ca14a36358928ca6af1aac9ab55bf8b8e3f1252fc12302a519463288390911f567c45d4651a1c21d52325c88f0c96194452f874cab7b1a2c3af54bd8d2652f2a8ec6a70e265472addc80106554b3e34292ceab73541c31250e58d5e4392adbc6710e9956d603d8306ab67493420555b1870243b436455af82f20742957d2af115556b61f4954aab571a2c9495583ab061e4aad4c3bb298156761f283110b0a162c2d781812b3a1db2ad3c23d26cd0bf6116949905f95696017818ca41711c435c920b0979568e2e181c7a6f63f620e2c1c500be071aaa0d1a920ca41ea127c24f2a8156861e19204a44f1a4c91355338b8a54caacfc745047a544e2389512ab3b3f5c1cc537b8e2e11249bd931b0a954b8e32a8398911f1d044478891116e22ac971559b8d321da2accc7012189565e04d9448ab2b0c341975593861a1c049765591831e3782976c3e70d360904976558fa92e0632ac6c2dd17dd0c8630583210e41562e41a84f0ab1319a416a55878d061d7aac2d00110dd560e45b8fd517e9560634e847110f543f617b82ce829743f40a5557f8cce0a6aabec687053155ee34c867f28d94b8e971874ca9db53aca768584aaf31a1c14d50df877a08f433f90dea8f311e4a3c54bb877252eaabbc66f10b955d633f94c8aae704040715571844a0c1a60dcc79190a13646484c1598363052ab7cf651ed61c74799556d8cd2120c24293d70069306e61384d9183555ae06694fd013e162aab4c7150dc5559e19b86e2aacb16bc9415563808a010c1a8556188921c5c35493acaabf1a6c902555d8d461b1a36dc7430db5552e34d906aaa2f552ca8b4a1994322d02aadc6930ce2481252fca5f1149556640b95588db71b6436d8891103a556645c935c8db3196436c55578d2651b2a5dd4bb111942ae35290aaa9a71a94a695531a92e54c23bec7150b8a1df2aaacea91bc6068c69e50b58b8a42d2a8bc6852a2d4ae608781572571336e0d78cdaaaa71a9c30e528d8d164a32aa8c85b10d1553e2ce954d88f212b2402c8051161552ea0284ceaa931edc4215547a8220332aa2c6e3210f) (ReplayFast.packedGroup 6 0x31f608793da97fb189c9ba4bfb834654421bdc22106f52fc6077940c97db009c7de4bc78ce254625dfc67b25352ef637a9206970b1a0c94941db83b650625b8c6e91fbd2a8637791ec8db30bb436c4a9b80fa191a401c67b253607a44014a978d0a1b1253cc7a71b4529d60af93da94e716fc2cf8a730eb2161436e86650ef129ce2df937894db19942c24a6b8e26554a531c3b51769295625d8b3294a31c4c7ff4a498d4253ea508c22b082913ae07c84ea941f1a7c36389f9a8220c0468046fb8df64b924f1c3e315bd23e6314887481631a5405848df89ae124a46dc66f117f18a4843935910e9223e87085aa90eb1a5426e86b8903f0f8c5e3474b82e2193e9a0814c8b570c4443a4555821e4bd227dc241072113e633990b088e71a5426e9526884f42ec7dc43c9a22e1d321ccc41d08690dce35184ce848b137435e41b789ce19cc35e4119823209140db8c8306e6431c2d78399148a2b2c45f91af165d0e66641824507ca0dcc382906b0d3206dc86385b30b5e27e46444373990622dc7ea8119048a2b2cad48a4486c71a4c35c42e581e6433a101c6992a2504661728245036e320c1f2870502321e4c83590c72b5a1a445f685b317fa11fc5f8868720b1046610186e90e0a046423c868d11761e9c1728245190616ac1f290d10b420604ace889b046e193c5308bfd06020a5c0f1874a84070464172824519062fec550889a823316ac1b183010d0e0c4438283e51172201c10188b71faa215c45d87a705ca096c12281b719061d145ad86010dd2224427c94c70e421c7c1b983710aaa154408c8b2f0dd2284433c81e3007a182414b8295084e08dc12683990192060c074926482330c445378a9b25da226ca6e83c9023211cc27d881e89f3189c50783639176216c12281b719060d8c63e8c9709f2139c349951926ed0d8e64183110e0a0f9445c8807040609141b18b6089f3320c0db88bd0f1222dc7ea88bb10720b9412285ab07ca1c141888aab18fa325c5fd859309ce54649768ff709f2154494f8b4286c709140db8c8307ca57bc4f1923085cb09140db8c8307ca1c14172906b218e1a642d98b3d2b462d22172c85905ca0c4438283e51172201c10188bb10b620e43d38245036e320c2d5836311b619b4343888f16c21a4c8f048db85da091c14b81e3165e28445ad436386c61a1c641824511b618a45ad44f98b2632242da84f891b7320c1228b6089f33fe47af81a90bd10d8e31382ed048a06dc64185ab07ca13e41b1888f98fa278c9188c7e86c70bb4123829b015a164c1b18a6116b513e635286c686c7325c33c8ff92332322a172c3110e0a0f9445c8807040622ec3d385ab05da091c12281b7190623e455582e506c648c454d88df15590d8eaf78a11155a078c343829685cb2aac31495cd155909160db83e50e0a0c44373888f2ab20efc1728245149e19f42c8928306c616d423f8a50848b1b9c3828479048a168427c424588f2223c1df955907ca1c142c7959d046e09045248a55048a295c36dc6a5204913e61f286da85cb223c1df86e7036e0f94382831105ca13e446d858f25060d8c2da847f1471236e33e8677152d13e62d082e486c74a0c3a685af114a16347dd900109f10b9637381b707ca1c1418882e50cfa16448d59283114a16bc7dd900120d61954af4839885cb223c1df88db05ca2a643828a970c0219dcae6836314c5236e172888f077e1b9c2d587050d1a11e48d7959d0b5e08dc3278241218e22ec3d388db06020a5c0f188df14d61d2e34f874a91bf1a348b348db94da216635590268e97182c31394a28db756742c2864f2ac913e6835818125c50d8ead6956111750b9638286e7111e0efc0db83e5244e1644122858f152e11e4346959d046e0904a2c8a6a848b1e4c45c8857177e176c84341b7990606dc5a981b70e95090e0ae911484070134025836683ab1bf4287851308662e120dbc1b703aa080c37383e5244e163ca5e83bf0ce21e4c45b8787177a16ac1c6947504860604868858b0cc219a42428a6116e228c437e81f111e2235409c956c848706dc0ea86e707ca489c2c794bd077e19c43c988b70f0e2ef47ea88bb0f4e22e43498c830e0a0c443a2838d07321964122824311220b9437e9535147d0b9646d88df05ca1664539885926c229d427c84f70f050b96a728a7884071b9c1f294bd077e556451641d5836e07541f28c830e0a1e4c45d87a71172215c37e859b214e2d6a0eacc8305ca1bac1f287931172201c188870506de0d841b18857299e531c31a8aab1172215c3918801076e4bb419586db065a075428e820285cb320c57c41b785ca06dc44783bf1481299614b829b03e200d4ab6809b0b15235628985170ade10d2172c1b705ca1d2e44783bf14790bf60eb93c085cb223c1df955905ca573451642e5911e0efcaac86e70b560f943b1870506220e34af583010d0e572489a836905fa166c1fa8f7d194a3c5c208874b039a073c0728d7b01de299445d88b92ac2201c42b88d5277a0b941b083630e4611343fd82112959299683595ad14c957ae1f28763071a29242cd82412b5a567445d8479149e19f41fa8ca52ac106de0db95eaa9bb180433c94dcabd7320c5b041b7836e320c56595d98d3e53eaaebc4350a2d283e18086ca836f320c3828a0f154e0eec0db4a0f941e08f464183e50622)) (q (ReplayFast.packedGroup 6 0x17e29b9c8bb28da2f8c3d39372ad67008c09e56b182f617cc0e856af8b4e0742b56c5232d2d5aae0b993faad53106421e420184020512b53d32d0f6a1f540e2543582be50d498556a588a24332b51c455219950d63da9434ad433f9c9ef5677820659da889c19122255a7e0c8943ead3b08d4869569b8a4a155a50fc45d09e2287c2ab569986ae4f72b4bc11504855a561dd8c04ad2708d481f5691820a5a1a2aac1570aa95a3e04594c2ad1b1e8405d4c7d82ae31f2a52c45329495a2e1de8754907f10d4234851281ab13c406a883ead1317340e843c98dda19dc1e44c5b82da316ab43c17b03a15a162bf8512ad0704140e8568182e6074297bd2f7017525de1ae8976acff0ab4a61567d8bbe06ac54a567b82020742b3cc08d01ea02eab3bc2c123bd59d607d81c2993319c433b8c98a21b08f43284a9195220f141db8c6e95232acc1dc8a9094c744346378a631865296eb388a5aa8ff19dc376947f24494f1e8e785a7278d207e40f8c109877313c60383b9187559ceb388bb514b60efc5ce5671ace231bc1e38a90ace30ef41dd8ab2ab0b2efcac28bf4acdf0d0c808510da21a0f0c1de8c10acdb153428a566b88da12ba1e4c3c90c114bd62c792f4acd308ac0fb56678b4211e434284a6accb198c33386c4acc35984b31ce45033e33cab30c1950356339ab2ed65d1b5a06ac665565d834e5972769ced31e56097c69f565f9cda33cc12f8e7aacbb06c4679565b9d523e9c2ec8fb2acb33aa47d685e11f4d595e7928ecf04be34daa55c65f295559560218041008a36e467f81a31cd9594e47d83c1134159461e183c7277d593e74581ab1a3559362ef85dd1f454abe9578754ac97158c39a46458c8619140434f99831a00aca764d859f4a361425b8f988977360425d8f949f3b3ea47ce84b71b1158fe38a963eac931a8c02b80512c8f11d426756459a6e39840cb8ddea4cb1a6493255378d4e1c4ca9b46c78d4611fc36388a9099d590e31c953aac830f14b0f4805878a4984402832ea85b0114a16530388ca4c0c29b963b8062112aa12c22704152fae1e790bc838f2c6ca12963b17d6071ab1fc05300ae152a0e3cb630b5e2d3c2da81c7167158de45b87872c6d58eea128b632c7658f65a285b3169d58eea128b63200a58e65a285b716714106370904097d716bc9cf85f78b36441c2af85f717d614422fbc55f0bed2fae2af936526c2260c041846320662fac289542596360fbca124e8d8baa3a32b1bd22516ad50963be94252c6e16bc5a791070cca1dfab1bc5b11689509659c85af284958d62a685eaac67032406786872821516e19a92a29e9b015ca2d4dd796160fa45704d1d9e9a34740d78dd6ac6305bc62d562f87b25022b16c3cf281158ae34d86d2ab4319fcad0562987aa1d7ab13c3c5271d55de1e1938e872b0efc1ca55458b6a2ceaaa1c6fd090a550a975c6fd0b8a1c54aa250af8c0255da845c6010cee422c8a8464d914a1d4a24dd0af072d125624d864d092922ceaf788a48da722ccb1386d325d5589e83586cf116558961de94c0ac470f949d056218b4a162ab0fc6710e9d5876384935c8843189430f842129a1586e33894c8ac3308d41c55617863209541d85615a822031ab09c5c3235d487690e9268ac231a4c9c7560f8d164dbaae1c3d1074d56f61ed95bca9731924ae194b90e9d583637e804500860d3a9cfc6fd273d582e94f8b02ac13189491f861e874f1bf41899563074d3dbe2ec8f6ea1c3438427d501584960f4480a5607809a1f72b02c6a72169580e35090c8ac030efc2ca8650a343163c8d055ffa1c245421d3c3a72a1d40a63819028aa4b1a54a9255fd8d3e4eb2ad6c6012b594a463439290abf71a14787c4791e1d02763338685013a031c36443a7874e488aafcc669094d57de3fa9062abeb3c7c3038eb6abe73a9c0d48d38abe318a434b82dd25d157be7dd9094aa4b18a4a9255ed8d46132aaf5c3e717dd572613880f504d556ee05c8d3c89e7059c07d84f2ab5b19ec809559d8d3e4322ab2c3e914655586589927515ad2fae36e8beaaab304740c654e388fe538a5c7c3bb171d554e08c8a84aa6b046458655278d1a129aa8cd275145d4b56380959925aa421a82fcb1f24ea2b8a3b7d0650edd3c3e2ce84a69ddb0ef482f4bdb9e1e35d41558eec979b2f341f28bdaaa270bdc3655511820e4bea96fc76f0eda195496f550b8d261dba15bc2dd056d48be564922f1639511e0af9446a9df11149d654e58e12417aa6ec3f1199148fe233822f0c8d0e9e1d3923f2a1607c484254c78d8219aaa2cc6af0ef550660ad93f8a81b2b8c16e8aca97c71c045f19598a77b15c49bcc6f50e714dde08e80a103194bd6212850ea5cb0c04abc52e3a386087410f8720a59f4afc673529ba5524c2a949c5b324f31c1c86248a789ba19c42f188a70e9949963808768a4630c2c401522d89fa49e23f3c5630a8d0ae611281dd0572082a3eec20f0fb9004e3e187e70025481e04580d2a3db0a1ca4f45f78b36161c2fb911582e640ca863c31b07612df60b1811116f942c63dc81329b2f033406794fd2a124afc014807b027a365a82cc479259d3fde06694fd04ae0eba7efc0291f7b01ec09e4da38aa2453a652d269078607a4add88aa992f09449164c8ba9de445c9124c89884a04a428b4135a09a04d2641c6850d91) (q (ReplayFast.packedGroup 6 0x254c4d6912b136e4a4c4c989b0933f22948008fbb1156201c00f85c90e12267c1f2962306224d741b083b303fe5b1c89e8962933f245cb7388fe92bf0f1446849258d2619c49c748e38d1216948a24681877623d2317c041008a011c75e8d1304be3c1205bc1911d49007e00f895f016e5bdc8828a1b03d21bf431788fb017201d4020804500ee0e2cb658cf4816f02dc2cd801f0c5e1a044af86e50dfa238c49289c5114a3eec05b96c5200a267a4e2c8150e9e0ef44c7499f8b92096c3a1899f0d3211c483d89c713fe08f487a908a933f5bcc2e449258b92238c4af86fd0dca1b7c317801f0d021c0405b8043008e484c1d9874f1156229442b8fbb200a166c28896c50a9a1c8cb66907b1249257e4c980b692bb41ec45b87871176216c2db89930dca1a6433e938f23520ecc2cb951f05b613e4479401fa20a17244718701016e007c03c899f0d4a44ac4b48961200a166c4ae96d72d8a257c225907b242a3f8a4cfc5c911c61c0405b899f12c6258431490050b365be44ae96c520f6257a4cfc041008a091cb7382ed0532198400d8019031a24ee2cd858a91c702dc2cd8a1711c6441451248e38c5e19e405b84870b921bb4471912b12ca5b1450187070086007c80288d513ea1bf434c85b72aee2672471c0b72d8a5b5c00f807700f2191c802844b240518be05b8041008e18bc47189e08c5f02dc317893b13b5264e2cd96de9277010402388e28c5f02dc02080470c5e238e2d384a88c5f1ba42e487010c5e15342af88e3112e229484389df2256521c4ad89e50cf61d3440a858f2db22642471c9d70b923eec83d900513a918be02180470893166c28840b7add602dc4ec893b126617244d28119138649d44c8910513ca11242ca88e8889319dc185836f0dd232943a6895b115644ac42b94cf13bd02de88284490c4e264c05b86fd00ea010c0238079253e5b6a05bc4490c4e24cc49d8993125601d40398041008a011c03b8079133e18bc89580b712a24a7c9df857b132a02e42a88d230c0e33ea317c629126d02de49d892b126611242e487010c4e4a7c05b430f86de0c2c19540b780ee01d41c592571156215c374801b00f215ec0a780b712a63f244af40b78c6218bc020804503d202dc38e836f19f602e447140b783d2495c45588570b221ba40218041006e01146528cf51b5e1c8c6ff830b061e02dc0ab85511353012c8df499f926624ec224862900ea0104022807714422684895896911f60e2cb6596c8932724cc49d84490c5224ac2e489a913263afc4cf912b2d8526a649d892b0b921bf4b6f858f13ee495c4528fbb2de226a493a8119138927de021804713ee16d4b368fca9d7f172403a804500ee264c4cf896913ee07a426b838b2d963afa4cfc6290b92495c45688ab114a1e9c4008fbb2de25bd41e18fcd13525b34185899e9327264c4d096fdade2419492b44499256172449d870112665bf4b7c84492de2257488289f70b224dfc64586fd03d2264ab7ec07700f244ac32392318082011c6a08f93091a3eaa224c0750086011c03c84490dfa1454ad1857a889344144a3892b126624ec374844912d22684b2989bd2d9648c2224c5c90e02495c9bf88ab0dba13fc42b844920521c844d6836f13295bee0f48c8aadf33f8c88296f912d13f8e3748043008e22e445b88570f0e1c7c912854d0b1e1442224c075003611227e5cfcb1fc64992b7cc8bb11721e9c42b86e90086011c5df871f0a9a1454b7bc6fd0df22682b61d6c314415bd64f8912b12b95bce4e2811913515b760f48cfea6ff1c0402180470dce495c45588572db947e6273937e889311248fc56f18b6a4992b77c5b50d324e3ab76c6270c524a7c50056eb8082011c2d084a8adc716bc8d756df8086011c28b56ddacda1c7a8eac07500e601dc03c8629143933f602080450b2e02e467e51058086011c37c96ea928f01d4021804700f214447ee857a91f30f648b548cb8c0244123c0c59b102517264a3900d1276010c02387810a22163cb7188cb201a248449585150dca1be449989410cee1d3445588570b9224942a88703210e23e22e4c075003617248ea478191964034b71807500f21e042bd492180ea010c02380790dba5b72465d6e3119523e6a6e893691975b7c4a0900d0086011cb7685110a2a163c2d0893b124224ac37288cb123a46a4499867d115a20e442d90d711f223fc8958936addb01d403c91a70af55bae2d18516add31b7428a56e7879a5b1ab72c6710ea55b8e0218047201646b436e96e1adae17b428a56dfa01a01d4021804700f21be480596dd8e2a5b6e2bd8514adb3010c02386fd0a2d5b5e02180472dab1b7428b56c387b65b0ab69ccc11b4e06446cd56d184ce2542b67c6770cfe2582b66c9a913ea0dbc4c956cb937a26841b78a248f030fc43c0510d8cfe443297bc08b01d64bdc90356c983d227b605c8cf490f7180443d87ed230927aeb6489eb0b6627b2b64c5b50b6e27f24f7ca1d0b6e27bab63c2ed2a3d5b1602180470abe1442b61c2470d164f5a16cc05500a219a433282d8aae3040cab8439988c60e629e6c03900924f32b60c2ab05c15afe35b845f23854f0e03e808127864042b5ed051251e082a9e4c15927915aee28386e2ad7309e49104dd3864e374ab5bc6dd0b3616fc5368778a6e718a434986770e024dcc86256b58b36) (ReplayFast.packedGroup 6 0x273a317c6e9008a18bc75986070e410f4e09683d327220104022888912d10f4e09683d312d21a1c4409169144922060968041008a0f7444089ce87bb1c041d988db025a4bb418683d713410f4e1ed83d30d060ecc46d869b12a20f3c4ab83e704820c3444692ed10321c043fa913b12c90f4e1d988db0d360f741e988e992ae09049b3895291b7007c09691051311235e1ed951e918b0c8c6e947e98de63faa3eec3b909c51e063f484aa8ecf189c97446d3803e333c4a6452d8082011412583cd1d5d138e1f38ebc854b0f3414a412d803e0a9409688a51f76138c4bd90951349138e2d086d2825b1b4c2c7852d025a19c403a807300ee01e4adb92250ea61b9c37783b3142e282c4cb88ef22862f044e442a58ece138c15288ad24ae172450b42a5825a01043b384e709c634dc0238f8b091201147678ca90d261b4c2c787810ce21d0c00f885b10ba1ae435e8607142e2604152879289c71d9c09686930da6163c3c09293003e010c02393ef09c51e062738671003e22ec45b885b0f0e1af42e4875305b60ecca8f898105ba25823b3c6d30b1e14b402180470f022d449f78767116e1e1c9128a088ecf14b44fe8707025a1d9c86247818a5a007c4bf86d30b1e04b437395b7114a3eec84a89b08da714b409686b300ea01cc03b80790da61f74323923111821e045a848c18b22139c7d347dd8086011c8a946d38086011c8a9852d0da6276402180470a22153409689e10e02276c46d894713a91e063148a0a8da7011c02084a88a5b264c37a8781025a010c023859b200a1444b62854d0fba22942968fbb0da51f762cd80770d6601e437a86470dfa1b940218041008a587cadb88e92c8206d40d98cc3132d1e06096807500e601dc03c878113261b9437e86f52b6e163c2cb96c5200a4efc47588ed11de23d42db93728f0322947dd8043008e1e042cd90050a225b142a6852d0da7280c83d89f48a5b22947dd88ab10ae04b43b1807500e601dc03c87012b32421c29644e392fa42544d6412d825a138c4cd86ef123a1b4c50691ab114a3eec3ee48bd8e0e36ba3eec01f0fba2612369c12d003e26143698a012d8a163c50a9225114a3eec3eed095136d1b4e00f812d130a24743a18707200a27c450a895d08e241ec4b195ad1175138e37e8993025a138c5af86e70e021bf400f89850d36247450691ab26fe22947dd87692de228542d996ed13e1138e37e831f003e04b44c288c5123a19f40218041006e0074022804700ee4fbc10589b71402425445b88bd0f0e1e244c985170a2a2834479858f0a9a16cc2f38753224606940d481bf037a0f1c2718cb90fba32ea096c6d312f2247400f895f12e225344c0881503d222b43d38fcd177e10a400f894d12e2205445687f110720f0c460867d0086010401b804511ae02e42cb8fd119fa32e4134865b0b3604b410f849712fe13a48e1495f92f21b4c4eb896112a2257c8a888a51f76333e84a895293af1b4c4eb8997102a22947dd90951369275e03a807300ee01e4b2882390d3624743a1807500e601dc03c9151211622b43d389d7017212247e693be93af45444528fbb212a22b43f8891d047219f413881e913191b4e4bc801f1a261b4c4eb894c8da725e448e8d130cfa1a6c6678961139208e41de86d2999f344c66786ed21be3bb41e388e69ddb1bb486f9151114a3eec84a89a292f3096c6678041008a25e41d9888892f33c144bc869b1dda247433e92050e021c1c38489ad1376010c02393ee9e0b1bb4377899692f33bb448e801f12e21bbc343867d00820114440830122b625e414c830d046e235c2cb86509ddb007c77683e712053bb600f8041008a3bb444089789ddb0fa44d18041008a220275fc69f2c8533ee12593d6999f007c6898ccf07660f5c67d96cf129a457c75ec2412c55333e0218041008a22241a489530706333a369c3e70da5275e4c0897912ea1bb44eb4dff877a1b4a48ed6eb123936be2d987689987330c65c4d23876645aa689c043008a1bf41e58fe8999f1bf40218041008a333c08c8cfb1fd2255c44489ca99f70f5c1e58956999f01040228b5f12ca0f5c4444c7d8616232a4ffd0c513ef4194adb49efab4e2632474c041008e12a447449eb9176216c1b149df8dfa48424ebc7091dd9271e34986ba938b49a488b8fcc933f0d5c66748f98086011447c499583fe44f2499c6390d95007e00f89328da3012c63e452d93de27fa00fc52d003e1bd4368892ba20a250241dc191031e332a368c043008e455c91245c98dda46aa296c52d0da20da4456885b003e1724021804727de1bd4487870f0e6e189c31c883b0b5e46bc3b3893713ae27f4349866f23c120ee2e48709114a3eec3b48693126d1b463c0801e8a5b007c37a89930b92243c384899f04b6007c023804327de22947dd801b003214b449b86930ed216bc4f59105235e11fc347858d233209440c6452d921e267c00f86f50e1e18e4296854d0e6914b600f870f0b921c244528fbb0da214b43b487678b6624aa368c01f0dea011c02193ef114a40042e4910522e2145c50283090b1e1bb4b128ca5138e48a44ca452d803e1a94b218437227a07fc38785c90e12007c37a88ab1076201c0218047220a45c428b83090b1e0d841f287670a5a1b444a08917194a49d4484499f803e1bd4023804327de22947dd85c9133e))))) (q (q (q (ReplayFast.packedGroup 6 0xdc0228047076a2fd48a58d111e62371c64f8ee11ada385c40b81e504be2244026808b021e3c0c20d878308021ecc9988e7c8a5b3c4c68782671d6d0f76378928a85cb007c120823d12990ace11c81e907823f42132c6830d421b12096c12d07ba1fa417282b3133a0f6c34593d70496273413283b711e9099646d812d07ba1fa417283db0d164f5c12589cd07ce285c1328b5f0cde199c11b951f05b60acc4ce869b0912223437f926710310f76172812d11b61a6c340896507ba14b41e788e88a5b1bcc02080470eb6346c7a9868912b612347af43dd8fde04b4172868112ca1bcc46d826505660f744b1866f0a5a18bc34d80430082011c1d983290eb6332c6ed86890c0e256c369848d26951fbe0968681118e2342340c8db04ca0acc296862f025a0f7411c867b03d21fbc43d462f93360b744a8452d84ca04b41598073003e01dc1838041008a14b44a88eb71a1e099c78983cf123a238c4c8452d80e6099400f8077060e04b402180450a5a3adc6e2832706523c2478983f7079e457c78b452d91b6099415983dd00e6007c03b8307008a414a1eec073003e01dc18380430082011450a8961132e0b7475b8dc51a1e235c1938f131e12101447781a31cf50b96159812d04ca236c00f807500e6010402280770e320f741c5852d060e0b941e7862f142a25844cb82dd06de3c0c75982671a0d18be13288db0dd218bc34082dd299a2542340c07700ea1c641c58041008a266c4b181e906de3ae41308cf48c5f01cc132801f00ee0c1c46d90951172215c03a871907160fa43808bef1336258c1b7862e8a5b0f7408c88db07d20acc096868b07b6547c9eb82db049614b45f789c887bb04b41ee83cf0d021a2c67d468187ba04b446d869b05661c0403b826500f21c6432383cf0d0201cc00f8307110223144da48d78086010413383291979231602080450dd219bc3148eb526b6343478883232da1220613289b68d0309944db812d05b6235c46d82dd12a50f7603b826500f204b438c86470e020acc46d8043008a14b41ee82db05ba235c4b0895712a21ba431483e70912536c19183251b6d14b6380826511b6272c4cd8489076e23ca1eec12d0e020acc46d83dd07b614b44e4899709120edc477452d80ee099403c87190c8e1c0446d869b00861ba4337862917de1aec9ad83e7110e263c42588c50c150f7613288db003e01cc03b830707ba2584af5895687bb01dc13280790e32191c46d83dd1392265c1f3958287bb01143148bef1d6a0f9c0f4898e856704b413288db0d36010c02283d92b56344c1a4836905661c0417289b7136a254c374866f0c520b749ad42e584ca236c1f481191396255cac689c8856704b468995ab11f2236c34d89651376273434095a6825b236c0968043008a0acc68989bd139e090408c88811a462892159c12d13420acc021804507ba0b946dc43dd825a01cc132801f00ee23741838a1b0de2288433783dd0566236c34d8041008a26f43849095091222ec4e787a710b60f34296860d0d7a33dc24689e485cb237415988db025a011419282e507fa26f41f48eca91bb0f7415980451d6d0f7609682651442236c021804705b60b744b4951f07660f341ee89ce856704b41328a2111b6010c02382b305b60b744b4951f07660f341eb89cf13420f761ee8489144a1c1c9f78a048ed7065c72742b391ba236c34d812d0086011415989a11a260e0c4de89cf069209041d993668567237409682651442236c00f801d00ee239c4b48a1b0cde0acc11b8241139e0f349eb820b137a197c84a88bb10b6271c3138e4c856704b41328a21143619bc02180470ed60acc44189c70c0e376c19483271ea6100c79c476b825a099451088e712d2286c33788db0d36010c02280471b8a547cafa8329079a1aec4e7888307ce1daa473c12d11d9237609688dd1449220644088da91bb04b41328a2111b6286c4738bee856704b415988da87a71bf47f442b3abde26f2132c12d07a6099415988eb13422374476c1e91435239e1f489bc91bb099409688fb07a6010c02080451b7233fc05c81b113ca168476842b385661fbc1e9426585660f4c46d804300822e143f7826504be346c66583cf11ba07a419389c91a2a0f9c1fb8d1e91bb236c34d89ef131d09961e982b30fde2e1446d82390082011467f8ec704ca0f3c43d88dd131e59541f383fb1d9521ee0228ec7079e236c34d88c711de239c43d83e7061a1dac24486f30dfe1ffa463c041008a33fc0218db90362065c7688e470afe486243dc8db11ce564c47a47ef8082011412e42e58086011476183291b950ace15983b327220acc1d9812d0086011417289a10dfa0d247f489bd0706273c08c8a2485cb04b415983d3063e594a159c12d05660b9450d4489861a4bb2172c12d056623b44d088c711b60f4c11c8043008200dc02281e9230a1fbc4258fcd177e116c2448eb71b7233fc20184071d865954736816104420b92244c0451d8d0ace9c888db0d360f4c11c88ed079e12244cb89c907ce2fd4186881925da1fd438082b3132a285a244c74311b61a6c1e9823911da0f3c0208045008e19ec4718947123a07a443d8cff09123b3248ec8db04721a6c46e898f123a54524a3c8db04721a6c4c889c3230a24761f3876b0fd923b65c288eb91b60f4c11c88818d3604b468989bd26ce) (ReplayFast.packedGroup 6 0x14ac21e93ce929b0f1c1e18a7c916722cc8d44015802a015c028847f12971aa4267492bab32458c5e9491d8cbe19842674015929624bc0138071124616d400a891f086a253448e85cb125625042a68fcb1279253648f8593119d00564a680150b9646ba00ac05700aa01bc03880151282191a4a6c935129a251433b86ed08f224bc49185b500ae015434284a7084a46bc2e58941127a499445d87a70c12189cae2495380da01ac0e8495184224744b60494d80d6008c01084790d12162caa685ad23da46740c6907f2021251e2cb91a89283015c02985630e22152249bc16702ca1c8a495c05700a6143c490c6dd0a91247602b80511b09245e8dc84cd295e4c82487c01904aa5232484c639224240f2262c27b051e1324262866a920706649f048ff85520844009434f8dfa0d3a47ec533249d05be0b7814d02a214fc9a048fb91f634c42298d2a91f7114422e8d2c9153405c26488a891f31a149cc48f58c7a44c2479c261033a59e2171c019201107b6108804b02ba11840f682e291df42842bd48ed9a2a350438e8d38887b1eb4416911b002210f2475c161064e0dda139c48d04e523a601c80f70f1d239e01c80eb0f0920960a2882507d5238e090886c91bb1c4488e48dba0fa445428948d78dea144a468c0f32d3d231e01d8039196d22fe33787030aa222fa462c7030aa2421a444c69510b620f426c920a9103215c403870506de4dd41b086272a3912f62388695097921ee15682ab1de5204e6b48d61055235e23ffc7ff192a164c55947ff8b22165c55447ef8e221bd4b2547df85da4a3c167919f29311e2e33a823905ba09aa392c30b06de0f72340cdd50346346a1e8c6fd07a20d2a317c45908550c2696987df17e10b96346824d01860a6214ecb55160a0f9458b412da6c24bea06fc15d028d01e612980df015501de27384d918b101d612882d080e71a2c14a829b03b207e2034c019010e43bc1198736808b006402990fe80870d5c9ef40418c761b0a00ec03f091a115c8f54019825a1e2c00e80190fde274a00cc019003a0c24b0686fd2ac6007e1fb90e6803b243c1728043125601cc3768677025a007c00e898b22c2090432883bf11f90076021892b00820ef400e4041803a010c03c892b07660efc46880190dfa558c3708041008a01a41fe877b008f197c333829c803b010c039892b22a2229480080471156215c03c836900ee007c00e820b0dda16ac382862f0e41011e03a801f130e16ac4dd404385ca010c495922500e5010e00c878b134601d44e68705003e04b44e9807906d201dc00e820b125601cc37686fd0086011c45588572a46189cb36872480f31e2c03c891685cb204c00c407980320114021834907ae0ecc495807305ca1a0400c960d0dc201dc00f801d041601d4096807907c21ffc4c58cc90c8e548a3ffc3e3121d1a06aff839080eb01d400c892b00e61bb433b86fd025a007c02180450706447c1a4830907660f5c17287ff0d02262a3ffc07500320114021838306920f5c17283b3223e0c2449580730dda19dc87383e110261942340d16122ca194203ac78b122d01ce3c589c9003204b400f807500e6010c020801d008a01dc03c8681143a0f5c105834911120e0ca6b95228d0325843ff801912560ef434089b50b56207445887531027163cb6c47ffad9e24aa3f7c31113811e2e68980188f071fc4456875280d301a400c478184720eeca8a878b0b5501a61eb951e803300648739105128200641f7891700d219c4340890f0da62422340c01f12050a9637783b92b810066340890900324414096801f00ea01cc03b8079131628ac51189fb0d2e1d0437786710f06284c26e878113d211c48d588ad10b61af415289d3048242bc50e4781a20a04b45158671003e262c34b8041008a011c254858f2b6e22b442d86bd05b60b744b6868d0f011fa633484aa8f0704b400c8a2312121e0c4558857220a04b451586ef0b3604b4021804710265b142888a29140e15348ea87030e3d1e0e09680191446441451589090dde590447e4681825a294434042a5825a007c4c582db05ba25b4020804505491b4e1f194c880d3006449b401b97ea07a480087fe8033006c484801900ea01dc03483cd0716010c02386d3274a4e4c36e96e112411b4e096807500e60104022807700f228a44e0896d11fa287482c836f03d227b44f4406980324414034812d0d0301d4039807700f2509a317c12d003e262c313952280d329241ef40198032006e00f8068803301040228889220a007c03a801b003a01dc00c899d12ca28941e1820b071626ec50b81e9029a452a00cc041008a222403a807700320e2c4c68951220a268403a807300ee01e4b288077003e0074105807500363ccc777835b029a38a200cc041008a2224882801f00ea006c00e80770dd61a04105838b0c5e24849c98019029a27244e7895713460f0c0f4914a8c5f18bc4c9468180820114444812d0d0118be0208045111204b4484862f0d0325b4882812d14560f0c03a8073008a01dc03c89c107160dbc75c81e9143918be02080451112242437286dd220a01d403b9393071600644e7895713460f0c01bc36f1e65006600f801d008201144448cc907c201d400d814d00ee082c8828019137a25d4aba89528033006400f807301c20dbc38288ff061a1d141f080430082)) (q (ReplayFast.packedGroup 6 0x3772296c219043a3ada12ec52d04ba273a7a6cdcb1a9236846c98dbf02b63d323b5c76b1a1d439608c8aaea1c710c401a50df8dc21b7c90850c58b6a1a6433e83bd047a22d43a986d5040622b2857d08d215e291c1f28a32a15f423485783e10dc25162857ca2f07c628ca846c3131469422e19a902aa1133aa40da8cf2a10b3aa40cd8daca103276c8374dff847a37fa83fd0011f760c441f2961ca0c31bf4ab35059847a0ef49b350578cd2438a160d0170b960b0c160877a9083056c087832502650006245845701ee13c44218841105243e40009420a0871064a19503180764f4a817d493269d183e08093f3098e5402235c1d70c1e0154235903d050a276c4c15021a8e604740b9903324462992804d34127153f8e3d1822914b93f1e584836f16bd2db604095b4863b00ac18e4b6b96d62db2379d17314460f641e786f30b463f2c7f194752012408439e8fc70a1d40862bb85752066575a804d02b0e56144a7facaf1162e2b0cac28b4c9fd3097c5634e399c720d5c7a04fe38b4645cc51183d9079e1bcc8b88b911fc63f1c8b684349fc7143c28b857728393f2e2d190570cc2162a7e4c5e11cc13f1e5119173269e0f3c2d19474987b0f8c1f38c3c96db2db45ce4f9988ba15727a6c35b28a13ce67418f3d0bc23cea798c1010206104a788c47512950c76014831c9e0b0154114808692c705944b14cf98a024d4262ac4e717e73ff4a85401b861a0ed400d478185ba1e023edc7db1f512fa65f984d917d12a7627384d7153d2a565528a9509b22a72629c81f1809314603f8085060d1f9e38887e680ef01dc62a8c5e80ef01dc62984dd18a131167278e610d6e39a261ac4dd1f512fde2ec85d71f452dde57383e9159d2db65b683e917192dae5b58b7697af00fc01e803919f12f265e48c63188a0f8c5fb4bc997922f5c1f48c3497930f9c1f28bc89e070f945724eed87ce0f8c5874ed1844607f417982d09d9b1c241b04ec594322cfc5aa85b11695286650c85b50b662cca75ec02d006609625c8c03100660c725bbcb9107c62dda5b5c3e707ca2daa75cc3e1082139f627392ca9cf31bbc1dc94e49ba7158c31395389b730edc2444db79d8a3cbc1938dcc9b5f0f9c4bd4d858906121401a4d6d862a07da2bcc1cf039a35b400c85790d9935b60e781cd00324e8a6b4c4831435358692896229a631ba442588570c161c840f18369069531266248c3d09ce3112696c36f0e0a1c8a695c20b044e08a439b4d238eba1d7c36f908c9a270f3c6394d0d96ae1a4cad38b069a0f3a642468ea499fb08bc11a834e85f30be406e891d0d910a961f182a499f7037417795e093ef27dc9494c1d983a144a19ec33d03e9207e40f83e507d22ee24ddc0f3032226ea67bc231045a0a5252ec34b062a082a47fc8ff14b933d608793e0999f04049f84cc382ba114cb4d4b7181ee5132555c69509ba2dc2544ca89077a2aaa100d441091a4ca20c2c1150309034e01d815f01f21e12009c21f2d7d003610880130f56034c006800f040132f625c80d899770f9c9584ca5881a08ac1a54c9f84a20fb416a4c598e1e18fc8b64bd982d24fe25e9c69f0d0619aa5e6c6830d91032ea0880ca8f0719f41e385970f063f425b8c5e32aa21ae2550c2dd1cf12016377880494fb19c49619292944b1bbc5124a658136063246dc6f50ae2236c803460d8cee18344e54a2b820e0c1a4f8c9f10bfd28a63998414944b00f401d83b92b29288e37985a30eb9183688b803d007e1bb43064a2182b60d5c4e493eb206119161ad92b8803300643224a1d80324baa50dc0192a85285e00c8f4c942b0064a7f4a1380323e62366c0190d99075600c81d4941b00645324a0b803256e2504c0191fe9281e00c95b0940b0064a764a038032541a500c01929cd27f600c949493f70064a47447d803211f24fac019236527c600c91d293df006483049ed803243da4f4c01921d9279600c908893c3006484249db803242024ecc019204100d600c8034810f006404349d7a00a248a4eac15b12d9274e14d824d049606324e7cd1b04be3b1a4e6cbcd07d20f9c61b49cb8dda410a2b4c5690be91dbe3b7961e8eb74f8c3ad49c982b605124e1c15d0a4a12dc50f49c1897217442788fc7287126f61e2921c89e7117427944eb8ce613aa4c4c6971311258608e896092b7013c4ad490992121e8a47fc35d11fd23be0bd88ee937704549e442a5861a0a924dbc04f294926d6247967c8bef16ec2fb49b18dce57c24d6c03d2c0d2696337952493031bbc652490f8d462602053c0a7121d12f626c84bc934719fcb4549a182da07424cec16d27f51086332842093371bbcb20412f82ae04ba481c1111205120622796a887a30c4c1e84079890201e24cbc2bf2ae126560768cb4932703ac903496987e225a24c8c6fd246d0d2e37e834a86a31bf41a8434d8dfa0d324c7c5c52c7d263618083cd29c1262e37e8b70931319d49a949878e822a824c2d497205d260623a951692ff198c8f3497d8dfa53ca101c7430405200e378880292f71bbca5d49798cc255b24bac6e917b125c637594cc800b0574002496d807e506a4b4c24721c9259600c846d046643da4b1c21d276504be087812e80231234a50879f017a001c008801c92c305cc81992750319257e37e835292bb0a0ca4f495b81f65a924abc157021e) (q (ReplayFast.packedGroup 6 0x52fa065c70d24ae3f2c805928b0dea45c494d83df21be0e0c8308315082634ac3bb80cb0b1e0c24066802d286e47ca184c3df063e15c4656830915264742184cdf71989032e18f870d0ae245c42c59475083e198406588cf1bee331443d8308a5371a9c9b5528b87f6439a942cdc50d6e379a92bd5bf21ce1c3437a83fb0eee4dac1ed900b07ae4a1492b85170b1e0a965e38a2f146a28cc52282a514614a162b886f51bee495c28b858f0afa3314934c29324cf09fc33552578dea15d48ac52539d4a377c0c78e609db7494473d4cc7998e3aa220fc6f5083e145a75acc45203e063c6ef48958c82021a43dc8951d69204e43d88131db63c52928cdc5031e393a80fd01f1cf548de90584ff0dc5366e0d381ad032a366a91ad39d240d39660ad8db48fd3198c3f44ce586263fda670cce519c234640c88e5899cb064c0d68ce4a463462c2c652299cae351a8fed20123f9487631294bf03be407290accef147a28ec2d88a389e3b2ae416e8ad099df291451e8a39148628dc373914e998b33bc78e8cc50322367278ec18f0346338a677ce4319de065c78e4d6d9ada0d32871c517094654c24edc9db21c6108a6b6cd6d06913b6e1588eda9e0f11a47874eb58336390a759c9fd069937de8df8eb509b22cd26dac35b0019367e0d18a929b2b0c541a74d27809e012c6fb4d09807e00e46844277851209da690cd211a4e3acc10d8f06998f22546cf8191198d351e0be838a99b728d451883b91489224e4498d471b6a336c6ca521199be068c6cc5105876e0f1461c4e57810a4c9a670c1ab032a33826e8d6bb0672481a672c1a919c921ee43d8812914f1bbc4534dab94ca162a6d3c7e30529363e882941c9b1b09e4145866a8fc705dc82387e32d7533c6010818c99db51ac0644cc19b9e063c72b4cb78cc2494a5fdc65f2afd2a766608a9d17f632dc0da8daa998333040d481a5035a331a660cdd1034e06ac6604bfb83662fec6784a9d99da2fec6d34a959b1e3632549c6b3152a2a7426e8a9284f709ec91a520ba61e12a2903c177238d480e34684aca10f042c1a14f2f83b207ea770c66f0dd24d8c8434c3f9886137461f4e179c2e3cbc1ae8ee0a2d70a44a305159a25a10d2826cabb07722b2a638cc7116a1108e21180349e6b456c826932c9cff05849ed4e6b9cfe0c9c7354ee3a60e1b8a674cce91dc536368b58d8d02b6369275ad1bf164d304e3598c1509ba304a690cd271d6934266908d089de301340258df099d303e46744ee399d203f407a8cee997300ec01e8039197138ae23291589c33386479a8e2b06b63bc270ccee31c320d547054ee386ae0d7477151eb8dbe145a276c6632bf1139627684e5164d479e2258a6a853f03ec025815928ba0a7a6a6c04b1a99458e0ef80349c13012c7044d6581f23592760cec11ac9363e0af8d8e829705640a581c09d8303f48b14d27843e085c10e91e11d81348669386b71a413c766d485011d453c6678e8f189d6b3ad48f0c3531dad3c7622b845f1e393ad610c82211d69239e01e860708b64eea06bc8e72202035a20ec399083a4d12704c04f009a38226a6c04d009235328eac055044a021a66ec6972bed2fdea1c92db19b91f6e5fb87da80231234a2080110f3e18b4414842ea3a703dc0758d80a28708848a151d19d4a04d46ef51b381f646ca100c457040145ae0b0815f02ae37ca7cfc7b90f425132791c0fb1e493c66791845b1e3121f643e837c97a33c0c5e84e7583e60dfc1a4437986b60de222ace751f5611547ca4e7588be11447cf4d59845608c41a44d0b8f661ee488087a128721364a314ce999d203cc07d8d0a99d333a407b8e749aab45ac6aa80eb19d132b66588cad1ab146fe27384dd164532b607b80f11959356667780eb1ab132c607980fb01da32c27a6c9cf1e99363e0b281591b1d46e602880ff010d46ce0768d809acb4b7496c8d64826b057c09a81c0a35312c4900516b81e603b4657516988da15ea50dc5df1e49107e2c5841f143545968a886ed25c1032e065941100d627f205dcdcb1c3a345405d8d6e97d3056c6c940a584a602941694be1a50a0b825efc6b317be2fa45f0516381de35628b0c05708c6021a8afcfab0bbe3ed28adc15f038123fe0ac88fea2af03bc07a8caca2a7043c0a4514ba402145a05dc08b0175451602796a2801700fc1be880b101e20ac00590cca28711849ea4d4385520ab46a1513b8a7a054a510c115144144c60af818f288a4cb2895c57b0a32448e44592b726154486232853702e215ea88fc03f23d54476204834b25a20a0c0159442994b0dfc652511788ae1064100510586725aea87fc4b728ae1ec42404ee581ee1e143c891010f3e50e426b80bc9dbb1bf419d86e29daf3b7476b821f04223b9276bcedd1dae08547834edd8426088410e8edca1ef3b9c1088f089d770c941948ebaa1eb0884a9f4f91844a082a021c15706ae010c7c5d3eb06ed390657f83e915a9370652180b9159130667e38c189127351c0d4889298e32d7c27384dd18e136f638b85489b6b06640ce8cb69a8f3904b69400d855600324abc451096a255a05dd29b01750c266de8dc11b6a33146a38d9d04be0c22694cf8b1f2234f42458d289f2312342478f909f173e2c69b84911f4d43be6b584b71e4143b67ce84b9096a35fa6eeccb3096e34ba4e7cd49096e) (ReplayFast.packedGroup 6 0x12462488fa51a7612347c749cd939a300463683e3189930064e68c0083ef0a3480d807d03ed34d697793d9285e501423a928c9a4b41b483889c689231244692848b1a69124624784911f0d1f7632f866305a10bbe55386710fb90bae17782eb010d451e3389556a26f0e941fa50ed84563f82871cad31e062b426c2cd850b153f9601d91469553015ca0b844522c52a1e7f286bc94d30efc1dd8aca8fbb2aa45348aa7150e1f7453b4fe19ada07f27cec02b03ba22727c9cff324420eb2678d6611d5234f40c88e64942733c45094f35a3a24ae40cf8c449caf0e0c20a4d0193de340225dd0ed09763e726e7cdcf229636b26e7c1a71b9d107e07880fd1ad50cee19d841e9c7703e479a4dab8d164152536d65d2aa91dfe536877e9b3703d407b8f248d031a047454d8fa5b2407a41dd1371076395c6d04d559f2612346a04cef99b2068c6c94ce39b363552511c1a9034a332a281d2110322063c65f40cb9cca378c0cb8d3c808f485c065850302ee0474023813d144616fc282809b0a020b5c2c18cec94471c349ce8a64808f140c28090d50a06011c2df817723fe15ea023c0cb0a06140408e81770e1a011c37a813d27a253f42ba80691446338c3f183d1263236aa023c6b3008e032c281870d19de1a3c8738777023a2612677c50114463f8219dce331df20d6c79d40478196140c02385750a0e1c340bb86e30676288c14a953713dd288e0bb8d8e86770cec1179306808f141c38687372826011c3bd85070dc6076c1fe8294808f33dc02386e306824c1a281c0cb0afe140a41fc7730dc51cb65118e3a8a0716fc67784790e5a0b5c41f80cb21ce1dd43bb92d328e21a34253850321c533be3968ceea3e70e644c184ce99df032c16b92fb107f171c396883f01961acc2bf84a908d247f241fc5bf23e6032c67786f9107e1dd42bf86fb0a2e30748ac483f99de47cc41f80ca99df032c2bf872d241616bc2a68ceea5bb367cb2e88c0907f15fca8d883ea5b34ae40d192b0907f1be43ac865f0ef620fcb6a4cef8b8e33ba905c5f111dd47ce2df872d019616bc2a685c70afe23bc9248cef9b3e5974677472d8b7e1cb28a5c1ad1ba9373e0d98e8a8e5b1c346e7872d01964c348a591f322e20e9453251f38aee5a0c39991cba396103a8a5d0e70eee373c396870d019615fc96c920b201a171c8a591f2995f03dc07e80f1195d4b6687380cb0afe373c39683ef2a364d3c28b52b78346343a006ce7b1aba41846fd800d1ce54a1618c8034a39747b42094dcf8196373c38686f521ce0fbc8b6d30d14c9373e38680cb0dea1cdc1c1857f0a2e4c3c986916d250a373a8b6c3ef2395373e38686f50196373c2bf8517261e1cdc1c1916d0de645642c1857f2a064ada969d4e928e14b4604d83a103194b2e8ef84cea56f2a74460529b9d4a499e69b81a31bbd367e7548d3d1f4e367c6f14dcf8e1a032c0bd96831b9e499c942c77b0afe4c82933c70d0dea0ffc39b4dcf81961c342bf86f50e6e10248e885c70de6565c20292b9118237dc0d881b51b9d41867418dfb06b639ca760d0611d82378c0ca8da0a45b063c0d28e5aa42b1a34933515782ae058470e50df95f22adc1de8ae89d6b407c6228eb5031e4a1286ac5050951032e86880ca9b3703e48ab4d339d82366c699508584ba28b2830cec1031e069c7324ec1a10a3912255c68d240613f42554eb1832e066468d4ea38d1a0a6a72bc1a319cd35969169320995305640b28e1c945338ec70a8a238d6e38ca43dc6b71f0117966b28ec0883f3c9477c8f3b1c66107c6c044c39d6236fc77a8ee71c1a0c9c021441f81de056c00642c186ba0d6c79b42bd9c5e38341aa8e1c854b0e0c1a540cbab7e0a9415e85ed019614042a68fcb256d0a9615e85ed11de032e15e84ff0bda14042c780cb0b5e1c342ba85770b8e179420f8a93054a0b042618cad10cb3a9494d8e60854b288c806841508220e0c1f782a4883f224c83084150e66107a2f2ca23201a15340dd81d102120414080887b152628f451c8a37148a28bc2f286730e8221946c08ca91e4a0a9cac0487b9bee591215ec5bf0579130e9e889ef2a110af615e80cb21aa153416b85c70b1623bc72b42bd819643542b888c10aee15d437a870d01961acc43d8a29153a5074b5d8ce321be1054207858b0eee130c15e4a29a0c228a472f487ba01a15d437a870d0b1645c443d866509860ffc8f987369cbf407c622819523a1395e33086652a1a4854670cce121123a2a15ec2330aee15d4a0e8315057a12ba699cf6703263992671d41d066a5aea034c10700d123065228a37118228f220fd01f188a064c0c78dd4819716fc20f80cb02ee15ec85085011cae153466395bf1f9637dc90a8ea31a66397c0d58ce29a6706440ca8d329d47598c7514e578b7e395a961c5071ba14ae66878d410d6e34da72bc41f0196141c72b81771ba223bc3ba8413067e0e2a20fcfcb083d4ac69588dc4883f107c06585ed0a9a171c47792b79bee494c90a441f9f96107a958cde70d6e377a43dc87b0ef54a6e79a8dde883f16fc065854d05ae171c2c588ef090a032420f9214a4af032414994108197032c0bb870d1b1d47467d38f290d6e3ed2830c10727a201a2663c2872a1121ee332858a883f597466340cbab7e032c184c3f921cd032e38680cb2016039c016802b286e)))) (q (q (ReplayFast.packedGroup 6 0x6e33d801a98eb2cac26b8b38918333bc6fd40bb817623042988c750df24b0c28b86f90ac214c41ec83cf22e6456263ac5a301752a4e6da8dca9183486405d42bba3160aea221c44300690b0e1619016914f323c64384dd18e921965499266868719c4271414b86ae372a05dd5a3017504d68f68ec0817702ec1fc8403026a3cc486e901705e60d0a09ac0bb10ca331c1fc84070806146409a85330a62052c9618df7253504d665693871bee3a9469b8135118206ac7d341358a9a163c2808ddf24ce04d418f88a6868715842b28342829737dc79d8ea51ee638cc8d98357029521962b080bb10ca014480b856513e92a4e2ec8de5034634fa4e7d65b136a3a942e98fa8936b17442ef8eaa90cb46bc2978533090e02ec20384030a3243448f6857f195a12a42828a9514da21944da91fc90cb32b48fb89b524ce273c0d18ddc8e9719c483a96e48a9719c483996e489ff3c0c1f48ad2817713fc05d88650e961014549968702021c5c2bf95a32636152c30a88c8998b0c9c75b44ff8176140427f886502f610141fd96910b423f646628df72c8a3e3a662c7170c9d323e2738c8694b3323c15482ad1ac5238e7848e151b8a010c78b48d19bb2347c0cb8e5c8ed71dac6e24865817613fc2b28a9310ca1d2c23687172b4629640508d65046a08a432788c890cb02ec4688a93285e17942808fd91bee494c43248d19fb22a4c471856501761d2c23685630a02163c28c8dd11bee23446628e3a91c714e405d84ff0ac6448429988e29ba339146d68dfb227e44aa468ce151c9e343c6e288d11e4910fe20c844f087d26d64da81c09b6b068c68a4d9fa56e3712695c1df1a5526d63e987d50f7e43e46cf9463136a35426cfcccb111633626c7cf4d031e37bc7298d531b6a392a6b2ca5901362964050908694b34c34943818c91c74d0482086e28e9702ec471853909fe1d2a471c0bb0a0213fc52c9691203e238c38b915e94b302ec2b18a931452140427e85650ac2146495c8d0900964ac40ab8a592d0e03a4080840507f6222c3e087c50f7e1ed43d692d9063e47843c28f1909ca36044c982ad1ee52a4e2d080ba94eb065c6224a59a562363c8954a0b911610f43e249b58fa61f543df90f9283e051a471ceb52562238c07c8f2291c728a428c921091a3444c44584e711a121b608a93c48e5b2c042da8b0e839734dc0d88dde81771acc2b180bb0396493494e41cb8176158c359886d03961cb485992fb00fa4a72396c587039714c443680bb08da158c35981cb25a2026c98785830c8e01f467641cb8a6214cc2b181cb25863b0439648c99bee0cea436c86d0aca232482e8586919321b46748fdd216623242839326919329b46cf8a9323fe3a92436c0bb08da158c35985330a6214bc0e592c31fba191c11486251aca4b72396cfd31181072e8b986f91ba226d205dc0bb2d22072c29980bb14ea161ca7e812111c64b449258a64839702ec0e591d1203e3e540d38e5f25621156a09811d10da104a0e5c0bb0aca15842b185310a5e474480f81cb25a25aec95881a70e59072e72f88c914b102ee05d81cb24da31b20e5c5630176448429981cb2d0e040426684bb1471072e05d85331f2902ee0e584050aca15842b18a0b017631b4819811d25860f2c2988a128177072c1fd84052d0e040407480bb2166486446040bb94521464298852f2586115495886d126161ecc3df9153242a0b7c10e80ba94173cd45058505095234a451b41cba3a24ae480f81ab03963e5680f91d11f4a174c51e41cba57233a4297853123a2407c0d584551452056496192b126664c2c3da87d50396177c7d5821f1435296680f8a2902b211547ca8a5894eb14cc8594a599cbe28f2505ca5923a126d635985610df21d6428b865f0d1610d41cc802d006200cc0668ce914da282c8e8901f256228a422a92b9136a012c0878a751e4a087c7d54a0ba53a08a450553278e2e3742990ca43148e28d408c8a328edf1a4c3b744f38bc213ca8b2c67722c9444e07991129e070f8c7814cbd81e232f217cc6a505f12a8633a8aa0a5d705b4b3d52e18ce221d2475c21911d54b660ab9338a5a30494968515382ae454a73ac3d71ce940be0b99682943b08bc817433d845a0cf24c7c98f143902c633980b092a301344a841ed807a07b25bec03b16f9281e3428a06803b03dc00e401381fa004a969c6eb26e54abe37792ae94171c5c50548a7948e28e451e85b5114d321e64384d918f5391e673825f1c8d4a361cf8412914f28e45228a3d114e28c243dc87b1ee5457e371930d25a143ce04389fd19f93edea088fb68e5b4ac489585af0a661cb470a4f95a3a2177c50d915f1f2a03e410f90f28e5b4ac47d2912b0a661cb2879c04f219d41c6344866a94b34ac4838912b1c65293652c8a4d0232292a468d0f311a11ebe07780d90f5e0b8290acf171c2a0d5c78451e1a3c23482908c88b0f7e1f4c8ad520b9cf63574077800ca3ff3ea46ef93e91c650616049818493ab3a0c73d8dfb1d3e3a6410e89d4a3fb357497c8cf29c773a946ef8e3b1cc1458e2ef9674a29741f4802947aa0e34ac462292b922ae4bf42478f9f81ee3e7a7dbd21520213e967d48fb71e5531b663691d09f1f377c7b98f3b2d3238ca7c3c5cb08fe162a69dc6b12b1252a2636d2b103624ae2626cde5036234fa600c45f0c6d) (ReplayFast.packedGroup 6 0x3a9c7318f791e7a0d5c4dd4ca18426087476f4c75996203ac6ae4c638602528a552c09301e22a940c284d7280102ae12b80aa98c308b40fa4c0ba37e31d23edc7db1815315e7e48e44983733cc2f08d36954f091c99a47db8fb62a9a605c7db1d4d23ce4798e6283b30764b344baf811a024c65948f39e4e3d9479e8d3911e637825d4c0932cfd23ce48192a911e52e5607690de97073dcc2ed8f7c85530aa410893428e5f19c493f47298e5e1ca43714aa79d5617547524aa581d62a8e0c2939525b526ee71a89bb1a711d861ab89c8874f1a8c17b830523be156a076d04d076a0f0c58f409581da025421340ed812a03b47eb8fdb0ec103b607689e5012a0e9c7d94a53a47200d21d3c3a7012a46ba1d3c0ed012a3f5c1d38c6089472a9c2518a52874f1614332866129fa4bec1d38aa49313092c972451d87da0bb4909840b03b60a52076c0ed012a161a1a3c10f048503b67eb809501da16148d7898908fe1d847b48fa900ee30541dc8c1a81db060404a8fd701da26242c2847f0ec246bc28e834716a1262637e89838a260474509476194322d5228ec6650cc243748eb8982868f2e545d78b951ccd03b62c291af068d025604a8d13012a03b455643959172215c45d87a7214d0bbe314898a81db1d8404ad07321363f5c1ca809505de172c26384b1280a03b47b08e891c4a3d7468c8f5708ba03ec2928cc315462ea442a80b92b1503b651e8c0b16a502562e584b1072a0bbc7eb8b5516a628f45618743078e3d847448ca11aea059c07681c90fa644047ae943901b2446c27980951311128e55383c5078e2e0a1cac3950b964cfc2c18fd70a3a28f454e84a3244659dc14a88710829128e0508aa509460bb4070451d98ae28f21cad09b1fae0bbc2d785cb072a40dc28e922307c22d545a98b05169e2d3437692268a3b172c81b84b11cee3d846508e2518c62d545a98a3d16822bc45a787090a3a19c44c34e7796a628f41e28af0872b06047eb829d16aa2d4c51e8395162d31ee376928298c73d8474481671d1238946ba80ed224207221a1c3bf06850bbe1778f86868f0c041a342ef85de3f5c630ca3d2112593a614c1ab1d152eb65a98597164d29de5b6840a93a71dbc63d44a383120a545fd89d320de0d4c53b84a315670fb43ee4a778a2240ac20a44a38732133c55991df006601f40fc42ef85de29dc5d685cb29fa1bf428792390945302e1e38ac294ef0bbc99f8c290312092c2e586fd0136143c53b8c0b0dfa1a3491c8a0c9817302c1cc8033123a11f23ffc7ff18f530a61778bad8dfa026c2898139031929de08382fb03aa0322177c2ef18c2318c2e54a5394ee0f0c5294aa7975a2a9c1e08c2898c751c403d94fd291210c4251c4a3014e40d2630c2ef1fae51c403d90330302235c6304baf975e318a630cb51172a3e92177c2ef0b96092c04d8aa501921a3481a4aa580f60bfc81988d72bc50bbe7eb85cb14ca546c08e851118164c7c6308dcf05de2a92630c6a329f5302e91e92fa972b302c63083c31729302e6148c0b077a2e0a630cbad076a3182738cb1716a60ee45784df3850643b2002c3570009359e0ae81691be5356e6b38e771ab63a046fc8e591ce1386e0b281591c3542ee7d68e370a4a3e6a556d0bb0b152a2e868956a94af2a2c55683bd14ad457e09c8d84a2b3020c1c55089a11206a40d68d3ca20b373c75481a51bc541d6344954c8ec316b43b086f9212e41d42874c5d945e55945234c57a67e0284aac8a9c987744fc5b14c11876e3172602cc3b220a30141f38bb695232a4460883bf186530168828c0494f7303453d8aad07722a2a4f5c9eb2a152a6e03f8a9a914f229c62b51438e1e108289fcb0907ca2c6a6eec4e71c8102466ee8b62811f0244047885ca2434c943e94d67a24203e40768d66a24339dc0778d5a97a32f44569511382d2450a87dc25107da51da872c6f70dc24952647c67f191d2dee1e38b7a949b0ef45264ab3886a0e6403f92ca951f2a3c5598ab0979f2f3c58f4bdd8dce4a925eac44508452f163808bd50e410d1e3328483263232dcb19807b29464d3c28785110dba1bf41a3813c94df29bc5e28bdc98df31bc5b250758b9604741cc818d01422472649c8a719253f5e7eb96588b9f173c83a50dd8dea143a859c67d28d9421e00c87348493092401a50759d523eb42eb8fb2a0e73e1c2c35041823a563a7ebd64d1d4e176c75245cf8b9e3f5a7eec6ed271d3f5e75585dd1f5d173e2e785d31d4d399e5618b352af62d4a214c4290791379659f90d7159936ee33086650d9131bea9a8b1e9807300c87d8c6e9a8b5014066809f09a12a065408b5e9a87379469f81a31d552a0654590e5150125ee5848adf16362bd45b083e312f532367338d3f032e3792559d5531565317e38b95fc9883324c62f81191881320608c8b0498af320426b8c8c987b350c6dd82ab1a892f965f28c3d18ad3eae621836f18513e5645c880111761e9c0f48c899f9a32241974c9597ea3f5c9534c2b8d4253e25d7cc9518563e545d74f8f8cfe3e3a7d2cb5315e22c5c5618f958dce19fc1868f8f847a126a7a6c46d0d953c6640e94849cbf014402b84cc9c7713ec1c8823d1569377e35196469bbb2c6c1f38ade9ba316549304db58d0a55723bec3ef0ef93596156968e99df3f5c65d4c8f8cee2b12643c02b2b49)) (q (ReplayFast.packedGroup 6 0x2fa276ac21904423b526edc03b007e376a7a1cf431bce0c9c76a4f8986ba3b9a7c2cf852ba239127c2c1930352339a70bce831ca6064468a4a939c2e382c54991ed1e653e0e7418f33035a3cfa6e5cf3f1b9606c468a4f7da22a3bf69088efd1dd306d40d98cca98d33ba463481a1036636827b1c24b24413bf668d81b11ba93ba672d8dd503363d9a549ca931d05385e74181a51b95382e8bd8e829b63471c90381551c15365e6d88e171c3e0d6c7744a23a45a0664722475f94461a02344d5bd0ebe1a246cb4a23944633cc0d78dac9d773d7c69b819d1cc13a865a88e712add3a6660d819118ad39ce7418dfb1c8a3a4c5ff8ea51d3233cc7398115007e03dc10982729d2f064c6d04e959bf6222c6d6489189ba2242743c6b71f6136fe7258dbf032e3412634cde31cca06647b3448989120cea139c15b04e520967938c69104926a602d89a89c871784ac88e629c1f371473d81a71e51382e79c920b067617846c18f271c6a396477d4d659e52361c69e8d651ef9381e52c8f171dbe0ac46b54e058afe29b26a5c07b1f9133365bd8520998b1afc7a8956f139923d647a820a9957198c8944ba98d4652ac36440af975202bc12f967f1a952ea66558ba91999209670a8d6b242a3b7c158882491c7238c6628dc49bdb1a7c3644d919b22063c6f64dfd9c6e3bf479f8f291cb2361a6e6cdef032233626e4c45308b23e0a6cec1911a71363e2f28a951db6363c9294d99a2e6499a66fc1071b3932fe65f819d035e366265fccbf0332337a6d8ce1706ae0d547024d9da5ba5432473c21b11cd359e29892069ab706c46e64d01844e5af2660c3570e3a50ea602c48d143d207e4e68c0506de207a634c16902ba383a629c1752c3130868fa87a31f3906f65f281bd1ab530460248b8b855a470a448c891182230825c4cd010815049e18d81268887397c22184cc9353091c5c482988adb11742288f9684e70d5c4d4404d971615b47d0845b1f09001e026804b000e37f46688e0b04e6381a624cd9d19812ffe5ff8ea108b23a525ffc45d08ae3a5a5c5c45d1b612e26947919f059d2dee5c48b8b16f52f960b38d66891312246094b6b96d60eec1e08c5297932f945e48c4909ce31a41f18bfe9b63115c22f8f8c9b531e8c8cf90668adb11642308f888ad715b42b58086912b18fc44a4cc199823a1a5e5c3b707822e32244cc71114e01dc38083b7091204645ef8bca99df33bc92543239d7636c41918dc899df076ca6f4c93859e0414a21922119dd229e4538c929b3b36a40c981a51b3936a672181991b51305622e805c9827304c60a4c21912230824a8c0ef12a1389e7b185251c4d304e2e68c132511311e2858c46a5bb041cb5c849ea597372c72981971a2914862908e5a988f05cc8e345219d62375228dc51b0a4109c60f4867b04e130fe61f8c469cfb16cc73e92929f5f3eb47d78de11a7215fc0cb8e62a55316c495452b78322398a954c4dd103534b62a88d2c9f2b1bc47ca52a583d21e0a78cc1e3131913ee1f38f1909f54a7631392e0a50f0b742a54ea78b2a3882711c6eb1a59308e2d79598981f1c0437389fe96f70efc5bd4bb99cc656447534bab8d3622d2537ca6f078a0efc5dc4b9ba57e499c7604b8197022eaa5c4cb8b1712303a5c5c3c1076e0f145cd494d984625341e28b8a8a3f147c2958e22998b3314784527f86ae2092933c0cd1fbe033a809c6e72b6d2e061e283c71701345e33f901299a71a142564c3399a6345a611cc3307822ed25d3cc2107822e9a5d5cc2307822eaa930c6ab05a9495e53693ab19e1495633a82dd047209ba770c6291dc143068608f7ca47b3a2c68d81911cb5484669e8f67035e378a904cd1f1efa06c46ec4b89876e0eec5c451ff8d52110431f953a840f081c3208e4ca0cb1b9c38f4f5987ae27bc72b4f558dce22ca710d26520ca4ab2604cf591eaa148c71049738d56082431248cb916e1e1c4b9488d876e2232190c8570dd619bc3148321119522461e283bf1811220618588808c07180c27b8890a3fb1aa472651e18dc21ce28efc6f92411035607880d4a3b718a45df42d9890a120c16c8034a3af3d9471485231ed122263398888a37f1bd439a518ba2a21d3c33f8ac4a2fb31045a848458dda21143c3860925ea1d52675c6ef0dda3092281c50319d544860679011093e1274342809f094d44168b98cc6a1bf1b9c8ed92ac9c5705dc71550c19d263d440ca81a7035639746ec8d1f2826472a839cdd51d16063c72d504d951633c2677c02b20a20b52446c3e719de22326c7cd8f001940d68be8e7a97c308745f04c299a3630a47b34e3f903a22c4b724da5ac924f42675cda519d6065c71f4dcf9b9e44147b3501f9cb63a2c91681951baa14047b34255988a407c0c892b883c3095418c81e09fb715dc2ba89f49f9346bc97d80c9013e16327dbcd1f1e2e03d47404e5981de39627d2d05101b53d8633086650d85309e1e28c26884f168c2134f5d8dfa0d347abc6e10e6d3a2672a8dcd032e345a740cf171c5e35ec79b8e591de9394602d90c0955b168c5564dc79c4a162a688cd111b8e065c72840439ea23dac6ea8f331c524524110804290f721ec78b4e779cee495c0674e77894a3eda53ad2b114ea4ae2733c59718ed3896330866508f254326bacf4d26393466075945099875094ae349bb9c6a) (q (ReplayFast.packedGroup 6 0x51420a827f8d4230ac5e683de84b305142e38259214209fc2e2951b0896321c206829387e252fa13fc1452516096620a8c870b06051413f809b08261ddc1f8926907be033412c907084ff15fc643951b028a171c2e2841307e229b48198083089652fa0a2c27f05522ab4154827f11920a4c850924d028a243408296871297191c60f92b1188a06647cb490da14249342908c0d0c8e29d2154c27f1f960aa230ccdbd1296172a154c1450526232413f83fb0766428492683df0c322434082828d1342074499f81551c4a162c868858f019200b4015825b0c8e10d43068d21009a5af416782a8921b09fc8688293249a09fc0a288c92596186485085af121a163c7d78647180729d45af871d1a8239a40cb8de6921b4284a3a923a8c33428498e96870176170c082964521a2243213fc8c9052605142bf8c870c320414a39968704fe56f4850924d03f2191c7508c030b2a307c95881b3229255bc6184c1f96be3034ab74c039ece4744606427f85261864a3981052d0e26842bf88c9214249341fd83db04fe4cfc64386472d7a46ec6fe8b83970621ec14e8595179e300a5c1cb5f187631043fecb831ef118662bf81451dfa0a4c0a288c90ffa15fca8d90a107be41d421a86192475072e2ed81ca8c33428498e91eb0c311ff62bf8efd07f6160c2bf92032a36428491d920921421ff498e490d98162d3a47acfad1a7206c46f048c98526232448688f50c9e4afc3428c1e98ef31bc61fc3c5077e2ba260fd207081923d60828dbb0b1639dc32f8dec83bb077447a42e185c21daa486d38d1219274e01581f4921b274c48688c9028a3332609d0a128ea434491d49d3921a274c2064bf787ce2f3c1e28ae893a74a441fa490d91920f7c47d857d121a1a7c13d490d8d0e457247dcdbb0b15232614988c90c9e51ca474c6852a992326464857f028a3bf2464c64f10db4e341ef464f8d3e53e2149c29310da15fc0a28a6c852721b42bf864f0b8605145328023052651c416b8095212e0f7a436c14510760a4c20a87f79f960f7a149c64f082a104c13f829323320fd2327c1450c9e15fc536864f082610540a292d10afe160c2e5861907be49a435583f48c9f21b4209814507c243447e587f724a514fe29f864e90db104c20a8fcb07be1a1c90347fd817630ea30cc6f91d3a425a2b2c531261d0b963da884085930d5456841ed8aca05fa0a2c61905ca051488a93ab2066546c2c1857f082a104c041848907c216bc0f682c889131be48fd42c99fae0ecc21a82c886eb23245a742c98a1e34a43728c7713a631e20f6d38d183e0f7a0a2c61900b20b2492690a102e65a047e5813d01d2040424484b10b8611fc98e858b0a12051423f8173027a00bc02c82a10d6252a462386110c3607e416795e107f62dec7b58ec704ba38a47898eef03da3d920a2c009021a4e141fa833b05c23c2490a8f1b121a2b9c5858ca106ea05123c2c1730d9a0dcc3088c4689130b24b4081011f960b9430c878509121ff420689a907bd1ff61f083fb1d761fde4538c1300ee31c438086eb076e046418694b9187d12260b9813d005e5a04080924d00b2082c24447858b960b240b9813d023e36ec2c584c58a164a02170c3f514b2438c7db42c99f9610541ef825b08260b9430c80590f0a385c67885010a1240d410e83f505421fdc164886d098e33a470482e10ffa23a465484c517ae4d0c47d8dc9256d21b670b9035043a172c674851905c21fec3fe87c310a623a46548dcd10da398c730845d18ae155a474cbff1d4a3bc46798dfb02b623a23fbd03519c60b846ee87f7132a440425880d91aba1fe66a9819119651e1620a83df0d0e48420a2c7910f0a1eac3df8bf7028a353a003c2c917ae33a417391c30ff243e40034fbdacca2f563088372926304f40368bd500691836498860d127d0b968689115206604748b982e49de72d7c5b187011de50b9620a8081031a0f7c01581f905c91866817912922b245ec20a83b304fe0a4c916917d1b621cbc2e58717258618626d8c02b005e3ef4064472f88fe4ad230cd02f285e4f4402c85cb0a9216bc30c8d851fae411c5a88b5516a61cbc5a786e50e02584230cc0590afa142c30c833b1b6238ce6fb8b4e932b172c6fb85191cc23a947198d8110da3f9c4ca52358a32172a916d12922b240bc20a82932423104c903d16707e945f689490d0a2f73fb48acd0d124cd44a608e8a64a24302ec02350ab82125a02756cd411d5a06447344d99850e36641ef4be597ca3a6460d8c571aba418468c8dfa9f8f490c41d4f859f0a48f26e0cdc116593ec676492ca9f432aec5668ab902322b22039c3db00e6493420a4f9d94ea30ea471d22122410aa66a688e30676130c4bd841f055221ea74ac1052b5d39167228d5d28523a524b1c45d0bc224b44b14d11954e088a65fccbf1a213dee5988b2d1eeb2c4408c8afe858f0b1c1fa4f15817637765af8b0916c6046458d48dda39e00a446e4bc9853a37745e44ef396c62b7c57a8db916353b267e38af491bb576c06440458fce1fbc46e846700893a7e3ee90aa9d374fbc1cc88dc9d0f1f6c8be4e2d9e4e35e67438fa294173a6c6d68d5d1bf647dc5058e9e96d7141c91a48138a422dac46840ef90263c547798ec91ef638b46bc8f7501de07b27cbcf5f1e261adc7b54f8d846a45643234be9a2ae) (ReplayFast.packedGroup 6 0x14442128fab22ca07f43238f431849035e0b480091bc634f47948d871f4e00ec8e9821d055a117486680d71716215425884dd246a155a2b6d0a12d0e4c742988565017648dc6948c1889a715fc1448405080e445400f839f07460f3c1e687ff00a2040466792eb274e51ec05084c90d965a1c0e8890f05a2184c4b98155003e062401a84170ffa48246e588f51c6e378c7d38f9b021e0d5c2b6852509a51ffe00f8289080a101c1e783cd0d3e1acc9269115003e0e7c1d1902503fa372c2968d650ffb2eb42c98595165d1fde18592ae8d132d4456d8b53158626c45a645a595ae2cf459c8b3b157e26c459b44ad8b1e2bd45ab8ac716c22c24764830b13010a2600f857f05120e7c2d78e0527563f5c1e783b321ce12265a88b4f16a6451c5aa42898afe38149d5801f079e0f344748fd705124e4c36e850f084a2eb45a98af1158627145a64289803e0f3c1cf857f2056104c47482f727563f5c56d8b51079a0ecc2d782890ffe1a6c59390b316a50a2659395bb158509e62e182d684ef315c73140b79dea0b0471740439c86478c505401f808609e405b827722b2007c8558f8484f309dc05b804320664eac88a91292a3615fc041837516f630a213bc043003e0bfcb4082ed091209dc180917b04f20a2c05b828905f60b6c2d790d101924f446d880291b0a473c09e840f01060f843238ea1183e46345e38a6f19be1a5c3bb8a912a1622ec42d86bd08fa302a244c043016e007c17f968104ee3e12144c5011b8e338213bc043003e0bfcb4080b720664eac894951b0afe020c1ba8fd71ce230a205bc2770fee09dc00f80431b32101c176830107b60a242e3966119e225ec2d08df71a6e02dc7304289803e0bb414488a9003e010c6cc840704ee0c041ed8cf10a120a042d0857d080601641fc82ed091226ec70b82ff05f63bcc0048cad178e12b4a9489d90c3112b65eb8169009a3ab476a871d2226413c5b28ae10da62c72244c50124ad09de02190332756546c2bf808304ee0f7c1bad173091109de00f804306ea04740c6857f2756160c6cc840707f20ecc176828907b609dc3488fd7095a16943b9831d296234a459345a59fae2d442d790c101222d4c5aa8bc728d90dd6180886c8087007c34483750086027e86895088087027c00f840121ce3fb400f83750506169404f81091342101c2048401249a4284323804318ee2a422d2c09f003e042434483752d0e101c204840105ee0c04a8492210b5a2dec2d287578d4240922d2d5090d0a371c6628cde86eb1a2404f801f080e0dd47e58ccc86eb007c04f840121ce1d5c1ba801f05da1a2404f840908021ff42d288d12c8a2f247d847fd803e027c20382ed08121a2465f840111a2207c2904757803e027c203868908020c043ab94d919991d5e00f830105ee027c20386890802204a344c09f003e1004873801f0eae527c176809f02120c0420382db0afe1a24b4384090802493485086471d421ff412c875b9ece3d942ed8f5e8eaf15fc1bac01f013e101c77e409f813e0dd4345d07314463a5c6d64375813e0aa62bf8dce813f007c04f83df220a01ca04fc28700e7381441d401f80e6027c74a801f2056434446e401f813e01cc15495db003e4344067401f80e61a2c2e2809f0b8e4bbc4b492292bb60aa400f84110eee30ac1ba8c491a66163c3ab8e7120e51d5e8c6875712f5007e039801f0d1701ccaed82a9013e22442088d3307ea15f412388c91ff61a2c0648297005608b43ad48c9a9a641cc6068f8d1d692246039889105520fdc327818f1876535c75a4891810602141c54757912239c20c7ce931bb2063c72e45658aca0b5a154c09f0136321c2bf858300e60aa42e285c725de576ca388ced12d24804a5f44f39c1e296456d42a98afe01cc1548dcf07660fdc860829d18763f5c05d92288553027c2c1807305521044aed83f525f651c435282470d0a45ac14b42a98b06193c1ef8cab17a50a4e7a484f31d09027e039829302ea490404f80730526439c81583f71f090a4e0398fc700e6490c702409f80e6490c04f425995222fdc537409f84b2027c039883b18a609546ee425980e6490c039825904ff314c36542599076027e039902b0afe027c0a2c4051df9027e039902b1c0901ce1548073028a171485082590b8e09fca2192bf005a00ac04f844b05261034b1083de84ff051487382a900e6041412c81450eee09fc1bacffb0d16543213fc14505520fec039902f214209fc2e2931d249a09644a5407384b201cc47180730eae0514154825907f61dd4556837480e71d5c0a282a9214209fc2e2931d249a096403990e707f61dd43238c4714ea307a3abc2590eae2324471c7f7081923260a285c50552428413f931d04b20fec5568c132d022a6c79a8c1e8eaf051487382a904b20fec65b858a84ff0aa40a286a104fe041461588e284ff05143ab827f08191d5e0a28259055223ec35083fb0eea30ac5e6837596f6311c29042a98826051420a877706ea0aa42be87570b4a49a41ef4757828a10543bb8375055215f493483df019a1d5ca0842a986ea0aa412c8145082a104c1f8877510761fdc20a83db0b1e142c46440e781ce3f7c07248c9a38e020c040864704aa25ea1bac259055205142e385c508260fc467892ef0b1611e4712807d00f60b5c0a88fd71d8236c410583748553)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xebc99b898d06021fdc20a924d260d1fdea6286ca8737007c1cd87e987de439a1cdc39b024e43421cdc0050766007c1e6852107c20fb400280cf2bb6499c95f812707e6163c2d78e0b098a0e6a060c07f00d601ec06081052bb62e221f9c3f3024e3f4a3c2cff326e10fce002812707e6007c9e889e48a931a8434296150d91148695f80cf2a12576c20943f3803e00141e681271fa62e6a093c005003e049cacb94730d1a0fcc2bf962887e715fc0938521003e0014a3983cd2d0605ec2a4875b2b2e1a341f98425020a3d8c92690a1222a42a4323924b08020a5c0f187e90f0a2d823f4c595078a4744a3f8c2c8a930014a39801f079a5a0c0bd8e95249a428488a8b512152191c925956f080215243c2d1d10d1306cc9584549984e3242290c01f000a049c0828f632b2e1a7c81243f38b06129a16cc689169d049e002801f024e472c81595db28e20f341544127803e0e7c2bf8dcf20564eac7c18fd7024d039e81a8e170ff206f4905400581ce001400f85491fe61e1492682d9215a490c29042d98f0a49348508005003e1524b0b8ff301ce0e341d983cf080e101416c812900b205ccb40813d01d20404086831b076209443fb820b06763a0486585010a1220943f48a590d6e191c6aa8ad485b3039c00f83cf0f0a101420383b3000a1524b0b8ff3249a16bc46892cb0ed63b243ff825107e60ec4262831b24660b642c7881f06ae33646f781971b25207e5878ab9161a1a4c45a42d985b2162a3ffc20b1e3a0d546df4785800a007c2a48ff301ce1e14856889307561b7c370831b238e473c53b46c18d820d5c1aa8cd11bd206446f846c18d820d6c6818e6f03223922285c50b238d1fde5b08b09169e2b1c57a8ec90b2a19fc3fb478581ce007c1e783b3000a15247f985af107633c4b3080590a021e142018e1713763b24093881f21ce1ffa40fc83b00b233c428089bb1c2e0e34150881382d23a646fd82771d26045493f47ff898a0b441ce836f0e362bec4ff8af88f0b007c00280e70a920f3c678883b1fe6104c629825509591526002801f0a9249341fd83ff08024cdc17481f504ba2ae455b8ac906de3454729819d1e65152600f80e7000a16bc7c283ef098a0fb41f083b3079a0f3c1fb83f91c2e40d4b308ec905a20e74a06836f0ce22f7457d4521881a128e084830685d307e414a40e781ce007c144c7132725072e58585511605049e5828b5106de2bc2073c0e7000a007c3ff8127215605cc09e831b19560eba093c785003e001407393370ffe049c1d583ad03961b7c370831b04ae0c144d0968703a2152403692590069049e00f8005266e42b420082e9024e0a2440990d90dbe24848518a0285d305b465592c102990a26002801f215a26242009337249a07d410586b30b5e204c1f08cb9248632fc0dd8fd909464aec2908d4d1dd225341448ca104ba1dac4798be90d324b34657845d05d1204e2978c5e8f0b1ffc85080050b9611fc40996810b1601ac08087849027039c002801f0ffe428498e8989215a16bc634858f10260eac36f90d9094614847d788d1170225342a88dd69027172c3ff840123460014073801f266e493435190a1263a42b41058813075e1b7c370851507321892409c7ff080232aa251c4a30a411ffe00280e71f091fee0ad81691bf11b1e84985ca8d8337d466a81911bd5131626287050e122d9a262cb0b0e022c3a261cb4b0aa22d521cdc39d05a20dbc55b8af315f62be433d86e925050b465688b0f161a2eac55c42c9809e012c6c88d26826f1c741ce40e7800a007c1e6839b2c2e039c9268407080a07d4262813719722344965876b0a5a0b2408093f52d0e130c95d85cb0d4a0944168827f84fe1b2a261c0050ed6007cb0b86b30b5e131c6559645076203f437095fd0542162c173858f0ff63ebc4db845d295a38c2164d61721f6082c2618a59059104de0b9813d063604da262c16d1956431c0a6427f8c2a36f2073c00501ce100c13f883a826f32ac1d840e78766007c1e683cf07361ffc2c780052c2e104c18182f71076016428089bb041604dc2e580e70afa02ac2208549103e0c6c50144418b9616bc37f853b073a11045f28e9923ed11065a98b551c422cd21cecae116ce2b245d58b64826f0e6c20982f70606001400f96171076016410587ff0a0226ec70b857d026e22a426386c11d5a142438e8b511d32478c73941379076585c0558509026e0ec418d8930826f198c4988023026e27a431d84410d8d0e6e00f83cf07c20e6c1ce83f707f60fe43ff881310aa13142e547f99b9a1fe472c8e4b0322341242ac0050a0201642be858f0b5e1a8c335850b0a1219b437186ff10aa131c674886d19e6341c4ea486d90da3a646ce827690db2d4c5aa8ceb250521565ea86ca903f142c3714813800a20ea3ffccf1000b15fc00244d3878e2b12144cba7078a0f1c5bf41fd878a0f1c55b41cba49a430c2064005800a3df400280d7a11230a2002c57f0512101c00f839f01ae51ec26493a707460b4468884b102025a1c9758ccf09a6101492690a1222a0f3c1e683b32412372c47a852d000a072c0fe40059a7a38dc7d38f9b01ee001206bc01f073e439c06b456d8e3a3ed206bc4d3051210142039115003e0e7c1d083cf079a0ecc9048dcb0ada23d406b911511ea072c92690a103fb23d46e58b510e3a) (ReplayFast.packedGroup 6 0x39c70b89bb026e3ab2073c6bf298d001e039800500860d1419c833f001a0f2c1ec818707661bf42098441000d007e74e857a800f49b400286fd209a163c280857d0dc61424003801f267e2f5c70b903501ce09dc7d096572cbe258c6ce40e78b5e122200fc413000a0c7c2d780090912179479c83f30a5a007c06780cd00fa00ac6ee809d009a28a4347860d27f219ac1ad90512321007e07383f51bba0a841658255132a1854267400788261acc0b7933f0d96189c0c782771e720fcc81a852d000e007c5ff418f9c2e40d429683f3000e2c9c5a6842916a5001e1fa82a1000d05be04e86ca826b0af41ab8f8880e7010c00283390dfa4074039412798de2da2039c043000a0f2c1ec812700e615fc89483b30b5e435409a412780e60034a4881270b9501ce00280730dfa010c19c86e30a6215fc1ec83b30b5e04d4093c00507961bf402183390dc614c408e857f067e0ecc09383f91fae0a7486041278dfa1b8c298951b0afe104c1fa86a5130a095c2874073808600141e59377001a0f641d980730afe16bc09381359fae1222093c5cb1c56247439740779a7a3cfc7d681bd1f6901ce2e580050796010c2c1857f26ee1bf41b983991c56143a021c18700e600141e583d9008601dc2c7857f024e0fe466392dd0a921abc35682d90b4a063c92984dd058d049e002807700e6010c00686fd024e04d424f877308260cc43714135800a01cc0c380430dfa033c06685c500fe0b5c01684350a29049e00280770afe01cc0c38043280a00341fb877707e2127c06780cd0b8a171c03f807b005a00ac014814f0676112c6c7407780e604d4760804300e6061ca02800d000a0f2c37e8c8728e22994968807d261a049c2e2877500b60b5c1058fd709e5010e039804323da43446634043830e01cca02800d000a0f2c1ec83b30dfa01dc1fb837f06620e040fb857f0bca09e42509667031e0a7461d816f00863ad427285ca84f350142f2857f000a1bf406780cd005a00a40b78fa1031e3b6c14e80430aca153c16f8ddc8087494c8118e9d008507de0fb90c11d820a74a3882791fad07de00286fd0b961b8c74e932280ef01dc20940899626046459f4077830e01cc006800507960f641d981f70afe4344a0285e50afe163c2d780cf019a00b4014808905923b6c7059253043a153c7ec807718e2229c08c8701103e2c222a7d253001201ec002831f0b5e172c16b814f0962122413b8e43177236b4722854f16f90b2603d85e50afe1acc36583f5029a0a8435282d322ce2a5430a8257059240f46d98edb1c1614b492994c32386115c6be4565800a1bf436382d70cbe129a0fbcec1000a0f2c04d8c8725a207dc1a7433b84160cec04291e689cb2a6c4ec8f10894f15f433582570a290cee3d18d9523e9095e3e486ca837b00e4889400d8cce198c00283cb030e1bf412b9615280a4884aa384a7067e0ce49369129219614043718565000a0f2c1ec85af001a104a04ec6110c3100362f283b309ca027454d833b091206f40068ddd0bc238b22b2c7750825129e0c382570cce198caa390d1030e095c91086670cc6551c33480050dfa15fc96884a70aca144a12bc667000a0f2c12b8073067e49b43fb87f90ff60ae43bd871519e2140441286c11c2d209658281cb13751fee00280730fee0cfc20947f98cce198c82047f784ae001403983390dfa11063ba86e287372d7c2a88b44858f2c244f18b1a83bb198c0ee42578cd2199c331800507360cfc163825724ba104a12bc2c7000a1bf412b839b067214041ec86e3067e0f2c0c383b308810b9e10e82e720960dda3e7c2d10f9b13fc7818b20888349b42bf86ff0b1e16bc20989bb1c2e110415c84a58d82207c6ee4441a4da385c20986ff0b1e00142d782f706060c141ce871d1d5a12947ec82b9088112962e5897f02762762163c00504ae0e6c19f83cb07f20b1c25244e5858a0fd2252c57f24da40d428083f5058a385c1f987f924150fce0b287fa8737095c2bf883a84af33c400283cb0cce198ca4b818d023a29b20c3c3d70009049e093930d0ee640b2093c83f2b1d007e74c8d9c800b007c0028127030e03041cd8d2304ae1b7c8d287ce84af3fdc1d7866704ae3d8c96e94432bc50e6e00f8127258a03020c3c0c1079e007a060c39b024e001400f818707de3fcc7c980c126e1061e1cd8127003e0fcc0028187094a45648569337205e330c02c85011fe6092c1f083af0dc20c6c28591cf082a0b6ca9484e504ee46340c991c520c22c2a272cb51169e2d54256cbef169912968ac902f04960c041d7831b239e10520c3c39b024e007c856933707e6001499f838d09ca128441284a500121a2c6ed924d1d2a0414a2189a12d0e0744251820b0ffe022419d87f702aa107c22e878d0f9a54a42568c45256204440c344a5800a0e6c093801f094a041c7c984010d1512961f9800509ca12946f6482587e6001427284a5003e049c1cd93371fe61a2c926840103f2537a3ffcca121ed1fde7b28de10332398a272c39b000a13943e7d2bf019e5424af1478587822be2272c01f000a049c1cd8785215a4cdc99f838d0fee002434590a1249a3a54082944908022684b4381d10c8e082c044833b02aa3b5c20f87ff188a4ac42728111007643343e781868fff2d7c7648adf231e35bc1558ee68fef0e6c093801f0496)) (q (ReplayFast.packedGroup 6 0x40cc46a441d8b4e11d448b84d1295640e4333841d1b8509362d3847519a6169c23a86850d46592489a90c9020e51bc2b981cd2381092612682488d7f03c425b843c8d6b1b9c9c4461b8d46134230cc6a90ab5183e11391ba8c1b2f447768b208bcb50dc31245a58c4e54b22b2c697250d153e3848a328a3f302428f8e268a934a3420a40458fde45e411a80448a7f49b474d42d185a205fa15acb0106162bb2102c2050569147656f9095161113ee5af9265167113ce349874a89cb1bf457d44cf8cc6199c36144c9877e0f1c5cc44c3962a046458144a787d22c0a0fec1fd0f0a2b2a170c2e116c5129623f952a894328741a7448987962642220c3c70881111e83d8a3888830efc55d442998d60eec5d9440b878e2b320bfc13b02fd0fce58183e915b105d60ba91f10e510e769ce91c68577405c08182ba86f3028499d424f968e41ec59d40cf8e2e093c5019356819b033ca84807d01990dce10f9342867b11fca9e433b95f62d9c1b78b0e819b50bc06680cf059e00ac7d24337963a0f9458542e78e021c1c5a342e19662136459f42df8dbe4782145c28b2a110116022917885b31a6c27d4273891e09ca168ca5f12f9077615c81dc859702b463a42c9879a14720c3c15b030d0b1e07c88fe85270f344c4427582ce386a103c6ab040d076613a81d881630a84058427f80923b92008c457002109e6203911c84ef3cbc768427381ee270212bc0f1138509563708aa88413164486241f78cfe37fa0c3c21306f100060d880008307166c46d4121891613d2072c3bd221902be03696b28147140406b4091845e0d2a044c52521fd01de146833c80870484532400d80ee00343508043020e58cc34289f8808700342e2800d0d42320c0068077000e1a84b19807f082253e41f880cd005a00aca5f85c70895007e59d80891601003600f8077000e001400683132a1e43447fb400d801a007c03b8301013d0036002800d000e007c20a945b0d15003600380050dfa436403b933f0122163c00f86b30b5e172c2be90d109621a8cb1982d706e60e6428a80af0816131419a86e31f7a010c85c8fa1013a00340518f4a815f4cfc1fa94d3019a094c16986150d95024600f807701220c045454091800e001400f8f871a6604e403b809107ea516c2054091802a2a2c343921f12f2534a00fc077003e00149cf80af0b0615fc99f80050626001c37e85cb1b4a024404a40af8afe001c6e7401f80ee026c00380050dfa15fc0c6951b2252008c18b8eb30a2630740be801e81470a4c1ce82d109fe130a04ec3bb078e2c7a03bc00700ee3e12048ce9d1c560dcc2e540778afe035c003c007030e0fec203840500ee0244080940513425a1c04e8101015e0394848933d014655ca072d09101c902be08096812d0e2684002831f0b8651ec6de81f725961854601409d84fe424495d87dd22cd024603b85c5000a001c03b86fd04aa001c00283fb00ee101c048809d059e1bf438b92610412094c6de86e3062e280a04ec007080e00141fd840500ee061c926809119260b3c02d83cb0dfa0c7c74e80bb0a624b0c18a8317066e02bc828958e8123001c002840500ee101c1e581870122027419c92a2813b493400286fd013a1e8c6ca820a8123060c002800707f6101403b84070796061c37e831f2d0e3a7405d85312586041419b8091015e15fc904425582da14fa04ec5130afe0274170418380ee001c00283fb080e1bf438b869f0dc60c5418b83392466060c6de84470d9632ac36487c9094e143a0c1c52f1ca2317a03bc00707f6439c03b409da1a24afa03bc007080a101c1fd8005030e0c7c03b809d0202501485085cb11de26840e896810c1e3e1c0c181f7259654a460141838b1e04040e8815509925a044d09405000a1bf418f85af0d6632ac253802d0306038465c82a103ee4b2c468876b2c8a14b407e845d05ce470c1ab804f1c6106f629693f8831f347c765825f1e2d027603b8007080a101c1fd800507b2061c1d986fd063e16bc85085cb11de11fc7c3858f031e40bc19c93b702e65aac37186ff037a027424481f707364ae412a90d11b81095626185510d262d2445a8ac083ef398c71a8f791e7a288479341bd80d62f54366418f800e00141ec83fb080e101403b8f870b1e0f2c0c383b30dfa063c3708337201243442d792bf037a1acc3b59645098a12247d084e70d6a2cbc45a8b30837b001418f80afa59623443b58fa10a5a391c51080ae831f163c47780050dfa16bc1a78183a1a2145495f8a1d0d963ebc60192ca80ef001c00283cb0dfa15fc477807726ee144a03bc005000e23bc2bf86fd00ee0ce42894077800a0f2c003858311de546c8508c5b0afe061ca398405080e0fec1ec86fd063e1b8c0c7968101d2143c0c1809d001201dc0de805b170506f6aa684348307546c12b8182831f001437e88ef2d09060e3fc86c682df49b441d41379ee617847bc4073981638ca021c2cf0c3634ea003c00700e64342006d0eb0f9d001e039800500860d1419c833f001a0f2c1ec81870766001c1fc8cc7000a1bf49368cf10a021b8c28490e70dfe15f42c785af026e385c4dd848902de0a840c189970949060e5eb827718363a644098cad1b823a4c6fd8bff1cda060c2a8821904e505be2d7848913761bfc1ce8e990aa239cc8e28997013904de2c785af05ee) (q (ReplayFast.packedGroup 6 0x6540dd85ff147907060b281951e520c7c8158dc502be070479385dd038a1f543eb87b510a64c2c70a96310a32155c22e8f2483833c8c0fd851902ca0c7c8158dc502be00ec0ca81c10fa61f643df888b1c2a14dc790856304d6083411a91451e5909ae6a3816483f70594b188e1502ca0c7c8158f231b8a057c0ca81c10faa1ed49854165837615240dd819521b6059420a83b307c2060451a8c87061a0e4c40e88b103f629148a88a3e83f70c7cade81fb147e414c51641ab8c7229020b2d0db07c23c240c081950376152420a83b302ca28c451a8a3307ae0f641888393145a291440c867f047a126c3f886e704de09ac824821910f9065679481bb1c1e06b40ca81ab1e26393c22a8d0e919315fc79548838a5e4802420d26d267e367a417c111222120260ac815f1c2a1e769368dc48ef34cfc6b546e59e4a02042e6816d02f605cc0bc8155020a3c9c6e2845d083e00ec7848e15001214b475b86d10f661ee43de87bf219a21247cc837127bd1b4696c8841063e3c4c80d828d13a514b60879317064e42c2259cd6b0d3a371401d9597090e041470a841f00123ca40e885cd0be23c9c22e82571e421ab425981b31e123c4c8ce83fb1d6e14b490a832717b11ab60ab810f0da204c410687b90f7a27648b0882f10923cb478f842f0c62442a34ed59728e61a3404d869d222a047481786fd07ae17c490f88cf14a51a760b9810524da4cfc0e88e151ad6173434e8093222a51ccacb91290dfa121c23c91af200a0c4c2f88f252a4e3c9ca3482571e41024e7948d6b1c2a074472781a1022a024c789840507f63c2490a8f170ec21f1c3e288110f5a161c2f88f251e4e107ca07845d06f64c5c7908f2d285a3ada34ec173020a166c0e845e58b42565a2b4c523143d12ce79481b3080a3c4a210c23513b10c566c38d7d1b02115c82142d19a7e33cc2eb8d38850b073c0e6808684eb16ec2cd856881e7123c3ce404981160124079803904fe4422073c35d2d424ec201bd21704ea52dc1f883f907fa00dc112827506021ab41f780e6806f09d43ba953707fa1ddc210803707c20c0446a8779000a28c451f8a2d26f6290a13ac7750eee1ab401b8421062254dc1fe83f907e20fbc20082db07c20b44441827515be2d1459c82410d3a1c2c14283151d9220240ff95230c4a119ca59431595ea2ce434e86f30dea1ce45b088c903fe44b42f2428584ea2b7c1208311044a1de4142919523ba49c48b8823313de0c5c18a8625286e35b40168501031a457a142cb5f169e31cc5b086e716ae19dcb008a4084eb054480b8311008e4de4259844d18a2096cb0787790dca0c7c37e82251ad2479483082851b1a01cc13a8ecf196226b477c46e5800a1b9452248939ac60d6c6a844b3808e27bc3bc901718e612cc1cd95d5159512ce71d918d1ebe35dc651881916a62b6c5618b350966224a441c77721690e6e1df83bd14590b463bb90b507f20fc45b6960f0eea0ff48bf87770d5a00dc21084010736011c1688779000a1b945a98b6515f20dbc79c46e58ce228bc3698a308737583c3bc8b6116be1b9c59c85af169e0e6c8a78b2b08f216846c692028d5b1b942e386ac8ecf19942be91b68e5f157cb5a46ad8d5a156a372c3f12cee56fc80b45ad8ae615bc4f44421a42e108401b83fd07f20fc420087750b7e17142e385ad1612011c3728b0516162c0c58088bf160d1b9616d92710e721cf43728627160a3f5c8c6858f07724ba434b8bb68b5b1dd4a9b83fd11aa16fc200800d14651086210938d1619108621086f3161910862108a73161910861fc842118e6310a210cb0907e20fe401b84210cde2c1a210cb07161a2c2c5848ad10c5218043a282db04821a5c35d88871106215c4628b0323262c04ac085ad15fd00de1f7803715f9040e39c873d0dca1d9a01bc3fd07de00dc0818b1b22f21c340239378820754dc01b83fd0e1a2352073c7130d42548c31284210c76112c75e80e6806f0fbc58e871302060c0c18283010d42236c3a383fd07f20fc401b82252a4618944ec813b1ad900de5748b95006d040e46d83fd07f20fc41f7840107c22c7458d86e70ce2040c443888511021e1c574961f0e9a163c112872f1b9e28d2397d26d20c206b451a4225844a1cba081c2db15a619c438986a7242e040c34b8919122a1aec35e86270c6a18cc5359523044a571c3d18a5d005e2ba489d836f1c3a3ccc7418d5702b230fc867428b99be4b7414548db87de2c741f783f107f2485c56982db11b62c7c58c8b1b0d2e581458a940911ba2c5c58888c526b206da46ecbe7000a28d246dc40107de0fe458f92172b0e166c0068a348207405c08180e1098e00ac9d648d5a2fe47744f448c9a0c6449c94c48a9a08e33e2453c54d20c9224e3a08d1691230f34a6f486d87860f723f9c67f0d8e1fcc1354855881e10541f09138907f014c8c14825a682054a40fc04724e1204e38886e28ff719cca9647f78b3617fa3e7c6e70e02556a177c70105de1e4a0c7c2772566063a326c3e90e12557a324c64920fe19323c2c71122e11dee4f486c88ee71c4c80592490df23f2c2d1901d2a36321c98686fb063a28023acd5ab14591d2e2df907d2d6e166c4c144c98b36466a214c4c908511cbe3d18a5c8d8f19fc3a746678b521be43ac86610eba45cc2b9962d07b21be42d4893b28ea) (ReplayFast.packedGroup 6 0x1dac78983fb1e2e1d843e287ad287212e44644155802239ec0a780931c2a05541fd921527b905560088e7b012638540bd8001214244ac0e881051a1e04046b58f25029e3c247898193064a33d43228d0b1dbe2424520414f8002004473d81211e5214046e2817b012638540e890a11d2a403c1ff840501d204046878f131ad606bc04581932256039c1c186f31dbe36a466d41218242055400884051cf504860aa80111cf60004789814f036a04820a7c14f1e4a174479581550b1e004473d817b0002074474a81011a1e06546b54155829e163c0088e7b02f600040aa8f1303a23c9408081050ba235ac6878f2b036a065624792f9146e12c48778883095105560088e7b000242840aa814f002239ec04983fb242a244ca278d0f1e4a123c5198aff0b2a45cc5864155802239ec000924c829f3c942c780111cf605ec00081d1147a0414687848f03622c9c86a8dc482433a5468740118382393c09080110382393c0008f25147a176446440118382393c0a78f27101200040ca85011b8a367c0d28155267e3c4c7958f251ad612e42ec8b35175213345a780bb2242501c0088b551c2a0e7c19e8f1715b64ee41f487c327bd070679180010382065451e81c114363ca20e0c14f1e4e14048988dc483270a5484241858afe393a0a7c001029e28f42f08f24829f053c00081551c9e49440c98f13000e15340c2811f26250616a0a817185be4c4a0aac57f0329053e0dd8f2b029e14642918e15276e055476d8d9f2c62152402141559e56175c0008a3c829f3cac2eb8001147a000479585d7168215345c388411ad63c942eb816708ba155c42993b881e70ce437140bd8f6a1f548ad4099a206155a049cf2502da00040e8926d28fa05b4000807f020204140498d6b1a1e1dac97c8a3d1472121c24684e71e3e290435191f2812735ac25884b921de3caca33853d2c75018e14a8bfb154d00062cd809326ca018c0aa800102a23852049c06302aa000482e8e1480c7166c0318e7b0382166c0318e7b01263c9c79480011c2a173479285fb01e614cc6878099096205c40a792ef006250dc87740998b36018c73d81951e523c948b187d3220217340798d0f01f64b6c3bc406381263c9c0008e1500c64c6c727406380c6166c0c093648127000470a879d0b363ca404994a71c9e0264000947d1c2902662cd854d0bfd024e094859b0b9a1ed43ea80931cf6383c0e14093800238540b685cd0f7a2124792845d0aae14640a8406380024af470a405fa882142478f4011aa361864a1b40018002166c0c240018b9a3c940008e4f022a00442f785f31e563c9c291845d048500462e680011e52017c79385f5053e37140088f2508ba5a5c727403f833e02f2008cf2508ba057472785190a4a3c8401f8d0f1b36067c046848f017a1e6c3d29101108e0d1c27884f51e3e12c41008011082e5344796403f8a4a3c84727810528aa35ac20f803f090e122c10d403f8a4a3c84293851908ba05740b9804b01aa12c49008f1f00c6276479688e71d6e00fc11082151e123b7c1a08352807f012c0ae88e7007e1174a56806721e2210c418871d09ea25d42174063810a08342258417223d017e14f8dc502e63ca40008e4f022a3c942e685f11e560714687810507263c84031805f0a32024c04c942e8127393c09f8d6b083e024c551409988ca40ec04c850519d9018e79284b90ef1017e08a945f10be21843e188350f5a051c031805f25b613c46b58487285d0e4e08a8451096a14aca2f885f10c21f0c41a86bf028e35ac02f9453285d0a7e0008e4f1e52066c0ab81151e4a173409887b30f7244043d0829f1e4e17d422e91110a32149479083471e3e122c5b88d0f020a515420f86e50d590d1e9f292011ad6107c25892da853f055c0008e4f022a066c09887bd104e3c942e685f11e564c242cc852b090e122c790821b87323c7a000cf25027e086c6b5829f1e5200046e28157021e09ac68795970dca12cc8974001a00a0a7c794821b1ad6000478f8f250b9a141479385f50d3a343c24782571e4216ec900429f80023c7c79285cd0bde17cc2848f2b1e4e3714291845d068d086e79285cd267e4e9ca3d80a11a1e12c44b08d9b1b8a055c087821b1e42114414f8f290bde129214fc48f036213c4aa48130843751ec263914a8003086c6e2810f02ae3c940fd813f0b9a0a7c1c9933f1a1e366c0008f290bde17cc79585691e4d0e4e09f8f25043637140ab810f053e07ec22b85cd1ad6107ca15429f896251ec6b584b91e5617bc794826b1a1e1b94259426b83624bfca32421b884a445437e821b1e5617bc2f8850e84373c940fd84570b9a16bc8a58d6b083e12e4a1541fb890e1234acb8d0e830b39ec0e081811cf6056479481951e4a458c3e987cb0b9a393c0798d0f0bf606146b585bd25dd07166cd819f011a123c97880bc8383393c090cf29143604820b2c10f288d04860b281fb03820da40ca8f29037628c451e826b23b238541c98dc5282621c484585052d763c4c9da85711d6e3c7c5228a430e9207143ec88351e463c942fd829f08ae04842d7877504362f8c52341c5832a07121c9c165032a07048ec8e1510123ca409787b50faa458c792426b90120e4ca098dc504d658c470a812f0f6a1f540e1cf2303850e4e0dd841084d714642aa91d91c2907ee7948f270bba)))) (q (q (ReplayFast.packedGroup 6 0xc5c1a640118dba143a001c0031ade014c6a8802300be00f46bb80771aba05640d28d49239e46cc0084077800635bc02a8d6300a6354420483ff000235ec1678a5912ed00f602f80031ade101401e8d5c80bf000c6b780771aee101402f8d5c80ef01b40118077027a23840578d4880ef000c6b780551ac6014c6a8831f11ca0d746bd83fd07fe00046ae80f902b200440b28d4880230c7c036807100de01ac008966f04b6000c6b780571afe01546b18341012626b46af403d80aa358c0128011000635bc03b8d5f041e014c6a88023282a35240ab806d00e201bc035966f050e000401080c9090e015c6bf80f9034e361ca25896d1af900460088d5d196601b4011803d027a35240d188e100be35dc057c32922de357a02fc0031ade01546b180531aa20fdc2018d7b058e000201eccb300220b2c6ae80031ade014c6a8831f007a0cfc6a4810f0346511a01ec0031ade0e0c18f80531aa200446ae815919660b2c02a8d631aee06a447288f706ba0d7c6bd83fd0002084413088d3052a078c1a088f11a9225d4982910e802332cc0018d6f00aa008c0088d49239e0d0419f8d5f1aee099c20483ff00020b3c14a8a59129d00460018d6f00aa101420483ff1aee000416781af14b22362001c03d000635240298d5100be0154449915302b6358c1098f8a800702bc02f805500a6224c6b182131aa2056c02b8d7f00d6008400480c9012602d43e3814900061e3c00891b31ab902d601e805500a6224c6b182131aa2056c9fb40af807a015402988931ac6084c6a880571afe01b40358009196600e404980af283203d400084071aee23940da80b51b0e5abc4d340af807200f402a80531126358c1098d5102b6002416593f88127113c2298d7d0a0a360a01ec06d00460094037831f007a357c0fa8093051a35dc1928540812701bc18f8025007a357c0fa805f00aa014c4498d63042635440ad80571afe32cc01c80af1a92454c19287c51aee0a0400080f5228a4f046c5403d863e00f202fc05f0f72015c6bf8d8108a2024c0298d510a56362402a8d63042601b403580210186352419383252616357c6bb901b196606c49998d8727f63572061c093015f0c7c057409380a6354402b8d7f0a5636242928d830a3201544498d630426056c03680710012230c6c0845100be203c3dc81870e3215ec2f685f125b235746a491b30a0a1e34415831480bf015c6bf8d8108a201540298893118635442958d890a4a360c6b1821302b600244ad90cd1aba17c44d984df09de13a44d589b91bbe269a01ec06d00462662008c173020a07442d3801128e62a2a008cd810d1a05cc08281d11e1e05cc08281d124da35442e685050a1a360c22e8011222a017cb4b8d52802305cc08281d10b4e14146c184310d1a030c9368d5102720f5c01e9021002244a44b0812d07fe487c80188910f4648046b780351afe224c29289ae807b0f5c6bb85051b0611740b9810503a2169c2fa84310a1a361c9368d511aa604540d0810503a2173412188cf0079017e9368d510a3204140b9813d0062008c0149443019200f46c4841d0a4614ac6c194371afd00f62d384870d1a173428c8105001217c46c1850f1b020574292843308ba35fc04389ef08964d14106841f096209f471e803d1abd004620090208003004473d80931c2a0484793815d009600040738dc502e640bcb408d0f01d2040479280391ad6117402f8f13080a0fec7848f17242a053c88a813d1c9e043468c89c9198243bc3e28f2d0c2a1ffc9e6414f863e0d140de405f802239ec00080e71b8a5a040808d6b1e4a03a48178d0f012638540908f2702ba0ecc02f81b5033a3ca472785091e3e07ec0a78f2b0baa148c25c8a1e829f00040088e7b01ce37148178d0f0766017c0da8f29033a061202fc001002239ec0738dc5205e343cb4081011ad6022c0908f271e4a117401c80931c2a057451e819304fe176c794815506823c243ff82211e5a053c3d490f900bd05560088e7b00025a040808d6b1e4a40bc68780931c2a44545528e4e81cf004473d800102423c9c0498e1502aa3c4c0ca8d0f035e28f40c981b3063e0c9478495af201e0ffc07481011ad6022c0738edf03ae340411141b3825228c42aa90e50aa2290a0cac1551e2600ec0088e7b0002048479380931c2a012c74a933f1e120c940ca8f2d2226107c7924195802239ec0008e951e12024c70a81551e2606541ad8edf064a10340828129036630841a482c51462508c0cc8e4e8367004473d80011d2a3c240498e1502420554789819506b63b7c206895f0f46467c30983ed07e20b1439c9321036606647948e4f093e565a0cac10f13920b943e04155802239ec0498e15021e00ec000924d02423c9c20283fb1e123c5c90a8cc10ec2244c79687c70f821f1440887b511d63adc0aa807b0da2343c79280111cf6101404983fb242a3c2470a810f1e2e1d843e3881111d63adc3e287ad0f821ed40908f2719823cb401d815d0096117407b90cd0ffe053c6b592fd1c9e51ec9d386b108fe09ec81e414f8116503c0a741558f5a004473d8001214249340498e1502423c9c0ae804b03a2500c79280e90202343c22e8d6b219a022ca0787ff029f18547904121802239ec0498e15000205ec0908f29029e3c240e88f25020204146b58d0f0a0237140878155035e) (ReplayFast.packedGroup 6 0x4e5c4a2405383ea251414380af00a654dc13f4287804a01bc7f583db06024f8c3f5405392262e14035802104b64044037806d0716008c0c6813d0d060a1c029905503a1014e467805500a61b042814287aa6e0fd2057d53704fa0bdc352827f015e2f344e8427f92de25ac4aa86f304fd02bea9b821b015e07d63798944815f01b4467806b03ea0a940e8805105ee015435282d30cd20f8402b800d050e135449180af170a24f448585b519290a9602882f700aa1a941698669004600840c6820f050e167c2c5429f8d262a1a146c05700aa014c7068ef70a4a3bea143c9bf13a2046451342819ffa1da213fc9590232259a13ec24705e21a948c4427b93ce48944ee426580ae014c85d42618b82397a122c5bd1cbd086e036806b00de01c4a1342159ee612dc7b6420f80ae3afa0fdc0510006015c0298f9b1c6e3e9c7328ea9096e4b9a0fac05500a243f20ebd095145d07263949618838b0fb420093a717f632dc26841c38b8a46bc29f87e683831a5412241bda64614441cc854283730494942818c83671c049b48792834f50345b041a58e2648720cec88f0ea1065637e89fd0dc5064e34692d6830f0efc4478bc0830b08f41de8e3f072105961e3856482ab1a5423884d90981053e33e86990e8216442da91ab115a229441c883d1f763fe48c0909f0ed24bdc15786d52b01053623f94e30d46497489a41378d62327a055c18b015504ae09b8e9282430ed45238a3505b228ba06cc00718e5025e2b1804680272c1400b8a3d012e2d4400280d916aa046458b831324ea2b6c1f492a30b9611fc35480131fda41bc5a98b270ffa3d52009c01315860b7425640d9947a005c04b800501b22c5c389939c81b328f400b8097000a1bf400380d915b61abc1f8812116a645cc7f58b2715860334ae54121947a005c00286fd160a2d4438285af002619c437383bf0e9e22b445587a710ae171c59a871311122c9c2d090a7169903665828311147a005c04b80050dfa2d4400983e301b22d4c8b98feb164e1e0456140d98ce21b9c1df80c3a1c21d3a04bcb05002e004c3798b530ce2025c80687e915b62c5c3698af124e202d62e28046812f1bcc5a98b05002e16bc0098a3d16aa1a4c3848769116e1e1c04b8b17077e45445a640978de62c145aa8709147a2d4c0098693002e16bc3b488b70f0e266c5788093a906039c3878edc802f004c51e80af16a6005c58b83bf01262b6c58285ab103a22c405a96e4812702bc5a98b4d0dda024c1f88096812702bc5a98b4d0dda28f400b8b17077e024c0094097947a02bc5a98017162e0efc009932b0125005e00b83cd012e2b6c1f6927505da1f7c9d7933f059249341744097815e2d4c9c18b55160a28f484a88b70f0e02d49128b4c802f005c9c18b54802f02bc5a98ac301862d4400b8adb01b2025c57840d980260b7411c80af16a628f41e380e703c61e2c3f987ed0d9e2c147dd83e920d9025e00994cb1699005e8d78a3d002602bc5a9927515e2266c456883915862c9c3fe9077166a1ac46a28013147a02bc5a9927515e2266c456883920ee02e445787d110b622ac37783ed05421a4c1e386710e8224b4494892f142a060458289bd03721c2418581bb02be13ac094812b271e07243e987d52202208406c85b90a32180c84d8017130e14a446040178cb2195c3028097002d030e00980af16a61a4c51e8ac3078e0e343388741125e1b9ca3687cf0e9e0f8405a88ad115622bc41c885b10ae1f440618adb24ea2bc48d78b27017241dc59a86b11a8a326c50a8181137a06e40af84eb03921f4c3f2882107d616e4185851b1c4502be05783cf084d02be3798b51015e04845aa40af8df2004c51e8feb249245cc5618b17160a46b4593878115b501de25c8d768027004c5aa8b4f147a01dc0578b17029a2b6c8068007235902be350936b274a0f2c0024077969e004c5aa8b05147a02bc56180770d4224bc0a78adb029a2c5c1f7936b274a2134955948b24be001400681dd214251cc6cb8a07186602e4593414f8e2653720a6cb4f00262d545828a3d015e2b0c03b85ab103a22c40a68627029e00dc873414f80262d545a78a3d015e2b0c03b86a104ca2a5c5a987fd13962d320a6cb4f160a28f40578ac300ee16ac40e88b110321e9c1f1838d169a3fd45c28b530dda268ca9787fd084a599a057cb4f002629245aa4013969e004c05781498d0e4552057c013169e2d44057812199022c5a057cb4d160a02bc9cb8b52815f28f43a380af15b6425445b8787244a1ff407cc69f29d102be51e80af078a0482057cb510dd24544455880124ea2bc41b7830b1e320caa009cb4f147a2b0c0578b1700262d4407c8b53078e1b9c36388ab10022d340618adb160a1c94090d27515e1030e5618a3d078e1b9c06186c681f302bc9cb8b168027004c5a740e787960c4c15240c3914a3eec84a8b0480272d3451e8ac300ee1bcc0578b17018622b445587a710721fc4400801315e20f2c189838324ea0d2c56d81e311f208e47e88b2680271bcc5a9867f147a01dc496892903d22efc47c8b05164e1ff418580b91fa20f74134865b04720db40098496815f2b0c51e83bb015e2d3406188a5200256a458240c3a2a22d4a05ad1af0ff902be3798c8116a1024e582829d297a2d5203bc3c1078e2bc45c28b5280bf05b401ed26d029a)) (q (ReplayFast.packedGroup 6 0x4792053c0a90026029c51b85c9147d029e05391ae815328fc0548a41014e030c52386010cee441c330846f0cca06e4521870129f628b48b38c5d1f8628ba0dcc27f200d02a60618a47014e28fc912858f235e401483e910729d628dc51c86650152000c1c88a3b0b6e41ec0dc88bb14861c3c4444391a54617da13dc5710e1e316413d93bc867f53ac2c385850dc602a4001424d850a4702053c0c3147e0cfc520824d002617249128a370b1e434447c869f204a4c84053843109d90dd637e850e849b28fc19f8a41049a0d7e13f84c8849b030c2cd8a3f067e29042d78a470e86290c8a8824d146e16f451c926508e222ec34f94fb145a0f0c1de95ad1462546451a424d8186291c52187012ba628bc126869b14721da41af95d914590d7e45d95d3145e1a141d980c3148e290c3808a3f0cee1d0c1e183bd2b5a28c4846846f1316334c3138a0e867f16bc37695b722a206e4521858f0dea0cfc51883b9146a4c4418d86e1068e28dc8d580130ae24ef48e788d6868f43440c58bed00050cfe2d780c3148e1a4c19f88bb0a9e1da219fc5af0dda56dc0dc8a4307062eec42d85af0dda56dc8a881b914861bd433b80130b9228dc868818114660cfc98880c3148e42341cd889b263e28ba19fc013018628e42e58875067b374c3c241b98b1e030c523870125a6566451881ab8dfa0e520bac3110721030e90b85c70ee629140d58a410d4206e451a80c3077a53ec51640c3946606e451a83110ee629140ba8a430dce1c4c873900b07c228fc5178677018506e60d58289148106ae51983470c4e581451d81b9110e1a9c3898773148a05d452186e70ce222143c3874f076656dc2c7870310ae1c841b4804703564dd4518900b0dfa3f8c91c94d10c4906e651c92170ee629141a3862725c206e20bac33d0b1e1bd438681ab068e434419f8a41012e4de40ba88d6867f1a843428cc929e254c219ec1ab068e189c51c92170ee629142df8013147e4894456885b25c223e452041aba42e28dc1af921714720cfc1a386270ee6291419e8a430dea06ac2a693790b7e004c0ba85910a2a10941e48a3e8357485c51c833d14860d1c2d78773148a06e433e86270b222aac0d543479472485c2d78773148a1c4c1a38a372c0a28ec19e8a430dea2ef439a80130a9a453c3768a3e867b16bc3b98a450dce0cf21a3d217068e0d7e2e28a3a868f1c4c90b8519068e290c37a8735008e45c48688a41024a1a848a6868513090d1e51f8a39068a004c45f960314810d162df92168683166c009433f8ee629143868a430dce1c5451d85af067b16fc6d18012837316fc0094003800606e20cac00303290ce600185ac850b000c142424980060922195c0030ef50c56001889485d7000c2b542e580063d62171c0031fb50b660018a5285a7000c843409580060252165c00305d50b1e0018d84858b000c87942af80063aca034c00300d10a960018422851b000c4ed42878006420213fc0030af109f6001969c84f7000c4f840a78006029a132c00312c9098600196928033000c00c4245800635a210ac0031429083e00195c283f7000c36641d5800607520d6c003141903e60018a088183000c50240af800627f2043c00313f501c6001940280df000c869406d800611f2035c00313e9015e00189ee80ab000c4f64053800627a2028c00313c900d600189e0804f000c81f4025800600d2011c003010d008600182e2802b00547bb85e11ee100562eb8f6e8007014402b8003099a248c07c80038042000ca9b85a3002900864a295370042233c0128003002616544938053127201b4035806f00e2509c53e857f077e0f141e380af1235008646780250006004c2ca80531272249c00a804704c9000e2d780030be200844a289d700da01bc0358071004a014c49c8047284e249c93c88b70f0e19c434988cf00ae01448fb8571127a1b9ca3681ad2b6d0086333800380aa16bc036806b004600840378071031a09142df857f1246509c0138945119e014c49c8025124e49e445b87871336242c93a890700ae01442ff828d00060aac158800108020852013c0550afe009c038837480ab01b4035806f00e201542df942680ab275c02989390b5e030449e95991176216c029893900ae015449d90d10cca247c31086730b49030601284b100aa450c49d40258182248c012805700a216ec25d40c184c200964a08053119e015c0118021004a01440608007088620fc05d84bb13e5030628c895304f60304467802300422514009818d123616540fd83bf0d1614048c640c184f64e7c46780570046008401280510182110c107427b8042233c03586f9234a03249b786610eba254c7c2857f1f71086e6268fb283eb5aec1a6405380a607d402b80512281083e25d892283eb014c49180f980ae014425d405380a209f4a7185bb04fe083c467802303ea00840c685af0436014c3a3892305ce24f434c86e71c421da41e388b712021e1c4a380f904f509fe01181f5004209f40c6806b0afe160c13f8cd31ec657ec34f849c84ff233c0298597123d09f60fa857f2a6e005210dd537043507d6a9b806d00d601bc038942700a6244c0fa88cf0b2e434448f41f580a6233c02881f512020f1c96488a51f7641fc84a891b21f6241a0fac05304fa241c84a88b70f0e489449a40af9202543c485405380a6) (q (ReplayFast.packedGroup 6 0xec7af845d021a3da42ea92bd0a320ffc2008f330002087402e4197809e37540cb842e80cf3ac4217404f80624af428c8f651ebe11740868f690baa3754a3e882f1cb500c6927855f021a3da492785371eb63d7c25a845128fa013c29c851920b649b40918dd500760a74200800101fa4c3c7a98481106e0ffc799803102c2019a14ecf691eb63d7c25a8f51270e0eac14e82af02da1332157c72d167e0f94589416d82025a1a096d3031eb5043647e810c80633ccc109821d0442086408d8eef1e263dac76380311ea50436086812d02d3346c07b8f5e825b043499f81119aee03c47af410d9eca043468d926d089e396c6ea8111025a3ccc0b4844302da3d6c027845327b6087410c8f131be63b1a0b6c44f1cb604442118105025a3ccc0b4844302da515420f800927b6083411089d91ed504360968f331eca05a422784431cb6108c0b684271eb614f420f9467276e04346ea8f5f07c612347a982af02364f6a213c12d1e663d940b484530072013c21390cd0f72113c72d92fd24da3752213c44f1cb60234221812d0236109c7af444fa8fa108a096c423018649b42218c5b025a111e2bf8efc825b04140968e948887108c9368dd51cb631a47588105133910bea3e8e5a884f445c7a9411b9e66086408d8ec68847030c93682a90d15107e22e8f5e85fb03ec7af411b9e66084c10e82211dde3c4c08d8f6a855f013c00493e51eb5046e17e846b062e04e41a64031823600c42048f32823709947b28109045605cc08d811d285a38a472d93851eb63d7c15f852521fe35da018c2651eca05a41b4802900620abc11182831ebe346c6ea895f091a0f8c72d8613261910761ad8bd887c73e7c97e43db86fe28441a5405584560152119c23300dd0f6615f949c87ab1bd41a386e287a718e43f743278e1e18e48ca42cb8596091c3468ea3052e03140f980228503062c012412f8ae21c3c93b83d280c316d42c882810d9e453a007c04b04320c9c818812f00c21ee4007968c87a74ef42b8859b0712507446b43cf8dea54c2107d4e9041d0bc617882472af90d6657d81e91599039633787551156200445687f10f4e0c340f4823d2df6260407291db2b920cbc315862d06b23f921e4c31b0dc50f0637385510781036606c921882a34edc927815302a21444018808308690f062d8914e837b157c9b085bb20fa166c5c381bd02d641721dac8cb25250e6e5378a2e810f062c043439595d2046457343938d6233ea1b2c6a929dd0cae020869f0655010634f804084eb0ef411e87f284070f1c36341b98e1e1cda09fcdbb0b09048637587012b41030e0548a45014e22947dd80c3148e080c089c2750c4e04fc2a680c3148e06e452080a9148a048451680a7114a4004455885710021d0c46686ab14661c24b128a3524ea28c437783c30616388c52182072a7628fc315862d03d231f4436832f022639fc2bb80e9142d09d60618a47037229040548a45024228b405388a5200222b442d87a7154228bc5199625146a49d45188bbf147d04fe0618a470372290434980a9148a048451680a7115a216c3d3813f0c4e2a8451f8a2f177e28c493a8274827f02a452280c3148e029c4528fbb0406048451680a9148a029c4529001115620040618a471466589451a927514620c2c09f836910da28fa09fc73d015229140618a470372290405388a51f76290cacc85af027e28ec2d9844708fe441c009413f8186291c0dc8a410152291405388a51f76290c3c983e12b3216bc3808693024228b433f88ab100e22b442d8717072628bc5199321273a09445188bc306160dbc0ff8365027e151a1c9c5af015229140618a47037229040908a2d014e22b442d82dd1542189c94f8a390b6a13e4009912f146d09d651a9059146506e60618a4704ea28bc0548a45014e22947dd81b884eb544c13a8121145a02a452280a7114a3eec45687a70186291c3138639148628fc9538bbf07c228c4931932084eb048451680a9148a029c45687a70186291c13a8a390d3216d42db801314764d8451b95130c4e28fc3008bbf2b3e28c49cf8a3484eb030c52395a31476075e2d99005002504860548a45014e22947dd80c3148e28cc0eb80a9148a28cc0618a47014e22947dd8395146a0f949d08a410d0e4c84090824705e20e4c13a8a3b226a57921cac0a9148a029c4528fbb0186291c1e68a33212a28bc1c8c3ed24ea0bb43ef933f00c504860548a450186291c05388a51f760484101ca2f037342545194121815229140618a47014e22947dd8a332132573452040a98186291c1c88013024228e40dc8a2f015228c43798a432de222ec3d3885b1fda28b411c8a3f0c023f342398203084a2904b338a36824304847f68a2c824302a4518839b146a0c3406181b9072a04821cdc0c3148e06e451780a914621bcc5218a3f146625c49cb8a40872b16bc8d843938026030c52385b5072506e61ca80c303710e561ca8a2d07aa09441f682ed1fe234d43ef4395815228c437983cf07da290c8e68a3f14661b7c53390d914810e4e8cc8a388723167c3798391290e29021c8ca43147e030c5238701015228c46d58a2d03d2476c770886f0a9a3eec61185f483731bcc99040a98eb2030c5238b850de62904521932124ea28bc62e82dd17de28fa013c24b0dfa40541e883d31d5e041c11880270ade) (ReplayFast.packedGroup 6 0xd6c02e4017802e3da47af803f1d161764009403f82da005c7b48f5f006238a40058dd5021e055c6bb80f10972004c2ec85d11d163d9c0bd96832d62346c9268109011650e43d587a909fa1edc87c8f53026602fc246831f265e097200bcf5f006238a40058dd5021e055c03b808d002e05ec9d396831aee346c135803e811b3d7c0058dd51cb6023474580fb2261023672d800b1baa05ec06196831d6101de08980170016375403b8e5b18d23ac408296b080ef005c0bd800b2d06111a00bcf5f006238a40058dd5021e055c74580fb2262396c154801680cf4cfc340403f8afe3d9a00ec00b1baa00c48918e28802f02f4098400b9ebe00740058e5b007e03a400b8109000204046bb81051a3600e40338f6508ba01dc258807f096e3d6c225803300fa023465a8bf10542082c777408d802e00fc0828d1b003a002c72d80e9021200040808d770072019c7b2845d00ee12c425b8f5b24023d4c246807f0896105c3d588290c5d01de0188e29022a4b6c3d587c3295a4ffc10f8211021a3d6a033c00b1cb6005c01f8101020a2ebc68d8d77003a14142808f531a523d9c9a3819f096212dc1008f5b082e50da01fc03f002e05cc28080670be20742033c00b0b0d00fe00b81732d1200fc7b2845d006238a40058e5b002e5aacb568f68807f3d9422e80311c5205740058e5b002e05cc0258f670eb600fc68d8039033e123c07b943f0f3e1e944298791108e083427a80230aae157429286351eb6119c7b5403f802e05cc01f86fd0a1a04f40148ced002e05cc09e802908f2032201fc75b003a005c7b2845d0016396c0b980311c5200fc09e91c7005200440648487267e35dc12b80d523523d6a01fc00b02724344064802b80560b1a005c017222a047437e803f00ce002cb4085f100ee346c04d959728e644a416c81f1004d01de005811d002e019c88a83791aee03c4b4085f11eca11740188e2902ba173401f8f670dfa00740b9804b0072123c12b8f5b21d201dc231850e80ef008c225820d096238f2005c01700ce00fc7b391150dfa0c7c00e80311c5201fc0748109020204140008d771a3600e424780770a0a17c47a988ef08ae1c641c18f3302b608740054077806238a40258f650eb6057422e82571eb643a422584b1025a38f2033c03f1ece00740188f690ba2019c8eb85f51681019e00b804f1a363da401f8f67023a44542828f5308ae09cc6bb810106f1013e0828fc8807f1404018803f0afe475a01fc017007e14247a9902f1a36123400e85a1164900fe0188e29002e14047b2815d0a123d4c2f7914b0b4e3da48eb8d772b2e013c68d401d802e00c47148519011a3d4c00e8f6502ba00fc88a86fd0a1e179468d8f5f01ee019c2e685ef2296301403b8f6880cf005c0b9803f011a007488a86fd0a1e3d7c2f28d1b006238a47b2815d1ea614640e881011aee013c2bf8f68809f03ac2ea84b9180900fe0468f53003a3d9422c80311c52396c01f8f692d5a00747b2803f1ed217547af403f9cb602347a9801d1eca11640188e2902ba146400b80670b9a155c02788511a3643e401f40679cb6019c7ad811b006238a408a808d1ea600747b284590a321d6c121411b8a7600c47148115011a3d4c00e8f6508b2146400b81730a161bf476e80df20463b1c3e283351e664c5c074968080cf396c0468f53083200c47148115003a3d9422c851901be090c3e087c5105620b4317848109ae3d7a00ec08d1ea6019c2978f5b0832141c74e85310abe00c47148d670fc60cd47638f3302b6086400b80311c52012c8178f5f003a346a033c55f002e019c0b68d7680cf14047b3808d1ea6046c72d8f5f0916115c00b91151ed2146425c82731066346c7ad809b00cd046e28095e8811b14140188b87006238a47b2815d0a32005c025804f1a3600e404685cd1ebe117407b8c150aae046c428840921f2000401f82171cb621c4763408d802614243ad403f811a17bc7af8f67091e03dc01f404f802e04142dd9680802f3a2c0ac8f650a023d9c0278017002505662a68017231a004a096c21f042204367b5805d8c2a3bba027c5df1ebd005e2cd8f5f1ece17fc2828f530916157c2b78e8b05fa173400b80311c520564027841708323d6c2de844a809f115c215882b2861005e7458f69009e017400b40678a6a53ac0ca405d80ba14042fd40318062019a02ec5fd002d00c602e812d00623a2c0af93b7280e3754b538e5a80bb00c4745810d00ba3da20afc12d0062501c80f412d821a058c7b480311d1604b47b285d7002d04b628c812d00623a2c29b8f5b1ebe065c0af8dd50a0214147b3943d1ea5065e0188e8b021a3da47af85d901f6065c29b8f5b02c614640968a3d051635dc21e9118851749b499f875e832f14dc7ad84511ebd058e018810d0e5d019e0188067021a5ad2096c03100ce12c40868f691ebe17f425a812c80cf00c4745810d1ed2004c02ec5d91ebd013e2e985d71ece14047b24031a4da3d7c0868f6900623d942ea80171ebe04347b4804f1aee12e4018805d0be9013e0278dd5267e019a04cceb11cb501760188f651baa058c01d8f5f021a3da42ea92bd0a3200246bb80f1032e346c02e809908120a2c799865f182a287c1108213090e3dac777949b289102667a88f651baa058c22e85d500020ab404c8cbc80bb00c47b28dd502c6))))) (q (q (q (ReplayFast.packedGroup 6 0x101c00582ed05e6101c2048d6d05da044404c840901520ca476180af296a3b9c017835d24663872054c2ed080e102420080a90ec6044c55b93af215a52d4a398ec304ce3452054c40705da004457d91ad248e403400280a91729044604c8407081210041ab811105da019c1928115023612249d790ad296a51cc55b8e0304ce336208dc409080e0444008811b235a403480586e1069a047e00280c282371024203809900ce0c94089811105e60bb46b64115a8fa4af402f90ad234e044e57483e515f5044604c8111064a019a088c35506ae101c2048401022212249d78b771f222bec955947d1c190446200811121ce3c0a088c40708121004574822500be0af204cc09901ab004408489a0815f1e8c1768222813310046ec8d930812052a045c2650be902262038feb21b2128a02ac0af1c5d004620090e7021204440e6808b13b208cc200805501aa4454203813d023e0eac008802901c200bc1058059050a15bca0484090112030c61f8a9114de2c3458f8af90e1236e2044cd9715fa2b447768d711c3e39547a58f451e9202247a3408b8802015406a9115080e073409e811f07560044088802f04160164142856f281210248da808b0016030c12c809901e33cdc7bc871d1f01035608882850ade03543a58111050a044c21980d5080e502402a80110802166c00580c31dfa565c078411382220a142b7844881ab0444142856f039a042406a823308910356088840708020a142b7811301aa48aa089c401080e004408882850ade128c26780d507510446203940900aa073420082fb0222445409e811f075603da088c2fb080e502402a8109080203dc08996b1022251cc7c941138802101c02a940905f603dc084859b21520ea47b181119dfa030a086c10d15ed043e1d5831b246503c612c80f0821b0c8c6db40f7972a002a078ce5d0332376206fcd1f035e376205ecdf3069101562cd8054811b18345e784ff077e2bf202ac055011a0dd202ac409080e1bf4084856f2d6217c402a8bf9067d023620381cd0812023402b856f017a0d3406ac59b215102f608481cd0466023402b856f08c61004911840728121424061926d080e002c0088409044a382439e831f080229ac31186210dc21aa41618279013223b401c81b523a63cfc7d691131f69026604c89cd016d02be1ad8ef48133312c1df8c36811b04240e68233080e50242048401011a14242828099050a3294189926d017a02bc95f947321a102f62038401050a329408481cd23aa102439e90af1e6e3de47178ef51f020b0438e8a82813304240e6823308120234282873d0a12101ca04801108023144219809917f20d2c9ce8cc9017a423400580bf951e293452d40bda57e02be39e800b085223b40da8f3f0ada3eb204cc407281210040ec921b018602bc005408d880e10241a48d591fc1004604580110185022e20090e68023166c0e6806b0ade02342008407011653d417684090022019c2148099017a06d40d080bf01aa51cc47640d5a1a24b3a05fc56f0dfa0424119850e817b1004203808b29ea023417b82ed00ba1a4c0088429039a01ac2b7840905b63cfc7d6871b0e3a4ba404e4011839a01ac2b7810908124ef439e8233002102be220809d813a2b2a04cd671173a0efc5da408d880e5022045c40728120bb42038067172a42b4a3991150186166c77e4067880e002a032cac507760f1c632405d80ba0efc1dd8bb080bb2e5c1e38c66809731140d091d0807f30fc061403b8abe2e1a018c71122ed0076057834e8017002c088933f02d2002e03b8f65003a3d7c2ea8f6908ba17340188e290016375408781570096019429285511eb600ec0988133063e00140338f330e7a017401f8fe480cf007403b918d0b9a00c4714800b1baa043c0ab803b02623d947af85d51ed202343ad405d80ee0da4109805d0e7900ee03b8f65006238a403285251eb63d7c22e800b1baa055c01d804b0f7243340338f33042608840864067806238a4025800b1baa00ec0ab80771eca3d7c22e87b9219a01942928f5b003a022c8c6406580ee3d940188e2900163754087806700ca1eca033c0311c52002c6ea8157021e01dc7b2801d0b9a3d7c22e85d51ed204c4099831f000a1c642ac884f00cb1efc06f401d80ee3d9400580311c52007405e91d70a4a3d6c03280bf00ce002c6ea9455199e026205fc00b1baa00c47148157017a35dc00e807701aa02fc799852d1d8e3d942928f5b0076012c009859b18d23bf44ae8001043a39648788eef0c2a55ba06ac00b0682373a05fc0771eca00c471480bd0a4a3d6c00e800b1baa055c01d81790026166c77e8f5f020a0ffc2108f5108123dac00086b7043e304205ec0771eca00c4714800b1baa043c0328242811b3a542bf809880cb01dc20f8f64803b007403b8f65006238a40058dd5021e012c032940b1ebd01960188e2900163754087815702621ef442480771eca14947ad80650aba023474593dd06e23ccc045c409011502360188e29001650d46ea4077806238a40058dd5021e005c2e680771d160bf49f3801700ee002c2cd8dce811704b400040778186005c2f88f691ebe17cc0bd85cd006238a40058dd502ae00ec0258c691dfa041499f959728e635dc243825b01e2255c25c8f5b08ca285c02b820d000238f43d7845f05563dac1148eee807f) (ReplayFast.packedGroup 6 0x158c98a40338066092c14a81db07520ffc12582950066076c1d796b50fb621c43af8a3c806700e404080330829020614a93af244648ac174822f2a7100ce125803905be0ebc01982950e7a08bc02681cd039e445403793ec806700e4125957917f60a5439e82df045e0ebc02681c528fa0d4c0fc873f0066534485084ae809b00e41c183130dfa01340fa8738809b1c3c01cc29502c207ac0d689910496020437083af007249b45fd8cb703e2047493a81d91a9a07cc18f9579071a057420a80010ffe161488385010a12428407a8647009a35e46848a29083a3c020ecc0a12392009422284ca82bb2c240e38efe807306b40b0899124da0a540f9824b01021b841d783a92af23a8c65b838d04b649d40f58415274e161428081c503b20a1422680011a2a3b9c70e8d6f1e7a00e40ae895083b300047738f411e7635bc1558bdf038d058612580810dc20ebc0d68201049602040d68415052a0d4c0ec95791d4632dc5fd816124d6441c47796e8835f4ae40d792b083b3092c040829506a655e45fd822f27fa48fcb3596e881034e740ec81ad04960a540408201a22a1052040d337075e07e436f8081073907ae93a87a283b30a545fd824b2af206b44c883532c11074e1e2800a835b0a5412581db07520ebc43883ff0ebe030a0b0d3fd0732188204fc0c300130044007809f02c2027c00481ad02ee014c2368f610b0906b60d68009001e29b20d6c30506025424808847b0012027ca4f8011001e16240b0c3390019027e0048011001e027c2ff800c813f002400785f90b9e004a004c2f7001e00440d681d90b4607ac2c0949d0b36004c0e9809f0ebe350c1fc90690402100c54980090b1e0c041d38cad0fb64a6c432854d118e33cc6ae8dad097250e40b08b3b167e2afc3d587650cfe43d435a4201a93a2da42da861b167907ae04f81d3001e20ea04fc301293e027a0ecc0372139074e2cd8013001e140400887db035b166c00641a58022104a00ac0151d1e3a3474841a1ac7a2d8a0cbc51118d217c48d795971df903f62cd82d1002503d607e80f51a6d01ee49592d5084a1534a44807b28d50656b39810d1512065454683bd1561065638081ab2b3105b633d8fdc82d30f9418887090c91058e37e92390dfa058c12481390a25058e3468297053607cc06281d480070c74001415f8e1e0f520acc59d20ad055e31294d10c3d052e7eb85ff0025020e00986670df63f2c8ef9475086a1be404184692066144a09ac3b9001503de1ef80f682673bac78682ab1ae504c60088932825b00441e58e56824b40343869171022644f208dc501005d045636f8f568023004419341138dbe34aa088c6a70349043e1f28d60821b017452b40878dd60c3a01ac035010d03c6019836481d711dc5ba40e18d42318a06ac40d001e103a05fc249035902de33b88448153212c1904099a586369a044c3cd19dd019e2ba85770045004618280210c86133c7b0838907fa100c00893af07520eb436f86e1024a0b4c8ba828080230e0c2018301002100be3ed801280231bcc07b400f8802439c2038c7300ce02a42038401275e00bc06a800b001e0044204809905da3fcc7c8911518ba3cdc04483251bb102660338099015200bc203800b001e02dc017800f14e102de1e18a4a813300bc0078a8480cf00bc06a84070016003c00884090802019c04c80b6817b2c3457e83bd157102de18f800b044a02243068afd07ce2b42044c1091e6e38bc77a815b04260ddc40587b519ea5a046ec4067805e101c005800f011100be203800b001e0044084840908025a0401780b700ce0bb404680df017a038205bc02f02120044b4084070016003c2048401132202dc17680e1017e313c1e28c0681c33cdc6ec832515cd02fe5bb83c5161902de204810900225a042038991005e02be0fe800a805f344c204840702120044b40802f0016003cb078bcb2d2a2de2054c407081210049d79223062659a41a5409985da29fc54283bd1495022653f8a7107722a12017cd59005d019e03383bf171d019e5c683c71871017e71c8f7e801f003c0b980112529015609a80b6805f56ac6b6400f8132101c2048401015200bc24493af00aa002c79b91571c5e02dc15c8f91057e02bc1d682ed1af63b2ca398d1f01be53dc075800e80ab51f4087402f805e0bdc008810903a2428402a806700be1c64a9440678de652ca02fc02f05da101c02f811101ed017e01782ed0802439c033842900bd015608480112d0e00bc17682f30152101c20484010e7a03c402a405f817e2a3202ad0ed1ada0432017c011011202a420484011e6e101c00580a90132101c2048401005e017c1928ae8805f0264192816101c202a420083110226439c02a81ff0f463e44765802f03a608649198e2f022a1ee43dd87e1102207ac1be825b0232298a02ac32502c23bd402a821328fa397448187bb10220df408c8afa822b0c9416d890319ea40645bd83bf10320c0466e8c2e822702a420384090802017a070c0a9080e102420080e10226019c1cd805f844a017c02a41138022022692686f90111044620384091eba099487240e1815210242008f368153101c084840908020444054811300160454a3e92330052048c07083ab1dce394c6b7838f05622b4a08ac4010812101c08880a902263e2470e41139f224ebc87387cc8153)) (q (ReplayFast.packedGroup 6 0x148c2cd8c9c83af215c0ed41c581b21b9c338874d114a3eecacc87931156215cad181c524ea075c0edcb0315de533c5a141c5838a075c25341c583ae2b620d7c0d90dce19c43a688a51f7656640d7801f2b4603640eb84c2835f566483d85b5098606f400940d981062d940d780c301b2001400381c5035e030c06c8007000a16bc5a8808316ca16543388b6700160f1c1df8ac9163a488c1f084c518f62d6206cc1af16a2020c5b280c30b2a03640ed8b67098a27fc3768b5881b303645b381db81862c2c0ed93831639076e0418b650ce206bc5a88187235a2b820e2c00b078e0efc91740d9835e2d4406c95a32a8906be0d78af7038a0c4c0b58b672c5e2d941e5927500162c2c6eb93a1116e1e1c06183c71592543c5ac86ed128e2cb4a748027214606240e4c1f1273a185c14641c5963a06bc57b962f16ca030c1df800b07ae05ac5b38693035e2bdcb178b65163a2b2419b81f6835f020c5b280c3063e17dc4cd88a51f7605ac5b39005049d05ae2df859b02d61d2cb5b907d0a2617e493d9114835b0a0c515419fa71e31ba0bfc10128f648c20becf7b09b2007a0b5c55f008d04e6218802481e71bf407940d98b662d1a041d1730186020c37980d881071734b1685a9010504b61eb800a821715c486e4091958a0f1c8c54085825a021404f8cab02d60e040bf4085813e193c09687f701220c4c04f86cb010a32ac1d78dbb0d3e4e7c31d86c9012a008c34294fd0afe042c18986fd0dc61844af6819e8123027c65583ef20890216042807d012233f2096c313013e1b2c0be817719560ebc280812d1b761bf409c85851d3a45a4802819fa4ea472209cc313013e1b2c7a6817d02ee0244280812d1b76042c2c2831319560ebc04d96bb0a0a05dc3658dbb0dfa3a748b495fb0c22339409c8687243d02460118261012105f604f8f4d025a0c4c365834d19fa05f4011819f25460b5a0cfc09f06261b2c1a6817d0b360c4c67e83510dfa145c19595d929261f220cdc38106fe008a0b5c313075e47640b58990827304e428282a48333420c12891ba832f0b3c7038a2e803300643654179939e17ec0094161961218a4583414582d22c2a07ac593018503be2ca80c281bf5504057c5970185000e0bc8002814b0f1c061408d800e030a044c8ab1172483a040c7a723d101be1f080d48097094c05282cd05a9010e0cf819b199500ce703805515a1000e007804b000651cc08295972d0602bc019827d0d9500ce1ff84050096000ca3995972d060414b5780af0d1a41e412d8081222a003c0d68071006617c40378089190e010c2df81f90db2082c04680ef00161a2453d40af8d1a3c3a019c68d1e0e17d2001c003001e1b2c11a81eb080a07141c540038102012c88a840507fe06b40a281990de60584a3e800324fa00cc643820b011a02bc980872b0c4502be26680df015d0236046800a815f151428f8d711e8e29547a74033880a06643798003001e00cc0574003833206b40259115080a0ffc00780f5000606bc1004145835a012c202800f028a065c14a8033190e07e20cbc1972bb610140e2c6f3015d000ea8d857f18da000c0e44145809644542bf814481eb012ca3e8405035a05843798081222a0ffc0078b09038a076c0f793af01ea31840f98c331fd238020f7cc870afe082c63081f483b71bcc0e28b09052a2fec3d194d5186606bc61d857f1ab634720e2d24514f606be9d782e8832f06b40259115080a003c0e8916113b206bc9fd8196835f445420281db035e42f4922803314f502060258405267e02049d3404b838a012c0d680710c7e0e2a0ccc1ad0715012e0f781c5041a003c20281051d2a0ffc7c9800b14f606649e3804a833329ec95881991889083600786cb038a3a5413f9618838b06b41c5840502c207bc1ff800f041a08440ed81c517f64b1ca6a825911a108469cd91ce841b101400782950403076c0e2c1ef03f906b60e281ef0359071620281c5001507d65848c331c0207cc12f8b73187a06c45ed41f39e1638441ae8ed8838b4454113924d045a01f420283ff03e633dc0e281fd17d64fec7f741f3801e51ccacb9423267e41e4125824703e906b61c3822700fa10141ff800f03e63e4c0d693d9001607d67038a6e83e70e2c2028cf7015d07be20286f30716502492641eb880a2feca7d41db880a002a0d6c40507fe003c116924d044e1f7436c800b20aa2e520b0c16101030ffc007808104a207641c581ad01ea0b3a0ecc07d0c1d0206643800f07fe0764ad7924d0202576c04082cf20a21c3c1e741d9801e44541ff8063001607165ca859f1df906b600783ff00c60e2c3798101035a05848dd825101ed05861c5800f07fe018c0b041ad8716003c1ff80630de603d407b408187fe003c1c5805b0202008c04091ff28f502061c5800f07fe016c08081d104fe1bcc03187dd01ea2e5480680812ae600a409e831503590206040838a835b3e7474441618de642b407b415d8416414464f40f5801e0ffc9d7820b04a242b4930947b020202068ff8022809f44bcacb4033809e00ca01cc033020a092c01c90a5113900e607c80332b2e05ecb4181052d6253ac14880391e0e008a01cc1ef006900ce65b8585009a00cc01c8295010217cc20a8cf70e561cc4771408181f2013414a8081074a4c1c0ed95b2810300cc01c85770aea) (q (ReplayFast.packedGroup 6 0x2ce201dc0c30b7600ec2af80811672084c5768059133614444568a79166d0206090855f16660204591833906be2cec381856f0ae6153410981fb1b76189c88390650b5e16fc2f88899112e2cfc3c38fbb1f7e1db41d98eb881030d7c59d81210abe2ccc381856f0ae6153410985a7067207ec64186271b8641942128b37113e19dc0404121853a2c8c34291c1039a0caa00fcb3f04262cec3738b01003e22cc09083ed15ad0a76109835f16761b9c1a28b3f1602007c09080c307da165c4598ad6852f0fc487342918522084a096c0c3052e04b4ab0429784261d8c14b8026825b1a4c1098b0120b20efc0968abe852f084c5809095116e1e1c5dd801301861654148d225166d04861358b3f071a084c5808b3b0dce0484ab09223212a2afc45b87870406030a090cb3b04d62cfc1098b0115da0ad41b7829715ae425434d83e9117222dc090880710ae1e1c55f8ecd26ea492c0ff86270dc244941488b38852f2cec5808aed06de0ad4135829d052e2ce214ec2132ba657345918abf166e030c2cb8980852f009c10942919336030a08ccb3b0dce165438080891002303c59c87631602007c08c829115ae558487d8aed25de0f141498abf0e4a2cda148c6e70e0216541f492830cee2cda146c2df08da0452145c009060d0a061ab8b0f0b662c0a13fc62704fb47e48d542798e264db2139c3bf001509ae1f781b284cf0fe4000413987ae1a3490f856f0ae6434416595cf1e1e54140c4813884cb03645af41ef801e35d20edc3bf018506d603584128367166c2df877e8067003c95e84050065065679b93811c5d05ce1e3800a827f51cc77e41098b2a4b22065c5b51d4d0266454851480ff18f431d8284805700ac03f81730132073c2bd40998a0200ac08285050952141c08480cb16d634a404c92c30fc6002c12e8a4f17260efc0ed40cb80561c9c2b885010a0a042408286cb095234a4061825323a22caa015c02b0185022e2f985f1009b022c2c2402bad02003c01585f1225d00ae0269597019200a4280802a809b5a1cb5885f1027e05ccb4382652d6215bc01185710a0a0f840ca804d0c4e08bc06582951a5209745cf40cb852a15340238d2904ba2e840ed8ba50dce06ca026d6b1032a01348e892b9036a002a026d6872d6214142f881950196445408e8a13071a01340e384911ed207bc1e38b9e84cb0654b4380d5000615bc0cd4261a95601b20cad6b12d0e17c40658173206604740ca40cbad0e17c4b5885868087010c065425f8006030a09ecd4b02790276220809c8107020c8c340f7810603da0fec08303f909660419672817b020c05e40658106019202ec08300b90276041809c834f020c0d34257810629a212ac0830851094e04187fc8493020c5ca4243810631ba11ac08314f50436041810c8467020ca0640ed810603b2114c08320bd08960418942843b020c49f421981062d22109c083167908460418ae2841b020c586420181062d920fcc08316d107de0418b1e83eb020c5b041f381060f7a0f8c08315f107be0418c7e83d7020c59741db81062e8a0ebc08315950726041868e838b020c5ad41b18e124bb20d7d09515f903fe0418ad315ca2b445678e7915c5018e3ef80ff00c506ae699916d1539067e0b9902f252a55e20cac3cb142505660ac875682fb2bec1e18acc824f020c093408587960212021c0431b4206c46734161870a15dc09d81610e7a12849f6416186620b7a030c4d70d320182075c3fb0015033e2ca8752817f13744f540af84aa1872048c1e910962004644408b8bf636ec0458f6080f706f45924051917619d45b7402781b21b9c338802700a21d3445688ab10ae01ec5988091002602bcad18b4b118a2d72057c01310b62cfc2398b5c81231b9c338874d115a216c8028b3f134a2d7203dc0d90dce19c4028874d1156215c45687a7161e13142d08b5d299e1394853405180a202bc5984051961e036403d84790b1e2c3c06c8051164243440c08b5d0122030a028c05124ea2b92048c6290dce19c418883bf0936459411e84252a4e2b3203dcafb0186266c4558857299e2d72028c6970b1e131433880d906260f2c028818916ba4e743148d31110e2a8435d8acd05b61a34a7480bf0c2e03aa013c027019d01be1e280c2804f1a4c26280d90dce19c43a3802700f602bc7bd91af0b5e05840cf8bc507660da4037407b8b1e030c2ca8597002606f406183e10d261b9c33890050122434423c91af068e062c2d7924b271e01ec26940919c822c8c59292750b6e589c57540278b1e1a4c26280d90dce19c4902906b076622dc3c3817d00a2030c0c581890b2a165c1e28013037a401401381ab15d62bbc57684790b6e01ea013c09116522bcc01381c929d105f606c86e702c205f40d941618d6618a40b08119163105f62a684c50d2641ac45d885b0ce2036437392050766163c1b189c70bb60b6c00981bd200a130c00f817d0b6e06540b1803e832b1d1c3598fa1088206545ca40cf835e036437386710e9a22947dd879307c256642d788ab10ae22b442d8693042a062c0c481c503ae06f400996f10e5a076c93a8aed17fa033a0ebc6e70ce21d344528fbb0f26075c0ed907b07e5076e580909515ad075e37386710e9a22947dd95990b5e1e4c1f082152136286445588570e8249d40eb85b716020ad45768e230a36) (ReplayFast.packedGroup 6 0x16bc4f584ab09ce07aa028c20d054208a41c18155002601ac04b81f90186158c2bb8575043201441eb82cb05ca07ac12981bb1cfa57340fa4051812e07e40eb825702ad00e61e685f10071006e0358571003601ac0b4873301aa0f340eb86270242086402884132d0e18e404b81f500b200040b581a680a3004c04b81f905b600440fa869300a24a4a0b4c09703f2060c108869b02e2006c0908219041a1c240aa80130b661dc445d885b02d20b6c00881f5036e057c0f5416982e21b2c0b4418380d615c400d81710242086404b81f900d6004c2d98f7f0b9605acb43818305c6104a0b8c17100221b2a0b8c1f50036083404b81f907d20844035812102e205ac0c182e30ae25a1c2094183870e019a0b8c097010505ae17a80dd026d04862b1806a803701ac2b181550026006c108806b02421ccc1b481f7041a0c4404b81f907ca1c2410c85b3197622e44038ecd03fe47f42e58f7e803704841c181f100d61cac39881f7041a05ac00d81d682d701ac090873303ee025c0fc820d07ca5734176816990f607d200dc09703f20f9400d81c4824307dc04b81f9041a01ac06a83b3024208440aa807103ae055eaef832703e901c617684132d0e05ec850924d00e23cc44d441558ae201aa090c311012e06c40fc40bf8b7a020a04ccbf503ed01ae38791bf24ee07c4387809703f2189c31c863f03ea071433786f101320834384806b20da22ec3d3885b177e182c0eb81e326f20f340fa8627012e07e41c480210e52015c18d831929320a54143810503d61fdc950801280d749dc0f88099041a0c2c0e2863f0c82189c04b81f907c20fa410886ab02e20da41c4802100d6419c8dc8101059210440eb83b3100502d62da80be813349dc0f881f7038a1bc431c81f50cde189c387809703f2083438483e520da22ec3d38609084a1bd404c850e812f485c8738121052e00dc00081a707de1ddc3ba85af012e0a5c09081f50b8e171405a803b111207ac3468479032619aca5f920121a216843fc8510812f0a5c1088819012e004c13581f7041a21cc0c085bf20f9025e0aa812103ea025c26e803b09ce07ac40c81f708ea0a5c108820d10e606042e3858c82ab04840fa809709ba09e401d4097812e2064061815503ee055c10c85b10e263ffc01d4157852e084410685ab10e60edc0c0898f03e1055604b85af2705025e04b87e903ed04b69ce91af07aa001204bc297042209043a28869024207d404b85e30a9a04b4100881b04321714a9991af086e07ac8c9803b194e1972096c54d0e1a0e348b886f50e6a055423386f71ffe2e440e1844a812f04840fa858f025a468437a80970386143c90081558dea0a5c088412d8402163c44f812103ea03d40f59479043223140e24121851204848d785c50b8e1a842d09025052e0774873877528ea055a090c0c302421c4c35090b5043202a40098125040215440f58fff0076135c7d141218d4242d40548121024a07ba090c0a90e2642fc092800c815316fc2cd804c810700ec359810b03f2020c05481eb024200ec08580a903d607e410c80590dea15c483d88bb10b61c3c90687fa8243099493288bb10b626940e240a982161acc0908265043200ec0fc808324ca22ec45c88570f4e02a437e80590b4e1c1c85381c48243048402c40a980b2042c0fc8083007604840f8848704321c1c3a182250d6609943759265117622e43d3885b038a19bc314892b25aa02a41b189c70c1611642a984f709c2085c88f41218b4e09ea085c0590142169c13d80268143028459880c30d660b8402c803b0b36165c33886950d660464456883910b6124c35c842516ba18a40858264823348945ae40a18142016401d80c30b3641ec45b87871336046457586fd004e15c438790dd273a1cd4a3a934e823341ec45b87871176216c41e88390b6e19c426c84bd09f21fec2cb8947087210ec10f8493244a1b9c21688790c6d0286050805881c7136423888ad114a20e441e885b1f76124c24b8155097a13e484f82ad13261ec421f40a18b362c9401d84d90186165c7d340598076004c2e584dd00b22d2c50c8fa880b300ec00985b1186900ee109801f0026016405080e3166600ec59f85cb13ee46bc2c88b2280771fa401d40e380761df410980a1167e1a4c0138213014219c402c803b003e004c38886f50ac60f5439a827f1645028609080a107a62ce2050c12116762ce402c803b003e004c109812d15da0a2459f80c30b2a001408c8dd1078a46bc4558b231002215c33e8b01056a0dbc32680871c464abc56b81e30bae17541f690fb042a05fc05080e32bb639aa096c03b0dfa0c4cab48b01167e00ec1c6801f0026084cab080c3212a165445b87870521048659c8b3300b200ec1c6801f0026084c1448b3f0b96286438391af01862c8c2ca8009128e19f494188a507c23eec45e86910d362b5cab090fb00ea4bbc68882931da62afa02cc059042500ee589801f0026084c580803b167e020606180458b2a0efc0b4403b852e2b5c58082130076011402cc6ed166d0116589801f0026084c077819c80772c4c0ed8212803f020459c801f02d62cfa00fc0c3003e00ec040805880772ccc383808127961d8c1098b390ce22bb437783c5271e16bc0c18026803f02043b1855f0b765ad40e780451676016401d858f0b4e007c5914059825a)))) (q (q (ReplayFast.packedGroup 6 0x914945802500e612ac6b6402595be2c6c09983bf012d007601488ef005a005c2e5900d0e1a1bd489694370221005e014802d0b8e00940bd81d1003a00cc1fd83f50726027400b403382f600a40e88101003a013400782cf00650076014802d0b8e11fc01288ef0dea05ec0e88101249a4284015800f009a013c06a801d0416077c98a401d80e2016ca5486b103e640f402584450039013e08083f5295218540dc4025805223bc0bd81d102d604040828024806700cc06a40258dea1c3c07883c908fe45c418c80ab004900b6014817b03a200b4080861880872b9456c83b5042100b601488ef005a4df4026854d010600ec8d7832700262d8c595806103e900b6016817b00520744080951b0c3250dc03e402d805223bc0bd81d1020a00ac00785870b1a3f143b38dbb00b2018c6464029801e05ec2f985f1039e00b42af856f0056030c142808b0086013c2c394eb14263f242c2802918da198433482c5045e0a640f9404f9f923bf2021c55f018600ac0e785f10be6010c7e4821a808700b42af802b018615bc14280430be600e407581b2808708d473a805c8073400c031402d837a030c2f985f1005600b410d85f10be6003c015802d008653ac1c6804f007200d2027c6cb18da071a01cc1cf02f611b47828285045e0782016c04f07f6003c01c81cf0be251c4a21933f2442585c016802904c250dc25d801e809f17cc00780390056030c09f8c68809b01342f985f1039e101412f80c30336159c0158c69009e3bf2031d63916c5013603188ef009a030a031c07b00c501f625d803a80c7000c031817b252a0ffcb4381012bb61cc439581970226204a031c07b080a05ec94a83ff013201f40808063059e03dc9d7815c813301ec202817b252a0ffc04c822d044e1f740cc800b0db2092204cc2eb1a8d01ee0bd81d107fe10140bd9295070604149cf90e70e2e0ccc12e82951f41014604b81f8809b0e0c001404186be0102024c69f041d01060209005007501060de805100820124373859b00f6030c4a388a51f7649942d7804c80ff1b9c06f407b80f602a45a5407b8e06166c37380c3128e002445588570d96189c38f854d00fe17fa03bc3bd1f1d01ae05c80c2808301440249005037a086404b81f90e860874112803b08e21a6483d88bb116e1e9c02086610cda1a1c0eb81c50c023f0411f823b041a00ec243859b0b160544a7e80c31a5202e421292011a5e34dc66c91e9087210ec26d8141028618c47e740418d3e086404b81f9007641ec45c8857116e1a6423887010e8601040e286010cf21ba47e082370cd6120c22586c30d92189c15d871f097615342be800f02950146024805103d61a1423c93612a9e3c3c0a68219084a00ec0e2809703f241ec45d87a70dd21a7c8648c831b1a189ca9781d680a3012402886851e1e10cc035830306720932035c69f1905014602880a9166101468028051007601ac4528fbb20f601ea035c0510dce01ac3638abd00160f347ba406b814a576455e405180761a6438086850b3a4d84aa78f0f25de480425d85af0ed222e442b8685065656740e68627114e052a024c20100a22cb4342815926c205345b38049049e22dc3c3915116b10146054804916ce01441008b1d0186165c0a240518092002c10083cd07962b2457b80c30012165c36586272df62d62024c20101860f1caec8ac8807b07e434d801b807a006c108809703f208341f48011024e075c100870120d622e440080c3009207c40fe872503890126000809703f20044100870107960c4c00586cb04c6189c69881c4807b027c00dc211012e07e410683e90022049c0eb823904021c040fa81a720da19d40008d25117622e40078b6d0c6a18cc3f887f510b6215c43f82b70d7a07fc00d81f107960c4c00583db145600f41b483fd1d264e7c68f8219032a06a40a08048807b002c106821d044a00f4830834b1952078c92d81a904d9006e1b78e230a9a1fdc0098f3907fa04aa008c09703f201ac00d83e102aa004c028831f0132028c0eb801103ea1a4c33a807704920fb41068211034e1c249d082390002349445d83fd001e189c3fa885b10aa07040ff91fd00750046051809900a2055400d83e1012e07e41068709016a084434d80c50ee2004445d40c5812e0fd400981f90b5e16cc07c8219226e1e12008c1c50f4e028c0eb805100222efc31386ca816b083418586b303ae0f8404b81f9043a089415083ed03ee03b40e2823d298256140f4867b1032205c3d387f110023f348c295c907ba116c10f836d2385028e0a481550026006c1f0806b0a9a025c0fc81f5024208642d980a303d6139c07a8bf2814701ac04c815500ee01442bb857500ae030c1db81f704963a8c06280212d0e105204cc05102aa004c00d83e100d6153404b81f90766158c10c87070b6602641e680c303ee2234108820d2b9a07d4087818121a207ac1298c548133086404c83f7064d02660eb801307c2025c0fc81f52526099c45b81a71faa0fb404c4051803607c4028813101460f5c0d382668147030c0f8805102620e0c0358077016a395c08a809d01ce122411581ad0145045617d82ff00cd02d60aa81f100a204c40fa83830dfa004c00d83e100d6003c0bd90a12d0e00040808105034e071433780b50c4e045439b8711262902d665b8bfb012e07e405a803b09a2) (q (ReplayFast.packedGroup 6 0x30c0118b1b005a061c2e391ad15bd00de00780151bb9003e00f81f5002a2d7c373800f1612008c01b80c30b2a1d3445588a510ae3eec5a28b631a5a147493a8af4806f008c13c802d802a2d7c00780371655008e0048012803f012c0fa40098186008c135838d038e40142cd81f5002a2d7c373800f003e2d145b1807f09f62cac45b83470f0e2d5c1019151158e0ecc1e2924b15ea00240b1801d0271008e00a83451bb9005600a800f168a024c57a812f03ea030c37787e916c61bd400985951ba21c3c0af88a5079245c45958fbb0632550428e803b04a200a40e4806c802b0054584900d21ce00241f0870d001e07d458d8adf22e2090401182df003a10541d98175103a22c4016402383ea0e0c1fb813515e900560078b0903ea30ec00a8b4516c62c6c2cd90050ae2235c385831100724f2c09487711172200402983690706008c57a40538e1e4ef2011c6ef07720cb200acb1b16c6004c584808103e9003e5848015001e030c0de87170259003e00785c32c0a06f40118b5f00aa014c017800480ab07d454c8aaf147a5bf454f40238e224e7400785c30b5e58140fa8a4116c62cac57a93cb0e1219f43779626802b2c240fa801501860efc58d4015802a58145b14015802a158c38886f50e6a189cb028c3b001e16bc0fa886b116e02dc5ab4015ac0a3772007d5a3235e58140de800f0ac600546ee400f970e46bc0de9605001e00561c681c700e63ea2007d26d004606f400a8e8728fa003c2c64023a35e3a6a007c4850cca19a48d7800f246651240bf812305aa1e141fd8a81001632dc02e4015987649b48d781bd07ea008c2c68013090a0054919944902461e144688a8080474764a3e802280a707d42ca8e66806f07d45a283c1007500be5b181f524ea58dc28e4029879a0e42004c0c307f2003c0148f850d16002c01b8053005e0bb41fa83f9001e00a47c2800b0d16014c017800900aa00dc1f082db2a1e0994764833b17de2bcc1e281c4805f041c004803707f20f8416d9221005e0fb41d7828b06264f0a029c3f9001e00a47c281070d16002400583fd0022016402b828300a642b404e405987f20ff40fe8c3f05f6092c1d7806705bd015e37a813b06962fe416f828d00d100be12c810d04aa2fbc0324029805e002402a83f9006e0ff400780290b3616ec06b8dcf020e026ca4f895d019244a42de83d102be020c7644029801e0fe401796b500521d7c6e7859d2a2100be1fc800f005e1d7c6e795110afe46ba017c03707f20ff4007802f00ae01642bf80d7012a527c4ae83d12755016608d80d7020e38942c24057a4da00bc08e800907f2002c01b800f14ca42242bf850101fa57cc04e81a905da37ec755852303422d2c10c8b1506862b62017c00f07f2015c00590890a0215fc017405787fa527c4ae809b023a06341e8813d22f2001202ac3f907fa003c0618a931f06140479c87f70025014e11581ac8047035401284128043081c8ff870f004245fc011404fa1363f12026cb2115f62b34377807680631b7c20982df00620072012c09f004900b68a88b56804b00b41328011004a19c4025c67716ad0096025802d04ca1c3c0088309002600942d7840305b60ecc02683cd05da030c2ca80cf009e138c56f86930086158c081404f80a62c6a026c04b005a09940088013004a16bc16d83b3009a013c02980cf014d014e45688a510b63eec0e089c721324a4c01d86272c15013e00883b316362b1c5ab83cb22a2030c57a8b09115a16540f487090fe222d432a926e809b012c016826500220ecc02686ed1a1a2b12026c3b3009600b41328011071a00942d7874f114a3eec80092df009600b4132870f0022004c16d83b3018607cc2ca89df0c4e13cc89f404b805a0994008830900260b6c1d98b6316ba32648a888ad10b6070401d91ff076600445ae9151114a4004587804b079a0bb41eb8b210b5603fa025c3b30022100c5ae91511156200445687f10dda0fe400782db159a012c59083cb01862bec1ac908f061639b419781a304d1012e56683b300222d748a888a5200222b43f886ed04ea16ac11e886306b22b941378181018649dc0da80ad02ee20ea016c0250e320232012c3f921ce027c012802d0026003c92787da805b004c012840307f2003c16d83b3005a0134762804b1f89013602f820d16122c3c58180330ce21c1c4da829e80970ecc76281a10bb2174c019805507b2012c02885b30431012e16d83b30a961a442ad4033841a2c3c53e8b02805b3a4c6fd8e8305023aaa014c50102f10096014800f004a004c016811d0066173c06093ab0796321a019c025001e046a016c5870a022e1a012c02d004a004a016c00f0b1a1214063883b01850096025800f0066015c007804b0066014c012802d07963c543ed404b8806003c01481ec806715843ed402da3da009400781f3071a00b400980c300664eac3ed403385ee003c6a181c701761f6a016c1f3071a47b4201800f018600245b690331a862a4c0e3833b004e00ae349801a8053003c014858d090a031c0b780c28053004c007931b0fb500962019178803b030c00bc029009a23bc016924f002e172c8cb8125008e1c3480693491612044c00e83ef07aa01cc70c401d805223bc01680170b961c34806804d232e4d240898125008e05ec0e8810502024934015800f003a) (ReplayFast.packedGroup 6 0x11fcad18b15252622f403d869b15a500d600f80128057074c06140178002008c06183c5002e0f3400540298ec600ec979959a802f004c01485b5007616cc00b803e8053005c00080230026030c6e888af0f1222947dd88ad10b620f441c83c500520944015809b0132034401a803b008219540008ab915fe4a945834041917a00fead18b02806b1a64932803523022cb2015c2a1003e0e3400086ef0ce229f4492876f16061b5c1f588230fca2034ad189110076579c97084dd038211841bd85e9043e034c95740298002008c00980c31ba2005c456885b0fea1fc41e2801f0dde1d0401486710d2629f44928c0f0daa00fc01d802b0082059492a878b05ba2a84a65823909de023c0f381e5180221dc880879922360812020d5a3158100fe00086711ba222b442d8f1d038100a600080230026030c6e888a51f76005c4568839005200ec64292651bae00d604f8ab900ca435c02a8afe805300a400080230026030c6e888a51f76005c015869b252e1da43808dd723de2c0a014c0010046004c0618dd1114a3eec00b88bd0d362b4200bc0010046004c0618dd1114a3eec1e286ef0e124254014803f124a1da434c803b07c200040098dd11156200400f804104a205ac04c8061002e00d418d81890761005e18580010026374445588570dde34b400b804b130200845ac404b80422b2200bc51907c20da41ab8017000a37040278cd6802f1464062801700e1010618580011ba222ac42b86ef156a00ac56e8d2d13022b841b480ba807f004c0008023018637444528fbb212a0c2c4558801115a1e9c1e2801f0b6600fc55a8ad915ba1c944c08bbf15c20da419e403f802600a401180c30b6a00ec0b583e10b5e08540c586b1114211fc64b8251031216cc0008dd11156200401a91af00a500d601d83e1013e026405682232b460c2c0008b2502a62b045a180b910da07a44cf40298026000401180c31ba222947dd90950e120c2c4558807078a007c377906b190a1db4913864b0d2200ec2d785b308fe3f1401583ed00160e84014402bab462b62014c09f0e120c2c055827703fe0d9c766815b022e051c3e08795082e548401a402380260004077800100462b3c5739095116e1e1c9128af28047008c000803f0046030c01481fc8047000457986ed00462ba4a728ae6804700040098af30dda19dc011803b2dde1c24573402380462bdc015803d82d60082015cacf00022b9c84a88b70f0e45445794023872a004c00080c30b2a4ab44528fbb00462adc065803b0e3200145739095159e0fb4358800b004a01d409b8223280a3b4c2d995a315dd008e0148ae7212a2b3a00fc0ef0001006e12380828023237c26b84252cda17aa001c30d01da0e5a000c0010022007a000c003000207ac02a809f00b2012a001c00103d65b8c00081eb00a21a4c1068709012e1da4001801b037a010200dc20d079607c418583cd03ae0ecc06185a1025a071436e8f94800700040f5801b00060d1c909401b800207ac346824b00a20834014821107d20714530815f0401000e01580508003014404b80010d26000c00d85af004606f405f401b842a03e41f683cd0035008e24380c304a6000400984e7000619cc028820d0e12426414f88bb05b620e401183cd03ae08cc05c8c1704a20fb424b8495007603341d882152c2e11bc2128079026e0c6c26382a48047004c0288001041a139c3848673053e000c85682110466543c01e81f0800700043398051041a000c011802904220fa402e81f106264e740e282ef01ad01761088001007b083402883e90e12552c45c885700220804a6781c48047000c061805100021a4c00d800b24ea07f2001c0c30312121c1e683cb07460e7c0eb94fd017200440f880c3041a0144100836f1a3e0fa41088d15282a000c0118a6d1a8e15fc07e40018022121c0e280010ca611c401d805d00ee030c0eb801b017249d41f681f104ee1484b6e4001838a19e4243820d00a2000432f866300ae075c01e83e107d2486c10881f104ee026c0f492b300d633fa01ec00100ae075c32f81c50c02027c1c68051041a1c247e1821104520fb40c7809a80030714300809f0002014410687090e86025c03e82110d360fa401e954b079a092c14d94df11764f643d1885d054e0a8c6b140dfab4600ea06bc70f0401020e8cc803a80834014041400980820022024c04900110356ae6800881934e640044085810a0022063c19f001103160d280088033006400440c1824a002205dc327001102de0988008816b038400440af85e20022056d0b70011027e04f800881573a7c004400d801a0022054ccab0011029e84e8008814b577400440a3acca002204dd0fb0011026636d8008812b36d4004408d85f20022045ca49001101fe54b800880fb459c004407ba9a6002203bd037001101cea51800880e35204004406da7520022034d35500110196899800880c742fc00440619146002202fc63900110176351800880b31a7c00440578d0e002202ac6850011014e35981c880971b2400440398d8a002201bc6cb001100be37386ef15ed00b637080ae804708c40ec401f8486014200ac6cf01c9003e3a088150f2e2292004c009002600540fa800f235e002400f80c3000a16540968713005d007e58d80c3001e46bc00481f5002a001c139400f803e07d4584800f006e))) (q (ReplayFast.packedGroup 6 0x2b3440a88ab100222b43d3817d06161bbc4a48601177e1c941ac8981138a2d9c402836b06da109422d911f02524fbc20d800f1695006600980010b2a000c57d8acd102a22ac40088ad0fe205f41858b5d0e4a0d644e2827116ce2014212823d02522c841ea85a12da9005e0618007000600345668b3101720044a7e8cff06b22d72008c0c30002001c0018afb001a2b3440a88ad1072004c5988de50fe211fc2c68005002a2b9401e8010802b0acc5ae4011800e03dc006c00d000e000c57d8b0f06160004377801307660f3459080c30b2a37440ce88ad115622bc572883910021e24123801503c60a3c043832f23322d9c094803b0dea2164598867d1ff2068c00840158002001c0018afb0026030c58783cd16420ecc3778595033a2b943558003161e00041e68b210766001c57d86ef0026030c2ca819d15ca091c6e888af0f1222b441c80250616409c598867d002a0b541f083f7237a194406a86550cb6009c273827d092e189c0c896350e7900560018b31161e00041e68b210766001c57d86ef0026030c2ca819d15ca3744456885b107a20e499f80af004e005405080dd0041005605880de801b0004001800700562bea003c015001a027c0018013000202dc5b384c50dce007c00b88ab10ae001c1b487210c4e00da003c003002a001c590800d09120f2c04f80030002021400580a90186031c205401782320002003c003002a2c3c006809f002600040618595077e002c1eb8acd0cfe08f49648187115a22945728839200205d443183e10302005c330805500b62cc42c68de5000e131c04681610031005e006807c802b003490b80c301821fa4003800b01160272006c017002a1fa400680d90026000433890e707e2006c01d80c30b2a404c457878925522c54581818715b1006e5288014802f581400ac001004e003600a8003001a207c00980c301262c840008595161e0c441c186fd0e1e20943718017004a0f5c566818507c200c200bc6fd0006207c00980c316422d2c00085950232229438786e3062e19c40c38043040e40044558807115a216c08586b1077e0c4438583830e320c7c1a481e3002e1cec726802d05c6007403381ff01b606ac54a80e907c216840c2817506c22cc432a8be1036d005e000862719162d7200ac001001a207c00180c301262c841df870f01e6002a006c013000219c400196050fde030c3138595023222b442d887501bd000e006800103b600040018671001a004c3b18015004e1fbc0618627008a2f04456885b254221d457f9613007500560098001001a000c00a800101860114581401581de29f2001c017001a000c009801524e61d8c262838d00022c1c33b86ed003602f4b7780de803700043b19273098a015c00d4015802e00340098001002a015c58187070037076c0008b070dda19dc27196ef00362b4200ac013000600341c68017002a0b9c0008c8f013e2c0c05e8ab916162c1c2d99151047a05b437388ad1156194c34c883910ae00ec8148627012a2bfc061859101721e0c3038498802f003400980810001003600180130002003400f80c3002e008c0149095116e1e1c9128109158a015c02440298026000c00683cb002e4e7437f80c3003e49d40008add244a22947dd802900ee05cc55a4023802e4e7437f801f24ea000456880b716162c1c1e5809f062619dc91288ab114a34c47dd86272a96028c9af40178ec600049ce870f004d003600980010ec62bf4384800d0ce21a4c01380c30b2a005c3f7862716321bb44ff827d0b5e46bc58840178002165458a89f70dda2c62006c003001a00561c180ba801b004c0018b1d002a030c00b8b1108f246bc2d0800d249a01b4b4381d4802f0004b7e80de802b004c00080ef163a004c58a85510b660004373809f15fa1c2448a89190112219c2f188570bce41943918937037603ec02c862708be088401c80a500e6433c336809d001a2f74326858d06ae4b8c84d8e128007004c0118017006a010401f801500021bbc3a888ab10ae000c55d867f15fa1c24b77803b2b462c5469680b71639000e0098023002e00d4020803f002a00043778751114a3eec73c8003007616d434c876900b2027c3b1800115721314104805f00fe2bfa001c0230002004c73c8017006a010401f80150dde1d4445290011f7611fcad18b03117a195400181810b1a030c05b8004802b00043b18a7d002a2c5473c8032802b000433886ef0ea222947dd95a3007616d4b77909912222bf455c8015160d00fe00080230dde00d400980410ea222bc3c488ab100222b442d876304b600fc73c8daf144a012c3388a7d0066568c027803b10b216d4af392e109ba0704061890508c217a40df816706e5013e00086712b4600ec2da80e315fd012e0098001006a008c37780410ea222947dd801700ae032402595a3007616d471083371909012e0008023007e39e458180570192004c0008035004600fc18686ef00821d4445290011f7641ec45e803b0caa0e5c0c0811f1f8900fe12d800100461bbc01a801300821d444528fbb002e012c588803f009e015c0648b1d019600ec23f95a300f62c54569869b1179013e000867d115a216c53e92a1162a189c25f85b501c5012e00b800100461bbc01a80410ea222947dd8859035e2b4a020c00100de008a01fc0012356053c452803b1f76) (q (ReplayFast.packedGroup 3 0x46b4567400d800200bc3f480b5014e01a403191ad0c4e0f8437f87511156229442b9001001a437c390902903960dbc577400d80022bdc58e929915c1002e00980010006030433890e70fd2001cb02934d008e00ec0618c3f019e002c45683f710b64a7439e4003800e000c57d8b0f06160004009800d159a05f440a88ad10721fc400781e30446005c59880c30022379405c8783030200541348237009a2b9416d8ab32331005e0018b0f000e2bec000800d02fa2b3440a88ab1002003c0f1808716ce0c2c00086ef0b421bd40488b5c801f00040038003001a2b3458780130186165400b8487003202cc5ae800115f6) (ReplayFast.packedGroup 2 0x60d140018001000a001c0de810a800f401400140058012000e0018005000e1fa407b400580061fa400380130002002c01780c30b2a30fc002800d01b2404c455800f052e4cac1f0888115fa586c568400f80021fa45738ae9033a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36081 : (runProg 6 (evenMask 217) (s36081,get4 s36081 0) p36081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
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
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h91 h96 h104 h106 h109 h114 h115 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s36081 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,Z4606,Z938,Z938⟩,⟨(R u96 Z1640 96),Z5311,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7205,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3823,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1113,(R (R Z4809 u78 78) u91 91),Z1113,Z1113⟩,⟨(R u117 Z1913 117),Z5704,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),Z7439,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4052 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1223 96),(R (R (R Z4955 u15 15) u79 79) u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2175 106),Z6808,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3000 57),(R (R Z7632 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z599,(R Z4230 u114 114),Z599,Z599⟩,⟨(R u96 Z1432 96),Z5079,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u109 Z2330 109),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3263 u125 125),(R (R Z7796 u64 64) u128 128),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3606,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z4714,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1698 65),Z5371,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u115 (R Z2662 u113 113) 115),Z7250,(R u115 (R Z2662 u113 113) 115),(R u115 (R Z2662 u113 113) 115)⟩⟩,⟨⟨(R u65 Z212 65),Z3866,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1129,(R Z4857 u78 78),Z1129,Z1129⟩,⟨Z1968,Z6553,Z1968,Z1968⟩,⟨(R u117 Z2834 117),(R Z7474 u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4078 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1290,(R (R Z4978 u15 15) u79 79),Z1290,Z1290⟩,⟨Z2195,(R Z6857 u104 104),Z2195,Z2195⟩,⟨(R Z3074 u64 64),(R (R Z7672 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z662,Z4306,Z662,Z662⟩,⟨Z1479,Z5135,Z1479,Z1479⟩,⟨(R u109 (R u106 Z2379 106) 109),(R (R Z7067 u64 64) u128 128),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3376,(R Z7835 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3690,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u115 Z1797 115),(R Z5490 u91 91),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u115 Z2701 115),Z7297,(R u115 Z2701 115),(R u115 Z2701 115)⟩⟩,⟨⟨Z258,Z3907,Z258,Z258⟩,⟨Z1163,(R (R Z4912 u15 15) u79 79),Z1163,Z1163⟩,⟨Z2001,Z6738,Z2001,Z2001⟩,⟨Z2898,Z7520,Z2898,Z2898⟩⟩,⟨⟨Z503,(R (R Z4114 u15 15) u79 79),Z503,Z503⟩,⟨Z1328,(R (R Z5022 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2235,(R (R Z6883 u64 64) u128 128),Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7731 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4366 u91 91),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1517,(R Z5202 u114 114),Z1517,Z1517⟩,⟨Z2432,(R Z7112 u104 104),Z2432,Z2432⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3754,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,(R Z4770 u78 78),Z1090,Z1090⟩,⟨(R u4 Z1838 4),Z5570,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),(R (R (R Z7387 u64 64) u104 104) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z3988 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1203 u32 32),(R (R Z4934 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2040,Z6769,Z2040,Z2040⟩,⟨(R u121 Z2938 121),Z7578,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4166 u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1363,(R (R Z5052 u15 15) u79 79),Z1363,Z1363⟩,⟨(R u106 Z2270 106),Z6967,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3209 u125 125),Z7759,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z859 u113 113),Z4502,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1553,Z5251,Z1553,Z1553⟩,⟨Z2472,(R (R Z7166 u64 64) u128 128),Z2472,Z2472⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3577,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u115 Z956 115),(R Z4650 u114 114),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u96 Z1649 96),Z5329,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2581,Z7220,Z2581,Z2581⟩⟩,⟨⟨Z175,Z3829,Z175,Z175⟩,⟨Z1117,(R (R Z4820 u78 78) u114 114),Z1117,Z1117⟩,⟨Z1931,(R Z5741 u114 114),Z1931,Z1931⟩,⟨(R u117 Z2787 117),Z7449,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4058 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1235,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1235,Z1235⟩,⟨(R u106 Z2180 106),Z6821,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3012 57),(R (R Z7642 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4246,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1439 96),Z5086,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R Z7035 u64 64) u128 128),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3337,(R Z7806 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),Z4726,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1724,Z5401,Z1724,Z1724⟩,⟨Z2677,(R (R Z7256 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z219 65),Z3875,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1134,(R Z4888 u78 78),Z1134,Z1134⟩,⟨(R Z1972 u104 104),(R (R (R Z6669 u64 64) u104 104) u128 128),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 (R u115 Z2844 115) 117),(R (R Z7485 u64 64) u128 128),(R u117 (R u115 Z2844 115) 117),(R u117 (R u115 Z2844 115) 117)⟩⟩,⟨⟨Z440,(R (R Z4093 u15 15) u79 79),Z440,Z440⟩,⟨Z1305,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1305,Z1305⟩,⟨Z2202,(R (R Z6862 u64 64) u128 128),Z2202,Z2202⟩,⟨Z3087,(R (R Z7684 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z666,(R Z4326 u91 91),Z666,Z666⟩,⟨(R Z1495 u125 125),Z5158,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u106 Z2386 106),(R Z7076 u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3384,(R (R (R Z7841 u64 64) u104 104) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3697,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4751 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u115 Z1808 115),(R Z5505 u91 91),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u53 Z2721 53),Z7323,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z3973 u15 15) u78 78) u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1172,(R (R Z4918 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2023,Z6746,Z2023,Z2023⟩,⟨(R (R Z2909 u104 104) u128 128),Z7535,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z517,(R (R Z4119 u15 15) u79 79),Z517,Z517⟩,⟨Z1335,(R (R Z5027 u15 15) u79 79),Z1335,Z1335⟩,⟨(R Z2239 u105 105),(R (R Z6900 u64 64) u128 128),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3177,(R Z7735 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4398 u114 114),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1526 u32 32),(R Z5215 u91 91),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2444,Z7119,Z2444,Z2444⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3761,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1097,(R Z4777 u78 78),Z1097,Z1097⟩,⟨(R u68 Z1859 68),Z5583,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,(R Z4002 u78 78),Z334,Z334⟩,⟨(R Z1208 u32 32),(R (R Z4938 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2045,Z6781,Z2045,Z2045⟩,⟨(R u57 Z2948 57),Z7588,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4182,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1394,(R (R Z5056 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2274,Z6978,Z2274,Z2274⟩,⟨(R Z3232 u64 64),(R (R Z7767 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z882,Z4510,Z882,Z882⟩,⟨Z1571,Z5261,Z1571,Z1571⟩,⟨(R Z2478 u64 64),Z7175,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),Z4667,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5339,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u115 Z2647 115),Z7228,(R u115 Z2647 115),(R u115 Z2647 115)⟩⟩,⟨⟨(R u1 Z182 1),Z3837,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1121,(R Z4825 u78 78),Z1121,Z1121⟩,⟨Z1942,Z5848,Z1942,Z1942⟩,⟨Z2806,Z7458,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4063 u15 15) u79 79) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z4967 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6829,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u121 Z3028 121),Z7650,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z654,Z4266,Z654,Z654⟩,⟨Z1469,(R Z5101 u91 91),Z1469,Z1469⟩,⟨Z2362,Z7046,Z2362,Z2362⟩,⟨Z3353,(R (R Z7814 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z1743 106),Z5415,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2681,(R (R Z7277 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z237,Z3879,Z237,Z237⟩,⟨Z1146,(R Z4901 u78 78),Z1146,Z1146⟩,⟨Z1977,(R Z6725 u104 104),Z1977,Z1977⟩,⟨(R u117 Z2848 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4097 u15 15) u79 79) u114 114),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1315,(R (R Z5001 u15 15) u79 79),Z1315,Z1315⟩,⟨Z2221,(R Z6869 u104 104),Z2221,Z2221⟩,⟨Z3094,Z7689,Z3094,Z3094⟩⟩,⟨⟨Z670,(R Z4342 u91 91),Z670,Z670⟩,⟨(R Z1499 u125 125),Z5188,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2406,Z7086,Z2406,Z2406⟩,⟨Z3390,(R (R Z7848 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3726,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4757 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1825 4),Z5521,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),Z7343,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z281,(R Z3978 u78 78),Z281,Z281⟩,⟨Z1177,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1177,Z1177⟩,⟨(R Z2027 u104 104),Z6751,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u57 Z2917 57),(R (R Z7563 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4126,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1339,(R (R Z5039 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2248,(R (R Z6916 u64 64) u128 128),Z2248,Z2248⟩,⟨(R Z3181 u64 64),(R (R Z7740 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4416,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1531,(R Z5221 u91 91),Z1531,Z1531⟩,⟨Z2456,Z7133,Z2456,Z2456⟩,Z3456⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3776,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1101,(R (R Z4784 u78 78) u91 91),Z1101,Z1101⟩,⟨(R u53 Z1874 53),Z5660,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),Z7418,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4028 u78 78) u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1212,(R (R Z4945 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2052,Z6789,Z2052,Z2052⟩,⟨(R u57 Z2955 57),(R Z7599 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4190,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1403,(R Z5067 u114 114),Z1403,Z1403⟩,⟨(R u106 Z2280 106),Z6992,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3237,(R Z7784 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z895,Z4538,Z895,Z895⟩,⟨(R u96 Z1588 96),Z5283,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2487,Z7189,Z2487,Z2487⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z4683 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u1 Z1663 1),Z5359,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u115 Z2658 115),(R Z7242 u104 104),(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨(R u65 Z202 65),Z3859,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1125,(R Z4845 u78 78),Z1125,Z1125⟩,⟨Z1949,(R Z5859 u114 114),Z1949,Z1949⟩,⟨(R u53 Z2820 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4067 u15 15) u79 79),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z6844,Z2189,Z2189⟩,⟨Z3052,(R Z7661 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z658,(R Z4291 u114 114),Z658,Z658⟩,⟨Z1473,Z5112,Z1473,Z1473⟩,⟨(R (R Z2370 u42 42) u45 45),Z7057,(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨Z3368,Z7827,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3675,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1770,(R Z5429 u91 91),Z1770,Z1770⟩,⟨(R u115 Z2697 115),(R (R Z7291 u64 64) u128 128),(R u115 Z2697 115),(R u115 Z2697 115)⟩⟩,⟨⟨Z248,Z3883,Z248,Z248⟩,⟨Z1156,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1156,Z1156⟩,⟨Z1986,Z6734,Z1986,Z1986⟩,⟨(R Z2880 u64 64),Z7512,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4108 u15 15) u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1320,(R (R Z5008 u15 15) u79 79),Z1320,Z1320⟩,⟨Z2225,(R (R Z6877 u64 64) u128 128),Z2225,Z2225⟩,⟨(R Z3101 u128 128),(R (R Z7711 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z677,(R Z4356 u91 91),Z677,Z677⟩,⟨Z1507,Z5194,Z1507,Z1507⟩,⟨(R (R Z2423 u15 15) u45 45),(R (R Z7094 u64 64) u128 128),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3742,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1070,(R Z4765 u78 78),Z1070,Z1070⟩,⟨(R u4 Z1833 4),Z5535,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),Z7358,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z3984 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1181,(R (R Z4928 u15 15) u79 79),Z1181,Z1181⟩,⟨Z2033,(R (R Z6763 u64 64) u128 128),Z2033,Z2033⟩,⟨(R u57 Z2927 57),Z7568,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4136,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1348,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1348,Z1348⟩,⟨(R Z2266 u42 42),(R Z6940 u104 104),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7751,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4486,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1539 96),(R Z5229 u114 114),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2463,(R (R Z7144 u64 64) u128 128),Z2463,Z2463⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3794,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,(R (R Z4793 u78 78) u114 114),Z1105,Z1105⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5691,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2759 53),Z7430,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4041 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1218,(R (R Z4950 u15 15) u79 79),Z1218,Z1218⟩,⟨(R u57 Z2099 57),Z6798,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4198,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1418,(R Z5073 u91 91),Z1418,Z1418⟩,⟨Z2285,Z7005,Z2285,Z2285⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7790 u64 64) u128 128),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z914 u114 114),Z4548,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u96 Z1634 96),(R Z5300 u114 114),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2503 u128 128),Z7197,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u51 51),Z4610,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u96 Z1643 96),Z5312,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7214 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3826,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,(R (R Z4810 u78 78) u91 91),Z1114,Z1114⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5723,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2781 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4054 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2176 106),Z6809,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3002 57),Z7633,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z605,(R Z4232 u114 114),Z605,Z605⟩,⟨(R u96 Z1433 96),Z5081,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u109 Z2336 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3317,(R (R Z7802 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3609,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z4718,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1706 u105 105) u113 113),Z5388,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u115 (R Z2663 u113 113) 115),Z7252,(R u115 (R Z2663 u113 113) 115),(R u115 (R Z2663 u113 113) 115)⟩⟩,⟨⟨(R u65 Z213 65),Z3868,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1130,(R Z4869 u78 78),Z1130,Z1130⟩,⟨Z1969,(R (R Z6565 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u117 Z2835 117),(R Z7475 u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4080 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1299,(R (R Z4991 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2196,Z6858,Z2196,Z2196⟩,⟨(R Z3075 u64 64),(R Z7676 u104 104),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z663,(R Z4314 u91 91),Z663,Z663⟩,⟨Z1481,Z5136,Z1481,Z1481⟩,⟨(R u109 (R u106 Z2380 106) 109),Z7070,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3378,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3691,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1802,(R Z5492 u91 91),Z1802,Z1802⟩,⟨Z2709,(R Z7301 u104 104),Z2709,Z2709⟩⟩,⟨⟨Z264,(R Z3914 u91 91),Z264,Z264⟩,⟨Z1165,(R (R Z4914 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2014,Z6740,Z2014,Z2014⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R Z7521 u64 64) u128 128),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z509,(R (R Z4115 u15 15) u79 79),Z509,Z509⟩,⟨Z1329,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1329,Z1329⟩,⟨(R Z2236 u105 105),Z6888,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7732 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z780 u15 15),Z4374,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1518,Z5205,Z1518,Z1518⟩,⟨(R u109 Z2438 109),Z7114,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3756,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1091,(R Z4772 u78 78),Z1091,Z1091⟩,⟨(R u68 Z1848 68),Z5571,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z3990 u78 78) u91 91),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1205,(R (R Z4935 u15 15) u79 79),Z1205,Z1205⟩,⟨Z2041,(R Z6773 u104 104),Z2041,Z2041⟩,⟨(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u125 125),(R Z7582 u104 104),(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u125 125),(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u125 125)⟩⟩,⟨⟨(R u4 Z561 4),Z4174,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1364,(R (R Z5053 u15 15) u79 79),Z1364,Z1364⟩,⟨(R u106 Z2271 106),(R (R Z6970 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3211,Z7760,Z3211,Z3211⟩⟩,⟨⟨Z864,Z4505,Z864,Z864⟩,⟨Z1564,(R Z5252 u114 114),Z1564,Z1564⟩,⟨(R Z2475 u64 64),(R (R Z7169 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3582,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z964 u91 91),(R Z4652 u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u96 Z1653 96),Z5333,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2582,(R Z7221 u104 104),Z2582,Z2582⟩⟩,⟨⟨(R u1 Z176 1),Z3830,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1118,(R Z4822 u78 78),Z1118,Z1118⟩,⟨Z1935,Z5748,Z1935,Z1935⟩,⟨(R u117 Z2788 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4060 u15 15) u79 79),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u57 Z1239 57),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2181 106),(R Z6823 u104 104),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3015 57),Z7643,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4250,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1444 u91 91),Z5087,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R Z7036 u64 64) u128 128),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3341,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z4730,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1734 u42 42),Z5402,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2678,(R Z7259 u104 104),Z2678,Z2678⟩⟩,⟨⟨Z225,Z3876,Z225,Z225⟩,⟨Z1135,(R (R Z4892 u78 78) u114 114),Z1135,Z1135⟩,⟨(R Z1973 u104 104),Z6714,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 (R u115 Z2845 115) 117),(R (R Z7487 u64 64) u128 128),(R u117 (R u115 Z2845 115) 117),(R u117 (R u115 Z2845 115) 117)⟩⟩,⟨⟨Z446,(R (R Z4094 u15 15) u79 79),Z446,Z446⟩,⟨Z1310,(R (R Z4998 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2207,(R Z6863 u104 104),Z2207,Z2207⟩,⟨Z3088,(R (R Z7686 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z667,(R Z4328 u91 91),Z667,Z667⟩,⟨(R Z1496 u125 125),Z5163,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2388,Z7078,Z2388,Z2388⟩,⟨Z3385,(R (R (R Z7842 u64 64) u104 104) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3699,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4753 u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1813,(R Z5506 u91 91),Z1813,Z1813⟩,⟨(R u53 Z2722 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z277,(R (R (R Z3974 u15 15) u78 78) u79 79),Z277,Z277⟩,⟨Z1173,(R (R Z4919 u15 15) u79 79),Z1173,Z1173⟩,⟨(R Z2024 u104 104),(R (R Z6747 u64 64) u128 128),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R Z7538 u64 64) u128 128),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4120 u15 15) u79 79),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1336,(R (R Z5028 u15 15) u79 79),Z1336,Z1336⟩,⟨(R Z2241 u105 105),Z6903,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3178,Z7736,Z3178,Z3178⟩⟩,⟨⟨(R Z784 u32 32),Z4406,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1527 96),(R Z5218 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2452 u79 79),(R (R Z7127 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3762,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,(R (R Z4778 u78 78) u114 114),Z1098,Z1098⟩,⟨(R u68 Z1860 68),Z5584,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z7405 u104 104),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4006 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1209,(R (R Z4940 u15 15) u79 79),Z1209,Z1209⟩,⟨Z2046,Z6782,Z2046,Z2046⟩,⟨(R u57 Z2950 57),(R Z7591 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4184,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1396,(R Z5058 u91 91),Z1396,Z1396⟩,⟨Z2276,(R (R Z6981 u64 64) u128 128),Z2276,Z2276⟩,⟨(R Z3233 u64 64),(R (R Z7768 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z885,Z4518,Z885,Z885⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5262 u114 114),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2480 u64 64),Z7179,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),Z4670,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5352,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u115 Z2648 115),Z7235,(R u115 Z2648 115),(R u115 Z2648 115)⟩⟩,⟨⟨(R u1 Z186 1),Z3841,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1122,(R Z4838 u78 78),Z1122,Z1122⟩,⟨Z1945,Z5849,Z1945,Z1945⟩,⟨(R u53 Z2808 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),(R (R Z4968 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6831,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u121 (R u115 Z3036 115) 121),(R (R Z7651 u64 64) u128 128),(R u121 (R u115 Z3036 115) 121),(R u121 (R u115 Z3036 115) 121)⟩⟩,⟨⟨Z655,Z4270,Z655,Z655⟩,⟨Z1470,Z5103,Z1470,Z1470⟩,⟨Z2363,(R (R Z7052 u64 64) u128 128),Z2363,Z2363⟩,⟨Z3355,(R (R Z7817 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z1749 106),Z5417,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2683,(R (R (R Z7282 u64 64) u104 104) u128 128),Z2683,Z2683⟩⟩,⟨⟨Z242,Z3880,Z242,Z242⟩,⟨Z1151,(R Z4903 u78 78),Z1151,Z1151⟩,⟨Z1981,(R (R Z6730 u64 64) u128 128),Z1981,Z1981⟩,⟨Z2859,Z7501,Z2859,Z2859⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4098 u15 15) u79 79) u114 114),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1316,(R (R Z5003 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2222,(R Z6870 u104 104),Z2222,Z2222⟩,⟨Z3098,(R (R Z7696 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z671,(R Z4344 u91 91),Z671,Z671⟩,⟨Z1500,Z5190,Z1500,Z1500⟩,⟨Z2407,Z7087,Z2407,Z2407⟩,⟨Z3412,(R (R Z7850 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3727,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4761 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1827 4),Z5525,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3980 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1178,(R (R Z4923 u15 15) u79 79),Z1178,Z1178⟩,⟨(R Z2028 u104 104),Z6754,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 Z2918 57),(R (R Z7565 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4130 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1340,(R (R Z5040 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2252,(R (R Z6931 u64 64) u128 128),Z2252,Z2252⟩,⟨(R Z3182 u64 64),(R (R Z7747 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z811,Z4418,Z811,Z811⟩,⟨Z1533,Z5223,Z1533,Z1533⟩,⟨Z2458,Z7135,Z2458,Z2458⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3778,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1102,(R Z4787 u78 78),Z1102,Z1102⟩,⟨(R u53 Z1877 53),Z5661,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2756 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4034 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1213 96),(R (R (R Z4946 u15 15) u79 79) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2055,(R (R Z6792 u64 64) u128 128),Z2055,Z2055⟩,⟨(R u121 Z2973 121),Z7601,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4192,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1404,Z5069,Z1404,Z1404⟩,⟨(R u106 Z2281 106),(R Z6995 u104 104),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3254,(R (R (R Z7786 u64 64) u104 104) u128 128),Z3254,Z3254⟩⟩,⟨⟨Z901,Z4540,Z901,Z901⟩,⟨Z1594,Z5294,Z1594,Z1594⟩,⟨Z2493,Z7191,Z2493,Z2493⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z4686 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u1 Z1668 1),Z5366,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u115 Z2659 115),Z7243,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨(R u65 Z206 65),Z3860,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1126,(R Z4847 u78 78),Z1126,Z1126⟩,⟨Z1950,(R (R Z6025 u64 64) u128 128),Z1950,Z1950⟩,⟨(R u53 Z2821 53),(R Z7468 u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4068 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R Z4975 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2190,(R (R Z6847 u64 64) u128 128),Z2190,Z2190⟩,⟨Z3068,Z7662,Z3068,Z3068⟩⟩,⟨⟨Z659,Z4298,Z659,Z659⟩,⟨Z1474,Z5113,Z1474,Z1474⟩,⟨(R u109 (R u106 Z2375 106) 109),Z7058,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨Z3372,(R (R Z7829 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3682,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1030 53),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1776,(R Z5430 u91 91),Z1776,Z1776⟩,⟨(R u115 Z2698 115),(R (R Z7292 u64 64) u128 128),(R u115 Z2698 115),(R u115 Z2698 115)⟩⟩,⟨⟨Z249,Z3884,Z249,Z249⟩,⟨Z1158,(R (R Z4907 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1995,Z6735,Z1995,Z1995⟩,⟨(R Z2881 u64 64),Z7513,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4110 u15 15) u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1322,(R (R Z5009 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2232,Z6878,Z2232,Z2232⟩,⟨Z3102,(R (R (R Z7722 u64 64) u104 104) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z758,(R Z4358 u91 91),Z758,Z758⟩,⟨Z1508,Z5196,Z1508,Z1508⟩,⟨(R u109 Z2428 109),Z7098,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3749,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1076,(R Z4767 u78 78),Z1076,Z1076⟩,⟨(R u4 Z1834 4),Z5538,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z310,(R Z3985 u78 78),Z310,Z310⟩,⟨Z1182,(R (R Z4930 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2034,Z6764,Z2034,Z2034⟩,⟨(R u57 Z2929 57),Z7574,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4142,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1349,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1349,Z1349⟩,⟨Z2267,Z6941,Z2267,Z2267⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7753 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4490 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1541 96),Z5232,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2465,(R (R Z7151 u64 64) u128 128),Z2465,Z2465⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3801,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1107,(R Z4795 u78 78),Z1107,Z1107⟩,⟨(R u117 Z1907 117),Z5692,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4042 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1219 96),(R (R Z4951 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R Z2105 u42 42) u45 45),Z6801,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R u121 Z2979 121),(R (R Z7626 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4206,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1419 u32 32),Z5074,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2293,(R (R Z7008 u64 64) u128 128),Z2293,Z2293⟩,⟨(R (R Z3259 u125 125) u128 128),Z7792,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z915 u114 114),Z4550,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u96 Z1635 96),(R Z5301 u114 114),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z7201 u64 64) u128 128),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z941 u51 51),Z4614,(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u96 Z1644 96),(R Z5313 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7217,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3827,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1115,(R (R Z4811 u78 78) u91 91),Z1115,Z1115⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5736,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2782 117),Z7444,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4055 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1228 96),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2177 106),(R (R Z6817 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3003 57),Z7635,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4238,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1436,(R Z5082 u114 114),Z1436,Z1436⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z7031,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨Z3319,(R Z7803 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),Z4722,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1712,(R Z5397 u114 114),Z1712,Z1712⟩,⟨(R u115 (R Z2665 u113 113) 115),Z7253,(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩⟩,⟨⟨(R u65 Z214 65),Z3873,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1131,(R Z4885 u78 78),Z1131,Z1131⟩,⟨Z1970,(R (R Z6597 u64 64) u128 128),Z1970,Z1970⟩,⟨(R u117 Z2836 117),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4086 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1300,(R (R Z4993 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2198,Z6860,Z2198,Z2198⟩,⟨Z3076,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z664,(R Z4322 u91 91),Z664,Z664⟩,⟨Z1485,Z5137,Z1485,Z1485⟩,⟨(R u109 Z2382 109),Z7071,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3380,(R Z7837 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3692,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u115 Z1803 115),(R Z5493 u91 91),(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨Z2710,(R (R Z7306 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z270,Z3959,Z270,Z270⟩,⟨Z1166,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1166,Z1166⟩,⟨Z2018,(R Z6742 u104 104),Z2018,Z2018⟩,⟨(R Z2907 u128 128),Z7522,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4116 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1331,(R (R Z5025 u15 15) u79 79),Z1331,Z1331⟩,⟨(R Z2237 u105 105),Z6892,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7733,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4378,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1519,Z5206,Z1519,Z1519⟩,⟨(R u109 Z2439 109),(R (R Z7117 u64 64) u128 128),(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3758,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1092,(R Z4773 u78 78),Z1092,Z1092⟩,⟨(R u68 Z1853 68),(R Z5575 u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),(R (R Z7394 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z3992 u78 78) u91 91),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1206 u32 32),(R (R Z4936 u15 15) u79 79),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2042,Z6775,Z2042,Z2042⟩,⟨Z2946,Z7586,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z563 4),Z4178,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1365,(R (R Z5054 u15 15) u79 79),Z1365,Z1365⟩,⟨(R u106 Z2272 106),(R Z6976 u104 104),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3230,(R (R Z7762 u64 64) u128 128),Z3230,Z3230⟩⟩,⟨⟨Z869,Z4506,Z869,Z869⟩,⟨Z1566,Z5257,Z1566,Z1566⟩,⟨Z2476,(R (R Z7171 u64 64) u128 128),Z2476,Z2476⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3583,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z4658,Z970,Z970⟩,⟨(R (R u96 Z1654 96) u128 128),Z5336,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2585,(R (R Z7226 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z180 1),Z3833,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1119,(R Z4823 u78 78),Z1119,Z1119⟩,⟨Z1937,Z5749,Z1937,Z1937⟩,⟨(R u117 Z2789 117),(R Z7455 u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z387,(R (R (R Z4061 u15 15) u79 79) u91 91),Z387,Z387⟩,⟨(R u57 Z1242 57),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2182 106),Z6827,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3026 121),(R Z7646 u104 104),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4254 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1447,(R Z5088 u91 91),Z1447,Z1447⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z7038,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3351,Z7810,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1736 u42 42),(R Z5404 u114 114),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2679,Z7261,Z2679,Z2679⟩⟩,⟨⟨Z228,Z3877,Z228,Z228⟩,⟨Z1137,(R Z4899 u78 78),Z1137,Z1137⟩,⟨(R Z1974 u104 104),Z6716,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2846 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z452,(R (R Z4095 u15 15) u79 79),Z452,Z452⟩,⟨Z1311,(R (R Z4999 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2210,Z6864,Z2210,Z2210⟩,⟨Z3092,(R (R Z7687 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z668,(R Z4334 u91 91),Z668,Z668⟩,⟨(R Z1497 u125 125),Z5176,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u106 Z2391 106),(R (R Z7081 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3386,(R (R Z7845 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3719,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4754 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1818,(R Z5507 u91 91),Z1818,Z1818⟩,⟨(R u53 Z2724 53),Z7339,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z3975 u15 15) u78 78) u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1174,(R (R Z4920 u15 15) u79 79),Z1174,Z1174⟩,⟨(R Z2025 u104 104),Z6748,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2911 u104 104) u128 128),(R (R Z7545 u64 64) u128 128),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4122,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1337,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1337,Z1337⟩,⟨Z2242,Z6904,Z2242,Z2242⟩,⟨(R Z3179 u64 64),Z7737,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4410,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1528 96),(R Z5219 u91 91),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2454,Z7128,Z2454,Z2454⟩,Z3443⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3763,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1099,(R Z4780 u78 78),Z1099,Z1099⟩,⟨(R u68 Z1864 68),Z5585,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,(R (R Z7410 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),(R Z4014 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1210 96),(R (R Z4941 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2047,Z6783,Z2047,Z2047⟩,⟨(R u57 Z2951 57),Z7593,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4186,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1397,Z5059,Z1397,Z1397⟩,⟨Z2278,Z6982,Z2278,Z2278⟩,⟨(R Z3234 u64 64),(R (R Z7781 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z887,Z4526,Z887,Z887⟩,⟨(R u96 Z1581 96),Z5266,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2481,Z7181,Z2481,Z2481⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),(R Z4678 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5356,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u115 Z2649 115),(R (R Z7237 u64 64) u128 128),(R u115 Z2649 115),(R u115 Z2649 115)⟩⟩,⟨⟨(R u1 Z188 1),Z3854,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1123,(R Z4842 u78 78),Z1123,Z1123⟩,⟨Z1946,Z5852,Z1946,Z1946⟩,⟨(R u53 Z2809 53),(R Z7462 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4065 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R (R Z4970 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R (R Z6838 u64 64) u128 128),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u121 Z3037 121),Z7656,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z656,Z4278,Z656,Z656⟩,⟨Z1471,Z5108,Z1471,Z1471⟩,⟨Z2364,Z7053,Z2364,Z2364⟩,⟨Z3357,(R (R (R Z7822 u64 64) u104 104) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1761 u114 114),(R Z5424 u91 91),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2684,(R (R Z7286 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨Z243,Z3881,Z243,Z243⟩,⟨Z1152,(R (R Z4904 u15 15) u79 79),Z1152,Z1152⟩,⟨Z1982,Z6732,Z1982,Z1982⟩,⟨Z2869,Z7510,Z2869,Z2869⟩⟩,⟨⟨(R Z466 u42 42),(R (R (R Z4100 u15 15) u79 79) u114 114),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1317,(R (R Z5005 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2223,(R Z6871 u104 104),Z2223,Z2223⟩,⟨(R Z3099 u128 128),(R Z7699 u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z672,(R (R Z4346 u91 91) u114 114),Z672,Z672⟩,⟨Z1505,Z5192,Z1505,Z1505⟩,⟨Z2409,(R Z7089 u104 104),Z2409,Z2409⟩,⟨Z3413,(R (R Z7851 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3729,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4762 u78 78) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),Z5528,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),Z7353,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z3981 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1179,(R (R Z4925 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2029,Z6755,Z2029,Z2029⟩,⟨(R u57 Z2920 57),(R (R Z7566 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,(R Z4132 u91 91),Z546,Z546⟩,⟨Z1346,(R (R Z5041 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2259,Z6934,Z2259,Z2259⟩,⟨Z3183,Z7749,Z3183,Z3183⟩⟩,⟨⟨(R u1 Z814 1),Z4470,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1535,Z5226,Z1535,Z1535⟩,⟨Z2459,(R (R Z7136 u64 64) u128 128),Z2459,Z2459⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3780,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1103,(R Z4790 u78 78),Z1103,Z1103⟩,⟨(R u117 Z1900 117),Z5662,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2757 53),(R Z7428 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4038 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1216 96),(R (R Z4948 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2056,Z6795,Z2056,Z2056⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7604 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4194 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1410,Z5070,Z1410,Z1410⟩,⟨(R u106 Z2282 106),Z6997,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3256,Z7787,Z3256,Z3256⟩⟩,⟨⟨Z911,Z4542,Z911,Z911⟩,⟨(R (R Z1605 u79 79) u91 91),Z5295,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7193,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R Z4690 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1689 65),(R Z5367 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 (R Z2660 u113 113) 115),(R (R Z7247 u64 64) u128 128),(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩⟩,⟨⟨(R u65 Z207 65),Z3861,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1127,(R Z4852 u78 78),Z1127,Z1127⟩,⟨Z1957,Z6217,Z1957,Z1957⟩,⟨(R u53 Z2822 53),Z7469,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4074 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u91 91),(R (R Z4976 u15 15) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2193,Z6852,Z2193,Z2193⟩,⟨Z3072,Z7665,Z3072,Z3072⟩⟩,⟨⟨Z660,Z4302,Z660,Z660⟩,⟨Z1475,Z5114,Z1475,Z1475⟩,⟨(R u109 Z2376 109),(R Z7062 u104 104),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3373,(R (R Z7831 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3684,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1787,(R Z5453 u91 91),Z1787,Z1787⟩,⟨(R u115 Z2699 115),Z7295,(R u115 Z2699 115),(R u115 Z2699 115)⟩⟩,⟨⟨Z250,Z3885,Z250,Z250⟩,⟨Z1160,(R (R Z4909 u15 15) u79 79),Z1160,Z1160⟩,⟨Z1998,Z6736,Z1998,Z1998⟩,⟨(R Z2883 u64 64),Z7514,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4112 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1325,(R (R Z5010 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2233,(R (R Z6880 u64 64) u128 128),Z2233,Z2233⟩,⟨(R Z3103 u128 128),(R (R Z7726 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z771,(R Z4362 u91 91),Z771,Z771⟩,⟨Z1509,Z5199,Z1509,Z1509⟩,⟨(R u109 Z2429 109),(R Z7101 u104 104),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3750,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1087,(R Z4768 u78 78),Z1087,Z1087⟩,⟨(R u4 Z1836 4),Z5540,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2736 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z317,(R Z3986 u78 78),Z317,Z317⟩,⟨Z1186,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1186,Z1186⟩,⟨Z2038,Z6767,Z2038,Z2038⟩,⟨(R u121 Z2930 121),Z7576,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4146,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1358,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1358,Z1358⟩,⟨(R Z2268 u42 42),(R (R Z6945 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7755 u104 104),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4492 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1544,Z5233,Z1544,Z1544⟩,⟨Z2467,(R (R Z7157 u64 64) u128 128),Z2467,Z2467⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3803,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1108,(R Z4798 u78 78),Z1108,Z1108⟩,⟨(R u117 Z1909 117),(R Z5696 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),Z7434,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4046 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1221,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1221,Z1221⟩,⟨(R u106 Z2173 106),Z6802,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7629 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4218,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1420 u32 32),Z5076,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u109 Z2323 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7793 u64 64) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z916 u114 114),Z4594,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u96 Z1637 96),Z5308,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7202,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u115 Z950 115),Z4618,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u96 Z1646 96),(R Z5326 u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2576,Z7219,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z174 68),Z3828,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1116,(R Z4819 u78 78),Z1116,Z1116⟩,⟨Z1924,Z5737,Z1924,Z1924⟩,⟨(R u117 Z2783 117),(R Z7447 u104 104),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4056 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1231,(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),Z1231,Z1231⟩,⟨(R u106 Z2178 106),Z6818,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3011 57),Z7641,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z4242,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u96 Z1438 96),Z5084,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R Z7033 u64 64) u128 128),(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨Z3331,(R Z7805 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z4724,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1718,Z5399,Z1718,Z1718⟩,⟨Z2666,Z7254,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z218 65),Z3874,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1132,(R Z4887 u78 78),Z1132,Z1132⟩,⟨(R Z1971 u104 104),(R Z6661 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 (R u115 Z2843 115) 117),(R (R Z7482 u64 64) u128 128),(R u117 (R u115 Z2843 115) 117),(R u117 (R u115 Z2843 115) 117)⟩⟩,⟨⟨(R Z436 u105 105),(R (R Z4088 u15 15) u79 79),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1302,(R (R Z4995 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2199,Z6861,Z2199,Z2199⟩,⟨Z3086,(R (R Z7681 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z665,(R Z4324 u91 91),Z665,Z665⟩,⟨Z1487,Z5146,Z1487,Z1487⟩,⟨(R u106 Z2385 106),Z7072,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3382,(R (R (R Z7839 u64 64) u104 104) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3696,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u115 Z1805 115),(R Z5504 u91 91),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R Z2718 u114 114),(R (R Z7319 u64 64) u128 128),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R Z275 u78 78),Z3967,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1169,(R (R Z4917 u15 15) u79 79),Z1169,Z1169⟩,⟨Z2021,Z6744,Z2021,Z2021⟩,⟨(R Z2908 u104 104),(R (R Z7530 u64 64) u128 128),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4118 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1334,(R (R Z5026 u15 15) u79 79),Z1334,Z1334⟩,⟨(R Z2238 u105 105),(R Z6895 u104 104),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3158,Z7734,Z3158,Z3158⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4386,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1520,Z5207,Z1520,Z1520⟩,⟨(R u109 Z2441 109),Z7118,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3759,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1093,(R Z4775 u78 78),Z1093,Z1093⟩,⟨(R u68 Z1854 68),Z5582,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),(R (R Z7396 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z3994 u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1207 u32 32),(R (R (R Z4937 u15 15) u79 79) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2044,(R (R Z6778 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u57 Z2947 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4180,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1367,(R (R Z5055 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2273,Z6977,Z2273,Z2273⟩,⟨Z3231,(R (R Z7765 u64 64) u128 128),Z3231,Z3231⟩⟩,⟨⟨Z875,Z4508,Z875,Z875⟩,⟨Z1568,Z5259,Z1568,Z1568⟩,⟨(R Z2477 u64 64),(R (R Z7172 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),Z4665,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5338,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u115 Z2646 115),Z7227,(R u115 Z2646 115),(R u115 Z2646 115)⟩⟩,⟨⟨(R u1 Z181 1),Z3835,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1120,(R Z4824 u78 78),Z1120,Z1120⟩,⟨Z1939,Z5800,Z1939,Z1939⟩,⟨(R Z2805 u114 114),Z7456,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 (R Z2183 u105 105) 106),(R (R Z6828 u64 64) u128 128),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u121 (R u115 Z3027 115) 121),Z7648,(R u121 (R u115 Z3027 115) 121),(R u121 (R u115 Z3027 115) 121)⟩⟩,⟨⟨Z653,Z4258,Z653,Z653⟩,⟨Z1450,(R Z5100 u91 91),Z1450,Z1450⟩,⟨Z2348,Z7042,Z2348,Z2348⟩,⟨Z3352,Z7812,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1738 u42 42),Z5413,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2680,(R (R Z7264 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z236,Z3878,Z236,Z236⟩,⟨Z1143,(R Z4900 u78 78),Z1143,Z1143⟩,⟨(R Z1976 u104 104),Z6719,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2847 117),Z7491,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z461,(R (R Z4096 u15 15) u79 79),Z461,Z461⟩,⟨Z1313,(R (R Z5000 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2220,(R (R Z6868 u64 64) u128 128),Z2220,Z2220⟩,⟨Z3093,Z7688,Z3093,Z3093⟩⟩,⟨⟨Z669,(R Z4336 u91 91),Z669,Z669⟩,⟨(R Z1498 u125 125),Z5177,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2401,Z7084,Z2401,Z2401⟩,⟨Z3388,(R (R Z7847 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3725,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4756 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1822 4),(R Z5508 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1176,(R (R Z4921 u15 15) u79 79),Z1176,Z1176⟩,⟨(R Z2026 u104 104),Z6750,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2914 57),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4124,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1338,(R (R Z5038 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2247,Z6905,Z2247,Z2247⟩,⟨(R Z3180 u64 64),Z7738,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4414,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1530 96),(R Z5220 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2455,(R Z7131 u104 104),Z2455,Z2455⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3775,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1100,(R Z4782 u78 78),Z1100,Z1100⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨(R u53 Z2754 53),Z7414,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4026 u78 78) u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1211,(R (R Z4943 u15 15) u79 79),Z1211,Z1211⟩,⟨Z2050,(R Z6787 u104 104),Z2050,Z2050⟩,⟨(R u57 Z2953 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4188,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1398,Z5061,Z1398,Z1398⟩,⟨(R u106 Z2279 106),(R (R Z6991 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3235 u64 64),(R Z7782 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z891,(R Z4530 u114 114),Z891,Z891⟩,⟨(R u96 Z1583 96),(R Z5279 u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2484,(R (R Z7187 u64 64) u128 128),Z2484,Z2484⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z4682 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1659,(R Z5357 u114 114),Z1659,Z1659⟩,⟨(R u115 Z2656 115),Z7238,(R u115 Z2656 115),(R u115 Z2656 115)⟩⟩,⟨⟨Z199,Z3858,Z199,Z199⟩,⟨Z1124,(R (R Z4843 u78 78) u114 114),Z1124,Z1124⟩,⟨Z1948,(R Z5858 u114 114),Z1948,Z1948⟩,⟨(R u53 Z2810 53),Z7463,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4066 u15 15) u79 79),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1271 121),(R (R Z4972 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6839,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u121 (R u115 Z3039 115) 121),(R (R Z7659 u64 64) u128 128),(R u121 (R u115 Z3039 115) 121),(R u121 (R u115 Z3039 115) 121)⟩⟩,⟨⟨Z657,(R Z4290 u114 114),Z657,Z657⟩,⟨Z1472,Z5111,Z1472,Z1472⟩,⟨Z2368,Z7056,Z2368,Z2368⟩,⟨Z3359,Z7823,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨Z1023,(R (R (R Z4739 u15 15) u78 78) u79 79),Z1023,Z1023⟩,⟨Z1765,(R Z5428 u91 91),Z1765,Z1765⟩,⟨(R Z2690 u51 51),(R (R Z7289 u64 64) u128 128),(R Z2690 u51 51),(R Z2690 u51 51)⟩⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨Z1153,(R (R Z4905 u15 15) u79 79),Z1153,Z1153⟩,⟨Z1984,Z6733,Z1984,Z1984⟩,⟨Z2878,(R (R Z7511 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4106 u15 15) u79 79),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1319,(R (R (R Z5006 u15 15) u79 79) u114 114),Z1319,Z1319⟩,⟨Z2224,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2224,Z2224⟩,⟨(R Z3100 u128 128),(R (R Z7704 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z676,(R Z4354 u91 91),Z676,Z676⟩,⟨Z1506,(R Z5193 u91 91),Z1506,Z1506⟩,⟨Z2418,Z7093,Z2418,Z2418⟩,⟨Z3415,(R (R Z7852 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3732,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4764 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),Z5531,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),(R Z7356 u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z304,(R Z3982 u78 78),Z304,Z304⟩,⟨Z1180,(R (R Z4926 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2032,Z6761,Z2032,Z2032⟩,⟨(R u57 Z2922 57),Z7567,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4134,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1347,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1347,Z1347⟩,⟨(R Z2264 u42 42),Z6935,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3204,Z7750,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z840 65),Z4478,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1537 96),Z5228,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2461,Z7141,Z2461,Z2461⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3793,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1104,(R Z4792 u78 78),Z1104,Z1104⟩,⟨(R u117 Z1903 117),Z5689,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),Z7429,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4040 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1217 96),(R (R Z4949 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2097 57),Z6796,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2976 121),(R (R Z7617 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4196 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1415 u32 32),Z5072,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2284 106),(R (R Z7000 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3257,Z7788,Z3257,Z3257⟩⟩,⟨⟨(R Z913 u114 114),Z4546,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u96 Z1633 96),Z5297,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2502 u104 104),Z7195,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3598,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R Z4692 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1692 65),Z5369,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u115 (R Z2661 u113 113) 115),Z7248,(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩⟩,⟨⟨(R u65 Z208 65),Z3862,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1128,(R Z4855 u78 78),Z1128,Z1128⟩,⟨Z1959,Z6493,Z1959,Z1959⟩,⟨(R u117 (R u115 Z2833 115) 117),(R (R Z7473 u64 64) u128 128),(R u117 (R u115 Z2833 115) 117),(R u117 (R u115 Z2833 115) 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4076 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R (R Z4977 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2194,(R (R Z6855 u64 64) u128 128),Z2194,Z2194⟩,⟨(R Z3073 u64 64),(R (R Z7666 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z661,Z4303,Z661,Z661⟩,⟨Z1476,Z5134,Z1476,Z1476⟩,⟨(R u109 Z2377 109),Z7064,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3375,(R (R Z7832 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3689,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1033 53),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1789 u51 51),(R Z5462 u91 91),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R u115 Z2700 115),Z7296,(R u115 Z2700 115),(R u115 Z2700 115)⟩⟩,⟨⟨Z251,Z3886,Z251,Z251⟩,⟨Z1161,(R (R Z4910 u15 15) u79 79),Z1161,Z1161⟩,⟨Z2000,Z6737,Z2000,Z2000⟩,⟨Z2892,(R Z7516 u104 104),Z2892,Z2892⟩⟩,⟨⟨Z493,(R (R Z4113 u15 15) u79 79),Z493,Z493⟩,⟨Z1326,(R (R Z5011 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2234,(R (R Z6882 u64 64) u128 128),Z2234,Z2234⟩,⟨(R Z3104 u128 128),(R (R Z7729 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z773,(R Z4364 u91 91),Z773,Z773⟩,⟨Z1510,Z5201,Z1510,Z1510⟩,⟨(R u109 Z2430 109),(R (R Z7106 u64 64) u128 128),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3753,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,(R (R Z4769 u78 78) u91 91),Z1088,Z1088⟩,⟨(R u4 Z1837 4),Z5568,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),(R Z7384 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z323,(R Z3987 u78 78),Z323,Z323⟩,⟨Z1195,(R (R Z4933 u15 15) u79 79),Z1195,Z1195⟩,⟨Z2039,Z6768,Z2039,Z2039⟩,⟨(R u121 Z2934 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4154,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1361,(R (R Z5051 u15 15) u79 79),Z1361,Z1361⟩,⟨(R u106 Z2269 106),(R (R Z6958 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R (R Z7758 u64 64) u104 104) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4498,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1551 u78 78),Z5247,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2469,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2469,Z2469⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3806,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1110,(R (R Z4799 u78 78) u91 91),Z1110,Z1110⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5703,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2762 53),(R Z7438 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4050 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1222 96),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2174 106),(R (R Z6805 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2999,(R (R Z7631 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z595,Z4226,Z595,Z595⟩,⟨(R u96 Z1431 96),Z5077,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u109 Z2325 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7795 u64 64) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z917,(R Z4598 u114 114),Z917,Z917⟩,⟨(R u96 Z1638 96),Z5309,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2506 u104 104) u128 128),Z7204,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36081 ok36081)
