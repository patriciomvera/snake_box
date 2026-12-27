import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s24714 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1026919677798285319) (lf 155655) (lf 155655)) (node (lf 12416524455) (lf 117659824472116) (lf 12416524455) (lf 12416524455)) (node (lf 14027448519) (lf 990899679556829196) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 114361826410556) (lf 8523800679) (lf 8523800679))) (node (node (lf 24740957921293) (lf 138547525812308) (lf 24740957921293) (lf 24740957921293)) (node (lf 1080961229026328720) (lf 136351925076026) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16577650887) (lf 7969669061156398088212) (lf 16577650887) (lf 16577650887)) (lf 3195149)) (node (node (lf 83418980840616371656237060) (lf 1117004865827602460) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94905178124558541550665770) (lf 16107044954) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731139018789) (lf 103364159832086) (lf 57731139018789) (lf 57731139018789)) (lf 3211591)) (node (node (lf 34636831121435) (lf 123151745499166) (lf 34636831121435) (lf 34636831121435)) (node (lf 8412634141899923931268) (lf 9298276032309361573990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2072781) (lf 7969849211738563002400) (lf 2072781) (lf 2072781)) (lf 3506547))) (node (node (node (lf 1597603) (lf 131950321729590) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 1035926877187555380) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461164236816) (lf 6789077437138304417806) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13872496543863466164280) (lf 14765555780) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 81605370723237347941498886) (lf 1135033558861054054) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538661834773) (lf 9298122885732774887482) (lf 33538661834773) (lf 33538661834773)) (node (lf 136903762043081) (lf 7969714097152671875092) (lf 136903762043081) (lf 136903762043081)) (lf 3326231)) (node (node (lf 1677910037) (lf 136347495645212) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504349) (lf 138553901154406) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108608413863) (lf 7674566195271317061658) (lf 128108608413863) (lf 128108608413863)) (lf 3342673)) (node (node (lf 53328528793617) (lf 95669054717996) (lf 53328528793617) (lf 53328528793617)) (node (lf 4899528773) (lf 12348842040) (lf 4899528773) (lf 4899528773)) (node (lf 62129454063665) (lf 990895283120865316) (lf 62129454063665) (lf 62129454063665)) (lf 3506557))) (node (node (node (lf 1237127) (lf 13690830855) (lf 1237127) (lf 1237127)) (node (lf 26941189349415) (lf 16643981366) (lf 26941189349415) (lf 26941189349415)) (node (lf 8855378520966094717072) (lf 7010483402019495477262) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1040507)) (node (node (lf 5436088337) (lf 1144008871808172060) (lf 5436088337) (lf 5436088337)) (node (lf 103915996881045) (lf 138552156323916) (lf 103915996881045) (lf 103915996881045)) (node (lf 138553499295948) (lf 990899680093700116) (lf 138553499295948) (lf 138553499295948)) (lf 3522861)) (node (node (lf 14563877013) (lf 113254932594718) (lf 14563877013) (lf 14563877013)) (node (lf 138551150198964) (lf 963883575726997582) (lf 138551150198964) (lf 138551150198964)) (node (lf 66527500738601) (lf 103364428267546) (lf 66527500738601) (lf 66527500738601)) (lf 3391835)) (node (node (lf 1351717) (lf 9371873825534146887724) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 990873291277369356) (lf 15638012101) (lf 15638012101)) (node (lf 811091) (lf 14765309990) (lf 811091) (lf 811091)) (lf 229381))) (node (node (node (lf 1646737) (lf 16912449541) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 1135030259721961526) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623764) (lf 101164599672846) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1720444884832141374)) (node (node (lf 1812127763) (lf 13825064988) (lf 1812127763) (lf 1812127763)) (node (lf 31339772813353) (lf 15435874388) (lf 31339772813353) (lf 31339772813353)) (node (lf 193520556769360) (lf 7674566193072293806102) (lf 193520556769360) (lf 193520556769360)) (lf 3309881)) (node (node (lf 102264984453258) (lf 16643981342) (lf 102264984453258) (lf 102264984453258)) (node (lf 17047216314) (lf 1026943867054456916) (lf 17047216314) (lf 17047216314)) (node (lf 9150666052579047833768) (lf 990882088712699936) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408231)) (node (node (lf 8486285992611741450374) (lf 131953073193006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301381) (lf 7674566187574735667212) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389566565) (lf 14765391920) (lf 8389566565) (lf 8389566565)) (lf 9060384798)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144013269854748677) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 131953475846196) (lf 15637749925) (lf 15637749925)) (node (lf 114363102445710) (lf 118756651761676) (lf 114363102445710) (lf 114363102445710)) (node (lf 7986798647) (lf 127555966140476) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017446539126980612) (lf 126452763508826) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 927843783457488954) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 6493947549655459119124) (lf 1777753) (lf 1777753)) (lf 3162383)) (node (node (lf 98966046916740) (lf 1080977167783411740) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124557991190806554) (lf 125359358771296) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15638241477) (lf 104463671476246) (lf 15638241477) (lf 15638241477)) (lf 3440973)) (node (node (lf 17044242358287) (lf 1080987063388209182) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630279) (lf 792714904921833492) (lf 1630279) (lf 1630279)) (node (lf 8523751535) (lf 990900780410650656) (lf 8523751535) (lf 8523751535)) (lf 3408249))) (node (node (node (lf 172037) (lf 12483338298) (lf 172037) (lf 172037)) (node (lf 11068316686594672508940) (lf 9372026952319524274228) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 123709085573321) (lf 990874390923231246) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905775456441) (lf 1044956073117417542) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7600842263877932630150) (lf 112155286552604) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 1135009369000984634) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867454570696) (lf 90169885884436) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3490077)) (node (node (lf 2214797333) (lf 1117018059967332380) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860061) (lf 139654083887216) (lf 68723570860061) (lf 68723570860061)) (node (lf 127558852591782) (lf 7010501423015074758682) (lf 127558852591782) (lf 127558852591782)) (lf 3490133)) (node (node (lf 10625756950164750401552) (lf 102266124582956) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416069) (lf 5903597691702104670220) (lf 5436416069) (lf 5436416069)) (node (lf 16175145169) (lf 1044956070835716132) (lf 16175145169) (lf 16175145169)) (lf 3408255))) (node (node (node (lf 335897) (lf 1106004) (lf 335897) (lf 335897)) (node (lf 34637904994319) (lf 963883575726948406) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 87970459942926) (lf 1728595) (lf 1728595)) (lf 208915598884980)) (node (node (lf 11879456911) (lf 1080962874132037660) (lf 11879456911) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 13825163342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16913244364) (lf 14765162516) (lf 16913244364) (lf 16913244364)) (lf 3211569)) (node (node (lf 1269787) (lf 12482723870) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 9150548944137946316878) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904835916005) (lf 990896381961420826) (lf 136904835916005) (lf 136904835916005)) (lf 3539291)) (node (node (lf 99517413499043) (lf 98967723868206) (lf 99517413499043) (lf 99517413499043)) (node (lf 8560262142083443769540) (lf 990874390789013516) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2023669) (lf 990895283926171696) (lf 2023669) (lf 2023669)) (lf 113258623778844))) (node (node (node (lf 7379454317793767374980) (lf 927853682484691020) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11215841098488869093392) (lf 1144046255204073526) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 990896381156114446) (lf 48934106488855) (lf 48934106488855)) (lf 17114775742)) (node (node (lf 12013707411) (lf 15033171996) (lf 12013707411) (lf 12013707411)) (node (lf 11511025036863824265240) (lf 17046683732) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101305041) (lf 990883187553255446) (lf 15101305041) (lf 15101305041)) (lf 3473723)) (node (node (lf 15944730714125) (lf 112155823800350) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 1135039055815114836) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 7674638256163890004000) (lf 909355) (lf 909355)) (lf 3309929)) (node (node (lf 1384489) (lf 927837186387722286) (lf 1384489) (lf 1384489)) (node (lf 121510062301325) (lf 6494001588452941152268) (lf 121510062301325) (lf 121510062301325)) (node (lf 7852564533) (lf 990896383974686776) (lf 7852564533) (lf 7852564533)) (lf 837764097616855084)))) (node (node (node (node (lf 1138823) (lf 112159112134710) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 9298077846437966217268) (lf 3154485291) (lf 3154485291)) (node (lf 62127843434573) (lf 6493920524759159963662) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130775) (lf 7674737355146901635140) (lf 16712130775) (lf 16712130775))) (node (node (lf 774698310208405636) (lf 1035953267547095140) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550840499) (lf 9150512904345811009594) (lf 12550840499) (lf 12550840499)) (node (lf 53332287332425) (lf 990876590349172756) (lf 53332287332425) (lf 53332287332425)) (lf 3277077)) (node (node (lf 84022336846697872777953286) (lf 6040485916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 138553498501216) (lf 105015911276699) (lf 105015911276699)) (node (lf 134705543946405) (lf 1044956069896192022) (lf 134705543946405) (lf 134705543946405)) (lf 3408207)) (node (node (lf 10551816850933027127318) (lf 1117018059967332382) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 98531217821732469624815622) (lf 936839988602601510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927759) (lf 1044956070567280672) (lf 7449927759) (lf 7449927759)) (lf 3506553))) (node (node (node (lf 1220741) (lf 102263507550266) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 13825065014) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178595473) (lf 6789095451536813932558) (lf 132505178595473) (lf 132505178595473)) (node (lf 136905641107641) (lf 127557308317776) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1140973581) (lf 6040043548) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593222676) (lf 113263388508236) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9150593986187843141784) (lf 96766955749396) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3211553)) (node (node (lf 5972959257) (lf 94564040146974) (lf 5972959257) (lf 5972959257)) (node (lf 68723570745373) (lf 9298086866831360507980) (lf 68723570745373) (lf 68723570745373)) (node (lf 66527500755045) (lf 7010555466210603302938) (lf 66527500755045) (lf 66527500755045)) (lf 3473751)) (node (node (lf 15033704592) (lf 117659287601196) (lf 15033704592) (lf 15033704592)) (node (lf 7047094345) (lf 7674485122781442850828) (lf 7047094345) (lf 7047094345)) (node (lf 132506722107568) (lf 8560081975002093977638) (lf 132506722107568) (lf 132506722107568)) (lf 3539327))) (node (node (node (lf 1253511) (lf 15033475168) (lf 1253511) (lf 1253511)) (node (lf 105015240155303) (lf 138546787287094) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134467) (lf 91268994875406) (lf 14430134467) (lf 14430134467)) (lf 1711436586065756220)) (node (node (lf 14026940557) (lf 138546787041308) (lf 14026940557) (lf 14026940557)) (node (lf 31339772796951) (lf 131955220676686) (lf 31339772796951) (lf 31339772796951)) (node (lf 17114603727) (lf 7010456384819777716246) (lf 17114603727) (lf 17114603727)) (lf 3375413)) (node (node (lf 50029859659787) (lf 13825064990) (lf 50029859659787) (lf 50029859659787)) (node (lf 69823216705583) (lf 1080981565829988436) (lf 69823216705583) (lf 69823216705583)) (node (lf 136904835915945) (lf 990906277566218266) (lf 136904835915945) (lf 136904835915945)) (lf 3490145)) (node (node (lf 8412490009117514285188) (lf 95663551856686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107521035) (lf 6936669403027247153164) (lf 6107521035) (lf 6107521035)) (node (lf 2023603) (lf 990899681972748336) (lf 2023603) (lf 2023603)) (lf 3624124421))) (node (node (node (lf 2885787659) (lf 1144026464598868044) (lf 2885787659) (lf 2885787659)) (node (lf 132503030849709) (lf 113262180548666) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104419007622332438) (lf 108861181181966) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3514795)) (node (node (lf 14161207443) (lf 16643981340) (lf 14161207443) (lf 14161207443)) (node (lf 136901614280857) (lf 126458199326806) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101206689) (lf 990888685111476246) (lf 15101206689) (lf 15101206689)) (lf 3350935)) (node (node (lf 33537319477269) (lf 113255335444510) (lf 33537319477269) (lf 33537319477269)) (node (lf 1613893) (lf 1117010363385856086) (lf 1613893) (lf 1613893)) (node (lf 13355992208999971373098) (lf 7010591498306157215776) (lf 13355992208999971373098) (lf 13355992208999971373098)) (lf 3375473)) (node (node (lf 3288670245) (lf 8486430111093989425198) (lf 3288670245) (lf 3288670245)) (node (lf 14832738445) (lf 990888684440387596) (lf 14832738445) (lf 14832738445)) (node (lf 16712114357) (lf 14765457464) (lf 16712114357) (lf 16712114357)) (lf 11678031918)))) (node (node (node (node (lf 1335435) (lf 117656670355510) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 1116991671688134708) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192721) (lf 81373390077966) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144050661371723990) (lf 990906280384790596) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 918828891648401540) (lf 1135032459349426276) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 1080966172667183162) (lf 12550824083) (lf 12550824083)) (node (lf 103972048106303450790821912) (lf 6789122476433113088020) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3211543)) (node (node (lf 963853893275631750) (lf 1117010363385823260) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103366643826842) (lf 138553766936676) (lf 103366643826842) (lf 103366643826842)) (node (lf 108203214782563847118798918) (lf 6789122479731647971354) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178833)) (node (node (lf 18144022470681) (lf 1135039055815114782) (lf 18144022470681) (lf 18144022470681)) (node (lf 8486430125394151096454) (lf 972878681226281016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 990888686051000356) (lf 7449731119) (lf 7449731119)) (lf 3391869))) (node (node (node (lf 188423) (lf 1080966174076698682) (lf 188423) (lf 188423)) (node (lf 11879686285) (lf 15033172022) (lf 11879686285) (lf 11879686285)) (node (lf 132506252353737) (lf 990876589946519566) (lf 132506252353737) (lf 132506252353737)) (lf 1121531563521802424)) (node (node (lf 2214731789) (lf 138546786844700) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447573) (lf 123158993305676) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558312547386998810) (lf 7010609506107596963860) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3195173)) (node (node (lf 12416393367) (lf 12080021534) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021037) (lf 1135019264605585484) (lf 139100906021037) (lf 139100906021037)) (node (lf 66528037642341) (lf 990893083426488346) (lf 66528037642341) (lf 66528037642341)) (lf 3227993)) (node (node (lf 3422855203) (lf 131952938975276) (lf 3422855203) (lf 3422855203)) (node (lf 14564270279) (lf 5903624713299868942348) (lf 14564270279) (lf 14564270279)) (node (lf 958515) (lf 101166210285606) (lf 958515) (lf 958515)) (lf 98964972404764))) (node (node (node (lf 1384581) (lf 15301927012) (lf 1384581) (lf 1384581)) (node (lf 104465417232550) (lf 126450683035702) (lf 104465417232550) (lf 104465417232550)) (node (lf 48933972369429) (lf 96766553096206) (lf 48933972369429) (lf 48933972369429)) (lf 139104597278908)) (node (node (lf 1204243) (lf 1008908577555300380) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 14362001492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17047486670) (lf 84672461881366) (lf 17047486670) (lf 17047486670)) (lf 3424567)) (node (node (lf 10403070090) (lf 15033171998) (lf 10403070090) (lf 10403070090)) (node (lf 69823216672799) (lf 126450683035732) (lf 69823216672799) (lf 69823216672799)) (node (lf 9150666052579048063176) (lf 1044956070164627482) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424613)) (node (node (lf 1368103) (lf 117659421818926) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 6125039685380314759180) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8389599349) (lf 990906279042613296) (lf 8389599349) (lf 8389599349)) (lf 1089566))) (node (node (node (lf 10403029131) (lf 126452897726548) (lf 10403029131) (lf 10403029131)) (node (lf 132503030833297) (lf 123157785346106) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577667287) (lf 14765113358) (lf 16577667287) (lf 16577667287)) (lf 3227913)) (node (node (lf 46732801187861) (lf 112156226453532) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116994424494424216) (lf 139652339056726) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1013430876934635680) (lf 990893083158052886) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227973)) (node (node (lf 10478020867438799962132) (lf 6040485918) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 97926090784102505085681668) (lf 1135043453861691482) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974445) (lf 990895282852429856) (lf 1974445) (lf 1974445)) (lf 3359091)) (node (node (lf 7046832169) (lf 102266661453876) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758551622) (lf 990895281510252556) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523817079) (lf 107764756545596) (lf 8523817079) (lf 8523817079)) (lf 918833288956182580))))) (node (node (node (node (node (lf 155659) (lf 1080962875541815348) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 12080332852) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 990900779068473356) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523800663) (lf 990910677894496316) (lf 8523800663) (lf 8523800663))) (node (node (lf 42334217805837) (lf 139647037456468) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080961229026295952) (lf 138550948364346) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430036119) (lf 990874391325884436) (lf 14430036119) (lf 14430036119)) (lf 3244301)) (node (node (lf 810731505810817156) (lf 1144026463994478620) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665754) (lf 16643981402) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13134604255219359170628) (lf 7674701301061115166742) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3260743)) (node (node (lf 18144022421519) (lf 125351037190174) (lf 18144022421519) (lf 18144022421519)) (node (lf 1026930679425286276) (lf 9372081023002843512934) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2072749) (lf 990896382364074016) (lf 2072749) (lf 2072749)) (lf 3539315))) (node (node (node (lf 7158066364012550996100) (lf 136348368306230) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 9150611980239078457396) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858317001) (lf 6936651389728249266190) (lf 114912858317001) (lf 114912858317001)) (node (lf 13872496543863466033208) (lf 8560226107782356140102) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 96216999387275) (lf 1135039056419192944) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538930286629) (lf 1008908577555562554) (lf 33538930286629) (lf 33538930286629)) (node (lf 136903762043033) (lf 990879888884105236) (lf 136903762043033) (lf 136903762043033)) (lf 3162395)) (node (node (lf 2214797335) (lf 139646433181724) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860085) (lf 139653412798566) (lf 68723570860085) (lf 68723570860085)) (node (lf 135805189808295) (lf 7969714100451206758426) (lf 135805189808295) (lf 135805189808295)) (lf 3375445)) (node (node (lf 10625473221738958618640) (lf 98967589650476) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5436416071) (lf 13959454800) (lf 5436416071) (lf 5436416071)) (node (lf 1657386792662138960) (lf 103365099356196) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3539325))) (node (node (node (lf 1368199) (lf 13825515598) (lf 1368199) (lf 1368199)) (node (lf 26941189349391) (lf 16912449590) (lf 26941189349391) (lf 26941189349391)) (node (lf 8855446076609906966672) (lf 7674566188674247294990) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1007707)) (node (node (lf 5436219409) (lf 11677319196) (lf 5436219409) (lf 5436219409)) (node (lf 6936804533563976614036) (lf 139651667968076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15034196172) (lf 107762072190996) (lf 15034196172) (lf 15034196172)) (lf 3359023)) (node (node (lf 12416458905) (lf 5637586974) (lf 12416458905) (lf 12416458905)) (node (lf 138551150198956) (lf 1080977167783460942) (lf 138551150198956) (lf 138551150198956)) (node (lf 108807751456828358694338600) (lf 7231979445490303877146) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440987)) (node (node (lf 55528894341157) (lf 1116987273641623596) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335817) (lf 81373255860236) (lf 14564335817) (lf 14564335817)) (node (lf 811059) (lf 990893084902883376) (lf 811059) (lf 811059)) (lf 1089564))) (node (node (node (lf 1384601) (lf 16912523388) (lf 1384601) (lf 1384601)) (node (lf 26941189365801) (lf 1144039658134208566) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308434414017740820) (lf 990895281644470286) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1720444884832075838)) (node (node (lf 3422740499) (lf 688156) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136309) (lf 16107044948) (lf 66524279136309) (lf 66524279136309)) (node (lf 193520556769312) (lf 7969714098252183502870) (lf 193520556769312) (lf 193520556769312)) (lf 3359035)) (node (node (lf 18143888236565) (lf 16912449566) (lf 18143888236565) (lf 18143888236565)) (node (lf 17047216302) (lf 1117018059967332436) (lf 17047216302) (lf 17047216302)) (node (lf 9150666052578913616040) (lf 91270202834976) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424615)) (node (node (lf 1035920284480454790) (lf 136351119769646) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027432133) (lf 990879888347234316) (lf 14027432133) (lf 14027432133)) (node (lf 8389566549) (lf 127555160834096) (lf 8389566549) (lf 8389566549)) (lf 9060433950)))) (node (node (node (node (lf 1138821) (lf 1144013269854748679) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 136351522422836) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 1044956069225103372) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 990906279982137406) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017453136398098436) (lf 126452897726554) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3959857203) (lf 7896134307331279798330) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 6936669407425293664276) (lf 53332287348821) (lf 53332287348821)) (lf 3244303)) (node (node (lf 98966248267908) (lf 1135020364117164060) (lf 98966248267908) (lf 98966248267908)) (node (lf 105016045559987) (lf 126458870415456) (lf 105016045559987) (lf 105016045559987)) (node (lf 15638241445) (lf 990900779739562006) (lf 15638241445) (lf 15638241445)) (lf 3457357)) (node (node (lf 34636696870935) (lf 1135030259721961502) (lf 34636696870935) (lf 34636696870935)) (node (lf 56630687948871) (lf 828743701940862996) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211023) (lf 990906277968871456) (lf 7584211023) (lf 7584211023)) (lf 3424633))) (node (node (node (lf 303109) (lf 12483354682) (lf 303109) (lf 303109)) (node (lf 11068316684945203691532) (lf 9372080995515052818484) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 132505178595529) (lf 82472901722126) (lf 132505178595529) (lf 132505178595529)) (node (lf 136905775325369) (lf 14765572166) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 927837190414786694) (lf 113254932398108) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 93091568025198314593337380) (lf 9298239979323086733370) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008925627905540248) (lf 990883187419037716) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3522845)) (node (node (lf 3825410069) (lf 1144052852273938460) (lf 3825410069) (lf 3825410069)) (node (lf 33538661785629) (lf 138555109113976) (lf 33538661785629) (lf 33538661785629)) (node (lf 135255433986214) (lf 90170288537626) (lf 135255433986214) (lf 135255433986214)) (lf 3359063)) (node (node (lf 10805772432) (lf 112161729380396) (lf 10805772432) (lf 10805772432)) (node (lf 5973286981) (lf 6124958620587021942796) (lf 5973286981) (lf 5973286981)) (node (lf 16175145137) (lf 14765293604) (lf 16175145137) (lf 16175145137)) (lf 3441023))) (node (node (node (lf 598057) (lf 14362386518) (lf 598057) (lf 598057)) (node (lf 34637770711055) (lf 113255738097718) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839167571) (lf 90169483231246) (lf 5839167571) (lf 5839167571)) (lf 1711436586065756220)) (node (node (lf 14026940559) (lf 1144013269854748700) (lf 14026940559) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 123159127523406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 138553499295948) (lf 5903651740395191353366) (lf 138553499295948) (lf 138553499295948)) (lf 3244337)) (node (node (lf 32437673631771) (lf 102260219002910) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576148511) (lf 1117005965339344974) (lf 34638576148511) (lf 34638576148511)) (node (lf 136905372803303) (lf 104463939911706) (lf 136905372803303) (lf 136905372803303)) (lf 3318163)) (node (node (lf 99517413531813) (lf 810743596478529582) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302231115) (lf 82472767504396) (lf 5302231115) (lf 5302231115)) (node (lf 2007251) (lf 103365904662576) (lf 2007251) (lf 2007251)) (lf 117656670355484))) (node (node (node (lf 1138699) (lf 112159246467148) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795094032) (lf 1135043453861691446) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419557713788998) (lf 104463134605326) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3293443)) (node (node (lf 14161191059) (lf 15301640220) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750265880) (lf 14362034262) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101304993) (lf 91269531746326) (lf 15101304993) (lf 15101304993)) (lf 3506491)) (node (node (lf 33537051025429) (lf 112156226453534) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161584323) (lf 1135043453861691476) (lf 14161584323) (lf 14161584323)) (node (lf 811083) (lf 990888685782564896) (lf 811083) (lf 811083)) (lf 3359083)) (node (node (lf 3288670247) (lf 7896134300734210031662) (lf 3288670247) (lf 3288670247)) (node (lf 14027432077) (lf 990883186882166796) (lf 14027432077) (lf 14027432077)) (node (lf 7852433461) (lf 107764488110136) (lf 7852433461) (lf 7852433461)) (lf 11543085061)))) (node (node (node (node (lf 1204359) (lf 112159246352438) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 9371864822732938641460) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192783) (lf 6789068429939049660430) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114783975) (lf 990900782826569796) (lf 17114783975) (lf 17114783975))) (node (node (lf 918813498284261508) (lf 1035953267681312868) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170915) (lf 9298086856935755857978) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 84672327663636) (lf 66526963769429) (lf 66526963769429)) (lf 3293461)) (node (node (lf 84023517438318590189256710) (lf 131948912214044) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104466222637234) (lf 139653010145376) (lf 104466222637234) (lf 104466222637234)) (node (lf 1099005867796758692) (lf 14765178902) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3440975)) (node (node (lf 10551816850933027127310) (lf 1135032458745249822) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 118211393151171) (lf 11811971120) (lf 118211393151171) (lf 118211393151171)) (node (lf 7449927727) (lf 14765260832) (lf 7449927727) (lf 7449927727)) (lf 3187075))) (node (node (node (lf 1351813) (lf 963872583764852794) (lf 1351813) (lf 1351813)) (node (lf 11879686309) (lf 688182) (lf 11879686309) (lf 11879686309)) (node (lf 123709085556937) (lf 7010456380421731205134) (lf 123709085556937) (lf 123709085556937)) (node (lf 136904835801273) (lf 14765719640) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214731791) (lf 123151745007644) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447603) (lf 13690896460) (lf 103916265447603) (lf 103916265447603)) (node (lf 1117015867454455960) (lf 7231952420594004721684) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3244321)) (node (node (lf 5973155865) (lf 1144008871808172062) (lf 5973155865) (lf 5973155865)) (node (lf 11658617006051033448476) (lf 1026932871938080844) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 57731273498665) (lf 990888685379911706) (lf 57731273498665) (lf 57731273498665)) (lf 3490135)) (node (node (lf 123156108083344) (lf 11543461932) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047159881) (lf 990869992742436876) (lf 7047159881) (lf 7047159881)) (node (lf 974965) (lf 96768163708966) (lf 974965) (lf 974965)) (lf 8925921287))) (node (node (node (lf 1384583) (lf 15033491552) (lf 1384583) (lf 1384583)) (node (lf 97318524477583) (lf 117653784674358) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 7010555459613533536270) (lf 14430134419) (lf 14430134419)) (lf 208915598835772)) (node (node (lf 11879587985) (lf 12482723868) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930791) (lf 136353267253326) (lf 34638441930791) (lf 34638441930791)) (node (lf 17114521807) (lf 7674539171474529533974) (lf 17114521807) (lf 17114521807)) (lf 3424565)) (node (node (lf 50031738740763) (lf 688158) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705567) (lf 1117010363385823316) (lf 69823216705567) (lf 69823216705567)) (node (lf 136905372803301) (lf 114359544709146) (lf 136905372803301) (lf 136905372803301)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 112161863598126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 7010456379322219577356) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 107763951239216) (lf 1728691) (lf 1728691)) (lf 3624124423))) (node (node (node (lf 5033271307) (lf 9060434004) (lf 5033271307) (lf 5033271307)) (node (lf 132503030849705) (lf 12482936890) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564384979) (lf 114358739402766) (lf 14564384979) (lf 14564384979)) (lf 3383707)) (node (node (lf 12013756563) (lf 16912449564) (lf 12013756563) (lf 12013756563)) (node (lf 101716906541208) (lf 131955757547606) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709890961617) (lf 96767089967126) (lf 123709890961617) (lf 123709890961617)) (lf 3547567)) (node (node (lf 33537319477261) (lf 1080977167783411742) (lf 33537319477261) (lf 33537319477261)) (node (lf 55531042021443) (lf 9298276023513268551766) (lf 55531042021443) (lf 55531042021443)) (node (lf 1974501) (lf 990893083829141536) (lf 1974501) (lf 1974501)) (lf 3408241)) (node (node (lf 3825541157) (lf 8855401021365870575662) (lf 3825541157) (lf 3825541157)) (node (lf 990906280989720716) (lf 96766418878476) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16980549813) (lf 990896384243122236) (lf 16980549813) (lf 16980549813)) (lf 11678048302)))) (node (node (node (node (lf 1597579) (lf 8926216246) (lf 1597579) (lf 1597579)) (node (lf 33538393350187) (lf 1135006070466052148) (lf 33538393350187) (lf 33538393350187)) (node (lf 101553310987325458780586000) (lf 5682272792713718054926) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039929) (lf 8560226106682844512324) (lf 2039929) (lf 2039929))) (node (node (lf 43433863667727) (lf 1144039658604183652) (lf 43433863667727) (lf 43433863667727)) (node (lf 837768498751226002) (lf 1116994970223018042) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103972048137830297584074776) (lf 6936696429023057936404) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3227927)) (node (node (lf 117657945956486) (lf 1135024762163740700) (lf 117657945956486) (lf 117657945956486)) (node (lf 104466155454618) (lf 139653278580836) (lf 104466155454618) (lf 104466155454618)) (node (lf 108203214782563847118798886) (lf 6936696432321592819738) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244369)) (node (node (lf 18144022470673) (lf 1135043453861691422) (lf 18144022470673) (lf 18144022470673)) (node (lf 8486466154191170060422) (lf 972878682836893752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974385) (lf 96768029491236) (lf 1974385) (lf 1974385)) (lf 3416479))) (node (node (node (lf 319495) (lf 1116994971095728186) (lf 319495) (lf 319495)) (node (lf 12684992653) (lf 15301640246) (lf 12684992653) (lf 12684992653)) (node (lf 132506252353681) (lf 84671925010446) (lf 132506252353681) (lf 132506252353681)) (lf 1121531562716496056)) (node (node (lf 3288473613) (lf 139646432690204) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 125358016593996) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388194831515674) (lf 990895282047123476) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3375405)) (node (node (lf 14563877015) (lf 98962086723614) (lf 14563877015) (lf 14563877015)) (node (lf 139100905971885) (lf 1035940071327088716) (lf 139100905971885) (lf 139100905971885)) (node (lf 62129454227529) (lf 7010609509406131847194) (lf 62129454227529) (lf 62129454227529)) (lf 3277145)) (node (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 6493920523659648335884) (lf 15638012103) (lf 15638012103)) (node (lf 974947) (lf 990895283255083046) (lf 974947) (lf 974947)) (lf 98965106622492))) (node (node (node (lf 1646725) (lf 15436128358) (lf 1646725) (lf 1646725)) (node (lf 96768768655502) (lf 131948912263222) (lf 96768768655502) (lf 96768768655502)) (node (lf 64327403610181) (lf 6936804512115580141582) (lf 64327403610181) (lf 64327403610181)) (lf 2089087)) (node (node (lf 1543675923) (lf 1080966172666970140) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 737364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17047404750) (lf 6493974572352735019030) (lf 17047404750) (lf 17047404750)) (lf 3473719)) (node (node (lf 12483518610) (lf 15301640222) (lf 12483518610) (lf 12483518610)) (node (lf 140200551866543) (lf 131948912263252) (lf 140200551866543) (lf 140200551866543)) (node (lf 9150666052579048063144) (lf 14765211674) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457381)) (node (node (lf 56628540203047) (lf 11677679662) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104460) (lf 6493974566855176880140) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121131109) (lf 114361021104176) (lf 8121131109) (lf 8121131109)) (lf 245767))) (node (node (node (lf 10403045515) (lf 131950321729620) (lf 10403045515) (lf 10403045515)) (node (lf 797232803100295312) (lf 125356808634426) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384919) (lf 127552879132686) (lf 14564384919) (lf 14564384919)) (lf 3260681)) (node (node (lf 83417800140907063963435012) (lf 1008918473160097820) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136351858360472) (lf 15033172058) (lf 136351858360472) (lf 136351858360472)) (node (lf 827491) (lf 101165136543766) (lf 827491) (lf 827491)) (lf 3260741)) (node (node (lf 10478020865789331144716) (lf 123151745450014) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926681079912863791333380) (lf 1144052852273938522) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2072805) (lf 103364830920736) (lf 2072805) (lf 2072805)) (lf 3391859)) (node (node (lf 7046897705) (lf 112162266251316) (lf 7046897705) (lf 7046897705)) (node (lf 100949364581849158054887438) (lf 103363488743436) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8121147495) (lf 990900782289698876) (lf 8121147495) (lf 8121147495)) (lf 98964972666932))))) (node (node (node (node (node (lf 548875) (lf 1116991672560844852) (lf 548875) (lf 548875)) (node (lf 11879653541) (lf 123157382692916) (lf 11879653541) (lf 11879653541)) (node (lf 14027448463) (lf 990906276626694156) (lf 14027448463) (lf 14027448463)) (node (lf 8523800631) (lf 118759872987196) (lf 8523800631) (lf 8523800631))) (node (node (lf 80999653353768227677749252) (lf 1026938369496236039) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080961228892078224) (lf 139650460008506) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16577650839) (lf 82473304375316) (lf 16577650839) (lf 16577650839)) (lf 3260685)) (node (node (lf 83572884127876) (lf 113255738097692) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550600218) (lf 16912449626) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13134604255219359170596) (lf 7969849206241004863510) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3342663)) (node (node (lf 34636831121431) (lf 131948912263198) (lf 34636831121431) (lf 34636831121431)) (node (lf 1026932878448541828) (lf 9372081028500401651824) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1679533) (lf 104464342564896) (lf 1679533) (lf 1679533)) (lf 3252619))) (node (node (node (lf 1089541) (lf 139646903238710) (lf 1089541) (lf 1089541)) (node (lf 33538124849165) (lf 9298185932829023305780) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085573325) (lf 7010438366023221690382) (lf 123709085573325) (lf 123709085573325)) (node (lf 13872496542763149099064) (lf 114362497499206) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 783705509597364358) (lf 1144050653720461432) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286613) (lf 1080966172667232314) (lf 33538930286613) (lf 33538930286613)) (node (lf 136904298930377) (lf 87970862596116) (lf 136904298930377) (lf 136904298930377)) (lf 3375389)) (node (node (lf 3825410071) (lf 1080987063388209180) (lf 3825410071) (lf 3825410071)) (node (lf 33539064438813) (lf 136355548954736) (lf 33539064438813) (lf 33539064438813)) (node (lf 135255501365446) (lf 990879889286758426) (lf 135255501365446) (lf 135255501365446)) (lf 3391829)) (node (node (lf 87046200935750735069642768) (lf 11543167020) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5973286983) (lf 14496325720) (lf 5973286983) (lf 5973286983)) (node (lf 1657386792662138928) (lf 990896382632509476) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3359103))) (node (node (node (lf 1630343) (lf 688133) (lf 1630343) (lf 1630343)) (node (lf 34637904994343) (lf 17046683702) (lf 34637904994343) (lf 34637904994343)) (node (lf 8855446076609906933904) (lf 7969714093854136991758) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1007675)) (node (node (lf 9731956877) (lf 12080021532) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 13825114190) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16913268957) (lf 990900779605344276) (lf 16913268957) (lf 16913268957)) (lf 3457327)) (node (node (lf 14563942553) (lf 117653515976734) (lf 14563942553) (lf 14563942553)) (node (lf 138551150149804) (lf 1135020364117213262) (lf 138551150149804) (lf 138551150149804)) (node (lf 108807751488355205487591464) (lf 7674701303260138422298) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473755)) (node (node (lf 88253503491431971867082756) (lf 963864884297777196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638077641) (lf 6124994649384040972300) (lf 15638077641) (lf 15638077641)) (node (lf 679987) (lf 8560118009296671146032) (lf 679987) (lf 679987)) (lf 229383))) (node (node (node (lf 1646745) (lf 16912539772) (lf 1646745) (lf 1646745)) (node (lf 62125695688749) (lf 1135033558256894006) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308436063486509076) (lf 103363622961166) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 14093884496544902529086)) (node (node (lf 10134659219) (lf 14362001436) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 16643981396) (lf 66524279136297) (lf 66524279136297)) (node (lf 193520556703776) (lf 990879889018322966) (lf 193520556703776) (lf 193520556703776)) (lf 3391803)) (node (node (lf 18143888236557) (lf 17046683678) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 1135033558256894036) (lf 1597507) (lf 1597507)) (node (lf 909411) (lf 6936768493214165762080) (lf 909411) (lf 909411)) (lf 3457383)) (node (node (lf 1035923583082487942) (lf 138550143057966) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912724033677) (lf 87970325725196) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566517) (lf 990895284463042616) (lf 8389566517) (lf 8389566517)) (lf 125353386082334)))) (node (node (node (node (lf 1204357) (lf 102263507337270) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 138550545711156) (lf 15637815465) (lf 15637815465)) (node (lf 44535523156041) (lf 14765096972) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114800375) (lf 990910678028714046) (lf 17114800375) (lf 17114800375))) (node (node (lf 112711552835723) (lf 136348368306266) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959873587) (lf 927843783860142138) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 7010456383720266088468) (lf 66526426882133) (lf 66526426882133)) (lf 3260687)) (node (node (lf 1237015) (lf 1144027563506122780) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 131956428636256) (lf 105016045559963) (lf 105016045559963)) (node (lf 134705812644005) (lf 114359276273686) (lf 134705812644005) (lf 134705812644005)) (lf 3490125)) (node (node (lf 34636696870927) (lf 1144037459110920222) (lf 34636696870927) (lf 34636696870927)) (node (lf 98530627489893313900199942) (lf 792718203456716826) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584210991) (lf 114359947362336) (lf 7584210991) (lf 7584210991)) (lf 3449251))) (node (node (node (lf 565253) (lf 918836587491065914) (lf 565253) (lf 565253)) (node (lf 11068316686594672459788) (lf 12482723894) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 132506252353743) (lf 5903651735997144842254) (lf 132506252353743) (lf 132506252353743)) (node (lf 136905641238745) (lf 127556637229126) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 927837190347636870) (lf 5637390364) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93091568025198314593337364) (lf 9298276008120105762874) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117015867454570648) (lf 6936768486617095995412) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3522847)) (node (node (lf 5972893717) (lf 11543085086) (lf 5972893717) (lf 5972893717)) (node (lf 68723570810925) (lf 139654620758136) (lf 68723570810925) (lf 68723570810925)) (node (lf 1908841) (lf 7010510430214329516058) (lf 1908841) (lf 1908841)) (lf 3408215)) (node (node (lf 123156108083344) (lf 113261241024556) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047028805) (lf 6493893502061884063756) (lf 7047028805) (lf 7047028805)) (node (lf 16174948529) (lf 6789194543922755797030) (lf 16174948529) (lf 16174948529)) (lf 3473791))) (node (node (node (lf 79791760605869320014184452) (lf 737285) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 1135020364117164086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107603027) (lf 7674593210272011567118) (lf 6107603027) (lf 6107603027)) (lf 1711436586065756220)) (node (node (lf 10805715085) (lf 442396) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 125358150811726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101255887) (lf 6493947550754970746902) (lf 15101255887) (lf 15101255887)) (lf 3309873)) (node (node (lf 50029859676187) (lf 1008908577555300382) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823216705591) (lf 9372081009808703979598) (lf 69823216705591) (lf 69823216705591)) (node (lf 132506789404841) (lf 990899680496353306) (lf 132506789404841) (lf 132506789404841)) (lf 3375457)) (node (node (lf 125906229502117) (lf 11677384750) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107537483) (lf 5903651734897633214476) (lf 6107537483) (lf 6107537483)) (node (lf 2007219) (lf 990896383437815856) (lf 2007219) (lf 2007219)) (lf 123154362794012))) (node (node (node (lf 1006739467) (lf 1035940073541779532) (lf 1006739467) (lf 1006739467)) (node (lf 97318524526761) (lf 1144052852273938486) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104419557713788950) (lf 107761669537806) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3416479)) (node (node (lf 10403111059) (lf 15435874332) (lf 10403111059) (lf 10403111059)) (node (lf 11511308765289616048152) (lf 123159664394326) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101272273) (lf 6936768487716607623190) (lf 15101272273) (lf 15101272273)) (lf 3522875)) (node (node (lf 33537051025421) (lf 1117004865827602462) (lf 33537051025421) (lf 33537051025421)) (node (lf 14161600707) (lf 1144052852273938516) (lf 14161600707) (lf 14161600707)) (node (lf 811051) (lf 96767761055776) (lf 811051) (lf 811051)) (lf 3457387)) (node (node (lf 3825541159) (lf 8265069182209072152622) (lf 3825541159) (lf 3825541159)) (node (lf 14832738501) (lf 6936768482219049484300) (lf 14832738501) (lf 14832738501)) (node (lf 16980582645) (lf 118759604551736) (lf 16980582645) (lf 16980582645)) (lf 11543814188)))) (node (node (node (node (lf 1335431) (lf 113258623778870) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 927840485325258804) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434513) (lf 7010429358823966933006) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114783959) (lf 8560181070686570725444) (lf 17114783959) (lf 17114783959))) (node (node (lf 7527046280383705464964) (lf 1117018060839911524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 963872580610719802) (lf 12148170899) (lf 12148170899)) (node (lf 66526426865737) (lf 6051252713483388846100) (lf 66526426865737) (lf 66526426865737)) (lf 3326229)) (node (node (lf 84023517546404981246148614) (lf 136347495596060) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855787295844221082) (lf 126459138850916) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1892455) (lf 127553416003606) (lf 1892455) (lf 1892455)) (lf 3457359)) (node (node (lf 10551816850382935736334) (lf 1117019159478976542) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 127008023109831) (lf 11812167728) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523735119) (lf 127554087092256) (lf 8523735119) (lf 8523735119)) (lf 3219847))) (node (node (node (lf 1613957) (lf 102263507599418) (lf 1613957) (lf 1613957)) (node (lf 103915728511117) (lf 14362001462) (lf 103915728511117) (lf 103915728511117)) (node (lf 132506252353741) (lf 7674539167076483022862) (lf 132506252353741) (lf 132506252353741)) (node (lf 1121531563521933528) (lf 15571058792) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3288473615) (lf 126450682544156) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995749) (lf 117661435084876) (lf 103915996995749) (lf 103915996995749)) (node (lf 1558312547387064394) (lf 990893083023835156) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3277089)) (node (node (lf 10268893333) (lf 11677319198) (lf 10268893333) (lf 10268893333)) (node (lf 103916399665325) (lf 1035940071327039564) (lf 103916399665325) (lf 103916399665325)) (node (lf 66528037642343) (lf 96767358402586) (lf 66528037642343) (lf 66528037642343)) (lf 3178841)) (node (node (lf 123156108083344) (lf 123156845821996) (lf 123156108083344) (lf 123156108083344)) (node (lf 13490512069) (lf 78074720927756) (lf 13490512069) (lf 13490512069)) (node (lf 958563) (lf 990893084231794726) (lf 958563) (lf 958563)) (lf 8925724700))) (node (node (node (lf 1187973) (lf 15301640197) (lf 1187973) (lf 1187973)) (node (lf 105015240155279) (lf 1080981565829988406) (lf 105015240155279) (lf 105015240155279)) (node (lf 117661905731730) (lf 7674638246268285353998) (lf 117661905731730) (lf 117661905731730)) (lf 139104664395965)) (node (node (lf 14027071633) (lf 102260219002908) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930775) (lf 138552290541646) (lf 34638441930775) (lf 34638441930775)) (node (lf 15034138830) (lf 7969687076654419230742) (lf 15034138830) (lf 15034138830)) (lf 3473717)) (node (node (lf 85231410240267290920763402) (lf 14362001438) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638307647519) (lf 1135024762163740756) (lf 34638307647519) (lf 34638307647519)) (node (lf 136905372803273) (lf 990910675612794906) (lf 136905372803273) (lf 136905372803273)) (lf 3375461)) (node (node (lf 8412526040113556504708) (lf 113261375242286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921869) (lf 990876589812301836) (lf 44535388921869) (lf 44535388921869)) (node (lf 135256306499762) (lf 990900781484392496) (lf 135256306499762) (lf 135256306499762)) (lf 102263507337246))) (node (node (node (lf 1812062219) (lf 125353251864660) (lf 1812062219) (lf 1812062219)) (node (lf 132503030849681) (lf 117660227125306) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311441748119) (lf 990910674807488526) (lf 119311441748119) (lf 119311441748119)) (lf 3178761)) (node (node (lf 14161240211) (lf 17046683676) (lf 14161240211) (lf 14161240211)) (node (lf 136351858458792) (lf 136353804124246) (lf 136351858458792) (lf 136351858458792)) (node (lf 123709890961569) (lf 6936804516513626652694) (lf 123709890961569) (lf 123709890961569)) (lf 3178821)) (node (node (lf 33537050976269) (lf 1135020364117164062) (lf 33537050976269) (lf 33537050976269)) (node (lf 55531042054213) (lf 9372081014206750490710) (lf 55531042054213) (lf 55531042054213)) (node (lf 2072817) (lf 101165807632416) (lf 2072817) (lf 2072817)) (lf 3457393)) (node (node (lf 7046766629) (lf 12080037940) (lf 7046766629) (lf 7046766629)) (node (lf 1695823) (lf 7010591487311040937996) (lf 1695823) (lf 1695823)) (node (lf 16443547829) (lf 104466221613116) (lf 16443547829) (lf 16443547829)) (lf 12080021509)))) (node (node (node (node (lf 1335443) (lf 125353251864630) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 1144013269855010868) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 5903633721598635327502) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 66527500640313) (lf 990910678431367236) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 81604190059559036492267526) (lf 1144039658738401380) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1482805) (lf 963872580879171642) (lf 1482805) (lf 1482805)) (node (lf 103972048137830297449857048) (lf 7010483405318030360596) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3277079)) (node (node (lf 117657878806662) (lf 123151745499164) (lf 117657878806662) (lf 117657878806662)) (node (lf 1548349) (lf 131956831289446) (lf 1548349) (lf 1548349)) (node (lf 108203214782563297027211302) (lf 7010483408616565243930) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260753)) (node (node (lf 53328528793629) (lf 1144050653250650142) (lf 53328528793629) (lf 53328528793629)) (node (lf 8486466157489772093574) (lf 120958627897400) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856913489) (lf 990893084097576996) (lf 62129856913489) (lf 62129856913489)) (lf 3441021))) (node (node (node (lf 581639) (lf 13690830853) (lf 581639) (lf 581639)) (node (lf 846773498580074636) (lf 15435874358) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8855446076609906966728) (lf 6493974567954688507918) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1121530463204868280)) (node (node (lf 5435957261) (lf 11543085084) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025317) (lf 131955086458956) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696388194831515674) (lf 103364025614356) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3440941)) (node (node (lf 10805780629) (lf 1080962874132037662) (lf 10805780629) (lf 10805780629)) (node (lf 103916332548268) (lf 1135019264605634636) (lf 103916332548268) (lf 103916332548268)) (node (lf 62129454227497) (lf 7969840201240773361690) (lf 62129454227497) (lf 62129454227497)) (lf 3342681)) (node (node (lf 12013854883) (lf 138550008840236) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 6936642381429482881036) (lf 14027399365) (lf 14027399365)) (node (lf 974931) (lf 103365233573926) (lf 974931) (lf 974931)) (lf 8925921308))) (node (node (node (lf 1253521) (lf 16107217008) (lf 1253521) (lf 1253521)) (node (lf 104465417232526) (lf 136347495645238) (lf 104465417232526) (lf 104465417232526)) (node (lf 48933972254741) (lf 7010591488410552565774) (lf 48933972254741) (lf 48933972254741)) (lf 1720444884832141422)) (node (node (lf 1812111379) (lf 1144016568389681180) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730988573316399126) (lf 15033172052) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1843297) (lf 6789122477532624715798) (lf 1843297) (lf 1843297)) (lf 3522871)) (node (node (lf 12483518602) (lf 15435874334) (lf 12483518602) (lf 12483518602)) (node (lf 12819316910) (lf 136347495645268) (lf 12819316910) (lf 12819316910)) (node (lf 8855486620552901755048) (lf 6789140497428692369440) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506533)) (node (node (lf 127005338443943) (lf 123156980039726) (lf 127005338443943) (lf 127005338443943)) (node (lf 1495237412451287052) (lf 6936696424625011425292) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121131093) (lf 118759067680816) (lf 8121131093) (lf 8121131093)) (lf 1105950))) (node (node (node (lf 84671925944459) (lf 136348368306260) (lf 84671925944459) (lf 84671925944459)) (node (lf 1080961229026328744) (lf 126456320278586) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311441649815) (lf 5903633724897170210836) (lf 119311441649815) (lf 119311441649815)) (lf 3293449)) (node (node (lf 83418980732527781374738436) (lf 1026932871938015260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1116994424494424216) (lf 15301640282) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 843875) (lf 7010609507207108591638) (lf 843875) (lf 843875)) (lf 3342661)) (node (node (lf 18144022454295) (lf 131948912214046) (lf 18144022454295) (lf 18144022454295)) (node (lf 97926681115941660810297348) (lf 9298194966416557129828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876173) (lf 7231979448788838760480) (lf 1876173) (lf 1876173)) (lf 3424627)) (node (node (lf 11342766245) (lf 113261777895476) (lf 11342766245) (lf 11342766245)) (node (lf 12322920481182758551566) (lf 990896381021896716) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8121147479) (lf 108864268189756) (lf 8121147479) (lf 8121147479)) (lf 98964972716084))))) (node (node (node (node (node (lf 548899) (lf 1116991671687872519) (lf 548899) (lf 548899)) (node (lf 12416524453) (lf 125356405981236) (lf 12416524453) (lf 12416524453)) (node (lf 13893165199) (lf 114358605185036) (lf 13893165199) (lf 13893165199)) (node (lf 7986798679) (lf 14765490236) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000833945388945089052676) (lf 125353386082394) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 9298077849736501100602) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 5903651739295679725588) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326221)) (node (node (lf 810731505810817156) (lf 1008919572671741980) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178115550791936065562) (lf 17046683738) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 13134604253569890156580) (lf 990896381692985366) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375437)) (node (node (lf 34636831121423) (lf 139646433181726) (lf 34636831121423) (lf 34636831121423)) (node (lf 1026932878649892996) (lf 936826794463068174) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584211047) (lf 990899680899006496) (lf 7584211047) (lf 7584211047)) (lf 3375481))) (node (node (node (lf 106501) (lf 12482723845) (lf 106501) (lf 106501)) (node (lf 11068316686594672508964) (lf 9371972909123995729972) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 114912858316945) (lf 7305586271203111387150) (lf 114912858316945) (lf 114912858316945)) (node (lf 136905775456473) (lf 990910678565584966) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 927820697673220230) (lf 245788) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339638464533) (lf 1116994970223067194) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930329) (lf 990882087907393556) (lf 136904298930329) (lf 136904298930329)) (lf 3391773)) (node (node (lf 5972893719) (lf 1080989262411497500) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860077) (lf 138554572243056) (lf 68723570860077) (lf 68723570860077)) (node (lf 135255501365414) (lf 87971265249306) (lf 135255501365414) (lf 135255501365414)) (lf 3424597)) (node (node (lf 10625756950164884619280) (lf 94564040228908) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7047028807) (lf 1802339) (lf 7047028807) (lf 7047028807)) (node (lf 1657386792661942320) (lf 990899681167441956) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3383707))) (node (node (node (lf 335889) (lf 1089620) (lf 335889) (lf 335889)) (node (lf 26941189316623) (lf 1135019264605519926) (lf 26941189316623) (lf 26941189316623)) (node (lf 8855446076609772716176) (lf 990879888481452046) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2072701)) (node (node (lf 10805715087) (lf 1026919677798285340) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759956) (lf 117661569302606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 138553499295948) (lf 990906277163565076) (lf 138553499295948) (lf 138553499295948)) (lf 3178801)) (node (node (lf 14564139161) (lf 138546787041310) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 8486466157483194499150) (lf 1564735) (lf 1564735)) (node (lf 108807751488355205353373736) (lf 7969849208440028119066) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490139)) (node (node (lf 88255274378863047984037892) (lf 9372080991117006307372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 7010438364923710062604) (lf 15638143177) (lf 15638143177)) (node (lf 111830139851395718072385586) (lf 101166881374256) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1105948))) (node (node (node (lf 1646761) (lf 17046741118) (lf 1646761) (lf 1646761)) (node (lf 62125695672337) (lf 1135039055815114806) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 7969849201842958352398) (lf 1761367) (lf 1761367)) (lf 17114783935)) (node (node (lf 10403094675) (lf 737308) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 16912449620) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305049) (lf 87970996813846) (lf 15101305049) (lf 15101305049)) (lf 3440955)) (node (node (lf 33537319477275) (lf 927853678659469342) (lf 33537319477275) (lf 33537319477275)) (node (lf 4765294659) (lf 1117024657037197396) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 7010555469509138186272) (lf 909387) (lf 909387)) (lf 3506535)) (node (node (lf 1035923583015338118) (lf 7600977388355065577518) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832771277) (lf 90169349013516) (lf 14832771277) (lf 14832771277)) (node (lf 7852564565) (lf 103366441533496) (lf 7852564565) (lf 7852564565)) (lf 138547525812254)))) (node (node (node (node (lf 1335429) (lf 1089590) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 139650057355316) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412365) (lf 5903624714399380570126) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130791) (lf 14765506622) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552868493) (lf 139647037456474) (lf 112711552868493) (lf 112711552868493)) (node (lf 92484965266054652776169490) (lf 8855364999165921312826) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526963769431) (lf 7674539170375017906196) (lf 66526963769431) (lf 66526963769431)) (lf 3195157)) (node (node (lf 47832447049751) (lf 117653516222492) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399648923) (lf 136354475212896) (lf 103916399648923) (lf 103916399648923)) (node (lf 128108474179749) (lf 118757322850326) (lf 128108474179749) (lf 128108474179749)) (lf 3359055)) (node (node (lf 34636696838159) (lf 1035953265466703902) (lf 34636696838159) (lf 34636696838159)) (node (lf 98531217785703672605851654) (lf 10738229280) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735143) (lf 990910676015448096) (lf 8523735143) (lf 8523735143)) (lf 3473785))) (node (node (node (lf 1155205) (lf 927843786745823290) (lf 1155205) (lf 1155205)) (node (lf 103915728511141) (lf 13690830902) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573265) (lf 6493947546356924235790) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905641238713) (lf 14765654096) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1187857) (lf 117653515780124) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 9372080998813587701818) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1117012018962432152) (lf 990888684977258516) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3178785)) (node (node (lf 3825475609) (lf 94563637493790) (lf 3825475609) (lf 3825475609)) (node (lf 68723570810909) (lf 139654889193596) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129454243941) (lf 990883187821690906) (lf 62129454243941) (lf 62129454243941)) (lf 3424599)) (node (node (lf 15033704600) (lf 11543412780) (lf 15033704600) (lf 15033704600)) (node (lf 5973352521) (lf 7010402336126691033100) (lf 5973352521) (lf 5973352521)) (node (lf 132506789224625) (lf 990888686185218086) (lf 132506789224625) (lf 132506789224625)) (lf 3506559))) (node (node (node (lf 1187975) (lf 1089626) (lf 1187975) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 1144027563506122806) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107619411) (lf 990883187016384526) (lf 6107619411) (lf 6107619411)) (lf 208915598884924)) (node (node (lf 11879456909) (lf 6040240156) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930803) (lf 126457662455886) (lf 34638441930803) (lf 34638441930803)) (node (lf 17114603735) (lf 6789095455934860443670) (lf 17114603735) (lf 17114603735)) (lf 3309875)) (node (node (lf 50031738724379) (lf 13690830878) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576082975) (lf 117653784674388) (lf 34638576082975) (lf 34638576082975)) (node (lf 136904835915977) (lf 990900780007997466) (lf 136904835915977) (lf 136904835915977)) (lf 3408225)) (node (node (lf 6641602578041397330052) (lf 927837185984872494) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107553867) (lf 6493947545257412608012) (lf 6107553867) (lf 6107553867)) (node (lf 2023635) (lf 104465416306736) (lf 2023635) (lf 2023635)) (lf 94567060045854))) (node (node (node (lf 1812045835) (lf 1135019265209892940) (lf 1812045835) (lf 1812045835)) (node (lf 97318524526737) (lf 112162668904506) (lf 97318524526737) (lf 97318524526737)) (node (lf 103367511405016791359471638) (lf 990900779202691086) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3449251)) (node (node (lf 12013723795) (lf 16107044892) (lf 12013723795) (lf 12013723795)) (node (lf 136901614280873) (lf 125358687682646) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101272225) (lf 7010555464011580047382) (lf 15101272225) (lf 15101272225)) (lf 3277117)) (node (node (lf 18143888187405) (lf 1135019264605519902) (lf 18143888187405) (lf 18143888187405)) (node (lf 115462010077379) (lf 1035945568885227606) (lf 115462010077379) (lf 115462010077379)) (node (lf 614443) (lf 6936804522011184791584) (lf 614443) (lf 614443)) (lf 3285391)) (node (node (lf 7046766631) (lf 8412643134799017001006) (lf 7046766631) (lf 7046766631)) (node (lf 121509793800333) (lf 7010555458514021908492) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712114405) (lf 1044956072177893432) (lf 16712114405) (lf 16712114405)) (lf 837765197128482862)))) (node (node (node (node (lf 1204363) (lf 8926167094) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 1026919677798547508) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 990873291411587086) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781975) (lf 108864805060676) (lf 16577781975) (lf 16577781975))) (node (node (lf 918828891447050372) (lf 1117018059967332359) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824099) (lf 102260621869114) (lf 12550824099) (lf 12550824099)) (node (lf 103971162662587912732344344) (lf 6493974571253223391252) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3162391)) (node (node (lf 83573018345606) (lf 117653784674332) (lf 83573018345606) (lf 83573018345606)) (node (lf 104466222637210) (lf 136354743648356) (lf 104466222637210) (lf 104466222637210)) (node (lf 57731273252903) (lf 6493974574551758274586) (lf 57731273252903) (lf 57731273252903)) (lf 3490127)) (node (node (lf 1318945) (lf 1144040757645852702) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 882806688678707256) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523735087) (lf 7010555471708161441828) (lf 8523735087) (lf 8523735087)) (lf 3375485))) (node (node (node (lf 122887) (lf 1026922978548154426) (lf 122887) (lf 122887)) (node (lf 12685025453) (lf 737334) (lf 12685025453) (lf 12685025453)) (node (lf 123709085556881) (lf 7969687072256372719630) (lf 123709085556881) (lf 123709085556881)) (lf 1121531563521933496)) (node (node (lf 5435957263) (lf 131948911771676) (lf 5435957263) (lf 5435957263)) (node (lf 103915996995733) (lf 13690945612) (lf 103915996995733) (lf 103915996995733)) (node (lf 1558312547387064346) (lf 101165002326036) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3326241)) (node (node (lf 10805780631) (lf 95663149137950) (lf 10805780631) (lf 10805780631)) (node (lf 139100906021045) (lf 1117004865827668044) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500754985) (lf 7010591495007622332442) (lf 66527500754985) (lf 66527500754985)) (lf 3211609)) (node (node (lf 2885984291) (lf 125355869110316) (lf 2885984291) (lf 2885984291)) (node (lf 14027399367) (lf 5682263784414951669772) (lf 14027399367) (lf 14027399367)) (node (lf 958547) (lf 8560118003799113007142) (lf 958547) (lf 958547)) (lf 9059942428))) (node (node (node (lf 1253509) (lf 15301910628) (lf 1253509) (lf 1253509)) (node (lf 105015105872015) (lf 1135024762163740726) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972369477) (lf 990888684574605326) (lf 48933972369477) (lf 48933972369477)) (lf 16980353213)) (node (node (lf 14027202705) (lf 102260621656092) (lf 14027202705) (lf 14027202705)) (node (lf 31339772698647) (lf 139651802185806) (lf 31339772698647) (lf 31339772698647)) (node (lf 17047486678) (lf 990876590483390486) (lf 17047486678) (lf 17047486678)) (lf 3506485)) (node (node (lf 102264984453258) (lf 737310) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216672815) (lf 1144031961552699476) (lf 69823216672815) (lf 69823216672815)) (node (lf 136905372803241) (lf 118757591285786) (lf 136905372803241) (lf 136905372803241)) (lf 3391845)) (node (node (lf 8412526040113757855876) (lf 11677630510) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535388872717) (lf 84671790792716) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 108863462883376) (lf 2007157) (lf 2007157)) (lf 245765))) (node (node (node (lf 9597722763) (lf 125351037140999) (lf 9597722763) (lf 9597722763)) (node (lf 132503030833321) (lf 12482986042) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564384967) (lf 118756785979406) (lf 14564384967) (lf 14564384967)) (lf 3211529)) (node (node (lf 1220629) (lf 927853678659469340) (lf 1220629) (lf 1220629)) (node (lf 136351858458776) (lf 138552827412566) (lf 136351858458776) (lf 136351858458776)) (node (lf 123709890896033) (lf 7010591492808599076886) (lf 123709890896033) (lf 123709890896033)) (lf 3195205)) (node (node (lf 10477894764999764770828) (lf 117653516222494) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 55531042086981) (lf 1117019159478976602) (lf 55531042086981) (lf 55531042086981)) (node (lf 1974477) (lf 7010609512704666730528) (lf 1974477) (lf 1974477)) (lf 3482023)) (node (node (lf 3825606697) (lf 98962086740020) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 990893082486964236) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 990899682778054716) (lf 2023543) (lf 2023543)) (lf 12080685108)))) (node (node (node (node (lf 1597587) (lf 126452763508790) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 963869282344288308) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901350691461298454544) (lf 6493929531958414721038) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13872496543863466164312) (lf 1044956072983199812) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 81605370651179753903570950) (lf 1080990363332509798) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538930286643) (lf 8855401027962940342330) (lf 33538930286643) (lf 33538930286643)) (node (lf 136904298930391) (lf 7674566191972782178324) (lf 136904298930391) (lf 136904298930391)) (lf 3293463)) (node (node (lf 1253401) (lf 131948912263196) (lf 1253401) (lf 1253401)) (node (lf 33539064504365) (lf 136354877866086) (lf 33539064504365) (lf 33539064504365)) (node (lf 135805324288167) (lf 7231844337501482516506) (lf 135805324288167) (lf 135805324288167)) (lf 3293521)) (node (node (lf 53328528793625) (lf 1144052852273938462) (lf 53328528793625) (lf 53328528793625)) (node (lf 1646665) (lf 120958628094008) (lf 1646665) (lf 1646665)) (node (lf 62129856716849) (lf 101166076067876) (lf 62129856716849) (lf 62129856716849)) (lf 3473789))) (node (node (node (lf 1171591) (lf 13691297868) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 16107044918) (lf 1433647) (lf 1433647)) (node (lf 8265082710607389065360) (lf 6789122473134578204686) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1024123)) (node (node (lf 3288604689) (lf 94563637493788) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025301) (lf 136353133035596) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103322218701) (lf 990896381558767636) (lf 139103322218701) (lf 139103322218701)) (lf 3457325)) (node (node (lf 12416393365) (lf 442398) (lf 12416393365) (lf 12416393365)) (node (lf 1135011022429913260) (lf 9298194953222417596492) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 66527500738633) (lf 990895282449776666) (lf 66527500738633) (lf 66527500738633)) (lf 3359067)) (node (node (lf 97867676287139) (lf 139649520484396) (lf 97867676287139) (lf 97867676287139)) (node (lf 14564270277) (lf 7231790286609372577804) (lf 14564270277) (lf 14564270277)) (node (lf 974899) (lf 990896382766727206) (lf 974899) (lf 974899)) (lf 102263507337244))) (node (node (node (lf 1384593) (lf 16644087928) (lf 1384593) (lf 1384593)) (node (lf 104465350049934) (lf 138546787336246) (lf 104465350049934) (lf 104465350049934)) (node (lf 12544308436063486623812) (lf 990893082621181966) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 14093884496544902529086)) (node (node (lf 3422724115) (lf 13690830876) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 15301640276) (lf 1515577) (lf 1515577)) (node (lf 53332287299617) (lf 7010483406417541988374) (lf 53332287299617) (lf 53332287299617)) (lf 3277113)) (node (node (lf 102264984453258) (lf 16107044894) (lf 102264984453258) (lf 102264984453258)) (node (lf 139650796044462) (lf 138546787336276) (lf 139650796044462) (lf 139650796044462)) (node (lf 9150634525732254580904) (lf 6936714450018637217824) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359079)) (node (node (lf 783718705347707014) (lf 126455514972206) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1495239061920055308) (lf 7010483400919983849484) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121131061) (lf 1044956071641022512) (lf 8121131061) (lf 8121131061)) (lf 112159246352414))) (node (node (node (lf 1155085) (lf 136347495596039) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 131953878499386) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134423) (lf 6789077440436839301140) (lf 14430134423) (lf 14430134423)) (lf 3326217)) (node (node (lf 83418980840614172431630340) (lf 1080976068271767580) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 15435874394) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 990895282181341206) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 18144022454287) (lf 138546787287070) (lf 18144022454287) (lf 18144022454287)) (node (lf 918844288368394372) (lf 9372081021903331885156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876141) (lf 7674701306558673305632) (lf 1876141) (lf 1876141)) (lf 3473779)) (node (node (lf 11879653543) (lf 12080283700) (lf 11879653543) (lf 11879653543)) (node (lf 12322920480632667160590) (lf 104463000387596) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8121147447) (lf 990906279847919676) (lf 8121147447) (lf 8121147447)) (lf 1026919680013271092))))))
set_option maxRecDepth 524288 in
private def p24714 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f27a9cf2509f13d465fe8cbf02de360a7a7c14503693c962528f249e9b058c0b78bd49e9704ec09c86389e93128c2434f478c6a18dc0a382f29a9b34946728189188d3306008801302b130066608d4d02d230027a2c96316223d0e0ce88f28ca318fc32846e39cce0962325c4fd0b26182437143518bc208541a8864a8dc7076c28d464b8b2e18fc32546738ce61b8a7a0c5e10c993cfe30686688db3182c087878d0db20b6a79ec60d1d951afe3bb86be9e77368c65e82a71bcd3ce61e78e3a9e6f00c401985f11ca53cd668b8c9702d22f6a326c63f0c993cce2a58e938c1e149a68dcca517ca05a4693465f889e12da325c64b1d26197a38ac7770e292f765e88bdd02d2346a5e8c16302de2f42328c6510dc53b4631f8ed10c95127622e849c9e63191410a834906011d6e30683608dab0aac3ad87770da91af63ac878d0d793cbe36286e89cb339642e346c38f4e1b0a78fc04d1e3e022a796c611093e18d23b1c7630f1a1c4a795c7770eb53ca64a4872186b228b233cc7850cf2013235bc721034a1bc435b471b8e360132793c7590f1a1e72783cf070ef618e23c9c7350d2f1e4c34b4f25894e01a2782c7650e891dee0a18f048d971e6c3bd85c684d7013433c87850d9609aa791c1a51e1b3c3434d449d893a03f4790c7370d1f1e54347449d8756127278fcf090ced1ce639c87851e3b1acc0d44f1b81b6044a745c13b022d1a0674586809e33129c78bc43b00d13c56300860914d93c4e3c686d89e2317a43bec78d0efa171a787c6af0d131e4c3444f0d8f0a1aca785c7650dd13a9e303846b1d4e1462784c7950d013c1e0a28f0581a601a2781c49d0cf7013433d873a8e371c6c33c4f018e721c6e3c2871a9137226c44e806882bb051c034415b82ba005c0ad4eff8bc6192225ec3051df612f277ec643051a054c72684b71df71bb437987489df3184c3344eb18c8a0d3476d474d89ca1cfe3a6873e85bb182c16e476b9dc219a2397c78d0e5d15c62b885a31d621daa77bc7530e2d3bd606b80689de71bcc37647658eee1d92751c645069a3a8a3d2c3950a49197e3d286e30c82197c2df83009de31d3c2714eef9caa1e5a776c06705091c3e3d3870e9d5313f47544bef844a2fba775c6010b1e1972774c0c9014d0b7608782dc9d770e2c28c47518ea23aea351c08306ee0f720aac1550d5e1e4c3514ee78d6a3b9633d804c8dc31d2c37046bb889e11b2339c6730d753b8e2c487189dc3174418947998b1219723b6c76d0ae119b633687989d5f190c1e68eae8e33190c3a88ebb0e7e197433985b30e313b7e3d3873e9d77190c25c84b70ace3aea331c6410cc53b762ca86629db7181433047518c7e1e943d486730cda1e5c3a08eda8ce319c43a84e91809a3a441764edb896e16dc3244ed981da0472256c5890c0a1972254c48b08d90a062548065095909f6140805f04f93b5e2bc83449dab165c320860506ae197a769c6410c923b467558ecf8c8218042c7865e8a3b13f428e4ecd872a185c29546538bc6194a765c35b0cd13b26339876b0ae11d1e33887469d8f190476286491ca31e5c339873f0f4a3942762c3cf0b2a19042d985b70cba110c25a4ec38f361d02760c65d0887110c3a04ebf803e056275ec25105053aee2de865c9d73180c32e470b8eee1c2a75bc4110796020c1ed4eb58b4a3ace3cc879b0ee51dc671b87709d631e9c3b84eaf8f5219b43a087a50ce61e5c32485b709693ab6320865e9d573a4c3d24ea987161472753c7650eee1cc2752c5710e8a1ddc3b64ea3851a0c02750c56f0b4e090c1fe4e9f8826093c2b783fc9d3b043c0ca465d8c82197274dc4b507b63a5e74b873e9d331e9474bc7a70e0d3a5639f8e938f4e1e5a362c7770d890bae175804d1d231b7c33dc76f0cf50b3601981fd0376074a161c2c30b9a0b32747c0d303690246017823501213a363478e8b8f2a1ac2744c0b9034503a607580e90ba93a1e14883129d0b00c42f8810a9d0711cc23c85d49d0300c409f80689cf314841dd8e789cff06ec0e84e79808639e2081c0e7020539f60fb82e89cf7039c09f81029cdb39b41344e7983c600841cd4e77828606aa73acd950b423632739c2fb05e617c41654e719cde16140494e6f805e0242736c6c90d731e5435c4e678086399a734c1fd1cd139ae0a181b29cd3010c0dd81e29ccf078c00780688dff1e4c37f4433886601a2732c63f1cc612e4181873f0b72194633987970ca1398e31f86e30dd619cc33887970e8e12dc2db86509cc3070c195866e9cbf190430283590cc939761e280689cb719443cb86730dc61de4180856d0b8d39663be878d0dcd1c2607281088cdf0ddc2f3808309f6141c3ac866f0d7a1c24115856f07b9395e02e84aa9cab1e9c3714e4b9c9613823a6c7a70e99110e33687a8887b10f403084428dcb190437286eb0cda19c43d487470cba159c25c4e4389f617a47214e5385220b2a728c6410b2a0f3c32e85bd0969393e1df86349c9b054c1844e4b9c6e1d32724c5e5065a192a723c7a91c8b1e6c372422b810608aa721c1c30a0d3906320873f0ce61c663cb864885ef1a243c9871885eb0bdc03182f49c7f0a341834e3d852e078a71dc643089a12d271cc369076a17bc1c14e378f4e1e920d8c6710f5d06be0d7805d0361156e02e8063050915662ac80670ab5) (q (ReplayFast.packedGroup 6 0x15ac25a50258c1e14aa811c5951cbd4086087848d08d9407e087838b08e140761488318a0371d243a38ef30f5e1dfc2b48e5ea03318143a187470efa1ebc2b28e5ea02f185c29350158c0a3f2a809c4fd0c121df274dc5991d353fe61aa8ff8a0230cbc2f2864ca01f1d2c3114d0582fa06046824b678bb2178c5b3500d8cfa1e5a773cee7034512a6087860b089612a2805cefb0971402608786baa00f113c2268b50a00b043c305848b0d75400e087860b0d7540061e7809b0b320ff27ffc19d1a4d3ff673183029ff704ec08d4ff9879e026c25c81930d5a1d227fbc20103c93fd603081b29fe73a5425c4ff182860bea7f7c05d088d3fb60a583029fd70a441634fe9861a056a7f3c137022d3f9634786749fc715f41c14fe18bc619247efce951c7d3f76225845e9fb70c341b04fd98522175238dc71b08393f5e7e687a89fab17843244fcb889a3f2a7e9c14300d1390672084b50ace1924755865c9fa317ac3be4fcb8bc63df472084b50f523f2a7e7c74f1f9b19b43244fcb8ace19727bac3cd02a63dd27e4c52d0c693f1e29683890a493f163a384b69f873aac3264fc18c9a3efe39487a09f7b0da41cb4fbb8c9a3bbc1814fb98e661b3a7dbc5db089e12347ce4fb58c260ee41e385249f67184c29585250406158a2a7c4a50a9e18d27d8c17d1a113ebe051825c9f5b045c2434fab8406077a7d4c7810c3e3e9e39587869f4b14b430f4fa38cda1cb27d0c64106a60a2c75686cb0f513e7e16f82c49f3b0ddc7c34f9b80f602927ccc66d0f113e5e19b835c9f2b03b47c9c139022d3bde2458ef19efa3bc23b3c20b05e51d861e7844f0ec21d9c7618ef70e6612ec1ff818908e13e46227848d1c7611ac7c7c72f0e851b3636686769f1b04fc0834f8b9f0212e27c4c07b01593e1e77e8e3e9f0b07341624f838f523b0c71f4f819d2a19327bfc3771c413dc60ce814d1ee13df633687849ef71a5c3354f7980f63b627bbc07b014d3dd610984bc9ee714b4244863a9ee312dc7b7c73f09c53db62ec8f6b9e923da674a86489ecf032c0554f658e2a1d127b1c49309c13d6606a81ac89cb05fc2724f49889e3c7e1e684b49e3731240c28c2a9e3317b431b4eff879e12d277ec45f1dd31c9c3a14edb81da045a75dc5dd0926187a753c3770a051c4e389872f08d53a8606480aa9d3708443b64e7186d20e6a72dc12f05d53936246861e9c7f0f3471d4bd1804e3c7a25ec64509791ec62cc8ea08f4f190c74d479b8c7e396a3cac4fd1d4d1e3621c8f188f170d2c77e47858c7e3bfa3c1c02f1ce11e063038eba8eff1914726466589fa19923bdc17117a11de601c8f1a8eef082c3bd465f8c82197a3bac6111e911dbe09c82f28ebf190476d43058c8a0c12281c4fb0a0503ee01480fa8a3313f428c41c78056071a0e2c02b03890dee016837a86f300b41bc437d805a0df2044c027011102160138084810f009c043408b804e022a08ac0390229044e01c8112822300e408840ff805203fa04ec0370139028601b80a0813f00dc04f41018052040207ec02901f91d5e3228e3e871f00f41c74391807a0e421c6c03d0719198632086608a3713f428d46a78f361a9a392c79b0e491d4e3cd87568cfb1e9c33e472b8f4e1d7a38ec7a70e551bee3b786fa8d0b1dbc342468d8ede1a32381c76f0e391be63b787028de71e1437c469b8f0a1a6a36ec6f30db91b0637986c08d5b1bcc35646ab8de61aaa399c7530e651ca63a987288e1b1d4c38646a98ea61aa23b6c7770ed91d663bb87748e971e343c546d38f1a1b4a393c78d0e4d1bf63c687588de31bc437e473d8de21cf2382c6f10e090a3e3a5828e8ed31d2c3b446cd8e961b3237bc7950ded171e3c185c68d9f1e042e3467f8efe171a33ec7790b8d0a3e367828e809b19fc02646778cfa013233ac677009919ae33a804c801319ac00446ed8dda1bcc3d88eac8e830d4c0a983030b8a1904182856f0b7e15a475687a90f361d0425d4edd8c823b72180c64506010c2632283088607191418143078c8a0c1a324c63f0c91193e31f864e8973190c25c44b58c8612d225bc643096d12ee32184ba8a0b13ec282450789f6141a745c0411d153b6601f8ee88123033c0484e7f80823b6273dc1fd1cfd39e60188e7a9c93080c73c41038062040a0efc04303bd078602181e083c7010c0f141e78086079a1cdc04507350e660228398872f01141cb439d808a0e720f2c04303c9074601981d09c7b010c71e4097805e025a049c02f012504260188108820b00c408240a9807e02a2056c03f01591c2601887088233010408c411d8082047208dc041023502ae01f80aa814b00fc05240a7807e029a04ac02f012902660178098820f00c408341178082045a085c0310215073e01981ce83af00cc0eb41d38066074a0eac03303a90e0601a838086ff00d41bf4385806a0e121c1c03507050e1e01a83869c7318fc7244be78c7e3d62111c0351c71087e111821f17cd343e2478d0e9ec32c9c4f2826513793d7e1cd836d0ba9114e228845300453d766bd8e0109be381224ec12d005a127238bc01708a919962c7851a836319042ca83fd0cca06c438b4f5b807e010c12d4f598c8619145544f578bde154c31a42278386089a7aac6110a961e925bec4fb09fa2df26b0cd3502ca2fca31ecd870a02358231dc63b0b92) (ReplayFast.packedGroup 6 0x16242fc8eac807700e401d8c2a8a2319ec24b447d8cee1b8473e42bd86d20e0a01dc03d18e2120c01d42238df61cea01dc47d0076314401e8c711c9231ec2918c77057a019403383b5023231b400e80e503c63064111845d10fe187417d8c60857b148c63b803d18e200ec6288e4918f6047423e803d18e2007c00e80e50736306411185110bea0e0c636845d10fe21dc30e850118c20af4625451188fa00ec62890e318c2187443f880708ba0a9c6368c4b0a220e0a111c03d18e217242f882230bde44b46368c4b08ba140443b4523807a31c401d8c511c9231ec23e813b0772046425780e50be2088c31885ef183231b463082cd18960a9c280880088fb00ec628803d18e2221409d847d0772046400f90ef0a460e6a442c885007a120c63851338d6244c634780fa910b00ec628803d18e2221429188969ce31acc0d34897a1de0472442cc770076314401e8c711ce231b48988e691c92312c2898c7b0a0221dc442848d112d44c67249131027218ea898c1191c92007431d820103c544be07281350231148629085230c69073e0dd81cea25b074c16682090a4d3eae2958fab0a4943fe2ed90fea257031c7cd512981a63d3a893c44f0975403e80787aaa24b1814756512389263bc2720c603089e3902890cfc30cb91e0627e8780a23f04dc08c511d9d2a12ea88dc6491d2a3bfa39fc73f1ec513963248f990c3d0ff620983cf0b1619243cf87970f421c5476f867107fa139425c4fa98b1613f429a8fa8a23304e408d472b8e561e5a78ec6791e39445e29c861ea22b081413d46c99e121b2287ed0fd0c3d444e756856906014446369874b0efa0ab422c8622a21f187422f475d9e561d12386c70d0eb9393e1c383c11c9d443610481d6a2170f041c35109851219f2883cf8d0c71441638a83f888db16e42d985b70bae3c4c39782db08da0b7c2448638a207084c1804f9f8f5a1eac795874b0a0a18840e08f9ea2030a4472982c5027e04123a9c7530ee543fe29c8502a1fb1d4c3c450fb828a3d6287cce371d5943de194864e8ee31dc432e50f59d1603bc07890f38c5a189c2ea50f1823243be07880ef0ba943b603b80c50f0543ae06381aaa1d3117406d80fea04b157481285628d6f030435b841aa1cf0a5c18c469381f60ba437086928d2b0e841b380fd0d2a0de2872c13d0209438e09c820105f11ce61c183e38afa0dfa025c50907c60e02024c16f01f9011e0258049008e1ce424b42bb8576041a2afc5730abd438638286a08d0f0de43788686a1bf017425850dd87d2111a86dc3eb088d11560318454a1b30eec1ce46958de21a5286bc14509614356033805f0889434e0768e8aa1a3421c08284b30be203a2867c067050543360f9802b0072049477250cb88ee12aa079c0f300f20c3c0af50c981e61752863c0db01f9431627984aaa18707f40ef50c181ce041285fc50f070542f606e816901f942ee2008483072d42e603c8092a16f01b405050b580ee031405350b38b76170c7568e4706013ad675a8648a163081c0e850af81a639aa856c50f070d28662f385e90bb62862855c67d0f0d42a6146879aa14f02d40598d68a14b01d404f50a3818202dc61e50a184ae0d8a38fc7690e3d427e09f82caa13b19dc3b48546a137019403382faa12f017c84b509982720bea84bc05d05f539c61da8e70a12b1d2c3d55093865e22f2848c6052055423e55e840f15a142361c48470a1170cc4327508985320422843c141021542160a28ff50955420e2e68318a1030fdc238429985320c6283fc1e304b541f624580f90896118283dc0cd013141e609b811aa0ef031c05550758d1e1a62839c07902b141c603d8158a0df165c7564c4183123102836c337203941ae07c82aca0270a24809506986360a6408e4fb989fa3ee25a1cb431601419e1ad8ecb0ba20c6a832c3310ca5418e225902088ab0174141436d86da1152830c3cd07b9417e07c8462a0a73b9482946a59dbe1a9282ec5f90cc1416e3d79004a0b303d482bc4550036056282ac35b0ed5414e39d8498a0a317b431a504f8c061982826c5670969412e14482daa09319842d98648a08f06bc819c15b1a4d40c61ae8668968740c43a387af168640cc594503195c611348184fc989123f222dfc7490e8e3bcc3d785bea08b01740825033a00a28fa3d2c6170f4940a61e38562a00f070c2f48504a00b0d643af4ff9829a12da2dfc3530cc619842b485bf06112d0e7fc8a7f02a640145a184b709a6401a802d005147e3fe453f828d06961d24779877f0426160c4dc5005947e3fe453f828d06962c9c81488ee9ff33fe48028ad109a62bcc2279031a06212da802c3cf206212e27fcc7430e5e28fc7fc84d309a240127fcc7490d5a1d0c3978a3f15a23fe42678ae3200e23bc579814d021e182c238902107162c9458e8f3d1df20d1c8194ff9947e135430a8ecb13c223bc0a68ff8a08717b431c5041869e08543bf503f82a60c1a5a1cb4302a62a6479c8a8ea07b053481dc44d096d40e61bb8506839b07341655037879e16641ff5005961a2b8c8028af2968712dc25c844d079e2d0a81ac30f0ba93fe65868ad1205e3fe2819c9e115e6043c0ca809b15a140c60a688eea05f0674477501b851a0d2c80d502d83b60b7236ec6dd0b8d3e162fa8f84a05719247558660a0530ca40a78ffca04f))) (q (q (ReplayFast.packedGroup 6 0x19f43aa5255819e0262929cc631af2060c67f4ebf80363afa928c17d1ad50f8e28983b506d20f8a927c06100ca06aa926c5fd091a188a925c141020d492606891e0a48f156c5cfc0d303552e765cf8b9d0cf949168648158a48701847765241889a12ea91fc0d705090a5e14b9229063514762c8838b0ec2147291ec643089a1b2a91dc2fb0591477e2ee91dea4731d9428e515980f2025a858c29122b2039c72990b1058d4566148910103a2018c1039158a46f1b1436d52358a5a1692919c2610b6148c62f085049fe70f347f98fd4a13f427c16241bf839206fa219c43708651d460a68750a1cf48a4873522f841e158a916c5310c9512f60a986630cc215a42b385bd097948ae1dd83969d5719347559004a453006400e81589f170f347c55227865a08441328e39044e1b043d14fc39f863ab278bc4391e2d440e297864a863f0a2c18f9102a44b0b8c2ff8620a1b7034486d4e8d82523a32790c12d1e411a4e09586929f53181c7d44f918bfa3e42810c60b2041406632090189ebf01147af47a7879a1e9a90fc605243d481e02e90c084470e9411151dd8766481a7eec5e31fb93c8e0708f22a30f17e48ee407580ea461a859c5652165418e30590629f0f11347c34f9d8bce3e7290ec28d243944962c491248a1b04ac2865177824e45da8bfc0b722fd45be1e2916e84a70324129404982520122874c12721d1424e19690928a9f183c2a75223877e12ba904c4051ecd462e104920880970f14025516989da45a28bec3bf23150aee09f82ba8f0316443c050b7816242da853c0b7214d428e06190a28ccb1804332477982421de203bc07722f9488609e90c0807700dc01d42bd876a0af27dec3b51f7939ee0198e7aa43f0d343768ea2a43b084c1a68300a437184c7d552199fae44928fec29523f9485e7e19124a2e704b48b95215829e12e2909c4b908863ab2908c24f0ade0ffa907c3c709650576105815c8447049c1b3846906fa088c24c42bf827e042c15f9196a41b034404c439d876e10041ce520b8072049c33c50ad819610147bb43c1878242b2904c50f03a5481e0fd9205826619e2901c0cf23c10bde17b841aa4033c240e351ff81a20fa485c4fb39f66156272ec20d1cb947f61498022a18706ec86151fb880a032c21f51f9879a0f628fbc6150cd147d61e583d8a3e73acc2d351f1a0220a2480651ef8b96173c31c51ed876e0e628f5c13d0355437e03090de94c329342688a60a3d30fcc2be82bca3cf1e7c7958506a3cb031c7bb51e3819a478603c8e6ea3bf181c2468fa8a3bb176489051db8b0a39bc1f94795871614c43ca50c78242431a08cc48302311cee772873b093547660608f1ca19303d486441c780da02c40434007800e071a8ebc06300be06aa8eac02d07523b928e9c3b900d146460b280270182048c8c851d18c5618c407450bb876e42ea201c3b708060e5a8e7c40721693c8607e8f21093147360a182f2a39713740d751c989d606ba8e3cee5238b1ad40d2515181a245428e1c4050196029a8e0c4ef035d46fe1e2857f0b52158a8dec403014d46ee30d82f4a26744cc0d451b9828e0bea8dbc16923550e6e1dd839aa36b0f1c257513da27a068a898c0cd01251c068988700a3670da41da837ea3630f9421f51af877e12aa8d6c0bd07ae021a8d5c06f010d46a61d1838c9e47048c0be8f2302251b860a280c703651a7e370869ea34f0804179469587ae1a528d2c06d0162027a8d1c3b9072d468603b80c501251e0e03c8782a33f039c86b519d8be20a44741519b801a004c0345199801600440344e859d0a04128cbc0e90209465602e80610965464e02e805f05660bca8c8c03902fa3b9a8c7d0ef1d1546360838e859d0a03a28c5c3ef06fd3e3615c8f8ca3130ae473c5169878604ec8b450bf878242fa0e7c1fd039d461e0c48247013946160c490a4a2bf00a48af5183805204b41d7915ea30308dc13e517f80da0f5c044517d818a39ba8bdc02f019a01a28bcc36b070945de23481128a1b037415380fa835b13ac0d642cd8a1a0b32174c6770dc20ba28bac02103a545ce07e8f21092d435e0a081049caf018472b4ff5828a3fd486b5171880e3dda43fc0bf10fd45be1f385a908813a360d28e8d01f945b61da84071f79397606b8e5c84a7094c0f0801901512ede03a809c8ef71dec5db8167177945ae0678092a2d311ec2554f299e522a14522916786962592794cf29069a0d4c49f408b87ae02f40455165854a04ac07d51638242036c08851618a6a2c528afcee50d2203f236fc0c500ee0292176cee50c3a1b7c176515d80de02128adc1410965456608282c6a2af0efc1c14135826a03940825155827a06d28a9c13d019a06d28a8c3e90125427e17a909f05f5453e09f90c0820319d43478100a29b0ee4259514b82c6037424e42fd80ca019c17e5149826e06aa8a3c13d021545160898793092d450e0738108963f14bc58f514181623b9289fc9ff140e0ddc4fd513d8d5e1a5c088513b85c6233289cc017012544de0918112a05f40bc4af5135833a2332896c56f0975438e7748460a1bb101485a4e71889e12da638c7690ced1eee78480848f731ee43dd806898db04fc0854c4b83c60962442c0d121b921fe33c8e708d9b1b341344877841e0bca403c7491de60c0a400c3cf097119ee06b84448a47) (ReplayFast.packedGroup 6 0x1b9458386e50bfe0a3447a91670dcd48760a7844d0c8a4b843ce879726061df27cccf991d753e9e7d38ebaa1ff28244e48265134543e61a590f89e630a3479850ab89f642ac7c14eb1963614e45944301842a0c02372ceb1243a4c143d48e450bfe43fc37288e6a43b4c143d48e4511c648744d746e5869a0a3490e86e513654c162c19305261a0ca42ec834d0bfe0a34471856511cd4c161a685ff051a23cc57386e716094bee1b48380a22f165497d46c98d9209a230ec5ff0c3e188c30e84e309c203041d89116a28b049c8a250ff8bfe177487f52258be61962909c5df2449445e17382e51dcd391e32282130ed91b960a786e51c8d43fe146864521fd1b9e0a786e6a1ff113487f4bfd9b0605cc5fe4f838bb6445a373c6450bba11343734ead9f063ab2859d0b32609391e18485690ade484a25ec7411c8e12f2986c5ff0bb23f0a985c14f24b14c261099308a60b1654756491b9236418c45c4fc3869a19349828fc2a613162490f530782da2f92976c7650c954b7e7c78a38a213026c81b4f8fa5be3e3c2bd8b089f1f2bec4ac910915da3e3c4745109a2124b7c2698acb25da2ae494392ef8aea2c32976c58125bd412e171904aa5bf4bbc5898b110bba2bec32489590f3a1e5c3978edf25da3ce496f8aeca5df2c442ff92ee9f1f11342ff848d1f1d442657d8b1312b211342ff9109068e19843d48ec31ff223a22b2c44d0ac94c163cb85691caa3a8a896c14d1ab51b9e93c86e722594c062ee9300a5e7053c4c052ed8bfe123480450f9851a190c97946518ca20c022b2d2ed0aca43e432447538a721d4a90bc589242d49de309927685571b4c15552d3829a4b4c32e5065a0ca053496e527b8bba49ea813d0270c914c0e2b58edf2481440614882cb01ce4402806c4fb201a3f52980c2e305120cbc835439387260dba97fc22520c14876192921ca473084c90f4f91879e3e42813c79d0f2e1df476f90268eaf4a943ab4731a4721cc297ec3290f354bde7e68788a5c70f1421f52d58b124862896c14f225a0c2287fceb124661eac2b2877ca1fb14e487e90fea2134bdc9718a390bba186c57d844d25aa281417a82e3051223a407c91090da20ab41958583136944261718643174244227c7c10f029a1aec7c784b6a5f70f2c3b652f7a5ee29e297cc1db0a354bde51c85ff0bba256457d92f586960a34322844d25e7054c75c84bb25e315bc2b58e590efd4b8e5888a390bfe4b8c58992ef9f962bea976c63f25d71df4972c79d0c914b8e9718aed14722c4457d8f7d0e5a17fc24686bb0f12186c140924d05aa4b92971cb1109a64b8a75cc34b051a054c93c465f8bf21e62221c65f08863ae2974c4610c3a0ac296ac3371d0d4aee2c48eb8a467190c32e87ab25aa1ea2183c32504260c1a35ec5dd08964aea113c265200e1af4113513180f244c21efc08306ee3cac38586bf1d4e0f7c114852d081648ca973c74309693b262cc83cb1d914a9e1e792a6a5cb131470652e38bba2bec9638aca88fb07dc23e52e1865219327e3c5fd091a112c397874b08d63f1c72652df89a62b2a7c8c38b1f214b7674a903aa07f395481f425383fe094a96dc0c7014d4b667028e090c3a379a15ac2b50ba9314e6b38cef0306314a760cec11c7d4b5e6648e3308ba388296ac77d1d86409a2e3c6410b8d43e687c8796a22719b432650b388863bfa2e3d0b30b8e1df477987ab222542ce2b690b2a5a7110c81d51878b12461a968ce051bf2117465e408980da02c404452cf877e12ca867c061219d4b3622e8deaa597364c664816f18194b26888879ca58f3da479c52c58296349a961cc691a0e060c6c152c1877a0e1a95fc15324bd2f360ba8bcc9edf3dbc81d46c18d821d2239fc4130e7e3ce2352d20f078e1a9295ec35b062544262ff9108a57717f48558e4ca5730efc1c352b78a5a1e927cec44d1f392e761448b9ca4f7112c93d52b587ae2fe293fc70b07b1443e7538377221d49ce3cb8edf24be11343ce87270f3e1c2c93f90608f370a342f1879a860f49cc183479b88961e6a959c1530296248a958c31b062e0a441a250818a020dea0cac10f0c1642040ca52af82d22f8a956c37723e94aae1b19266a553183c29252a78b321db23cdc60b0f354a960b184608087010c022852aa15317fc854451b8b0e14d42fd851aa547037407d52a1805200b4231529f82a6499294ec58b0b494a6e02e9138a53303a4084529786ee179c27d83cd1e561c2c3b68ea70b3a0f6294ac45d1b1d4a4e38690608d9f1ca43674e4d8bba3932926c5dd24994a461bb90fea51f01e40af528d829e497a945c6ab02f139362fe8e4c8d4b018c2b1417ba4be1a940bd52898822168a943c58b0a720ddc2088753a1fe1d4c2d152859dbe12ea941c1631a711b9e37384bb0ad61df2940cd39228632d24c3c14f130d49fe0b48462837f0a4c0df527d8c26149a93dc48d08c149e632287430e921df4779856d061144462ee91108f030efc1bf476187161d843c0527783b2149a93ac01b003e05820e6c5f5039949ce2e1876c8453020c114527180c6017413d526f993a05a45ef526d99762fe40b78d78a4d705d46bc526985220cd418c5267866a3a1a932c44d079e12ea931ccaf1a6605a45f8526186b60c6a92fc44d24b1497669c8d7302ca2fda92dc455173d49661e684baa4af)) (q (ReplayFast.packedGroup 6 0x2afc80185f1043a15e44dd421da49a3cac3958ba7174a07d41bb870b0c7e400c2cd84fb0be208747b592eb0e161db41ec83dd0b1e0ec405e85450e3e107a975c3cd1605087638583cb043a445a7b5c56f04390f7e19883de9387270c2f88b029387270c2f8924d0bae4baa5a9c215254d270e2f88961138617c42698ad2966f419447849c393864be4801872b0be22c3c57a857709163e7455f49c38be249342eb8b53261e270c2c28f6b166d4c3e2f88ae5249a419496252f98bae17c492684d116062b4c975d2c715c94b967c08f38a4f349e425d4e658652399296ec60b25e94a4e226837708c53a8e1bb9293174d1cc639884709cb319041468e591d4526562978994a5ab1ea43368fd4a58b17c447852818c0a2902935c6031f95400e2f88a410be2400c935835912c149ae801924d0bae17c496a8b24a06f162433150038be249ac56990030be22c3c2689036a00749ac2f88ad32502493481b85f115ca134c3c28af516061e74245872f20062902940c5f112c149ae92685f10bae2b949638b02a49b17c42f98b2a8ec3181c3b051d9a3b238fa871c0d7088140de2f88b2c9de34b743c2472b8be217d458b872b0bea2b7a531c1fb092613841d882e88e5717d4871872b15fa17e47e543bb877608242b1472b9de24b7c53184cf0e56438c2fa8aef1f8f175c2e48fc725c9298e2fa8a62962b1d1438a90368e572c543954465805200b42324b159de24b7c2fa8b1515fa13442678acd1f222bba174c4e309c204bc06082e89de349342498ef121c549362fa895b033a23aa395c72b21c617ec2fa8a631f962bf2531c22b14c51cae2fa8b148a37146c3958648a43b104c8f8cf3923b33d9480050e38bea17cc58c50a994ee29ec5398f9d14dd422603280630aba18ea2a9c5530b61087610e83dc98e331c42a2506b9c7e1d745d35021830e31e27cfc5e507f9058603d81609d63056c6ad47a781061e9a726c5f90cb92e2e79c80f9089a438a365c2890bd61b2a591c66315f33df43d445b78b6e19223aac5dd25ee39321ffc71507fd1ca6036809c8dcf08d490146d7845e073a368c11b022e1844877466f9bba32c422e8dd2845719bc1158b2f0da2489436888f515d219bc7c78a850c360bd43738a0f01f24a0465a814921111b463378ae911ea08ac5978f8f150a1b4407b80f9141e0a442f982cb038215ec58d86d7174e1ca236bcaf90ea91b4658386d70da12be676f8b0715d21604561925f029241b236bc22b165e1b5c394c58115851b5e3918edf160e38fc57446d195d211342ee822b165e11842318493162612fc56183770af62c6a337cae90bba23d41158b2f1f1e2a142ff861b063a0cdc17a86e7141e0a2407c906b0da21b5c3948b070c86113433e927b0cde13f45c58af90caa2c8c30b9298820f005c02e8106973b3b7c25c46d586561b5256bc3631d0d19be2ff861b05ea1b9c5ce8a0e845708ac47a42ab85561e72323cb230f4a2be2115c22b0c8e16144df4647845615f433785d9066219343ce8ae90f2e3b7c3a585ff1d62393475d8af916262c1c2668f3915ad08ae3238ac304563e7c4df8083099640827cfc22b162619bc2ec86490f3a1d2c2ff8ae91f3e3aea115c66f1652176456186490f3a1b4c3cf8f2b1f1e2a1457493012522283c58d8291045615fc4df422b95861764324879f1e562ba49488b1b0bea1e743a587270d7e1c2c1988eb715ae08ac72684cd15f108ae75b8ad7010614b429a8b230f4a2be4926927b05be03dc16481c1045a08ac2d0856f07b519be2ec8577158615e44df83310c9a1e7c795870b0cde15cc58d8ba515d119be85480830cde14048308b068cdf19bc57451678af226fa855c44f1dfd42a62b98b1aa10348c47938fd4a07315dc5615021981a456403b907b1ab631e46c9817f12c93e7e2bf8eb09f1f1b941728ae8897b0d4c25e4f0b875a4202753c16f24d501d605a8074974f179c81c4ba58bce3a9a5d1c5db1f3d2e3e2f291f08dab401c0e186d496df04a48af49179e623c2c97c4757864a2cbc2c189be8dcf0b8c507456d878610fa27ac6130a490f8e86183e285cb4b14172844b089a2baa172c5ff051a1b9c962861b05ca3e3c1408493174a4082172c6e70bba17fc14684dd204215b427e856b0c921e743cb87270e5e1d2c72a92a1174e245c246846f249a39345d2845f05ce0b9427a84f3075a2e3c5d1875723b1245e2ee86e70c921e5c76f9167258a17fc1468917243a0ca485483471df22dba48bce3b122d40862ee864525d51b9e8109167258a17fc30d828d0dce3e3c140849317491b9e27e86e7091a2e942738ba68dcf23945788ef9068e1b9c5755021a62242ac32285ff051a1774365872d20424c4c2bd895aa157191414685dd0bfe1df43a1930f0d9642ac98893130e5a40842ba895ea62719142ff828d0bba1b2c396902112c54c4614685dd0c8a17fc3be8743261e4b1457b857b15de42ac2ba8af2a61f4b1424688e515ee160455a928d15d51d5e194875688df00f401c846e9f333e647ea530580b200cc018805705f60b0a8fac37723e93e662988f98a3eb103c8fa5303833a3612962d30511ce0bfc9818f8f02b606bc4ab819d25894c162ff91670c2a0a3498286e7261b0d1c33453058bfe177422690f9114d4c0e26791669fdb0a341a58feca5c3162c20985a2a2cf) (ReplayFast.packedGroup 6 0x190c0048fd5201a1e7c3ce87971e561c9c397874b1dbe0dd422f84610c46187c79c837301be04ac29880e308d61aec1c782d121c20442071cf39089611ac81d838f029a1c02004c21d0e5617cc23280090a722c9a004c465043208740e08001051e1cac2f985d7053a112c24685fd0c3e1e1c38e846f0f1e3cac3c48ec309f6190c35e886112c62c9c80490fd033e1aec282837325be038c0dc800924ca134456a400982a2054c0044465851e086410e81c10002123422585f10e5617cc7db84e509a215dc5988465096913962468467050238cc2bb84c08433139428a872b043a0704000848d0e3e1f5c10c85fd0bae4bdc7c18577160113962f98aff160a1cac2eb821d000217f40e0848d0a62139225ac5f312162cfa232c5910f2908664858b3a80031e4410e872b0382187496f84b50f0a1e743a585d707be1f442ff861f0a5a119410c828f0b920004564879f0e2a1b144ab8aff06aa13d4293838903b217d23e8c21d0382187496f84b50f0a1e8433883df12351e46395821d0382187496f8791096b1f4c395821d0382086430e92df096a17fc2988fa7245912d600087d1043a070430e83df04320a3c2f985d71642258c2ff8b051e7212d43a183890e963e9427a40018002134c14747d18be62b5230ec28f099e00022fac59901364842000caeb0fa21cac7ea87971dbe1e7414781c1043a0a742eb800125be4b1c30e45bd98c233ec0c18d748a07251c53a4219843217d44ec828f0382087439585f309a616f43c289c30f2e17fc76f850313a1270e26783df25be134c3c284650f3a1e843a586710aee3aec27084c10a5a102c71985b108ee3a8427a8e2b18f20fdc4f845f5851e172410c81c1043a17d476589c3099e134c1ef89cf05ca15dc85449cf838216f43c287971dbe28dc79c8a30938728d42e4821d051e070476582e514e9086610c81c1051e08742e489c313e6295476582e5153d270e10e81c113c2270c1728a3e93870a3c26981c1043a17cc2eb85c91d9614fc54792c71549251e1728a34923724fc89a84e28f231e143cb8edf0f3a0a742eb80019e720002349c19d11cd105620a8a568a7f299c1728aaa84330704147821d0be6172410c853e8cbb133c57b45bd83820a3c10e85f30b9214fe4f28ecb15060b94521441585ca2a8210cc2190e5608740e08539082a14fc96f87910f0914fe14784cf15d5105610c828f082a1344564441584320874395853903824b7c3c2879d0e963aec2ff8a368433175c395821d0a723f543cf8f2b0a0a1d6431f84fb053a14fc2c583cf1d6a168c3b6821903e2105473685bc8a7f0a3c10e81c10a7e4b7c30ec4d1099e2b1a29fc72b03823f543cf87590f3a087429c829d0bae4b8400045039e72273a20ec6450d250dd61ba853f0a050006249844d0e4e117c1ba84611f3a3f548918f7d0f2e04a43a78edf1ec640ec06092a501ba03ec3488703083a14e400041c194660704539865d0bae0a344a9834b123618747dd491b8296238a3c8ceb325c11e0e227815309751c962688ac48e1b3bbc7a0469382a60f3c5a986e90e8a41042e284ba838307045718adb0cba1cac4718953029a3fcc2bb8ab2838317cc5738693043a163439585390be2175c7ea891b1d6a1e7c1308f2b135e48c49348335038208f43c19097240e0b0a349c9d7051e17247654625a5da1d122fdc58b0e1912d604d8b151e71107e20f8ba482ef1aac0bb419f889a3dc43c787890f223cac3ac8ec30e4a19c42818505096a12dc23084e109c60dd42b380dd0832067c2d280fb03e23f922dec1f1043206dc0e244658bf63e62147c28f043a0ba61158a448003124c3c2879d0e4e11943d086710e961e7c7958ebb0a0648c431285bd0bfe0dd40f9846105d20004349490b8be6242c5604943813630aa48dc5390b1a099475a490b851e2b0c55b8ab30bae242c26992c71561242e559821d1f8e2ad2468c359148d1f6e1ac8a368faf0ddc3c28fbf1fb91f462f98af68e374a4479387848e1b14e494443df89264b7a173cf2b17490a3e38685f312c61f441ef871b0f523b0c81d821d0f563ce4397870d05ce4b7c2f9814d0fae242c266891a80130a3c00447d78fa20f7c38d87a91d8640ec2f9870d029a23423e9c5f314851f46386871f8be62c1238dc70d0be6258c8028a428e1b1cac96a83df043a17e47e58a37200a255a30ec32911c50f7e2f98ae70c3a254a173c2e707be187432ec5f315cd187610e85f90bae40ac1ac8a3287bf0b9c10e85f9053a175c24983df0c3a1e148918fcf0f3a0674393874b08ca3aec31187c514c5187626e85f31e8a1c322b4c5f90cbe42547c143df85ce17cc10e8493200a1ea433687850f5e19c47a184e285cf1c7c10e872b0be6175c49f85f91292258c4a987d70fb61e14249912320563f3c270879f0f3a1e5c1a380c10e9638dc9338ebb1f06188c30e865d205e24b429f854105ce15a42ca83df0e351c7e10e86e50be6251c10e86e50e3e1e1487b88ac8e3f087414e85d70f4219c43ce874b0bf2250c3e887d309263aec5318622843b17c44b0821d258a067426e85f30e1b06bc2628d92883f1c348fa4305869e0c1210ec5f113862cb410e841e8a8b0c9c7e1441fa49a17c457289bb12c22cdc581421d8b0a08721eecdc918c6091c6dd421d8be22b94395924d043a1e7c7ea421d8be2)))) (q (q (ReplayFast.packedGroup 6 0x1b8a156c87d0fd90aae3fb857f10ae0aac2c2883e85572094018803506ee1f0c07c8cc2833f38e47938e42804b06d4402885f0bb21c6c012819f102e1b944188fd10ff638e419681c305c60a24155419f833e06d4402885f0bf23f2c40d419f8e36201402b805500b2016c0cf8701033e3f44402871b0662217c0da86e50f7d067e0da8641100a217c2fc802509f61b942ec8f410f3a0b4c0cf877d089a0ab47e88834855b201442f81b50bf2009427d86410e360ab43fb419f90be0b7c0128805036a3d043ce87270f3e3cac32085f90e3613ec15685d90b8a0a1c167819f242e200c2bb910f0ff10b4e42f8025100a06d47a0879d0e9619042fc871b09f60ab42ec862305a61df414382f9033e3f2c3fe42f980ae016417d42d380ae00c401a805908b2115c17d8cb2855b38e419682e305124b22012c71b036a201442f85d90bf2190402b803500b217d43ce874b004a0be41698875103a1ffc171832d055a188a169c0250bea1e5c71b81b510be11f42b9857d092a1fdc2fa879d0e9606d4402885f0bb217e41698fdd0c450b4e402871b065a016402b802505f217d43cf870b0f3a0b4c0da885f0bb217e43208035091a0ab440f8819104220443d288151d6e1ef2156c6d305c60a2488882ad08ba2e5a24ac65f10f511f62fa879d0e96201442f85d9036a17e429686211fba1fdc012c5f50f3a1d2c3cf8759100a1c6c0da885f0bb217e4019803500b2016c14e80011fa2199428985730afa14b42b086210c3e0b7c244819f0ba2174c0128831107220b424685890b4620cc2088f11105d009609980250dca205c3d98821092a16242d2826708f9199643a881d05ca20da2fac80510be17642fa42d3900a217c2ec8fd7100a217c2ec82d30beb193418e9305100a217c2ec871b0c9a015c02a805900b61c02169c1b5100a217c38d85f90c821e7416985f510ad0b4e3ce874b0f3e1d940da880510be3b3c2ec85f90c421994169880e8beb13f401980350a5a14d428985730002208443d8803065a17d238dc7ed0af22174412880510be16142bf88570e3620fa402c863100a22362c187ec900b218c7f2880510fb070c02b8055006200cc02c805b0be21f0c07c8ca8900b13ec0da8ff310fa20142f39305066e0c7441d8213111a113441186051cb13fce7f993050fed3fce7f987f7066e20a27f9c1b50dca203a7f2c57b10ad3f76171880e9b4f0ddc0e18da69fa30a440a84fad83864202788c057001a0e547d648918a6a22426aec4fb1e2131066ae82a91add08ae68e8c4119bd06d611581b510cd3f3e226828d1ccf054c3e4c807096d1ed62f192c6836b015c02a805900b617c402b8055001a002c42787b5036a1f0c0ac87c90fab130c3e5c58109891f2642887c9033a1f623e4c031005e399a3dac60d1e7e133c268834706b61f543da87cb0f921efc3de929f25ba043c23687428fab1f5481d87430fb2212c414880f25ba043c23647d5829e05343ea4e6799464abc6924c8b9b0e4a54651463d8c7a36425dec3371e6d22965de8c9b02ca322a115c85f0456209441482e5101d209602b805500b2016c2f8422b8456419c115835b00ae015402c805b1df2399c12f800d20e108ae412822b11493f1e19a8f369f87178c3284fbf86ee390a003c501000e3c2a1dac3b525f53ede013803722813e9e8438fa58002465a7ccc17d024644f27c2c4eb1cd53e0e27881ae9ec70d9c1c640039e121a3c0018086955704ec5554f4387463b9259bc0c9166d3cbe0b291aa9da3058c06e915e9d770ebc20d8f01092d3ace01e83a51e393aa607091449d2b083c7404e6d89e22d4a726c3a5240936ee0668dba9b9317847684dbb89de3d3a6d0c4ed21f533ee0208045090d33d61f484ca98c705041e184b098b704f40d64bf587d248325a9c13d1eb12cee06a9148966f09547cd4b1582861d9a557c143173d2aae23d811a95431694759864c94c7031c8f54987861a0d0245dd2b3130e22ea52ac1531ff91946109865093e7080c0f149f193e20cbc1908aae93e324ac19188dc93c3019403382f293a30f4c1c249cf8bc2479c7ea49c388d21cea4a3c2b918d9246e1748b2c921706744b2484980b2015413d4847833a23d23ebc02b03e63c723e9c3c720490126030805f0ab9000e00180488fa30a941538da08f7346543cac3c30889089e10882268f23127c828478f879a0f3c5584787a5be2c3a395c4b71d2a194a38fc9db04ca26ca38ecd931c66137c7174701865a0cc43dc46c58aaa155c03446bd9d361d1230ec5951c99010e30980428c07152c95445f585120b8c88840098bde152400445f38b0a132a2f8c847109201a2282c04523a5093e16e9237049d13966fb8cbb08ba380a25ac321097911be1e684b8849b164c126446b86621932173c2e70f590876303821c88cb112c30185c687c711347e84305842a0c121ddc34d224909361a48f3103b63cbc126438f8002430c0ef820105890dd610481d086e72fd40b28d7085a334040c18c648533316c0c18cf4851f3b2c13e421d8b223aa210cc5eb01f20aba0e6c10922860a620e0c74720b506e619a9269052207348a78f84833f00040198031059105460008059006600c402b923a81c7000416282bf0595037e29583bb0a4d002630984f507c6149a000c29d0bae1cac10e8001038217f4225848d0432) (q (ReplayFast.packedGroup 6 0x14660a0850da2b6143430884aa8a1b0504868447d86860d1418782c980020b22232c139022e046c24290ee88b311142bb843e822705f4089438da126231204fc68d0df2027c002838c87f70d9c1d0837c86af009c058866a869317f42c5838b0a6a0c0628c876307f10be600585cf0c6a47bc1078fd285b317642f18b5c84ff02e4797426787520ec470a424d82823e9a122c44f2235090e3a58f130bfe0b8c90982d90a5a49da120c249048e36fa10acc57189e091463440818102099c116415d997a05bc5fd415180020cd416240a982ca05fc744405b87560de202cc0b501762eca02bc1390da2000417940558ede426400086d0806b04b406084df02e244ca019c127022500c6005806902ba083431b402f8016035c72e815d0c6d00960b4850c801f178c7c09240801b40047b292648017002c05480250fe220a4006800f05f1003640785f1001a00c401982c3063a1c34798400f8016187a006c00b015200040128055005e003c019803500b200343f788370afa144c2bf857303be203441687e904fe20e41328057107615243df8a7d0106076c5f440578016009400687ef006a02a441b857f0fd200cc2b9883904ca163400085130a5a17c42ec8eb4801b00342bf8856801b1fb42f8832702a217c41938465004a003c02c81df042a1dcc02b805b06923cc477987a30c9a1764006889480b720742b9882080af02a4000835700ae015402c805b0b36163413285a50cca14b444d889524fa151210ac5f11c8a19b4798864d0bb2208a0a8c0a900160004019803510ae144c2b98549042a2172006c033006a02a400085130a5a15cc2f885b90bb20c0459286e90a921d94410864b113d002e1ab88670482015c00681170152015400080310066394c0d5800b004a0294148815100b2003c0ef8335005e1fc43f687c3101e1f64132885d1e66116442d808303b62eac5ec8183178909060548025000200c40198e53066a212402b8055001602940d5824109a21fc43e187d91086026c61e8031005e2eb40b78c10848302a402a8057000200c40198e530356009419a88490fe21f0c40787d910a20d540ce8d67061a1b8a0f0c211064a08a43398f3081530934012800f00b211f42fa80a903c214b412088a310de15f444c852f0e022282120c0a9107e16143f680250fe21fdc2be87a5244e215a0f0c47d10ba119405487f7049a1634431883f0bca16143f6832d04ca2a82054c71b108611943d285f10fee18fc2f28649082216641e5805500b611f438d83d3088217d400580250152003c02c879f0f2e1c543ac85a70b4614b412183fb170e0e2476484f50482078462642438822009400780590486091c76481df17211c6e1ab871b10cd1e9623e885c8e37134c3fb85f10bca18fc425884f101e113c144860b204d1b960c3818f19b511f623e87f68be30934431447d849a218c2b9885708b215e402b805500b2016c23e85f0855b123c6f6424d804a015402c85750b0609fc3f887ed10ba0994126802f006608966e58bf3044a366a126c24d066e17d401282ad0e3615ec02c805b0dc91c6e2ba885d049a17d419d871b066e0c7410ac0250fe21fb413282148efb05bc0b18bce8e37009400780590e03077c93e46d58b060cf2126c6d50bea009412682ad8c2640c2126c5750559085601287f110b620a4407821504990ab636a82ad063a0094380885f0fe2216c4148917101d1c0641c8b2510420b9443d45458a8a224236ac339055a15ec380885f10ae216c3e187f7101e1fb42ef853105120b8c36a470180b2009400781df055a17d42bd805b0c26149c2ba8562855b0c742fa857b00b217b430685830e023d1c156852d004a1fc442b87f70fda089c42e47018bda17d4306857b00b2016c7a386e58aea1572371c031005e3cd230fc5f5004a0d7479f45f586ae219a2cbd1f51d2e3ce22a2c5390a62227a22cc577107d0d7e2688613099e0e5c7d5435788ca0d5c23284590bea151442e802500aa016414185970cb600bc01986e30fda099430f8bbd1052203c1af923917de365a30fc57b10ae009402a8059050600cc30f87f68dc7160c2fa454590be15143d6875908b217d42bd84650b2e217442b85390b4a099444645458a8a1192332c033006a48d428946218002394a30fc1c31b35116622c857510c517d622c88628b8f03e493d4565882e38ba2a2ced5101d0d5e1ab880e88b3116441244958bc64b9222cc459101d11f60cf87ec88cb00943f8445988b218142f180250fe2213c3fb83570512159222cc459000218142f18025006200cc3f8882906ae41bc72987a9063a444a22cc28d069a18142f18565109d115e1448d5c8777178c7c08e3e85a73f5c3cc42ab8b120d6490c419f86ee067a0dac1c320d5009622b802505560b4c7e38579104a06d4407885d1052218c57c83ba88af160c169c025055620940da87ed101e115c169886308b220a479b831d1d561f6222cc6050a890b4e3f682ab004a2ef441482d3064a1f0a169c0250556203c5de8829051a06d41a6882508ae18143f685c72472119422685890b2a212c169885d1eaa210a22bc5e70bc6215c2bd886285a706d42c78888859f178c1bb9272855b183c2a58f468557209401281b500ae0154019803500b2016c3fb85eb05560ab442b857b0ae617bc289854910c60a1442d8ed3068e) (ReplayFast.packedGroup 6 0x111a5e2c48302392ef601c80290cd61a5c25584670ef12ee63bc9075218d1a1e1d483670d0d07c65dc8dc303e236725dcc1f303ee36625d5cbab177207e40f58db697732eac6d681ef1b892eae0f681fb03ee36c25d1cdb903d6371a04ec1a31e1e0272402c47f10091f5e09787d68ef722940b9877a972f05ac0b68bb8914b2f744524b91944e49ba5c7ccd11a3a060c6194b8b971606340c0818b18392e2e115817f02fa3092513c16502c62f0a3fdc8d3114e054c4734521927228140ce88c485e706bc27581af0b02137430685ed0aea15ec32c85831e7e133c27884ef144e18e431a8143041e06ac5cf907b015e031c8c980490baa45e4179833705720d7412d8521170e38bc96b8d1318f238cc3fd8e2a970f38bc60683d71c41203662c83f71bad08960f981f71b35087e112821f10192d8e2ba88ee96bb0f3c0a9900b0605093e0ed838b049d2be6108863f079e166457c876d0e8a1e7c2dbc5b71dfd2be62e085b522352a8e1de844695431d44453834b11991d4614888d282233dec08846db8bd6417a1ffc3ff089a3df432987a90f2e198c76f904c87ff0d6432987971dbe1d4446642b580020ad216ec0e720e5093e04d859905ba093c36d856f07fd299e07083af1d520f7c3c94a4d81a20ef48d8450f8a1e08cc73d4a27a1de447a511c46901b63c8250cc1450955273e6178d17030633323d3c4110f4d22568438894929b112c305901e8bcf179c2f588c6924b323468e816f17a524766c18cbf02c6352248bc1bd03c504360868d4d02fa060c61c4907829e1f2247dc4df1aa5236606480689147167c45992f31299167e2cf88d9029a2a8a2cfc14b02a62472183c08304260f34946814f04531d143a4870b0d7e3bcc1ed82290b3e0c1a450c2890c0a48ca44fc19d207a05349458748913737e49608e008e3704bc38d4899a10e441a44ad29918da042c30790889123392c81b488d8bda19642c084c291132d0c4c2487f885e10a4034487d8bce17ac51341e184ca078243dc417081e242243ac92511f61044483477f851a084c3bf486f8c1e1572418c14f1061219e8cc919b02bd218e0338063095521860a6817a8a0314041d6909c90bf17ac5c5485d9992421c71943e387c61d0a00cc0ad0156006402f81de90b710448ec485783ee3c7242ad1050e89038e071800100c6081c8cb82c690a30174179484f8a5e401a426c3cd082e1d360a6819d0e9a12e2425c2e30bfe188a101c1df0402080c31b4849a07a2302422c0651fdd210e104820f059120fe50c8a230bd62d8a0aac155034520ee06d91649073009c05d8ee48ffb031c8b841a785aa069c78687fc8f27049c24d8793006520de26989d88d0f46b41eb8686906b2af413289d2906717bc2ea48319f8a16ca417c5f11f923e72414c141235d1d7e10282c48cc317bc31b4309851a053c18445b38b661ebc81b8575105116ce3d7905d105e1e84330875f0b661924535482f8f5e40dc3d08831106620d476e86610b6619244178a66906b1ebc82748338f5e1d7a418c7af0ebe1ebc3d090490f5e3b3c532482f94ae3d5452648298ebe28fa283c4fb05520a8492b8506904f0f3488e864890470f14223451f8a3e39a2410c0970132005c82247f58aee130a3e0c8290f8221323f5c611093e3d5a3e0c82310aa1f0442285e31f8220823e0c7c1065e0ca419887f5104e06e43f5482d8c1a18e2414c861108a160441e884d004e00ac751857b10a9182630487e8904b03a49254823805600b44e7430586520c12410c44d25411a7e0c5812505aa1ff434f8e7c8e2729bc19189fa80ab04e402a46c58c0e0e2c2c883cf089e1c4c1fc400b80161b12282c00b0a0910ce0058432903f002c78b481d801647f240dc00b1cb9114e00584529033002c7a9481780163c92407c00b1e0d1dde00587768f1b002c3c640238016008a034c00b00d1188691086208eb72fc46ec83d71ba118867f4875b01a603542b985b10af2056c91483750c411d6e000875b101e205c30686370c6a13bc73548178eb60d8473b87c2902b15cc0e8475b800239dc18681af0356129c3ad8638901f002c000880f0d8a0bc40a282c71023174431c480f80a206aa406cbfb0442368a0f2c1e51fee080c31d48058b9e172c44b480380160f0c77a47ff9e36063c0c38ce68ffb049408847fb824e11a41fb8eba8ff3053c7324701807a1c021f1c64307c51fde1aa902c815304bc05440038172000a3f8c0e11f31001e0fa80068fdf00f472647ed8bce4b1a3abc3290ead1fa62f192f4835b04dc0d647d98bce4a4a3b0c5910ec1146e2ec851a81f7048407d47c7819646f2228c3a11ec505461488150872711441c9472981621ca23e1c0011fd51efe0008fd8858b000416242cb80020b2a163c001058d1ef609f81410c751ece0008ba2860f191418347a5800242c23d1c63f171d190632091168edf000488047638c864a9a3aec643252d1b5e16086d68e3707dc43f40fb81b603ea166c00105991c3611892028e0303047a1438d871a0cc419789a28dd30ca47f646e38bd641f2182c14b060906ce3ee81b310a519ce6898c790306364a0d9c051009e00fc02081b3198235340ce87c68ccb344c0c48c788c9705fc614461f82fa344a2fac3771c3117262e485cb090d17c671f875d174916e687684088a9315e42a2c5731cf5))) (q (q (ReplayFast.packedGroup 6 0x265614083c30956050450c8d0b132a157430686691f2e13124cac8a70c960a6c4ca85830989342e2c08d0a9abb058c0b88d408efb1df479a4d51850218347fd8e571e9e010c1268d5121da273c2c084c50483332412088a69aa3218c2cd80431cae35642c08d509ab316141424d51850218341268e571e9e131414d8d5d114d34c62628dc49a1716141a24c11817e3042654c16902d62fea5c5c16f17ad030e5c580c2986b30d455c48a58982371200ac0151e8d010e021859b1bde13b427388a50af619642c18d831b2e40a41428dc4914b22946988d0a914b37bc27384ed1ab2010c0b688a51b06365c04c859b0afe40a411c8dc4914b010c6ac8def09da139c30684a7114a05b48d084d11aa215747458d791951229674288a49aa318347428d509af3005c8b54d5d9b8a43d430f46598bda19626acc4ef210934ce0878cd29817315c67881891a6519963328d5a9167095475045659b26381c0b38d5a82db35740b68d788a2722a42b288b28087122469880430282384414084af09a213bc2738fb5078e0efc8978d8b0216041400082c1002e144c76c855d0d8a263c6c88c0b1ab104ee09d8d2719ce062c6c24c0b82ca302a708c043028234c48da859b1a6222d46f784e71b8937be6988280808734c40218db189ce0a0209dc13b1a96061466c413b83023ec2021cd311b2e360c021859b046e0a12021c59b1a6222d414084d109de365c6c1859b1b8a0f1c021813b1b7d22d61e184ed108a12c2457c17f18d51b164558db1116222bc36288b49bdb254c4b183bb12ad34c6698860d04991eee0918c0d0f7631e26e6c1f71dcd37167178de10b4238d26dfc61f1aa1362e11a9254995337842d090f51c69273e65489cf1876060c66c4d319a62139c27684ef09a235447fd861e9aa338bc1258db09a63130c842859b1cae35346988e2e9a9b0f0c2234d3184963fec6984c438baa18dc1598f46985f310c61789cf82fe05f461540c9939e03240bf817d183d032661e818919b500c606480309a6334c430fc61f1b25338667892511a65310e6708c4303123482663c3450f7e0d0a659c44f1ccd2f366598d348c3f187c6ad48a59aa2331c0b18d8a8c9735946b6455d979a04343258d4c853722946c9424b999209066c981631ab50056034919b0aba005414d8832842b090410a824b1b9935fe95883429acb32c40b18d34980b331c60281691aa132b673a8d6c992f33940c78c4697db35fc670818b1a412f6e77790f697772f6c5f68bbb02e632b25edcd6517b605d464b4db993f227fc4fa82e514152fb60b7817117d9025603c80949b6f0fcc00d8fe29a17342c4734d5d9aba2fe40b28d3e9abb059c6ae4d0b91e623c44728f6d11bd322601c8d0a8efb32243be8165177536c64558411115118f647988f111c2239431e88ec9937326c60b4dad91da239c47086c511c9310618683428b7322f413288c28497092c6d742bd8bb20912046c08d057a16e2463c81d058d18f62ec8fa885870b0c620863d118d36a60b7887497c300e45f04c958d6632548e34d8380ce360a6cbc06100ba12ba2b0c3c70ac2360e03184ae979b043466b4bc1a19e11542574b97946628c451b87b5148522967a68c9102ca2f023bdc77b114a2e5c5e68c8699131df46444d679292067453c4d5f91e244ec4624d5d82e62f520b6cbe302da34926a9cce51b06062c692424184820852698c8a9082e22ca047c321065e2a0a046c08d011e476a651c1fb186704bc748487b986621ec6514c33a4da05cc0b88bc090f73a9c5f141259866049243ac59b10ea21ec20988f6993705bc5d9472186a61c8263dcc7b137532664ea8265135932561d683a71c2131066208c9519320a8c64d4d0d82523b425dfc029005a009c5df4c259c460e8470d4be1807a3092092cbe118fa049464c4cef9a1a06040be8cee9a1b34c40c28ccc963f2c7c8b08b1698ff0c442ea4995926a099449649918826105c558498f932a264429a898e84cf0e8c1334c559a1a07cc0fd8da8971f0b543f8422b971e08aa4cac53913292c7e29c8b1e8e03030401c812323aa4712359c0c1034a1acc35a86790e02099a5c5c0bf18a908ae1158b8b185a063c66540c381863152619c12918fd030e0618c328f7701b40c18e89013a1ac413287ba9a2b01b4013867906ae1a0c132808486af0d5c34490b69a1b36740fa8dee983b00e460e4c4198820a941538d5e98bb31740c28c2099ab00dc6144cbf9ada31640c18cf2996735b40be8cf28fff1ffc6358d850306342260ec03718390406014810085db07ec1764c1b99aa06146a34be1825604a40908cdc97631a4434291b691b300fc46c4b8f97162e3c0c3818518350ec61d88e31074e38921d8c3b1074638b25d6cbad187a02c45ed4ba997622f8405e80b717512f865f080b118852ec605c80c101662ec2654cd27189206246734c8198e6060c6864c7f825e048c63f4c55a14e428c62a4205840a082c1644bad817202cc5d6478b84261e2a63dc26513c5304e63f8c990306304a626cd531b1a05f46864bef82522fba61ac411159530ce05a8c42808715840218068985f30d40c18cd2984f04a40d14c25806e309a608c0b501762ea208ac0db02292fc668a818318f52fbe096812119c52fa6091813119012f764da826513b92f6612b90c285db0ecc1764bcf81a2) (ReplayFast.packedGroup 6 0x119420286c4811b11cc62140498c220934239808d0092184405480f3132a43cc69840a98092023423b847b094612846dd8125199237c47178de11c56344c6c98b1f21da07dc1d1810d1779023605480490c220584452862d011a0e4c2398395a06a056a1c9cde11be207dc664812b181a0fd46ad82411bc202ec717847708f638ac689803d074634548c88c790dc2364a046c0a9011905861c985ed00921844239847708120e54864903502c10e561c9804908ee102437085ed1d0611ec2c1857b0c223c64054824b072a0cdc185910d0d3d0e56269848906d62a843e543938c2217b402480a908f6136474182f30cd20c2c0ad8dbe85a346741a242b58c023b02054c58100920fcc3088585198e0d142e982b50591012602484a10b3602a4000834505a216145e742d1809202a4000834509463d642cd831d037a080e2c2843c815312842cd90db0092128c7ac859b063a06f4054843c837b134c9658d931e8a238c47a88a707fe239a054c61109463d642cd8795037a0f4c054903508ea0b420dec3d302b602a2024c6110942166c2bd85811e3217b495c8bcf088e10f40248393009e032c1ca852b1d062e2c0de830b04ba080a5c5c36b02b601f440e46c589ea1b12168c4f51b264b2c1684b1f817e03046ec4a27807a3222340ccc5144e353a054c4f51ab6364c6648c791be230348db86810151289e0b48c02932b43cc78c479581961e524c8c3c70c4e12ba34fccc91be237846898e0f1ab636ac06e82a70d3d263e05e8bb0916b15ec2c092b8915b02cc05f8c5691570c441b04863932230d2151ccbb196a0a8c65347cb91ea23a43e588908ee31dc42d347cb91be105c47447c9982e2ecc0b48c388f77032c7cd47819b2630340b28d5a8dab44e487246c59b260b461688de082bb05746bd46b3963e38d2284cd1b144e2e2c649436b8daa0d0215ac2b506d61422330c44d0f9114268ab90bf0cc113d66088bac86e305cc0b88bc285a31eec68942c3875a0e9c70b426788222382120cd5b199205a4606408d8b3610f40d78240808702348cf8042834f0c9419489bc81870b446bd408d808602340618d97034e16148f041a7834e010c061859b011a360c8148d970afe02520d3c08d1b62099c2768043018602342cd815b1b8a1b9c82a8bc08187010c061808d034e0a04268815b1f120c3482a41a78086030c13384d1245213d2061c0c3011a010c2cd826709a213b42738ebf07e6468c1df81a70a123eca0d3c26700863afc27680c309ce0fcc8ab826709a2010c27680c309ce0fcc1b883bf02b6137404682c321a6166c2bd8db7095e056408f814701b2069c1ad8bc11b89069e5d484890ffe22ac7a88df11b26069c689463d963e14165f88d948187030c0ad8042858713bc7fa41e799e606146e740c384ce139c27784d109ba166c04688b50086434c9148ebf23460b0c186835b243621ec7c481e70a0a15ec912855905ea1e045e08125177e2eac0614505891218f2161c267008648a427384ef09a2434c77c84f509121ffc16144f59df23ddc7bc8f8900be312a161d2cb0d890a163338c7e84cf0a04046c043011a056a061cbe1018632b414286b2811b010c13380790c1a02343189244850b32b45f88cbf0b4222e2046c04304ce01e4306808d0c5a4912046c2850b023cf404684d10086139c86992291d7e468c27a81e70a090a16133860d00860a1431682c28a0b2e5c6f88d1305ae3702161c07924890a16021808d09da139c13390b9019e3712133c04302b6023427384ed00863afc13383f30afa455a133c2670c663cf4318808d008613bc273828524521834101927d09a221ec7c484a709da434c244859b0d8a371410587ff062209f41198e72850b010c141c30d1e7d099e04684ef0086434c09284e709da134426e860d0912166c14185ef0c5a265443d815b24523afc79e91a322ae3e247d58bbf17522f846e2827d046631541618dad04ce3c72141cf3f0c1a010c1428636811b0a0c2cd808d0786436a141c04305063cf40ad42838b36023472b8d4d0786286443180430506056c3068669215a0c342c084c5245221ec0ef88c318f237841238dc0811b1834334808d0c5a010c142d0c902b60c4482b90f2849f05bc5f941d586aa093a046c2850f96395c431828503aa010c26a85050bde02348f045058c1a18dc4c781471e7a141436f8408850b010c45681d5835e18340218c250cd23fa42c084c51cae218c021859b07e616142be83bf07060a14255802124ea32b40a387a503aa3d14290838d1e75309672b88630c1a010c26a8c25098217b478c898f028e3cf42828f9b081130962cd8dc502b63cf414149959e7e3fa4021498f8c6e051c28284092192058245ccc811b1922b672b90b88483364c6068e2f1b523322021c2410086199c12646b38d66471c64a8c248ac335d467382d71ac5010e4ca82410282139c27684ef09a2010c79f8561216a488c1f94561a25e08ac2cd8ef90ac215f44c78e34848322b44ca84e709de13447fd90b5139e0902456cffb1a1522ae45c88b1115a22ac2f18f39089a3bf2685c9950086139c2c084d109de0a6c30f88b9116222b43da88aa932b010c6a883eb0b36395c43180431ab20a046a883c3095605042cd8e570f2a10148b480431432342c4ca8f3d0b0a16041a14d0b8ef61604262855d114d)) (q (ReplayFast.packedGroup 6 0xa1e0fa850084ef11543b34273962226d419888e884e329fc0a78b0084df326c62342618196116211bc18d031e335a11ac3a7075a384a117cccf1862060c68c420d8a9a14920afc15f1aa506ce0d98185030631a20d9cd07030e30a20afc15f030a05f46a4415f99ae060468340a39856091c6754091878647ea029c3c7078616c2011c5f90bbe4014171900e802b005401792ef004500c6660822a8047005442984a10946008c0188053006215d401880150046128c25084c5052a004400987cd02be02440829129053500c61b78015806215d400a405384c20b4200ac4c5002a00c401184a3094246741a281b304c100c600a8031066e00bc0514031802a008c2518611005e12240188235045e0cd412684c522521d9c42e8df11b564b2c15388c880630b4400ac0150aea014c30880150cd2008c018827106b900c60298611002a19a401184a31d1e11ec26988b3068e128418e833f00023a0c1ae828704e609d40348867105600c444087e114aa21ca018c9cf0fce3f0c3e7401580a609dc2f68611005e008c31884a3094200c417984d30912056c106833b046e08ac15a825108e611dc137826d0a56005215ac35d045508362f680230c2209f419e866908ee3a0c12882b31e3208342bd87d284ef008c308802f049a44a41a1902f046a13140ad8d250536169a029c0530aea014c01184a309420c7413b834304e209842b9886510561fcc1a88858852b09841a14277859e014a130c27704f201a2011c611063a0ad41308023052a19a42698f3d06160c34239847b1d0643cc2f685b10aee43ec7b384c10aba262c4c0851312f50dbe0178b0c84c30ad4308802304c217b4334830b1d0508de11b897c84c3008c15a8611063a0a54334857309a63cf4185830d08e611ec8ce90f30b6215dc2bc90fb1ece13042b692b90aba017c0eb826112fe24dc497897915f225c2130c261130624c449d8da712d50986289826112e90a56011802f233a028e18e867a80470ad4308831d0046134c2f680a30cd20d1c741828714e6254c56d8b5d1589028e0118575056a008c30885ed005e3a0c1438a7f16020c744af930d0cc1008e15a802f0146008c57140a3856a0ffc011c4770c0611cc2b986110cd2128c2bb857925720cfc1b780011d060d74159829505263d6c31b89f30046002c051825a87ff00bc18e8a7f12be2c9c5808153089a1caa15ac5690dc20ad42ba8adb063a2b9c2cb8ac51eaa15dc57086d515650ad62b485750ad21b8415a831d12ae2c1432987971c6e401451b42b58ad21b8418e877907fe1dfc3728f550aee2c8415a8ac08eff3ce43a387af2046290a3bcc5770ef11b86574831d0aea1b823bccded129d1b9656a83ff12a11b865978b07077640e22cbcadb0b2e2b9a15ac58f05691b567578eea8c5b0bbc03442cf863a0d0c597857f16363d045748b2f11ea2c1c16790388b2f3b14728864c80a700bc0298b288ad315a42cb802f063a18b419b867b95c62c044778b0d12be0954504462d805e014a2d3c8b711b6054c48f405395c629fc58088ef147e0d340294597805e13140d78b0d0b0f40bc6c94569805e2ca2289c3bb092a259a130c96f0b2e264a12ac0f9113d08de45b893d12e6217c4c24053889a20c2024d07b181900be11b84d304aa00bc024859b091244a4130851300a615ec11a833b0b0a4ae48438b872596240c47e85691201144e11b804904aa00bc2508611094617b40188477081108de024859b0a2608dc02945138092144c6c5825508f21364894824d04c211dc23d8473005e128425185ed00623a0c1ca88b5053621d4334836f185e0c2c3db8b8a8a27160412a42618cae0952018c03f006109560248473046e01242cd83450686014c30887be80a7156c8ca8eed096500be2cd804904aa098411b923f00a60f0c36a802f096509862c1855a84ab11ec2cd8049078619ec205831d04aa134c87d85130ffe098424485a712c500be30884a3005d09566d0859b00920f0c33d80d70c5a3b342058261091209542698347063a13147f480f30b0d095612a91808b0f161c370899f1122262a370d1f30c9d1b562f684b28b4f193c3cf87a10eb219c42d384e10b1226322c3c5890b0e265a362c6c50daa062c0c68c2a8dab30ec0c78cd88d8b31ac68481891a951a9632a84c487230d9c1d08390849f093c65840498092195c262466182a6198204fc779013e1a721bdc53d06f5044e07081128afb04d49654513880a1e52024c47b0091111e0769072837b2c3c96f8adc8093012422381bd0282483c6e241bd888e012418e857d0d4a06bc8ca8e2f0a2642e496581bd10e9144e125861f0a251a9622380490d8915f602484470d8a166c698857d0d491b162cd857b0d4a3712223c0490786456c02486c5078606bc2cd831d232a1ee422383eb03791b161e1859b232a1604223469f9c1e344c0c78c788c6318548c7462d83fe3af228ec34b0efd044e0918112800705bc00144758c0e14721c9c0cd0da904560908114860304a45f442218b9e09320b0c6110f2100be1e1802e824b1644180410d97ae088469540f398f2364c0bf8d5a8153358c675818318a1023662986e5183e061461e4049809218cc6e2859b0942436c2cd80a909a6435402486310c66184404640a9809218c430880a905722092054c04909463d6496584d90c62) (ReplayFast.packedGroup 6 0x208616984c5049513d627a86e78b02130c169833b0dcd13d626284f48f97121423f87be89eb0cec169831d04961e0427a86e79042092a27ac5770f950b4e27a82d309a63fa44c942d38682262426282d28be71c744ac44f586822624373919f098a06f41a88e3285a71b9c09a919f0676310427a8577037a0b4c856871c89eb0cec37390c100ba47848cf8341056e0ae40de871d09ea2112169c7ff05a625842ec896289eb0d04000829d215a26042d685a9007613d42f94989866e056a373c6e70682056c19b84c48dcf26247f4833b068200041a18291259601dc373915923c249242bb825d1bc21edc4ca871c93131de496547cb826a01dc26c8525139e262438e87cb081120864108780941b101421e45f3981a37c471985f31c69265674190de93033a0c63145f3804e0bb219dc1af06760d042f983351302265c09a90ed139e364c5068d5a9303056c125433b86820cec26245f386820cec2f984c5132917ce1a0833502b50d061a089810be6294c2c18a5886830d0452c83390be6227c52c8657035e2604125476d8eda2e8a52cca590be60fc455046618cc2061c0c08c3a9543131c52cc5f3035e260487682f504961c244e782e31be126062f98779098a29644c04a678af215dc8ac43eb87d601ca169c1af0ffe257c4b1896112ca17e41694a658e3a06f252cc5f304760d124c4c989161d292e64281831831262e18680d08be706bc4c585f3104526560d787808be717cc0d7898b0cae1e022f9c1af13160d142f9878085c724e44b082e3127d0dce1b98d36845f08bc4ca8c3f031233724cac17f02fa30824c5c98b035e26524c5ca4b0cae262a52acb4312bd292e262898a931b140c703498b835e292a4c4c9891316461c4c64a4ba2864b2a1a0c34114960cf40ad8a53835e227c1b84a4b86820cf452543418b060d0236ac6d51aad292e0d7815b104528366b389f3829e255a1a0c15b068206bc262856493e306bc28443418b060d024c0c1af228603423dcc2991add0dc63dc837113023292083c0ad020e02aa2afc55f0b6126f66ff83af1c05265e073928e805f00bc021499389aa47dc26c48239326208a1f1c4fb07c505ee07c832b02f525e64bc891a932b450c0ba499393264c1c693499382ce05cc5eb493d927a27ea4c2cb2b141a0b8c5214983a3fe05d21b8cd5d02d6349a0bac15d06e22f940ba8ca49303059c649497d9992356c0b58e06893718448f7848686030c0424d497b98f62c92498cbf9126234fa4bcc5f925011de62c1858122b1126e5f78779024e31f220dc3af08363c0424d4037807200dc61149759aee34ec0b18cb892e728141908a7892d7137c533496792ce059c0b88c8e92cf34840b58c9e8a7f14fc5b4479195020b8c516472b8e561e4249ecabf05c628ba24dc3af093524c60b48cba90a3017c428492f90ce1d0a42cc8591e71241e2278906924b3bac58e491996b20b9452c484b891e212a487c6490a5a175c31a43e387c63ce2121c24315e123ee38f8b00811f023c4fc83291419236e0b18c1688af182c22b92e690bb217455b48c9889e113456c48c793fe2b941718a3290bb26cc501885d15b522de5648411156d22d613289d6914b025c0838098913f227c737805d0215227e00b8108912335cc9418cb482df32d46b9816f17ed220639387d890eb280c51b82e31605219e305845690cb17945054863866226ca429ca53169e0b945b847d3946e214c56d42298426053c3e983cd010608a242fc26513b121767308afc90b31d1c3d7861c90a70b94581483196960b945254307864a0c1a415cac513fa26b45588e611599208e6bd8bfb02ca350220acb73082a2d523f9c0010fe515466068e0702ea33220eec1dd0aa23a4a3f9c2d10c711fc62f185d915351f9e2f185e513fd090e14482428f47182c3d1456b8bca0cbc32687a30f2e15ac94242f78bca3e2a05bc0b705ee4292092c38b02491f4e227930a8f9f178c2f08b608f9b15dc04c47cb828245323dcccbd1af6058c6a047b797ba2c323d9cd611ad9194e19486528f2b2e4449240d181a2381a1abc03706ad1e464318b0c8eff0fc411d80988ef30c045f78ca08edb07b40fb8db28e57218c84746e58002225a0c6c18d193918de032805d088908de31b8bec8317062c6348d07031235220c5c2371872062c614418d981e063464346318c62348c6c0818b19c51b863e19275118d1b5647d8d268c5b18b46c0862d1a46063462245af81ae16bc411467b8c5e18a42ea46619a4e31240c68d848c6f18dc0c0817d1a0518de6a2818519a518c66828c1a8c5b18b46a3817f18cd18b60c08187186d180e29c87b2836706cc64b92c28b4f18ec31c85ef2215165e8f48408870b0e1c1c2806722e915b624589188a9b153448a456987660e9c713454d891e243a292c3eb2419144e06087f0813f11a404f45039b2605cc60640d19b2605c4664407381a242e2038c07300e21db2176c13305d9025606880948a03178c2f085e5142d128e4f888ca89430b945324459936e0ddc4d5444399ca36242348d8e87ff1624221435186a22b642498af486df280c7a489fa86bb2bd42818ad886a3123c2458ae4867f0d84707430b865e2812168c2f10c590b3e1c688f3137a0cac50641a7859e069c4d4833115050b3e46988bd064e23ca15ac5cb0b9e18d214ac00b0c69))))) (q (q (q (ReplayFast.packedGroup 6 0x406c51f47a3879a0cec25c87a30e8e1ebc2c48e5f0b061e96516830713491e8e539901b14651d5e47a84bf158625945748b07150a1d5c95f87491de63fb452247798ef211c425f87a311be229c47788e711c6162471f87470f5e24223d1c77911e91d4e19b90e70ea51e6686087c28cbf1d1c3d79005147e197c520477988e2195c3bc47538af61d4a3bcc57b0b0625140e683710ef205d23bec95b125a398449c44599346116436d47538f4a41b238cc58906ee1d4a374c98306e116fe2df903a8dbb257449f81db12690ffe1ff8a368cc7043c521465391be233445388e311c223ac304d0231d324ab22cac0cb1eed000e001873688e313a4062446b829a2002062c0c511ce0314479846b018a134447187b511c111ae06288f309920314235847111c513f676388e088e315dc9358f7d0f5211c42ca8a590cc511c626688e488d7031447a42bd918238e446541c189fa1b743fb40c5857a2c140e082bd018a133c56d847112ae28dc23580c888e30af44ab82bd146e070415e80c5099e3cfc1a38adb0bc622242358a9d02960a347dd446b8e3229da064c8531539031615e8b05057a255c26481c1057a031451b84cf15b6178c5758b0320c63f3439640c5946e134456485771e7a18342678adb16862bac225846b15fe3be40048afd09f61e8c50180010f7e18d431c82850a9e2014533926915f20b4438f80c9018a1df2235c10f0896162c1c5860707ff076c4ed42bd857a258c15e81c109a2254c2f192c712a10d762bb895e857b070415e835d029a134426789ad0e861cbc57b8b2b15ce418c521435d89a205344d687490d5a1d0c267860d06ba3cf479f834715ee290c4648a83021e182c23690f886bb053457b89e514862b5404d83551d390af60e0846b099e0af40a6835d07fe39c215ec4cf029a11c440087430da60af457a8a3515b24c048328a01136200049349267050b416414242bd8f6a0af4572447189a22b1c0a68e710e861cbc5188ad320c62b12235c1c1099211ac0ad84cf09a205343048ef9068e11c440087491de61ba4227814d10021d2435687430e5e0f3c3fc8a2d14e606545908495026a259a238c471158d18262678609029a20043a48ef3099e1ba43068f3f068e053440087470f420f3c3cc87f914f918262688471168e29245a08609151511c60a68e710e8e1e84562865314e111ae79e84cf09a218340a6846b10021d1438a8471013644241c487db243614ac914801918751f6e267860d029a200446487470f422b8440087450e2a40043a387a10e921ab43a1872f0f321f6c51e4471829a20043a387a10e863cf43f88ef9068e23244ec847113991fc679e860d029a20043a387a113be2b843ccc90f0ec111ae3cc8f3d13aa18342358ac70fe205342278e710e861d1c3d08a3108e31cbc79e860d021e182c23684710c9a0e2418e90e7243511ae4ea87f108d62b1a3f8c355146111ae0a68e710e8a1d0c3a387650f4228c4808810f08da11ac56789fd220626623edc35503290ffe3a387a10fe107063ed8b0503821f6c4b141c18fb6218c1ff814d099a07044d6c80120762d124cccacd037226b2444c32914ed1f6e1ff84cd10c61f6c44489568fb7132443187db0f3125c60768486928b0a4418c90e70f492506519902315891f6e2e287db206e1ea433686490bc62b6a444cec712e240544a04863965e2c1c4b2814d1de22ba23ccc577168517160a68ee287ff13242bb84c90b0a17144a28b05165e258c2c4814d07fe2d5452b860525a517162e28b0710c61e6444445c59332295477185c524d605344a9499992ca05344cc87971dbe40ec7388b5693331e1457449459686266238cc34b25f917162c487190b8a05344a245c58b121c643028fcb029a25da2c9d1a1144514fe29f8b248383070452141d58b260e2c0ea810f03b617143034b33830e33da4f9c33b13e62522594c8f111a63e3c4664b27899a2542511ca2304551ba653a86e914692c86087819519a5041e09a8107139d248e0a68f691001237607390709177398c37444a393ee076c51042f79256240c49188cb11ba128c45d82f6963f3b2c46148b7946e22dc6998aea95f309f4934827695433f6c3ff47998c9e2a843cb8e370f324aec30289448fe3193c3f8864895c319242f18ad895830b944664097a4aa025a550c64f0f2e38dc95d9005146922d645a89ae90bf217c4d847f186521fc2533c629057d025e04b8faf0131296645383591199242672f88cc8b2b16242ca890890231734408423984724952529c35314e5288e08d929b02391cc631784648cc30d1c3304229864a08a2048c4ed0121141e2f48506813b02cc04e428780560a1a303c6070e610be62e582f8932b0e94511492992020ddc49449939666372459a4007800e19d2328c34111890c9e1938650924f244c493837711fd005624f80149313120c08d47218e42229a4bfc8e711da229c472876111c125865af8b4516ca2d543b0897e8413082416240078d721bdc0034821a29e18e2292c52514ce0b4c2bb857509961592118c23122291fd6009805102091b9e743815a8a4b1fd429245f38af22052292c2d3131913d60a78a7285a706bc37382d2867705340a58a7685a70cec169807712c10b4e4b084c506760b4c4108135139e35fc19d84f51042199c12685250be5258616984c50f01) (q (ReplayFast.packedGroup 6 0x1ea4302835905123c4c76181b105b606244004117889a38fc3a2870b23f20ddc89f895b0b7e28ea04acac912ae2b6c57e8609146d015e2668037093e18440058f2d0b9633ec0b087eb099e025c27c840b00ae2dec5b68b7f0c062d3202bcae9160e15e425f4037899e15dc561849f0c22002c79685cb19f600042eb85cd0c7605843f584cf0aee00dc26682f70b6210e421d809700ae121c4a7809506c602ac3ff40958b6215e408b8e8103ba3ccc04a85952142057a04ac25d139e3f6c04a887b11520b3c92941dd8f16006c01080a720fd045e10081dd04b61e2c00d87c680af04e402b8989022e3e548d3820d002e07c405382e706350bde01b85ad0016127c0b08577099213e201bc49f00163cb431d803700022c520f8c1f116fa2cf459f8b3912de2844543844d0c02163c7d041f18e2607c41a98ab683e325a45298992806f002c27885b08017002c2bb8ab70aea00dc005854b0aee13340f88b3f167225bc5988601089a234485941f18aee133400587eb156607c447e87ed11ed07c64a7906502db15e44d540378aee133c561800b8aea002a018c4eb012d002e01887eb093e15dc264800b0b5213e42648555070e00dc0668b8680b3140432640378c221fcc76b400b8aee132424f84cd0fd615541c380310f82184423384dd05f2002c0b684f925b616ac01b80cd0af2069c6fb92b51bfd00de2aa85570c3601a43f98e770126047c09b875b0af2016488681a703e200dc70189bd0e7505b617c849f0062002c0ad8577099213342aa87eb099e1844205843b09e21fcc049816d0ca60bda005c15b0aee13242d4800a80fb069c272400b893e13342a5855500360e6401884f90016050c3ba400b8aaa155c005917b018e01f217cc57709921fac2aa83870062155c24f85a909f20c5c17c813722f62e1a18bc031093e439c26685550a96184422987a7062d0be601885770992127c2d484f9099a15542a5861100360e64243849b0ba60be418983190c4318844284317893e133401885550aae152c267861109f24b6c18b9083101d1e9e75f8159073225c218bc319062e38f4173c25b06c500c62bb87eb0a5a127c3ed84cf0fa601043088045090e1124266854b006221a4436886b0c0242cc1ac88128063127c2bb84cf0fd614b43e980410c22011424384490a9600c41a382e71e3e1d143a38f2b0f5e3b3c43c8ba511250b9e443888b10e60b9c76740318f4e15dc3f5852d0fb6010401f80308fb71f7c3f087e30be21f923d3c49f008201143d3849a8fa721c4441888f0be222723d3c04f1ced1dd609b91ef0ee9031606284f88ec329f454a8a9712961d845444231819e08c2183c10f060d1e960878c2a8f47127c021478b880247b23bec3f104711de60878d0e8e67056c4e740e981d2226235dcf4b21e111c627584e708e10e561ca860d0ce3184426b447388e6010a301cf391d2e4ab22b8c09709f1148e2fc86030a45144e27d85390ae1138e3a386710e6639c427184e10a261aea10ec953043a255a3abc20104b11c96029855e89fb23d427e88e68e43139c04b47078646280a36eca5f16f20b9455445ff8002427a2e3c5e307760d4e32683530f2d14761918a2c833f2adc4d98a03033e2bf225fc3bb1c7e1d1438589bf16360ddc97f906a88b32d6c5528b2505ca296a208c83115190d4e76f8f39156108764ae86dd12a2255410e8f051e7105ee144817a860f17fc825400f82a6178c14583230c9a003c3cb856f207d084623286388383184422987be82f7182c0e0409788e2025c0bd857504220c1c46b891f097e23e448888b102b6233c17289210bda1344416890508ca13a41a943078422255c25f821114ee052c0ad8b010fa6133c2f684d1105a119427488b6842312fc10888df0422229c10888e311a64afc3a187490d5a1cbc0a9844d060e2b04478430782b617b4268882d11c2133c466846511ca0d2c2748b20842312fc10842298bda183494c42118b0608444d58ab3089a29bc4a7878b145d08462c18211125a254c4af8307129108462c182110452133c0a6925f0e923bcc3a2870b079a1164041851d07b629fc20884d114e111660a6925f0e86160c4d489b105ca0d2c96e810f1376183423642298f4a28fa108c4cf042229cc56c822915c508462c189ae82f711c404b857502f6239c25f817b11c6229c47788df0422230c58f8f3d099e184c47884d111da14d44bf421189a2216c470417b897e160c3a9817b0af621720bdc4bf02f6254c2c18753129e15ec3be417b8e0e053425f85830ea611640bd85830ea6113422c89fb01f2084455f84b70e861c9c2e384cf1569084655e86430bda18342688f3d25321e3c558827d106a274c25d858b17120844752417b889a053404184d116861e9c0bd89fc88b311342c187531356497c3a187270af61162383c14d097e160c57189af15660f343908b9d0e0d1c8675b87248b7f0a2480c433b918a22f47df88ea812f025c2ba8470812f11c43bc8757012e1c8423884bf06750d4e2088c4c8677229c47788e711be238c4698589079a4afc75687450b76391c0f0c5831179025e3ab84bf012e25244ab895f12a6253c18385831259025e25f85bf160229dc1a9833b14ee2adc0ad858313660d8451b808303c22f4c04b89da8b7f0cec25f87a3156616fc53747a386760f3425c87a314fe) (ReplayFast.packedGroup 6 0x4440b420d80221dda0f8c0110f1901a6008806880a33a0c26a404f8dd20342020c29b10f60c340d9403f9922062464140118022014402781aa802709341634011802600440ac803f0082273c3ee41e78b121dc20eed2bb1249075e1fa84448363183482141a98c1a41420d2c65d16210686000881d0ba9061e4bd8070811f0f7c2b6408b811e23cc047808b011e23120bdc4eb0e4105b61f7839282c304bc05f8856812b025449f41019b0a22bc6a540a7818e4552049c2d3165101c613e8004806b29e425e8b1280630ee427390ca8057465400a8e56800f13741b3802d007a07d402687050de23c2c20b840f050e46a430d84670501001600280311ad9001603880051a6a00d46ee919f0202093a002c0351bba05b40cb80050292077403881670f66359487690871b96435c01d82c1128e146400b8d9b1b8e01841cf83bf078e024c737802b03e6374c6f183d3042e001a01ac0710912065c0028de1006a2fcc3d980a702e6372c16980b7a3de03ea01acde1091200d400281011a6a35940b381351b9633cc16981611bb625ac23384691bae02dc075836c82c345440af8017078a3e3431d40b7826a33cc8768c59006a001426f83af12d6228c23384d709aa18341fa87bf016e08ec1e988a482033784002907305ba03d465881711b960b4c07dc6a50729039634786b1184d029e5f98d6d049e1ecc0b991891b95027e2028260806306bc002cde1013e00146798041091200c2022c0ed1fcd00166f0800509d2376a002c045000a029c6f087f5012d01162738de0800b029c6b680c11bc2048c01a84dd172a2e4c65880db008a2fcc12781a51d1a1abc35886b50d121a5c784868f0dee1c0c89b916301f6112c30582890d9617ac33e867f0ee61c8c0728c59007e025c244845f07520f5c38091ad0d6e1084002837b253903960e38729234a01b41ea8e9b010901166f08045013f139c6ee40459962029c6b680c1006a378424483af21da025c62c80451bae203404f40a789d63782045c32311a501c64538035832e029c5e68cbf006a43b446e824e806b37840cb80a7197e05840538cf3032e2f3465f88dd1962036c0f38fe91b96022c0c390ad1bb6039403d817b02fa00e40b68b95172600d46f185b102023c7433c8ee516de1a0c34880fb0552366c103829d1686105c2ce8bd1010e01c410b832d0e8a075c81d857b160900d60538cf3032e2f3465f88dd1962036c0f38fe91b96022c8568ddb034206a46ee866f006a0a741548d9b217e00848c541a9828e139c319920e8343022c0cb80a7197e2f3467990ad1bb601ec0bd816d01b6431c34786b10352137426f8ddd028e18cc8a692cf1bae1a546e9410183ea07bc6cd8bd91b65022e0538197197e061c0808dc7032e029c5e68cbf030e33cc8568ddb01ca01ec0bd803f0072079c0b684df21da37745f9919f1fd232c43708dcb10761a4434290cd1dca366c3b681fb0376073c6f1918b042e022c6e94187804e05868768bf28203029c6798197197e2f3403d817b02da371c8568ddb01ca00e43eb8d9b03ce3c745ec876c81cb0ebc1d183a91bba375c6e9840708ee3ef2053c197014e039409a864b20e6093a072c1dd1556377407284831bae0e9401e848508fe029c0b681611a6a04d465880290342137c6f08ddb215a31640c38dcf1f263fa46e38dcb054a0bb46f181010eda08941668edb0baa017445584d322dd04060148101092630ca0d0caab1bba039423384831bae04d4658802903ba0e9401e804102da065c0d085110e7606c41ef41dd818202e40598ddb17e6437462c41a1955603942338485008206846e3876d03f608946f182cd0c7237740cb80470f0e06c604b8de08343029c7c94161955603942418dd7090a119c053817f030231646e78f9303ba05840bf8c591bba0e9401e80f71bc206c40d084df03e234320d8cddd074a378406e80f702da45cc0d881f18cde067c6ed41dd9b8e07a43b682250376078c12b8faa836303040148eb2833f101427483bd04c1039608e80a7955637740b68197003e005c06c80e501da192c69a817f030231646e7817b014e10142038ddb1bae137c01e819f2232046c6588ddd00ca017405282570eda460c39c866e833f37741d783f501ca32c406c801f08ce1214266917321de4b7c3378b0f083617bc4e840a781da34d40bf8c59032e03943258cb101e203bc06c8017003e2aac6ee8041014e018402e80cb1bb6137c1d7811b08ce12148b98de10cde025c1c18833037905ee05780c1014e10146ed416d824604a46798161826a32c20afcbf50af2221208bc36f140102561a686050b661d1c90a856f0ace1bb41844037829e39c2004c037001215dc7f089fa806f002401b8fe10aee13442e3832d02d901662ae830d24a500de2bb8ac300120eec19691668013178c0058b070c1a19a41a38009006e287c54e828b064e15e44e24037868e29dc50185730e0e1e6c02c87971caa0c7c2bc89a680131834334835b09a2002c2bb8037001215e40cf403795d6178c31f844b006e087451b8aff02f6276a01bc9cb09462854510893b13ee16641c5810f0c0d002e24f800b0c7600dc278814300af2e7c2d84037893e002c3088f2d0b9633ec2b88057099a00dc24f800b1e5a18ec16f80010bae1fac2bb840b012a0f3408b8953158a25044ff8a330f56))) (q (q (ReplayFast.packedGroup 6 0x380415ec09f18c908de1d283ab1bfa0da46fc422b931e42f20d2c36707420de20b0c03d074a05820cdc4ef1431066627588e882cf45dc8708166831b13dc5a9416788d20e42025c3690095059604b88e882970f0c86240b7829606bc05b816517be265c8a19267240e47820b2c959029604d405b80e702ca060c83882dd175d05960739073178d02de0a58135035e059401c895911d202dc6c28167004e06cc8568e0b233e46246f4819b0c3638341d79143053a0b0461981f31b49059e03f8bfd1be502de0ad919f016e1b9c1898e79102105964748cdf02e633f468380b7a312467c05b414b835e052a0b1c121005200e41d289c28297058c0de88e902ca04d43ca891d02ce43b44ba814b023601743bf416591d2256468e81990336186c1158cd121da2f4c3ca802702e634ec4a38373031a05941cf809f0a3208dc1d78630831b07dc0f981ed19de34a436b8d2c82cb00e41758c33021e0a7439d90870c61058e4ac81af11d2058c3ca813502ca36120b5c5ad07ce28320b2c17d02ca2f1a0b1c1af12b243b40b188e9123a052c1f8859282c704d48a9822a82972564006814b11d206bc0de81a512b208ac23d862d090a24740b1818d04222b74265845d07de35f20b1c95911d205ac0b1817f182905ae4748959035e24740de81a5045611ec3168485191a05ac108c5ed042105ae56e84cb08ba0fbc6a1416782d6059c0b88c8c834b06bc4748795001a25640a5cb1306b228e2006c00d037902361858b10801b2b74006808d02962bea046c08d0349052e4ac88e920ca15e44da408d8aea00360a5823f11d200341948afb011a056c15e85830f6d0af617984d3047e256415e8d171d4230b404d8aca857b25646b382bd159502360a5800d09a60ca457d8643047e25642c187b704fa02345c68acb136a0f3c35e8800811b17b417984d30c2a3e241dc876b011a11fc81a43b99fd22232194c959065223a2006c95911d20ca458884d312b2052c56e8afb1596125400682730b0a1caa0d2c4670349052e4ee81af0296256447483b91ace167c81943b98c2a3b2a194c14d15f5052e47483b9065225640a58afb117628e21dcc1bd12b218545888669068e2b744468a3915f60c747e743a3a1861dba1a4c5b911dd099e4ff84b512a5089e35681970325019e470806711c623cc3da88e680cf238413380670af623ac943839511aa160c32283cb0b164a1c2898213117d019e03388f0843b019c470826711ce0c7410e88f107960e8c267857b114e23942c188eb0692113c45e853911da184c77c8347044e0cdc7ba88d2844f0c74462836b044e2c7a1d1c8e711e223a41c9c73f11c5087647888f50c3a1eb43ac85fb0af623aa10dc2f30745079e1e984c280cf238413383d30b36160c2bd88bd11d613ec1dc88f500ce10f410e83930cae380410d81e711990e4e03388e907a6166c21e857b11d6238413388e3083e17d4296852f076a4aa4476421d8c821eb4092c4ad1199019e0bd81250af6099c47583d311c60ddc03383871c31019e0308067249e0872092c57b11d617b447083cb04ce13b41c983c50a9e3cb431a88ed11ca17dc092439391d6238c1e992c10b36438c4738377072637421dcc57b11d617b430688e7105e238a092c52f02490ea61798659005e1c721d1c7a3012d0d3e08d89ce865b2f2c5da818317c9087610e809704490af61a783cf02a610742e085b50b76170c93c41b789ee025a096c1b70aee04b210cd087228e03120dbc12d0b0204b42c28ae9165e06dc50784ff10fa0af4326879d0da60cb40e183a3149e0a2410c890c8747283c5748b2f09fe21f415e92e4865b0af424a89c0857b0cb44df41b7941e2ba422684ff10fa04b427d86430b0a06dc5c289c714da0a2415e8b83109e3c5492b42bd8b0a271c2268643057a1d0c4cf903d12550af637e8867200e4adc5ba41b78c8613fc574887d089a283c09681b71c721e743cf8f2b057a3eb42968a4510ce191a15ec84f202629a20dbc585036e1e5c4998edf109106de80882bc825b2ba45618377089a06dc09685e907461d143a187471e561c9c3d08ba7038a118c1548f410b0624aa1d1ce3f1585071622686da836f23d40968ac315d239844df412d942628741bb83cd1012202c71f85f11f3a41ac3a287430e8e07d41d9870b0e4e1e841ec90610fb202f409686750d7206dc3ae8a290aea3f5451541b7836e3dac0e2436f86de3c7c2278976873349c45cf4395845a15d4571422d8b0615ec1168ade86db166c2c084d105e61e8c04b81b1035227841b6422d95b6160455983cd0ea608b44d788e313fe020c4a9836f0e8a3cac38590070b420f6a116cab3135e238c4ff80830656070c4a9822d0d820dba1c9c377079a38fc2f887450b4249fa1c1c5dd0bbe176c50b437ba10e451c04b436f829a11ba1b6c85110ee11040a184f8852b0bdc032829486a70534738408f837a023c2a6416b9a3a05ac64e41e78c0a079a1a6d03b09720f34559432382a60a2c1918807224d0c9e47d8070862f13f447941a184c2157a008c011034105ee008817a818b00440624309802211c20e0c0110381025e008809685f3004439042f780221fca14ac01105290b4600882d085db004443f42db8022200a166c0111d290a1e008843284c3004440f424f802245ea11dc011103508960088818843b) (ReplayFast.packedGroup 6 0xe5c1b280031a02062434586f300b601e42458958813b000c680818901c24614345869b241645dc0fc81eb1bfa38247248dbc810b001c03780610022066a037ce0718b6001a018d221000d00460039221000e01e40088dfd0902001c09e8fa5021500460018d011a8203840088df900de38141d58467000e04f41c485c90062116c1ef8e07013a465c019879302ce17dc30886150d3a1be42288591010a25b42c0899b22422672042c007081e06347004031802237e41b380031a0203840378e050756049c2338007013a00cc8a281670d321a7435086f70df21cf402d837d08a212641e9853107ea103c7048e0101aa4b8a008c007002213bc0038011077e04f42864011800e01e4042803117f6001c56e8e6d1c0a38041d78010810b00c45fd802700063404702812708ce001c09e803924423504070808509ba124400880d5077a01a417581e90cd61a5c01981890579004626e80031a02001c9108d4101c2009c702812708ce04f401c8e01017a439400f801701d6451c0088611013a00cc34e8ee503d20bec023409d800e000c680818922aa031c6324085800e48846a080031a0202140c48c6500f2029c0034085800e256403cc4eb1c0d00c6003816d1c0d001e003802d82f6381a003c0311a8200b40038e051af6000c6808e0711d23d740428bfb00f2119c234808f1bfa0e7420083b70c1e0e5c15f8639003e0004084407982261a6478481e704fd00c60438007012e000c00384f9215a030c453802d800e38146bd80031a0200e401880e72286453c6f3808709ba0be427c898d215a01cc03c80c307ca055c6fc876f005a0eac386871b0009021e3ea8e068063001c6a088231c0e025c018808599ea160c5fa40319af6381c04b80031a0205f47ae8958800f35ec0018d0100720504003810b020a467c1268e07053a007c00b882308f22644273803122fa45441408e09076237e430d91d1016600b46518de6800f001c02ac4e71c0d001e4748e071af602cc0a080031a02048c01c919f006235046fe817d00de12ac414828102960e7c1e38df91c02382401680071b4601546f381fb1b9a2e3c05891911b9637d416b8bfb046209446de406f88f2093202ad1d1057500f66548d40804b057c65440039556000c012803d17f602f459d8e00804b00945fd803d80060304703402580aa379c702813301da035c6a08003026e00946fe8483013a0464897801f01b232f485d8e01007a08ac1eb8df90616011c8af403d804e379c702813325a20c2c8b680472366319433a83d3240100960768d4100de009c02a8de71c0a04cc06b8003007a0e9404287ef1dca19dc34186910ed24574043821707a6044409a8cbd25a200949518e071b460a7427583c1070a073c1ef8e0909fe36f428b8542822301546f38e0502660e94013803d010a3b9434880ed1a8242f409a8cbc810b03b46a0806f01ae01546f38003026e07dc0fd8135008e372c704808504763802076c0450005035e0018135197a35044be8ca9018303340d640558006015402f8e76810b37e496886868007000c88c80d7000639fc001912f1af6030426e8aab1eba3814703811101da35040bf8c6521ba05ac5fd87c50109035e07688a681832aac07680b8808f379c0f98164800735ec05980ed08ce11ec24184851c0a37f4098803d074a04d465e8029018204bc5fd80d71c0e000c0b080470a2105860b092d082cb07b46d14003997a38141d283d300060fb496840038262000c24b40d79c0a0e9401e8d7b026213747ae8e07010a05ac06b8c6507a60f840e38df925a21a0c37981a4810b35ec7028e071eba379c65e8131000a02140fb8839033e42b434892d1217a350206bcde7197a00a470285af01ae382496c81fb0cee414c3b492d125822a8c27f859b0a8d04be0608de7026a32f4014847b1c0a120c6fe83a5007a35ec098848508ce02cc076812f09ba3d7486e8e0718ca0fa48ff8d4101ba05fc6e68dcb0b5e382496c91dd1e421a2c96890a507ea2932097ccbd1c0a0e942338e07025e4b441f781618b4e025c0de412fa2e6036406e90731a81030623d80ed1af603047ae8f951a82229c0bf8f9318ca005c8e140c181da11ec05cc1651c0d02ce06080b9016638045fd90dd18c903b609a8371088e05d204ec3af046e42ec700408598ca35ec6f38005013a05fc0618d41010a36f412380ed1d1638140138c65007607dc6bd812f017e3b6c5e2806500ba37f41d2816104d60d5c26e8f5d0b36075a042c0ed1d1638146bd800500da01fc01381f7017e3b6c5e28dfd0fde058434184dd1eba071c04283d3042e087c2a28844813b01b403f8005025e02fc0d1809d0d6208fc1238f091b7a0214861821e841b15ec265411187560e946fc8dfd07c20ed42008573087902c6070803902fa0304088404d824e11a46fc8e09074e009c01c83291b9608341fd82230dea1bc437f839108a2145428b853707ea36f4058804c841b00e47048df908d2049c1948dcb09120e9c013838904a61bfc39a849925b2150433580b9041a35ea129c3291b960e9c013839108a2145428b85310a660fd46de90530163094c0588c6486530e9c01380bb03f219d433590530dee1bfc1fd853107210836244820d079242bc27b8e0683db379c0f681f703f636f46e5850f1c110c2e01e803b22da37f2175c0bd0162)) (q (ReplayFast.packedGroup 6 0x31c2d884090a9618bc314839b02f61cc47af8ebf122e096c1b1821500fa062c49b402d82f600e402b85770016137405a805f0876034c06680c70b621cc42a5802d122e19ec82c8241017100b606985530b6218bc3148e4f0a96436406380cd04b6030c01680bf0c423cfc26d40bf980a016c3408c0107ee27a44f3837713dd00b639880c7019a034c057861b042a188493180bf005a34ba061c731018e034c057861b114e230c10a8621181602fc6748c4f031234ba05fc1eb048e31d46378c1702c630a205ace77007302f42d4803880eb0d141678cbb1c0633fc6fd84e5132900e601c85ad017900e605e809700ae002c01c90ad223200f43e085770c3613741808cc9016a363c67280db093a361c2b98074816b38cc2bb861b09ba356c06e914b016a34446ef8e1f017e46cc79184691c5102d61d980b519e233846e88793236611a46ea40b583f202fc0618e208073015c3e080390016446201cc0971c6a025c01c81f903ea07bc6cc85491b5d00e604b8039060202f42bb800b0c3613742cd80b5115a030c065839d0a2a31c41d983ad1c3900e601c8cd48197025c45683010c36137451382351c664b5c78140c38b3646cc03a8a2709fe15a484e40b58602363c60e8d6b188e0ecc05a873b1e06110c8d98c8a80af015c05e843b08720b446364057827e31b453382ef04c2015a03ec5750aee393c2bc9197256235fc03e40c19c7e0dba05ec09709f102e633288a6816714ac915852681630e5456d84f51d6101262c183d3010a01240cb80b10092065c9658049032e02cc3c0409f80c6019404f40b3810a450a058d159113e092a053ce6115b9027e43787bc813b021484384f881272f240c1817d176642b45ea407992ae28dc0878aea8093364c024808307a615ec927838700f101261e980491b2502169128337005e056c4f98d5a80f326dc7bf89ae805f160446f8b63244a08742c1831d066e22f44698213005e23d42c4921f119900be2688079005e15d40d7858680f34bbc017c093010a01e491283370002027404f81af06c200bc41681a905660ae433d90590495027e0428581244a00042bd80150c2200cc31a82b3057219ec8bc92d715b9027603c9225066e0d8404980850b02160c912800105e600bc1d4882d241a0ae49654093810a00042ba9225066e1604474809305e6229c04e802f075220b4232809e813b15d42c340938aea23bc9128337063a160c47a88bd119a4c244694085a44a0cdc049922505a615d40d788e9244a0cdc2c0808509a610f438e802f16c5021645381af11d2021404f809d0e39027e5068732813b06bc474802f0b0d021e13e8349000901e6912833702b615d42c09225035e01e4334860d0c2a0b4c45388e90276021608d8ffb108a1c7203cd225066e3ca47074075a2164b042d8406f80020a52035c85f15e5016e01e87c880ab27cc3fd40318b9600c2026c17b0989012e1c1883e808f13cc0db403da1da090453187808067184400a86388063173c8cb402d97d605a46554021818e4522008c07f01ee0902003c8510355000e001806f016635ea001c055005a13740198021005a13740018d01000e32f406d8121006200f46bd80c3009e004201ed1cb005900c620580551c0a001c65e92d108ba381c1f0820d1135008601684dd00aa00846fe8031006706bc7ae403180aa38140018d0109ba001c20290b5013e2fec1de83c525a20132010c02d09ba01540038cbd000634042038021006200cc6bd8f5d215a032c1db843f1c0e35041f0817d25a22ee2019c02d09ba473c3fe8bfb1a8200cc1db809e80673804703803307da46ca019c055000634040038cbd024237e496883d7045500c6010840709ba015470280031a02001c65e80db0242119c245916d1bf203f434886850df600c47008f5d239e4b6c5fd806b235900c606583b7080610fc1b283d300b5008602a8021007a3d72016c0551c0a001c0018d0100ea00b42348dfd006600c401ec007197a473c3fe803c8043001c02790ad09e20edc010403380ea01bc00380030186034417c8958805b01d402a8e05000634040038cbd01b604840258047005a07a403c8497228a1cdc34780ff053a00cc8e680c28067001c01990ed018e3e142a8407980ea012c02a8e05000634040038cbd01b6381c03c879302f60f7a03cc00300de00cc061402d8096015470280031a02001c65e8121005200e401640478096015470280031a02001c65e8121005200e4023802d8a221cec01683de808f379c02a8e05000634040038cbd0242011c6fc92d1092e1cd439b86970d1e045417090e88097015470283af07560ecc1d28e011bf238240258dfc80eb381c0cc80b900ab0154043406fa392381a019c007006343b40ae40258faa0342010cd41000e32f4012897c8023039407e4007800e00447368e008023004400380031a0200c46a0806f015e034c06380cd000a31945fd8189004e02147028127075e02741fa83f71bfa3ef46fc80210d321a74784868d1f6e45fc1318bb6804300440188d4100de02bc00380d3000a031c63280cd17f6009c0428e05075e02741fa806107ee37f41cb8021000634040c4805f01c200cc03c8bb700ea08fc0ef8dbc80f3001c03780cd17f600440188d41015e034c00280c718ca009c0428e05075e02741fa83f71bfa3ef46fc83d700c2) (ReplayFast.packedGroup 6 0xe146f580e30bf2020a076ccb705fa00bc1c380e31985020604080ff06f6451c04e408397420a84154923d1b3e1e241c292cd0c4501b618e807501fe04142bd80ed06720e540368e3f0e8a3cac19d8101136e020c50341018e861c9c3a2870b079a0ddc35181c5134501b6226804b11be2afc4fd89ab157603e40e1806d1ff21d143a18f2b0e4e1b4c974900681db0c740708105020203b45374101820a03fc0708101089a15ec08889f914f6234c1bb89f324b23ba40e24111820a0384076c05501d9040653988e3029e03b6088806c81c301d448d408181fe04142bd80ed01c2041404083950af60404475840b10b22384216842511de1c6446f410181c201d447840e1808e01d4070858102010386082808101fe160c1ca80750af603ac42c8435085a20aa040c047020a0204469815b225a00da040c10500ea011c594814f1d6101d62c0808100ea237a040c07511c615ec03a88eb020a03fc03a8583118a06d445e40758aea03fc2bd85810c3604140898075006e05344fd8ab3107a210455d8abd0bd20cac07c81c3069a1d143a187490d7e1aac04080e102f1044e2c080750b0626aa088c7411df60d32082c58102f6239c0248ab6820323c40248abe81ff05ec04240d381a617fa07ec0671201020e04180f910c200da076c12d163503ae01b844d0cbe3fe2073c037033a2bea072c9cf006d038e494891481c3070c37e86d3200e0ac4157853d0a760a2472d4063829a3e04738401f82360474031801f003a077c05940dd9f722532061c1a70185035e2ac861301bd01ae035800481ab0a4c0df81c9058a08042ff40cb851a0d2c22792f10f06113c75c40c5879e0e2c42a912681270a1c039406f98ba060c5994065a32a467c065405380ca426c3cc405191f2019c48f4039807201bc0288575017a035a01cc03900a601bc14880510b62000404982c7108646e2049c1411d0612ba037c05100720a442d8806f0c4e18cc009406f85220c642bc806f0c2203543b7406f80a23a1c1488319017a000414284d680730a4418c803900de024c2ba80510002467c062914f105a135a049c291000218442ea831904422082037d01d0072467c148831900a201bc38e80bd11d20a44069898d0e1a17fa037c051017a1f5201cc29100724af4069806f0af209ea037c29101a615cc165827921ce074201cce870aea014401c8093017a01bc06bca650aee1322037c61106c609d4037409380720a440008e8280730a4416380d30126135c0bd91b900720d8a049c051017a135a048c66315ed0146028809109ae10b426d40918122024c33386e68127024414886670629024600082910baa014482c831880d3024c5f14051852201a42bb831900a2133c2ba84c1257a1eec04887c3026a4884339803681ab0a4487380e31029024684b909b09a610fa034c5ad05220c64743805106c642b412d80d90bfe06ec2f9405180a20bc43e185a90f790146028806905de155c31d406980a20a4400080690c2217542d482b480d30984048806908561352048c43109a9014614880010786024416382cb028e081c034826108620142048c2910002050406b809101aa09844c040db841e082206ac2910282035c04883c301b6037406a40db81b62b5a06ec4cf0965036e14880d90282035c04883c304b60c642ca842d0965036610081fd0589035e06982da81230934148862b058a15243068e8706c615dc048825a81ab13b425840d384161d7a065c2c70596081c16891b8805f46ec017817b23761f5401740c38686000a057c6610201028609a824a812b22341a0403792ae254c03689630f0a00dc4a78fdf12a501b60368959006e253c453807582f60122036c4dd114e00dc4a784c3009100de4a9803700da01d4050406d92ae25942c089631f96181449f403792a601b401b857712be25644ab89550916113417f858112c6178c3c28ef71efa3bc43ce87970e9e1c9c76f84e108c24a9471d8419025203741e88154806f0d7401b895712ca252404a88a6806f01b44a980370b02255c4b187850f2e3b7c2268eff0143134c4a84037806e160c01b895912aa122c0218949125a229c0d7832500aa056c6aa8d3d09aa1954169833d0daa20b4213842305a100de4aa89630f0a1e5c76f8949114e00dc4ab406d80da254403ac58112c6254c3da895680db01b4268896480db254c2c089630bc6255c72089551d8e2c9a013c02d0c75001e08581ab249e475c1278007173e06bc013802982f637c2013c0c3000a031c01d80d5015e06bc01480cb02f601b401381f70aa20d144c382171c1e092413480750d8e1a2405081f7199238bc095840d0d99032e0bd8c788053001401d8c07176a2f0c095802903ee06bc0bd84ef0aa230241a28987075e085c5ff82490d99030e0d780c182f6090205fc59706fd02ee3e88d9d0552379205cccaf1956091c60b4039841609d401c81f1044902d60bd85248113026c470407581760924364808880af002c2bb802d0aea18ec296854b00ae18e40008075016a2acc56d896101821d1c3d0901113fd02d62bb802d09d6015c31c80010aea08642d392d680eb13ac01680570c72000431d800b016a15d410c85770b4e152c86c861b0af201d205ac00b20f101f696b8b871565015e005860d09b500b601c8143001600b4216857309a239dc030805f01a6)))) (q (q (ReplayFast.packedGroup 6 0x291a088c0151421043600a8a24821300545b54105802a2942080c01516c903fe00a8a1a81f30054263404d802a0132076c015034d03ae00a8b1081d3005459540e38f0a3e8c25440bb81760a8a069c0150689016602c81b2812b311c069815b012a06cc02c817102e6305c16e8bb2812b04d404a40d3988e157461c813511b5030e7b3907709f102c601e855c814f1d143a487150d5a40040c9840b032e13e204cd0ad23ca13e204ac44704dd001e00a84cd0612001c01b809500fe026404ed1e30b0a44c204cd2210aa1025603f80451fd2479434f4083802a2b9a03fc07f00063fa4041857d259623743ff4083a16a111c3ff407f863a01fa040c015160901fe28182dd01a1001e01b8015000e0c24024c03d0cc9001e00a83090142133c00a8137000e1f2c794833e806b113c2ec85fd091e19247b884e30f4100ce324879f0eb21c54209911b0f6217043b1403181a608f2017c0151702128453e40238186005601180150b061d4a011c02f035e056c01180310106160411c8822806300c4011808301da1422018c575004603ac00a802f057200c40198519036100c6011802f01060b4c2c185750ab6005415b80e30062029a011c005004615d404182710aea00bc586902f1a4d008e02a80230106160c03b802f009200d40738d26806b00bc01b80830b0601fc4da8325006a00340de8043139e1834108407f9ffe020a024c02f006e01fc0418a7914ee359c4268d2514de0fbc5398d1f20763dbc3a4845d02ed00ce04e8082804700bc2c18083004600dc0ce89b500aa0054041850910460b04086402380aa349a00ac083005e0d0400a8229002a17b4017867101d10056041802f002a01244f84015802a020c0ad802f06820a0c2c18575005e0054041815b06823cf413e860d0bda01240d780e900462eea00ac083005e0d042f684d70c22025401980151cf20202011c02321fd0126024858310a2160404c40818b0600bc19e83950bda06bc040857b0b02195c7278c8a809301242f6802f016200cc44640b1809200bc2ba84d70362010c05840ed8b06160492a408582721b42041c581010501ae13e806a8107020c01784c3010903ae2c1924281c700bc26b40e1833a00da058c0231411029e2f686110ba9027601782d28107008c4624081805e008c2904049804600bc3284023804600bc0248080809722d457140498af615d452a802f0096160c2c08049161226d40538ab8809301242c1802f053a012c0d785ed112a020c07c89af0656000a041c037033a3292024c29d0bda2254017804b035e00dc024819d194a03e4017822d00aa411a024c04b0bda012430880150c6a14b4017803716122b7457d814d20761d142c18f2b200e26d2024c02f0092135a025c8e70aea238c22685eb009223d4477858911422332024c04b11ce012402a80830dd61d1c738880111ca134c47040838106012c0248f3f068e234c18f81e08097020c79f8049053a27cc0ad80830c1a17b407482f3006e02740ce8c8701f22b6c1a38049053a27cc0ad80830c1a17b407482f3006e02740ce8c8701f202c42698a73158a012c14583031df611aa058c34700920a744f9815b010618342f680e905e600dc04e819d190e03e40708321016103860ad82f30bda183435d8ccb006e29d40878a2c81630a2c6598ad8813b0124041829d005e29e40068aed15f625cc1458f3f068e241a041c02f0046020614e8080809315d40178037009223bc5868b010b0626e419582550729012601780370046012458788e9001a2bb457d85ed0c1a160c79e814d0d763cfc4da87b704fa28e4195810f19da3fa46664049805e008c14e804901030d0447840499e7a160c01b802300920204041834919320534269885f1ce21d0c39386e30729020e2c18f3d00e1020601781af006e2b24581869309a617b430685831e7a1aec13e871f00f2336a024c02f035e00dc011841300922c0c34985831e7a09f44ed871f013635a49048c3c8093104c01b80490c2a014458f91f1072901461e784130e9a00da024c3f5005e1352011c02f004601244744035805e00d2011c0230092020402884d311ce0e4c47040518092239430d80230092014404085fd06a2010c04188e280df01bc66e8c3f031e35c2041c44b053a0bd46af88cd17362e64365872d095102060248b6280a30124453402385d2186c14e802f068200dc01788e307be008c46640498c360a741a0802f82f6160402884ef00a200bc92780850092451c2bd84d10aea0e1c04e405181021604042857b009200bc0288085228615ec024802f017a134496080b0810316040408049005e15ec04192c109da1344058c575013b4b5c48980671565020e2c080850af6012401784f900a3122426784d1008615d4028891311fe249c2f38f868103012404288a7013a1c2408480172386273a024c575009101d65a48b4115160b94524406d8c1a1162024c17b0b0201d4058802f009201b42678043156a38cc2468abe80db00bc036808506d901d62c0817b00922af2036c21b005f1604017404b872a27fc1908a72805f00bc07080ff020a012c1ca826714e5012e08280e1005e01d42ba80ea805f01b4040857b01fe01d402580e1020a190c46288e311be23ac478844d09f60ddc2fc802f0006020c283829f0d9e1f62041c003118a012c07682a91b3e) (q (ReplayFast.packedGroup 6 0x10c57688111e920b7c36c874280a703ac2f2829d12b200344748aed011a018c57d4035802a064c01a800114aa1efc23986350a5a3cfc402844921920c340a4823f006e014c8389229074601d451c88e915da2bec1a9810f0c1601ac3a1921b0e5e423203ac1af006e295403a84b70e8a1d642c685a50b4602a42058247019101d6473807901ce339a035ca3915da2bec58586251ce1014e01a81930f7e201411f84d31f1200dc0d78064806b005411f80351e7e0c34001815f00a61b7c7cd857f047a017c91481d280a706bc01b80531f2a0196026867280a73cfc0d7830d039a014c73f847b1db6134c00686370255014e79f81af061a000c01b85bd025a0a9401288c4806b3cfc1868003006e064c22a8e8f04ee2cdc76d85bd231a04b415288c502ea1df4068401580d6019400a8a5500a6064c2c28669068e0bd4021823f00ea00dc01a80eb02d20ab408c40358bb2192401a879d15da28e45028f13060d00d62ec86490f3a1e5c76f803500fe045a01aca35006a28da03fc74b0bb2063c425824280d7019411f80e90285019652a806503261efc00a8053008608fc402809900d6023c01b800504ca1edc3bc89a480cb0a4400a805314aa08fc19a81b924d2035473f838f006e1614032909b212e48bc7358f9b24fa18f2032ca5503260a4419a80d5071e06e40a880df01ae03e4359401580a608fc0c9807f0f7e0054043905924d10056029819300fe000444b803709a22954021823f018601940028075002a17640448923013601e4615408994aa0a4411f8ac7193228c419a80d5021e0e3c051407f806e134452a8053008608fc06182f500fe05a4630809b024101fe17a803709a229540298043047e030c03f8d5f01123182074c38d01d101fe11f8a5500a6010c268803700fe01d42ec80c3005e041c1868003065e280c500824513f9041e83c84eb0cc901fe04b807f020e092a032c4d114aa010c061845524b6046c04b807f139d014e267823f00a600340d787d501c2364a029c00d035e134c52a82ff010e059c3a8833524d21f54029806504061c720b3c8a7035e357c17a88c51aea04ec3498f9f11c1029e0a680a682cb082c3ab405780ae02f2062c591018903ee0bd80fa811f023c147412798da450c093831a82c705ec965415383263b2a0a0c291058904b65258ca481930324624412b8faa1c7200bc0170149049e2e685d1104a204205cc3dd01720a9462f8db5048e370a02bc4d100ad042609987bf01a5040633290770c3d03a6069800281973b0c33685b6819331dc26f8c72810b0324472402b8faa06bc04282910002032c0158e8301ba1364202871c81bb4984904871c8057135c26a819324c210142ea871d0056029400d8716819706bc3ea80010aba1f2c26b8193112d02163ea8001037a23a405880850f96135c7fd882c819304a445388d3119a182c47387e911c5008e2bc802280eb23c404c803713c601d45208355019203a406591250f5219b480892ab1415032e59680c981d201d40c98099019249a40dc87bf02922c5c22485e11606209c2c28abe819300dc50590110f2e3b7c1a084d115a611ac581407593c603a403a8a80815f1c3c361858d01363a7a03ac075006d02662cd818680eb2f6c182406d86b600be01785790cd20634011402f806e19a40c685f702f63cfc77c84cf09a202bc0368043013201d40b180c9005e05940808535021100be01780cb0256477c09640cb82a6352c6ab834b091a049a064c16715b501d60a0807515b6032416c84110896032c0b68a5d16ee0a3406e416d95b6477c48c40cb94fa477c5534075819601d454d87b5152101d653e85350ec21d543da80748197054c6ad406d828217dc5928a3f02da2d9c036819b05ca032c5a8419b94fa2a3c54f8f91153102be26780af031a056a061c0c320ee025a0cccd932042383a019c0830fce2b8c4eb80331589029e04d844f079e12ec0bd80a6802b048400a8943025d064e333818d8326023c268818d0c26183430a819b006e05ec0cc825904ba07648568f770132017c0218725163a2b4423a8b008337064c04784d10c2a39fc7c4803702f61a7a0ccc08f09a2184c7bc825f03fe0a5c0f14193811e134430a85d124c2064c01b80af815e41e4362408f8faa183430a819905a60a040478e328333199c770418d831a066430a8aec8333183430a84d102322bd401b8ac715d6176449188e483273e2418d418d8c2a18342e8818d13b24af426e8192831b063430a81990c1a2bd42ec861315e228d411f806b03360c74326879f0eca48b42b98aee833718540cc818d1362000c19888e48333063430a860d15ea184c5788a35033227640c7857915e5066626e860d0c2a174495e819385a623920c7c1db0a35063630a811882ef034c0af8002812300f4048829a8287050c0384091826a157200ac015012105b600a853e811b0054046416b802a0c5a045c015011505a600a898482cf005436e4165802a25820b1c0150829058600a827282bf0054167415d802a35fa0abc0150991055600a8c40829f005423e414b802a29820a1c0151ec1050600a8be6827700547a24139802a2c62099c015068504c600a8a42825f00544f2412d802a2a4a095c015155904a600a88f2824f00545354123802a2a0a090c01515a9046600a8af6822b00545974113802a) (ReplayFast.packedGroup 6 0x478201dd0f309f1008e001803902bd006e09e8b9e803308144218032802b00f401b809117aa2ecc83c81891791004e05080b0801300dc2678009004601b40028019002a006c0099271069d004e00d80150046064c0bd80090032001403684cf007604d488c88050dca04242b280128077006c00a802300120064072401b802a00240118019000a00dc267802f1fd239fc01c815f009500560048023000a01b4278924f23ae0e64043801524523afc1af4015804601b4267907902f613440808036801300dc267860d02f60054004815b0102021400088970161005627784f100ad0026036817b09a2183401b84cf005e006c00a800900021efc44b90590201006e01b802d0c6644640a384ed006622cc3b38059063a00e200cc4d100da133c0558ea1003202b4030805f00ba006c01d808e802b00dc6b9806718be3e2400a8d3902fa33e2033c03702fe060c69c8e7f19f1012e00482f50f7100ee30980b2805300a404040218042475c09b8b9f20f23f9c1b1800b003a03bc078825b000a0c640f18617021100a60028176803f02f45324005803e001401481ae803f001417a8017003e0d040bd80070076019c0258d7280cf00dc11790ed24b9012e0bd9143006e05bc44890ed00de304c1868171053100ee3848e7f1121004e4628013218602ea00fc01f000a00a617a80170051007e00282f5002e06bc6ba813b003e233401d88f5001a018a01dca59212100c604688e88027231405c88c2800b0cd40028013155e2e7c09e87c2802700148eb81af249e06e40bd84f100c6012c6e24005800a16140ab4005866a00e40068e8705220d8c002826d046617fa002c3351d0e00e40068363068e0a440dc9269013200148768257011600c403381cb080e01ac8dc85290c32004a002d269013239fc19a8039000a3a1c0068363006e0a440dc825b01b200ec03585050b4222e4276828080770cd401c803b000a00dc001800d1d0e0d1c14881b924d20a7417f821709ae02f41f58585131a0cb403391bf06660bb421484010a0a1bbc75f811f070207e4161883881330cd401b829124d2000474187cb0ce6022e87690ad131a02f438e88e880cf16144c6806701fa23f429189028107434c550408186d6022c001404389b2001c26d400f9b26344c0c28e0e8013133c017834709a20024006800f15b6020453b8a3715d61c1c3cd400f802e0b7c021882d0bae003400780370262020c08c92dd0245003e00b800d05be010c41685ef0bae0d1c01b8099001e27fc50092dd13f1003e144809b001e29d453d8a710c160f8a04dcac515b229cc1e78322813328cc4fa851d092a28c2004c01709a2196c0288099013600243218ac515b223244ff8a3315be24bc855409b8132190c00b84dd00a2014c16f84d10136027c3c788c90272115c08c409f820a052c51d81131e7241ac3a182a71101026e086811101fe3e747b985f08133005c32d8adb0012020200bc2e310ea005c46381691b72003c3c84017918e21d40b48fe1127a005c48d88c702d221d44bc8fca801b166c006405780ae2952011c02314a900b60168a54807300e452a4097816a2952013c02714a902562cd809e8127166c923408f83422952044c59b03b9002e0058a548013002452a40878abe295203fc5a914a901e62d58a5480eb149452a40718f9a2952035c59b205101a62a98a5480c715e452a40538aee2952028c57314a9012e2cd8562806b10b452a40338b62295200fc5d910c9005e2bb8032801b00340a98033002e007c01a8a54803f13441ad801e806b230c01b89dd13b621344e9403382a600340978585001a00dc4ed801f001a230c4d0908b0f2e3b7c1a98836803f0034461819314aa007c0198035006e053402587450e861d243a387150e5e1ab43d0901113ba27544e4802f0b160f3c00087bf068e273422480510086276444b80c3021e06540c883f9018a065c1c489df012e486c914855c80a3003400388c280970034461846b06a627b400389ea806b00344ed4033801a276c52a800d00a2275200fc00d025d005e0c98668802b046c08e805d002d003600a800d09a208fc52a87a30186064c00f8a31099e1344563860b006e043c52a812111c21e8c79f83471592113c1a9814d0ad61d0c3a489fd08da1ab4000806303221aec31a8639032e05cc10782f1017a05ec2ae809300d1007e00a8f3f006e0034268823f14aa1e8c06184cf068e064c04d817b006a007c02587a50065012e01b88e515d605342358095044e1d2201ac09b14aa1e8c2678f3f068e08fc0f28035146a2bc40ed8c4e806b29543d1803303aa23b40538afe806729543d188cd014e28da006c00d047e295401b803304fa00d40a1800504ca217c4d280e3009500d601b8a5509a601ac11f827d14aa0c9c0028c990826032c38890008067005479f8037001a00d41a3823f14aa49a402984d300d61f9c324879f0f2e1d6476f807500e200ca03ac23f15924b84057852d03b20ffc80b8afe80e30ff481e88e080d70204090921d0105014e00a858514aa010c01b800d006a014c40880f9035e03740794053a4d2214488c8e6b01f2187a006c035002a08fc52a80530f6e28e49348a050512256457d80710b0a2ae4006806a80e303ac9348a050bca0c6400688e9063a018c5764053806a08fc0298a0524d201c2035cf3f068e))) (q (q (ReplayFast.packedGroup 5 0x42007c015004a000c02380d3000201c402e80cf0da2004c17c800e8027004c01240158062011c00680c10079004601b800d002a016c008803e807b0b4c01240318062003412540318006025a012c031203a003401e877b035e03b4012403d800600f40068370806300340188371008f000c01ec0cd00e100c6006877b02be06bc012c17b1261004e02f8036801b00340bd80128037000c02980f880271f54006c00d026a00dc0d780b0801b04d4006800f800e000c00480370162018401e84f10066010c2048e4905cd003609a8037003602c2001c003001e05ec01b8013004a003405e803101a24b2c87680828063000c007800d017a467c009400d801a4884009400d80260274009815b0006493c0bd804909de004c007800d1d7e00c4023807c8093000c277801302f6003c0ad912b018e43b403d91eb1cee15449278ebf02b20c3407a80490126053c6e281090a3e0962024c58506fe01f2009c00302f600dc009800720f20122023c3f3006302fc021400f800613c401b8003008e00bc0094003835e0134001800f1319000e00182d30062000c0689207009500c62b2800f85a6000e3ea8037000606bc00940038006003c018865b035e3f6c0268037259643b40cc4031804a06bc589890b009a364a012c00d02b5003e001815b061a003c9338126801f000c8c4919f02b647bc084860f0c2204d418680f7063a00944ac81af01f6003a012c00d004a193c08a8119029202243d486a7027605e2012c1490f421aa40708178800700940018031027e453c02b810a8063000c0128067004a06bc0364003804a01ac09a8003035e00dc036803119ce35d4037856105aa36141b1825700c901be01b8a450262171451b4031806e04ec0ce816100622c4c51c81b90f9e0aaa036c0371e520d8498180b680d70094006808100021834126882c80cf183415f4025835e0092030c03d0315017e069802b0265015e01b802b2039015673f9068809f04a402788e700a6237c7f088e2809f04a402a8085001a013a02ac05700aa239c0948ef111c5015e02b84cd001a05aa02bc129006e003447481af0faa364c423869311c6162477181811645013e47a81250f5219b43c288e2805f00bc7f4802f09da13c40bd804f00be015c3de863b02060bbc14380731319015e276804f09e200bc02f8057078a056c188800d00c2036c021842f05da0b3417b80950a160502030c4f1005e073402f405780fe009a027c4f1009e13c40bd80030a06015c039402f806e42b4278802f026a1ffa017c02f000e0184039842509b50186278816280bf3fa40274059a33e13e202bc17b086e2634025c997000a) (ReplayFast.packedGroup 4 0x4c0018b9f028a01e4013401380163e0c003800f001a000c019801300d20054148926700360b2200ac0030026002c00791c1102200541894013835e002c00780050026034c0af801702f63792009c00f000a3e0c00180330016001c00682910592004c00dd22906e9004e00180508017470400181af23ae00b47f84007827a43ac0d7817b006e0034022869e8003003c001806300060034000830d00450006003800100520034005801321a63e5440883130002000c00a40138006004c00ac06301a5004e01b887b21da06ca005c00122860032000c0070002000c03a800d006e135c91487cb038201ec0d94007803600060bd800d000200bc02c4001801a000c007800100a6002c01b8e7f000e01040319158800f0034001800b21da21ec1878063005e034c05e8019094a129c82c88d9007600ca000c00f001a000c00280110002425c8f0887b02aa00547bb807b014a00d40b291b9003d00060078013001a001400887c302aa053c0008003002a001c010801d2192010c30c840700a20dd473d8528804341c40064015806e01043e580548027003c00280110f8600340aa807723c2017401b8edb0365004617a801701a6057c6f2400f82b600360018063006e0094069813300560094099815d001e005400680030012002c0bd829b0042)) (q (ReplayFast.packedGroup 2 0x1c005800100121f5400680050021003600180070016000400487d5001a450c007898b1e7d002e0038001001e064c003800d000600e41868668800f003c0068007061a002c009817724421f0a009c00300c5001e0d7800f000e002c009800502ee3e0c001829100320b24001800f000a0a5c02881d08027) (ReplayFast.packedGroup 0 0x278003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24714 : (runProg 6 (evenMask 217) (s24714,get4 s24714 0) p24714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h91 h96 h106 h109 h111 h118 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24714 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4291,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R (R Z5343 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u111 Z2008 111),(R Z6859 u46 46),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z3010 57),(R (R Z7758 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z242,(R Z4584 u106 106),Z242,Z242⟩,⟨(R Z1232 u96 96),(R (R Z5518 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 Z2232 111),Z7048,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3373⟩,⟨⟨Z466,(R Z4846 u78 78),Z466,Z466⟩,⟨Z1469,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1469,Z1469⟩,⟨Z2576,(R (R Z7256 u64 64) u128 128),Z2576,Z2576⟩,Z3644⟩,⟨⟨Z708,(R (R Z5029 u79 79) u109 109),Z708,Z708⟩,⟨Z1761,Z5866,Z1761,Z1761⟩,⟨(R u118 (R u117 Z2787 117) 118),Z7456,(R u118 (R u117 Z2787 117) 118),(R u118 (R u117 Z2787 117) 118)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4354 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R Z5392 u109 109),Z1088,Z1088⟩,⟨Z2056,Z6906,Z2056,Z2056⟩,⟨(R Z3074 u64 64),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z304,Z4702,Z304,Z304⟩,⟨Z1294,Z5557,Z1294,Z1294⟩,⟨Z2276,Z7077,Z2276,Z2276⟩,Z3430⟩,⟨⟨(R u4 Z548 4),(R (R Z4880 u78 78) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1506,(R (R Z5645 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2649,Z7301,Z2649,Z2649⟩,Z3696⟩,⟨⟨Z767,(R (R Z5060 u32 32) u96 96),Z767,Z767⟩,⟨(R u4 Z1822 4),(R (R Z6529 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2878,(R Z7527 u46 46),Z2878,Z2878⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4423 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1130,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1130,Z1130⟩,⟨Z2079,Z6937,Z2079,Z2079⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z352 4),(R Z4767 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1331,(R (R Z5596 u32 32) u96 96),Z1331,Z1331⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z7148 u46 46),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,Z3534⟩,⟨⟨(R u68 Z587 68),(R (R Z4955 u79 79) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5708 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2681,(R (R Z7361 u64 64) u128 128),Z2681,Z2681⟩,Z3735⟩,⟨⟨Z864,Z5147,Z864,Z864⟩,⟨(R u68 Z1860 68),(R Z6744 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2926 57),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R (R Z3997 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4461 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,(R Z5492 u91 91),Z1182,Z1182⟩,⟨(R Z2159 u46 46),(R (R Z6991 u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1396,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1396,Z1396⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7196,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3586⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z4988 u32 32) u79 79) u96 96),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5768 u106 106),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2717,(R Z7407 u46 46),Z2717,Z2717⟩,Z3786⟩,⟨⟨Z966,(R (R Z5243 u32 32) u96 96),Z966,Z966⟩,⟨Z1961,Z6787,Z1961,Z1961⟩,⟨(R u57 Z2951 57),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4084 u79 79) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4309,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R (R Z5348 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2026 u101 101) u119 119),(R (R Z6877 u64 64) u128 128),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u57 Z3014 57),(R (R Z7768 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z251,(R Z4630 u109 109),Z251,Z251⟩,⟨(R u57 Z1239 57),(R Z5532 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z7056,Z2242,Z2242⟩,Z3382⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4855 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1473,(R (R Z5632 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u118 Z2598 118),(R (R Z7264 u64 64) u128 128),(R u118 Z2598 118),(R u118 Z2598 118)⟩,Z3674⟩,⟨⟨Z716,(R Z5038 u79 79),Z716,Z716⟩,⟨Z1765,Z6121,Z1765,Z1765⟩,⟨(R u53 Z2808 53),(R Z7470 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4370 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1100 u54 54),Z5414,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2061,(R Z6913 u46 46),Z2061,Z2061⟩,⟨Z3087,(R Z7828 u46 46),Z3087,Z3087⟩⟩,⟨⟨Z330,(R (R Z4739 u78 78) u79 79),Z330,Z330⟩,⟨Z1305,(R Z5564 u109 109),Z1305,Z1305⟩,⟨(R Z2289 u106 106),(R (R Z7094 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3456⟩,⟨⟨(R u4 Z557 4),(R Z4891 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1510,(R (R Z5649 u32 32) u96 96),Z1510,Z1510⟩,⟨(R (R Z2662 u113 113) u119 119),Z7311,(R (R Z2662 u113 113) u119 119),(R (R Z2662 u113 113) u119 119)⟩,Z3713⟩,⟨⟨(R Z784 u32 32),(R (R Z5102 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1831 4),Z6716,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u118 Z2897 118),(R Z7562 u46 46),(R u118 Z2897 118),(R u118 Z2897 118)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1137,(R Z5455 u91 91),Z1137,Z1137⟩,⟨Z2083,(R (R Z6945 u64 64) u128 128),Z2083,Z2083⟩,(R (R (R Z3179 u46 46) u54 54) u64 64)⟩,⟨⟨(R u68 Z366 68),(R Z4795 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1338,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1338,Z1338⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3546⟩,⟨⟨Z599,(R (R (R Z4966 u32 32) u79 79) u96 96),Z599,Z599⟩,⟨Z1564,Z5722,Z1564,Z1564⟩,⟨Z2694,(R Z7366 u46 46),Z2694,Z2694⟩,Z3741⟩,⟨⟨Z895,(R (R Z5195 u32 32) u96 96),Z895,Z895⟩,⟨Z1865,(R Z6760 u46 46),Z1865,Z1865⟩,⟨(R u121 Z2930 121),(R Z7648 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4006 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4472,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1203 u32 32),(R Z5505 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,(R Z7005 u46 46),Z2198,Z2198⟩,(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1415 u32 32),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 Z2482 111),(R Z7223 u46 46),(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3594⟩,⟨⟨Z657,(R (R Z4992 u79 79) u106 106),Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z5784 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),Z7428,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3799⟩,⟨⟨Z970,(R Z5258 u106 106),Z970,Z970⟩,⟨Z1965,Z6806,Z1965,Z1965⟩,⟨(R u57 Z2955 57),(R Z7701 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4322 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),Z5361,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2033,Z6889,Z2033,Z2033⟩,⟨(R u121 Z3028 121),Z7797,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z275 u78 78),Z4674,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1268 121),Z5539,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2253,(R Z7064 u46 46),Z2253,Z2253⟩,Z3417⟩,⟨⟨Z514,(R (R (R Z4860 u78 78) u106 106) u109 109),Z514,Z514⟩,⟨Z1485,(R (R Z5636 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2606,(R Z7288 u46 46),Z2606,Z2606⟩,Z3682⟩,⟨⟨(R Z728 u47 47),(R Z5044 u79 79),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1789,Z6425,Z1789,Z1789⟩,⟨(R u53 Z2818 53),(R Z7484 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4382 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1114,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1114,Z1114⟩,⟨Z2066,Z6921,Z2066,Z2066⟩,⟨Z3094,(R (R Z7842 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4743 u78 78) u79 79) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1314,(R (R Z5587 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2293,(R (R Z7117 u64 64) u128 128),Z2293,Z2293⟩,Z3470⟩,⟨⟨(R u4 Z564 4),(R (R Z4913 u79 79) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1520,Z5661,Z1520,Z1520⟩,⟨Z2668,Z7334,Z2668,Z2668⟩,Z3721⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z5118 u32 32) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1837 4),Z6725,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2910 u119 119) u128 128),Z7576,(R (R Z2910 u119 119) u128 128),(R (R Z2910 u119 119) u128 128)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4442 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1160,(R (R Z5471 u91 91) u106 106),Z1160,Z1160⟩,⟨(R u121 Z2123 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3183 u46 46) u54 54)⟩,⟨⟨(R u68 Z373 68),(R (R Z4811 u78 78) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1344,(R (R Z5604 u32 32) u96 96),Z1344,Z1344⟩,⟨(R u111 Z2435 111),Z7179,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3563⟩,⟨⟨Z614,(R (R (R Z4980 u32 32) u79 79) u96 96),Z614,Z614⟩,⟨Z1568,(R Z5757 u106 106),Z1568,Z1568⟩,⟨Z2701,(R Z7384 u46 46),Z2701,Z2701⟩,Z3762⟩,⟨⟨Z913,(R (R Z5214 u91 91) u109 109),Z913,Z913⟩,⟨(R u53 Z1891 53),Z6769,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2938 121),(R Z7663 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4061 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4512,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1212,(R (R Z5510 u32 32) u96 96),Z1212,Z1212⟩,⟨(R Z2215 u47 47),(R (R Z7021 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3337⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1436,(R (R Z5620 u32 32) u96 96),Z1436,Z1436⟩,⟨(R u111 Z2489 111),(R Z7234 u46 46),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3613⟩,⟨⟨Z664,(R (R Z5002 u79 79) u106 106),Z664,Z664⟩,⟨Z1712,(R Z5793 u109 109),Z1712,Z1712⟩,⟨(R (R u53 Z2736 53) u54 54),Z7435,(R (R u53 Z2736 53) u54 54),(R (R u53 Z2736 53) u54 54)⟩,Z3826⟩,⟨⟨(R u4 Z982 4),Z5263,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u118 Z1970 118),(R Z6825 u46 46),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u121 Z2976 121),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4202 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4334 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R Z5379 u106 106),Z1077,Z1077⟩,⟨Z2050,(R (R Z6900 u64 64) u128 128),Z2050,Z2050⟩,⟨(R Z3050 u91 91),(R Z7804 u46 46),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z280 u78 78),Z4686,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5547 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2266,Z7071,Z2266,Z2266⟩,Z3424⟩,⟨⟨(R Z543 u91 91),(R Z4873 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1498 u85 85) u125 125),(R (R Z5641 u32 32) u96 96),(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,⟨Z2634,Z7296,Z2634,Z2634⟩,Z3689⟩,⟨⟨Z759,(R Z5052 u79 79),Z759,Z759⟩,⟨Z1814,Z6513,Z1814,Z1814⟩,⟨(R u53 Z2822 53),(R Z7508 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4406,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u118 Z1118 118),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨Z2073,(R Z6928 u46 46),Z2073,Z2073⟩,(R Z3101 u128 128)⟩,⟨⟨(R u4 Z345 4),(R (R Z4749 u78 78) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1326,(R (R Z5591 u32 32) u96 96),Z1326,Z1326⟩,⟨(R (R Z2319 u46 46) u47 47),Z7128,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3489⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1535,(R Z5670 u106 106),Z1535,Z1535⟩,⟨Z2677,(R Z7349 u46 46),Z2677,Z2677⟩,Z3727⟩,⟨⟨(R u1 Z819 1),(R (R Z5123 u32 32) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1853 68),Z6733,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2918 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4448 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1177 u85 85) u119 119),(R (R Z5483 u91 91) u109 109),(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨Z2140,(R (R Z6981 u64 64) u128 128),Z2140,Z2140⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z387,(R Z4819 u78 78),Z387,Z387⟩,⟨Z1363,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1363,Z1363⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),(R (R Z7187 u64 64) u128 128),(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,Z3575⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z4984 u32 32) u79 79) u96 96),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1572,(R (R Z5763 u106 106) u109 109),Z1572,Z1572⟩,⟨Z2713,(R Z7393 u46 46),Z2713,Z2713⟩,Z3778⟩,⟨⟨Z917,(R (R Z5238 u32 32) u96 96),Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),Z6780,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z7674 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4070 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4572 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1224,(R (R Z5514 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u111 Z2221 111),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3353⟩,⟨⟨Z459,(R (R Z4841 u78 78) u109 109),Z459,Z459⟩,⟨(R Z1444 u91 91),(R (R Z5624 u32 32) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2506 u128 128),(R Z7244 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3635⟩,⟨⟨(R Z675 u46 46),(R (R (R Z5013 u79 79) u106 106) u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1734,(R Z5835 u109 109),Z1734,Z1734⟩,⟨(R u118 (R u117 Z2783 117) 118),(R Z7449 u46 46),(R u118 (R u117 Z2783 117) 118),(R u118 (R u117 Z2783 117) 118)⟩,Z3833⟩,⟨⟨(R u4 Z989 4),(R (R Z5327 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1998 u47 47),(R Z6844 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3000 57),(R (R Z7747 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4298,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,(R Z6865 u46 46),Z2010,Z2010⟩,⟨(R u57 Z3011 57),(R Z7759 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z248,(R Z4588 u106 106),Z248,Z248⟩,⟨(R Z1233 u96 96),(R (R Z5519 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2233 111),(R Z7049 u46 46),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3375⟩,⟨⟨(R Z487 u78 78),(R Z4848 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1470,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1470,Z1470⟩,⟨(R Z2581 u54 54),Z7259,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3647⟩,⟨⟨Z710,(R (R Z5030 u79 79) u109 109),Z710,Z710⟩,⟨(R Z1762 u106 106),Z5868,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u118 (R u117 Z2788 117) 118),(R Z7457 u46 46),(R u118 (R u117 Z2788 117) 118),(R u118 (R u117 Z2788 117) 118)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4358 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1090,Z5405,Z1090,Z1090⟩,⟨Z2057,Z6907,Z2057,Z2057⟩,⟨(R Z3075 u64 64),Z7821,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z310,Z4714,Z310,Z310⟩,⟨Z1299,(R Z5559 u109 109),Z1299,Z1299⟩,⟨Z2278,(R Z7078 u46 46),Z2278,Z2278⟩,Z3441⟩,⟨⟨(R u4 Z551 4),(R (R Z4882 u78 78) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1507,(R (R Z5646 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2659,Z7302,Z2659,Z2659⟩,Z3707⟩,⟨⟨(R Z779 u32 32),(R (R Z5075 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u4 Z1825 4),(R (R Z6669 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2880 u54 54) u64 64),(R (R Z7530 u64 64) u128 128),(R (R Z2880 u54 54) u64 64),(R (R Z2880 u54 54) u64 64)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4426 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1132,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1132,Z1132⟩,⟨Z2080,Z6940,Z2080,Z2080⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1335,(R (R Z5597 u32 32) u96 96),Z1335,Z1335⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z7151 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3536⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4956 u79 79) u91 91) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5713 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2690,Z7362,Z2690,Z2690⟩,Z3737⟩,⟨⟨Z882,(R Z5154 u106 106),Z882,Z882⟩,⟨(R u68 Z1862 68),(R (R Z6747 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2927 57),(R Z7639 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R (R Z3998 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4462 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1183,(R Z5498 u91 91),Z1183,Z1183⟩,⟨(R Z2161 u46 46),(R Z6997 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u1 Z401 1),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1398,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1398,Z1398⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7197,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3589⟩,⟨⟨Z653,(R (R (R Z4989 u32 32) u79 79) u96 96),Z653,Z653⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5776 u106 106),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2718,(R (R Z7422 u64 64) u128 128),Z2718,Z2718⟩,Z3787⟩,⟨⟨(R Z967 u91 91),(R (R Z5244 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u118 Z1962 118),(R Z6789 u46 46),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u57 Z2952 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4092 u79 79) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4311,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R (R Z5349 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,(R Z6879 u46 46),Z2030,Z2030⟩,⟨(R u57 Z3015 57),(R Z7783 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z254,(R Z4632 u109 109),Z254,Z254⟩,⟨(R u57 Z1242 57),Z5533,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z7058,Z2243,Z2243⟩,Z3385⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4857 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1474,(R (R Z5633 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u118 Z2599 118),(R Z7274 u46 46),(R u118 Z2599 118),(R u118 Z2599 118)⟩,Z3675⟩,⟨⟨Z717,(R Z5040 u79 79),Z717,Z717⟩,⟨Z1782,Z6125,Z1782,Z1782⟩,⟨(R u53 Z2809 53),(R Z7475 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4372 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1101 u54 54),Z5417,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2062,(R (R Z6916 u64 64) u128 128),Z2062,Z2062⟩,⟨Z3088,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4740 u78 78) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1310,Z5582,Z1310,Z1310⟩,⟨(R Z2290 u106 106),(R Z7103 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3458⟩,⟨⟨(R u4 Z560 4),(R Z4903 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1517,(R (R Z5650 u32 32) u96 96),Z1517,Z1517⟩,⟨(R (R Z2665 u113 113) u119 119),(R (R Z7319 u64 64) u128 128),(R (R Z2665 u113 113) u119 119),(R (R Z2665 u113 113) u119 119)⟩,Z3716⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z5115 u32 32) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1833 4),Z6718,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u118 Z2898 118),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u118 Z2898 118),(R u118 Z2898 118)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4434 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1146,(R (R Z5456 u91 91) u109 109),Z1146,Z1146⟩,⟨(R u57 Z2086 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R u68 Z367 68),(R Z4798 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1339,(R (R Z5601 u32 32) u96 96),Z1339,Z1339⟩,⟨(R (R Z2400 u78 78) u106 106),Z7173,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3547⟩,⟨⟨Z602,(R (R Z4969 u79 79) u106 106),Z602,Z602⟩,⟨Z1565,(R Z5729 u109 109),Z1565,Z1565⟩,⟨Z2697,(R (R Z7369 u64 64) u128 128),Z2697,Z2697⟩,Z3756⟩,⟨⟨Z901,(R Z5200 u109 109),Z901,Z901⟩,⟨(R u53 Z1874 53),(R (R Z6763 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2933 121),(R (R Z7651 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4014 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4484 u109 109),Z175,Z175⟩,⟨(R Z1207 u32 32),(R Z5506 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2210 u47 47),(R (R Z7008 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3325⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1419 u32 32),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 Z2484 111),(R (R Z7226 u64 64) u128 128),(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3595⟩,⟨⟨Z658,(R (R Z4994 u79 79) u109 109),Z658,Z658⟩,⟨(R u65 Z1694 65),(R Z5786 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2731 53),(R Z7430 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3801⟩,⟨⟨(R u4 Z976 4),Z5259,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u118 Z1966 118),(R Z6814 u46 46),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u57 Z2956 57),(R (R Z7711 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R Z4137 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4324 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),Z5362,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2038,Z6890,Z2038,Z2038⟩,⟨(R u121 Z3036 121),(R Z7799 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4676,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1270 121),Z5540,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,(R (R Z7067 u64 64) u128 128),Z2254,Z2254⟩,Z3418⟩,⟨⟨Z515,(R (R Z4864 u78 78) u106 106),Z515,Z515⟩,⟨(R (R Z1495 u85 85) u125 125),(R (R Z5637 u32 32) u96 96),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨(R Z2610 u113 113),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z2610 u113 113),(R Z2610 u113 113)⟩,Z3683⟩,⟨⟨(R Z729 u47 47),(R Z5045 u79 79),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1802,(R (R Z6489 u64 64) u128 128),Z1802,Z1802⟩,⟨(R u53 Z2819 53),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4386,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u118 Z1115 118),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨Z2067,Z6923,Z2067,Z2067⟩,⟨Z3098,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4744 u78 78) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1315,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1315,Z1315⟩,⟨(R Z2294 u106 106),Z7120,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3471⟩,⟨⟨(R u4 Z566 4),(R Z4920 u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1521 u32 32),(R Z5666 u106 106),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2670,(R Z7339 u46 46),Z2670,Z2670⟩,Z3722⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z5119 u32 32) u96 96) u109 109),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u4 Z1838 4),(R Z6727 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2914 57),(R (R Z7577 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z3915 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4444 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1161,(R (R Z5473 u91 91) u109 109),Z1161,Z1161⟩,⟨(R u121 Z2125 121),Z6973,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z3184 u46 46) u54 54) u64 64)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1346,(R (R Z5605 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u111 Z2444 111),Z7182,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3566⟩,⟨⟨Z615,(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),Z615,Z615⟩,⟨Z1569,(R Z5758 u106 106),Z1569,Z1569⟩,⟨Z2703,(R (R Z7387 u64 64) u128 128),Z2703,Z2703⟩,Z3763⟩,⟨⟨Z914,(R (R Z5235 u32 32) u96 96),Z914,Z914⟩,⟨Z1924,Z6770,Z1924,Z1924⟩,⟨(R u121 Z2944 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4063 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4560 u106 106) u109 109),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1215,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1215,Z1215⟩,⟨(R u111 Z2216 111),(R (R Z7026 u64 64) u128 128),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3341⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5621 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2491,(R (R Z7237 u64 64) u128 128),Z2491,Z2491⟩,Z3620⟩,⟨⟨Z666,(R Z5008 u79 79),Z666,Z666⟩,⟨Z1720,Z5814,Z1720,Z1720⟩,⟨(R u118 (R u117 Z2780 117) 118),(R Z7440 u46 46),(R u118 (R u117 Z2780 117) 118),(R u118 (R u117 Z2780 117) 118)⟩,Z3827⟩,⟨⟨(R u4 Z984 4),Z5281,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1972 u101 101),(R (R Z6828 u64 64) u128 128),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u121 Z2979 121),(R Z7737 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z4204 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4338 u91 91) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1078,(R Z5380 u106 106),Z1078,Z1078⟩,⟨Z2052,Z6901,Z2052,Z2052⟩,⟨Z3052,Z7806,Z3052,Z3052⟩⟩,⟨⟨Z301,Z4690,Z301,Z301⟩,⟨(R Z1282 u91 91),(R Z5548 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2267,Z7072,Z2267,Z2267⟩,Z3425⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4874 u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R Z5642 u32 32) u96 96),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨Z2635,Z7297,Z2635,Z2635⟩,Z3691⟩,⟨⟨Z760,(R Z5054 u79 79),Z760,Z760⟩,⟨Z1815,Z6515,Z1815,Z1815⟩,⟨Z2859,(R (R Z7511 u64 64) u128 128),Z2859,Z2859⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4410,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u118 Z1122 118),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2076,(R (R Z6931 u64 64) u128 128),Z2076,Z2076⟩,(R Z3103 u128 128)⟩,⟨⟨(R u4 Z346 4),(R (R Z4750 u78 78) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1328,(R (R Z5592 u32 32) u96 96),Z1328,Z1328⟩,⟨(R Z2320 u46 46),(R Z7133 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3527⟩,⟨⟨(R u68 Z581 68),(R (R Z4944 u79 79) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1544,(R Z5682 u109 109),Z1544,Z1544⟩,⟨Z2678,Z7353,Z2678,Z2678⟩,Z3729⟩,⟨⟨(R u65 Z840 65),(R (R Z5124 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),Z6736,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2920 57),(R Z7593 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4450 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1178 u85 85) u119 119),(R (R Z5484 u91 91) u109 109),(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨Z2150,Z6982,Z2150,Z2150⟩,Z3211⟩,⟨⟨(R u1 Z389 1),(R Z4822 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1364,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z1364,Z1364⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),Z7190,(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,Z3577⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z4985 u32 32) u79 79) u96 96),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1594,(R (R Z5764 u106 106) u109 109),Z1594,Z1594⟩,⟨Z2714,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2714,Z2714⟩,Z3780⟩,⟨⟨Z935,(R (R (R Z5239 u32 32) u96 96) u109 109),Z935,Z935⟩,⟨(R (R Z1948 u46 46) u54 54),Z6781,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2948 57),(R (R Z7677 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4071 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4574 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1229 u96 96),(R (R Z5515 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2222 111),(R (R Z7036 u64 64) u128 128),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3355⟩,⟨⟨Z461,(R Z4842 u78 78),Z461,Z461⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R (R Z5625 u32 32) u96 96) u109 109),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7247 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3637⟩,⟨⟨(R Z677 u46 46),(R (R Z5014 u79 79) u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1735,(R Z5837 u109 109),Z1735,Z1735⟩,⟨(R u118 (R u117 Z2784 117) 118),(R (R Z7452 u64 64) u128 128),(R u118 (R u117 Z2784 117) 118),(R u118 (R u117 Z2784 117) 118)⟩,Z3835⟩,⟨⟨(R u4 Z990 4),(R (R Z5340 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2000,(R (R Z6847 u64 64) u128 128),Z2000,Z2000⟩,⟨(R u57 Z3001 57),(R Z7750 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4274 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4302,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R (R Z5345 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u111 Z2012 111),(R Z6870 u46 46),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z3012 57),(R (R Z7762 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z249,Z4599,Z249,Z249⟩,⟨(R Z1234 u96 96),(R (R Z5520 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2234 111),(R (R Z7052 u64 64) u128 128),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3376⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4851 u78 78) u109 109),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1471,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1471,Z1471⟩,⟨(R Z2582 u54 54),Z7260,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3651⟩,⟨⟨Z711,(R (R Z5032 u79 79) u109 109),Z711,Z711⟩,⟨(R Z1763 u106 106),Z5871,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u118 (R u117 Z2789 117) 118),(R (R Z7460 u64 64) u128 128),(R u118 (R u117 Z2789 117) 118),(R u118 (R u117 Z2789 117) 118)⟩,Z3854⟩⟩,⟨⟨⟨Z35,(R Z4366 u91 91),Z35,Z35⟩,⟨Z1093,Z5406,Z1093,Z1093⟩,⟨Z2058,Z6908,Z2058,Z2058⟩,⟨(R Z3078 u64 64),(R (R Z7822 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),Z4726,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1300,(R Z5562 u109 109),Z1300,Z1300⟩,⟨Z2285,(R (R Z7081 u64 64) u128 128),Z2285,Z2285⟩,Z3451⟩,⟨⟨(R u4 Z554 4),(R Z4885 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1508,(R (R Z5647 u32 32) u96 96),Z1508,Z1508⟩,⟨(R (R Z2660 u113 113) u119 119),(R Z7303 u46 46),(R (R Z2660 u113 113) u119 119),(R (R Z2660 u113 113) u119 119)⟩,Z3708⟩,⟨⟨Z780,(R (R (R Z5089 u32 32) u91 91) u96 96),Z780,Z780⟩,⟨(R u4 Z1827 4),(R (R Z6685 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2881 u54 54) u64 64),(R Z7535 u46 46),(R (R Z2881 u54 54) u64 64),(R (R Z2881 u54 54) u64 64)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1134,Z1134⟩,⟨Z2081,Z6941,Z2081,Z2081⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1336,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1336,Z1336⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z7154 u46 46),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,Z3540⟩,⟨⟨(R u68 Z590 68),(R (R Z4957 u79 79) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5715 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2691,Z7364,Z2691,Z2691⟩,Z3738⟩,⟨⟨Z885,(R Z5157 u109 109),Z885,Z885⟩,⟨(R u68 Z1863 68),Z6751,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2928 57),Z7641,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R (R Z3999 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4464 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1186,(R Z5501 u91 91),Z1186,Z1186⟩,⟨(R Z2162 u46 46),(R (R Z7000 u64 64) u128 128),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1403,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1403,Z1403⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7198 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3591⟩,⟨⟨Z654,(R (R (R Z4990 u32 32) u79 79) u96 96),Z654,Z654⟩,⟨Z1659,(R Z5781 u106 106),Z1659,Z1659⟩,⟨(R u53 Z2726 53),Z7424,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3789⟩,⟨⟨(R Z968 u91 91),(R (R Z5245 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1963,(R (R Z6792 u64 64) u128 128),Z1963,Z1963⟩,⟨(R u57 Z2953 57),(R Z7693 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4100 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4314 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R (R Z5350 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2031,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2031,Z2031⟩,⟨(R u121 Z3026 121),(R Z7787 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z264,(R Z4638 u109 109),Z264,Z264⟩,⟨(R u57 Z1248 57),(R Z5534 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z7059,Z2245,Z2245⟩,Z3386⟩,⟨⟨Z493,(R Z4858 u78 78),Z493,Z493⟩,⟨Z1476,(R (R Z5634 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2601,(R (R Z7282 u64 64) u128 128),Z2601,Z2601⟩,Z3677⟩,⟨⟨Z719,(R Z5041 u79 79),Z719,Z719⟩,⟨Z1787,Z6245,Z1787,Z1787⟩,⟨(R u53 Z2810 53),(R (R Z7478 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4374,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1102 u54 54),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2064,Z6917,Z2064,Z2064⟩,⟨Z3092,(R (R Z7832 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R Z333 u79 79),(R (R (R Z4741 u78 78) u79 79) u106 106),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1311,Z5584,Z1311,Z1311⟩,⟨(R Z2291 u106 106),Z7108,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3467⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1518,(R (R Z5651 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2666,Z7323,Z2666,Z2666⟩,Z3718⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5116 u32 32) u96 96),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1834 4),Z6719,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u118 Z2901 118),Z7567,(R u118 Z2901 118),(R u118 Z2901 118)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,(R Z5462 u91 91),Z1151,Z1151⟩,⟨(R u57 Z2089 57),Z6965,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1340,(R (R Z5602 u32 32) u96 96),Z1340,Z1340⟩,⟨(R u111 Z2432 111),Z7176,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3550⟩,⟨⟨Z603,(R Z4972 u79 79),Z603,Z603⟩,⟨Z1566,Z5752,Z1566,Z1566⟩,⟨Z2699,(R Z7373 u46 46),Z2699,Z2699⟩,Z3758⟩,⟨⟨Z908,(R (R (R Z5209 u32 32) u91 91) u96 96),Z908,Z908⟩,⟨(R u53 Z1879 53),Z6764,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2934 121),(R Z7656 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4496,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1209,(R Z5508 u91 91),Z1209,Z1209⟩,⟨(R Z2212 u47 47),(R (R Z7015 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3331⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1420 u32 32),(R (R Z5618 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 Z2485 111),Z7228,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3596⟩,⟨⟨Z660,(R Z4999 u79 79),Z660,Z660⟩,⟨(R u65 Z1700 65),(R Z5788 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2732 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3806⟩,⟨⟨(R u4 Z978 4),Z5261,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u118 Z1967 118),Z6819,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u121 Z2973 121),(R (R Z7726 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R (R Z4138 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4326 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),(R Z5365 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2040,Z6892,Z2040,Z2040⟩,⟨(R u121 Z3037 121),Z7801,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z277,Z4682,Z277,Z277⟩,⟨(R u121 Z1271 121),(R Z5542 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2256,Z7068,Z2256,Z2256⟩,Z3420⟩,⟨⟨Z517,(R (R Z4865 u78 78) u106 106),Z517,Z517⟩,⟨(R Z1496 u125 125),(R (R Z5638 u32 32) u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2613,(R (R Z7292 u64 64) u128 128),Z2613,Z2613⟩,Z3684⟩,⟨⟨(R Z731 u47 47),(R Z5048 u79 79),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1808,(R (R Z6491 u64 64) u128 128),Z1808,Z1808⟩,⟨(R u53 Z2820 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4390 u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1116,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1116,Z1116⟩,⟨Z2070,Z6926,Z2070,Z2070⟩,⟨(R Z3099 u128 128),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4746 u78 78) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1319,(R (R Z5589 u32 32) u96 96),Z1319,Z1319⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7124 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3472⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1531,(R Z5667 u106 106),Z1531,Z1531⟩,⟨Z2671,(R (R Z7342 u64 64) u128 128),Z2671,Z2671⟩,Z3725⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5120 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u68 Z1848 68),(R (R Z6730 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2916 57),(R Z7584 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z3974 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4445 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1163,(R Z5477 u91 91),Z1163,Z1163⟩,⟨(R (R Z2131 u106 106) u109 109),Z6976,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,Z3203⟩,⟨⟨(R u68 Z378 68),(R (R Z4816 u78 78) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1347,(R (R Z5606 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),Z7183,(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,Z3568⟩,⟨⟨Z620,(R (R (R Z4982 u32 32) u79 79) u96 96),Z620,Z620⟩,⟨Z1570,(R Z5759 u106 106),Z1570,Z1570⟩,⟨Z2709,(R Z7388 u46 46),Z2709,Z2709⟩,Z3775⟩,⟨⟨Z915,(R (R Z5236 u32 32) u96 96),Z915,Z915⟩,⟨Z1928,(R Z6775 u46 46),Z1928,Z1928⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u125 125),(R Z7669 u46 46),(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R u121 (R Z2945 u113 113) 121) u125 125)⟩,(R Z4066 u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4566 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1218,(R (R Z5512 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2219,(R Z7027 u46 46),Z2219,Z2219⟩,Z3351⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5622 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2493,Z7238,Z2493,Z2493⟩,Z3632⟩,⟨⟨Z669,(R Z5010 u79 79),Z669,Z669⟩,⟨Z1726,Z5816,Z1726,Z1726⟩,⟨(R u118 (R u117 Z2781 117) 118),(R (R Z7443 u64 64) u128 128),(R u118 (R u117 Z2781 117) 118),(R u118 (R u117 Z2781 117) 118)⟩,Z3829⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1977,Z6830,Z1977,Z1977⟩,⟨(R u121 Z2981 121),(R (R Z7740 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4261 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4346 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,(R Z5381 u106 106),Z1082,Z1082⟩,⟨Z2053,Z6902,Z2053,Z2053⟩,⟨Z3072,(R Z7808 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z302,Z4692,Z302,Z302⟩,⟨Z1288,(R Z5551 u109 109),Z1288,Z1288⟩,⟨Z2268,Z7073,Z2268,Z2268⟩,Z3427⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4876 u78 78) u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1500,(R (R Z5643 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2639,Z7298,Z2639,Z2639⟩,Z3692⟩,⟨⟨Z762,(R Z5055 u79 79),Z762,Z762⟩,⟨Z1816,(R Z6517 u46 46),Z1816,Z1816⟩,⟨Z2865,(R Z7518 u46 46),Z2865,Z2865⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4421 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1123 u85 85),(R (R (R Z5438 u32 32) u91 91) u96 96),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z2077,Z6934,Z2077,Z2077⟩,(R Z3104 u128 128)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1329,(R (R Z5594 u32 32) u96 96),Z1329,Z1329⟩,⟨(R Z2321 u47 47),(R (R Z7136 u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3530⟩,⟨⟨(R u68 Z583 68),(R Z4948 u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5685 u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2679,Z7357,Z2679,Z2679⟩,Z3732⟩,⟨⟨(R u65 Z851 65),(R (R Z5125 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),Z6738,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2921 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4454 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1179 u85 85) u119 119),(R (R Z5485 u91 91) u109 109),(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨Z2151,Z6983,Z2151,Z2151⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4825 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1367,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1367,Z1367⟩,⟨Z2454,Z7191,Z2454,Z2454⟩,Z3579⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z4986 u32 32) u79 79) u96 96),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5765 u106 106) u109 109),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2715,Z7400,Z2715,Z2715⟩,Z3782⟩,⟨⟨Z950,(R (R Z5240 u32 32) u96 96),Z950,Z950⟩,⟨(R (R Z1949 u46 46) u54 54),Z6783,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2949 57),(R (R Z7681 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R (R Z4072 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R (R Z225 u85 85) u101 101),(R Z4578 u106 106),(R (R Z225 u85 85) u101 101),(R (R Z225 u85 85) u101 101)⟩,⟨(R Z1230 u96 96),(R (R Z5516 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2224,Z7038,Z2224,Z2224⟩,Z3357⟩,⟨⟨Z462,(R Z4843 u78 78),Z462,Z462⟩,⟨(R Z1446 u96 96),(R (R (R Z5626 u32 32) u96 96) u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7248,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3641⟩,⟨⟨Z706,(R (R Z5017 u79 79) u106 106),Z706,Z706⟩,⟨Z1736,Z5855,Z1736,Z1736⟩,⟨(R u118 (R u117 Z2785 117) 118),Z7453,(R u118 (R u117 Z2785 117) 118),(R u118 (R u117 Z2785 117) 118)⟩,Z3837⟩,⟨⟨(R u68 Z999 68),(R (R Z5341 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2001 u47 47),(R Z6852 u46 46),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3002 57),(R (R Z7753 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4282 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4303,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1010 68),(R (R Z5346 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u111 Z2021 111),(R (R Z6873 u64 64) u128 128),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z3013 57),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z250,(R Z4628 u109 109),Z250,Z250⟩,⟨Z1235,Z5530,Z1235,Z1235⟩,⟨Z2239,Z7053,Z2239,Z2239⟩,Z3380⟩,⟨⟨(R Z490 u106 106),(R Z4852 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1472,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1472,Z1472⟩,⟨(R Z2585 u54 54),(R Z7261 u46 46),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3671⟩,⟨⟨Z713,(R (R Z5035 u79 79) u109 109),Z713,Z713⟩,⟨(R Z1764 u106 106),Z6077,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2807 53),(R Z7464 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4369 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1098 u54 54),Z5407,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2060,Z6910,Z2060,Z2060⟩,⟨Z3086,(R Z7823 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R Z329 u79 79),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1302,(R Z5563 u109 109),Z1302,Z1302⟩,⟨Z2287,(R Z7091 u46 46),Z2287,Z2287⟩,Z3452⟩,⟨⟨(R u4 Z555 4),(R Z4890 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1509,(R (R Z5648 u32 32) u96 96),Z1509,Z1509⟩,⟨(R (R Z2661 u113 113) u119 119),(R (R Z7306 u64 64) u128 128),(R (R Z2661 u113 113) u119 119),(R (R Z2661 u113 113) u119 119)⟩,Z3710⟩,⟨⟨(R Z783 u32 32),(R (R Z5094 u91 91) u109 109),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1828 4),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2883 u54 54) u64 64),(R Z7542 u46 46),(R (R Z2883 u54 54) u64 64),(R (R Z2883 u54 54) u64 64)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1135,(R Z5452 u91 91),Z1135,Z1135⟩,⟨Z2082,(R Z6942 u46 46),Z2082,Z2082⟩,Z3158⟩,⟨⟨(R u68 Z365 68),(R Z4793 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1337,(R (R Z5599 u32 32) u96 96),Z1337,Z1337⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z7159 u46 46),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3545⟩,⟨⟨(R u68 Z592 68),(R (R Z4964 u79 79) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1553,Z5720,Z1553,Z1553⟩,⟨Z2692,Z7365,Z2692,Z2692⟩,Z3739⟩,⟨⟨Z887,Z5192,Z887,Z887⟩,⟨(R u68 Z1864 68),Z6755,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2929 57),(R (R Z7642 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R (R Z4000 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4466 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1198,(R Z5504 u91 91),Z1198,Z1198⟩,⟨Z2189,Z7004,Z2189,Z2189⟩,(R u111 Z3256 111)⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1404,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1404,Z1404⟩,⟨(R u111 Z2481 111),(R (R Z7201 u64 64) u128 128),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3593⟩,⟨⟨Z655,(R Z4991 u79 79),Z655,Z655⟩,⟨(R u1 Z1663 1),(R Z5783 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),Z7425,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3791⟩,⟨⟨(R Z969 u91 91),Z5247,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u118 Z1964 118),(R (R Z6805 u64 64) u128 128),(R u118 Z1964 118),(R u118 Z1964 118)⟩,⟨(R u57 Z2954 57),(R (R Z7696 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4116 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R (R Z5351 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2032,Z6886,Z2032,Z2032⟩,⟨(R u121 Z3027 121),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z270,(R Z4648 u109 109),Z270,Z270⟩,⟨Z1256,Z5538,Z1256,Z1256⟩,⟨Z2248,Z7062,Z2248,Z2248⟩,Z3413⟩,⟨⟨Z512,(R (R Z4859 u78 78) u106 106),Z512,Z512⟩,⟨Z1479,(R (R Z5635 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2602,(R (R Z7286 u64 64) u128 128),Z2602,Z2602⟩,Z3680⟩,⟨⟨Z722,(R Z5042 u79 79),Z722,Z722⟩,⟨Z1788,(R (R Z6345 u64 64) u128 128),Z1788,Z1788⟩,⟨(R u53 Z2817 53),(R Z7479 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4378,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1113,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1113,Z1113⟩,⟨Z2065,Z6920,Z2065,Z2065⟩,⟨Z3093,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z334,(R (R Z4742 u78 78) u79 79),Z334,Z334⟩,⟨Z1313,Z5586,Z1313,Z1313⟩,⟨(R Z2292 u106 106),(R Z7114 u46 46),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3469⟩,⟨⟨(R u4 Z563 4),(R (R Z4911 u79 79) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1519,(R (R Z5652 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2667,(R Z7328 u46 46),Z2667,Z2667⟩,Z3719⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z5117 u32 32) u96 96) u106 106),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1836 4),Z6722,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2904,(R Z7574 u46 46),Z2904,Z2904⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1155,(R Z5463 u91 91),Z1155,Z1155⟩,⟨(R u57 Z2095 57),(R Z6967 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3182 u46 46) u54 54) u64 64)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1342,(R (R Z5603 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u111 Z2433 111),Z7177,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3560⟩,⟨⟨Z609,(R (R (R Z4979 u32 32) u79 79) u96 96),Z609,Z609⟩,⟨Z1567,(R (R Z5753 u106 106) u109 109),Z1567,Z1567⟩,⟨Z2700,(R Z7379 u46 46),Z2700,Z2700⟩,Z3759⟩,⟨⟨Z911,(R Z5211 u91 91),Z911,Z911⟩,⟨(R u53 Z1885 53),Z6767,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2937 121),(R (R Z7659 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4052 u79 79)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4506,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1211,(R (R Z5509 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2213,(R Z7018 u46 46),Z2213,Z2213⟩,Z3333⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1435,(R (R Z5619 u32 32) u96 96),Z1435,Z1435⟩,⟨(R u111 Z2487 111),Z7229,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3602⟩,⟨⟨Z663,(R Z5000 u79 79),Z663,Z663⟩,⟨(R (R Z1706 u101 101) u113 113),(R Z5791 u109 109),(R (R Z1706 u101 101) u113 113),(R (R Z1706 u101 101) u113 113)⟩,⟨(R u53 Z2735 53),Z7434,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3823⟩,⟨⟨(R u4 Z980 4),Z5262,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1968,Z6820,Z1968,Z1968⟩,⟨(R u121 Z2974 121),(R Z7728 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4330 u91 91) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z5376 u106 106),Z1076,Z1076⟩,⟨Z2044,(R Z6897 u46 46),Z2044,Z2044⟩,⟨(R u121 Z3039 121),(R (R Z7802 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z279 u78 78),Z4683,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z5543 u106 106) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2264,Z7070,Z2264,Z2264⟩,Z3422⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4868 u78 78) u109 109),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R Z1497 u85 85) u125 125),(R (R Z5640 u32 32) u96 96),(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,⟨Z2623,Z7295,Z2623,Z2623⟩,Z3686⟩,⟨⟨Z758,(R Z5050 u79 79),Z758,Z758⟩,⟨Z1813,Z6501,Z1813,Z1813⟩,⟨(R u53 Z2821 53),Z7503,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4398,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u118 Z1117 118),(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),(R u118 Z1117 118),(R u118 Z1117 118)⟩,⟨Z2071,Z6927,Z2071,Z2071⟩,(R Z3100 u128 128)⟩,⟨⟨(R u4 Z341 4),(R (R Z4747 u78 78) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1320,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1320,Z1320⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z7127 u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3475⟩,⟨⟨(R u68 Z577 68),(R (R Z4927 u79 79) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1533,(R Z5669 u106 106),Z1533,Z1533⟩,⟨Z2675,Z7344,Z2675,Z2675⟩,Z3726⟩,⟨⟨(R u1 Z817 1),(R (R Z5121 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1851 68),Z6732,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2917 57),Z7586,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z3976 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4446 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1172,(R Z5479 u91 91),Z1172,Z1172⟩,⟨Z2138,(R Z6978 u46 46),Z2138,Z2138⟩,(R u118 Z3204 118)⟩,⟨⟨(R u68 Z379 68),(R (R Z4818 u78 78) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1349,(R (R Z5607 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),(R Z7184 u46 46),(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,Z3569⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1571,(R Z5760 u106 106),Z1571,Z1571⟩,⟨Z2710,(R (R Z7391 u64 64) u128 128),Z2710,Z2710⟩,Z3776⟩,⟨⟨Z916,(R (R (R Z5237 u32 32) u96 96) u106 106),Z916,Z916⟩,⟨Z1937,(R (R Z6778 u64 64) u128 128),Z1937,Z1937⟩,⟨Z2946,(R (R Z7672 u64 64) u128 128),Z2946,Z2946⟩,(R (R (R Z4069 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4567 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1221,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1221,Z1221⟩,⟨(R u111 Z2220 111),(R (R Z7030 u64 64) u128 128),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3352⟩,⟨⟨Z440,(R Z4838 u78 78),Z440,Z440⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5623 u32 32) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2495,Z7239,Z2495,Z2495⟩,Z3633⟩,⟨⟨(R Z674 u46 46),(R (R Z5012 u79 79) u106 106),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1729,(R Z5829 u109 109),Z1729,Z1729⟩,⟨(R u118 (R u117 Z2782 117) 118),Z7444,(R u118 (R u117 Z2782 117) 118),(R u118 (R u117 Z2782 117) 118)⟩,Z3830⟩,⟨⟨(R u4 Z987 4),(R (R Z5319 u91 91) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,(R Z6835 u46 46),Z1984,Z1984⟩,⟨Z2999,(R Z7744 u46 46),Z2999,Z2999⟩,(R (R Z4262 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4350 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,(R Z5382 u109 109),Z1087,Z1087⟩,⟨Z2055,Z6905,Z2055,Z2055⟩,⟨(R Z3073 u64 64),(R Z7813 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z303,Z4694,Z303,Z303⟩,⟨Z1289,Z5555,Z1289,Z1289⟩,⟨Z2274,Z7076,Z2274,Z2274⟩,Z3428⟩,⟨⟨Z546,(R (R Z4879 u78 78) u109 109),Z546,Z546⟩,⟨Z1505,(R (R Z5644 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2648,Z7299,Z2648,Z2648⟩,Z3694⟩,⟨⟨Z765,(R Z5056 u79 79),Z765,Z765⟩,⟨Z1818,(R Z6519 u46 46),Z1818,Z1818⟩,⟨Z2869,(R (R Z7521 u64 64) u128 128),Z2869,Z2869⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4422 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1129,Z1129⟩,⟨Z2078,Z6935,Z2078,Z2078⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z4758 u78 78) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1330,(R (R Z5595 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2388,(R Z7141 u46 46),Z2388,Z2388⟩,Z3531⟩,⟨⟨(R u68 Z586 68),(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1548 u96 96),Z5700,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2680,(R Z7358 u46 46),Z2680,Z2680⟩,Z3733⟩,⟨⟨(R (R Z859 u85 85) u113 113),(R (R Z5126 u32 32) u96 96),(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,⟨(R u68 Z1859 68),Z6740,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2922 57),(R Z7601 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4458 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1181 u85 85) u119 119),(R (R Z5486 u91 91) u109 109),(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨(R Z2157 u46 46),(R Z6988 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1394,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1394,Z1394⟩,⟨Z2472,Z7193,Z2472,Z2472⟩,Z3585⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4987 u32 32) u79 79) u96 96),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5766 u106 106) u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2716,Z7401,Z2716,Z2716⟩,Z3784⟩,⟨⟨(R Z964 u91 91),(R (R Z5242 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6784,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2950 57),(R Z7683 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4076 u79 79)⟩⟩,⟨⟨⟨Z228,(R Z4579 u106 106),Z228,Z228⟩,⟨Z1231,(R (R Z5517 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u111 Z2228 111),Z7042,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3359⟩,⟨⟨Z464,(R Z4845 u78 78),Z464,Z464⟩,⟨Z1447,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1447,Z1447⟩,⟨Z2560,(R Z7253 u46 46),Z2560,Z2560⟩,Z3642⟩,⟨⟨Z707,(R (R Z5019 u79 79) u106 106),Z707,Z707⟩,⟨(R Z1760 u106 106),Z5862,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u118 (R u117 Z2786 117) 118),Z7455,(R u118 (R u117 Z2786 117) 118),(R u118 (R u117 Z2786 117) 118)⟩,Z3839⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2003 u47 47),(R (R Z6855 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z3003 57),(R Z7755 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4290⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24714 ok24714)
