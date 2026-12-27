import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s15869 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117004865827668044) (lf 90117) (lf 90117)) (node (lf 135802102669463) (lf 7231952427191074488352) (lf 135802102669463) (lf 135802102669463)) (lf 123709823844512) (lf 8926511204)) (node (node (lf 9597698182) (lf 7305577262904345001996) (lf 9597698182) (lf 9597698182)) (node (lf 12819341473) (lf 990895278289190972) (lf 12819341473) (lf 12819341473)) (lf 16712130775) (lf 119855223881756)) (node (node (lf 14563877013) (lf 720654011073822734) (lf 14563877013) (lf 14563877013)) (lf 14430134419) (lf 3178801) (lf 14362001492)) (node (node (lf 11342766245) (lf 7010609506107596963860) (lf 11342766245) (lf 11342766245)) (lf 120960977617050) (lf 3457387) (lf 8265060178308352278580))) (node (node (node (lf 1597603) (lf 1135030259721961550) (lf 1597603) (lf 1597603)) (node (lf 101717107974313) (lf 990879885126402080) (lf 101717107974313) (lf 101717107974313)) (lf 811051) (lf 16643981340)) (node (node (lf 3422724115) (lf 8191048000041778364428) (lf 3422724115) (lf 3422724115)) (node (lf 1630279) (lf 8191345269503022563398) (lf 1630279) (lf 1630279)) (lf 1007675) (lf 639022)) (node (node (lf 33537051025429) (lf 882783597659455502) (lf 33537051025429) (lf 33537051025429)) (lf 52232641372183) (lf 3326265) (lf 14630551642)) (node (node (lf 34637904994319) (lf 8191345242015231868948) (lf 34637904994319) (lf 34637904994319)) (lf 51132995575837) (lf 3391869) (lf 981883683269722164))) (node (node (node (lf 1368199) (lf 136347898544212) (lf 1368199) (lf 1368199)) (node (lf 94905178115550791936065562) (lf 7231970444888118886438) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 2023669) (lf 1135007169977434140)) (node (node (lf 810731505810817156) (lf 8117414146134136815628) (lf 810731505810817156) (lf 810731505810817156)) (lf 14564270277) (lf 211114689265760) (lf 12080627764)) (node (node (lf 85837127663780156267462668) (lf 6789095454835348815892) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 9076798001593970114710) (lf 3244369) (lf 1032294)) (node (node (lf 1482805) (lf 7010483408616565243930) (lf 1482805) (lf 1482805)) (lf 69825498701903) (lf 9060384796) (lf 1135007169977679926))) (node (node (node (lf 1812045835) (lf 120952923586608) (lf 1812045835) (lf 1812045835)) (node (lf 1548475) (lf 7231970454783723536440) (lf 1548475) (lf 1548475)) (lf 7852564533) (lf 119852807864348)) (node (node (lf 1677910037) (lf 6051198666989325418510) (lf 1677910037) (lf 1677910037)) (lf 44535523106831) (lf 3162391) (lf 13690847308)) (node (node (lf 12148056227) (lf 7969714097152671875092) (lf 12148056227) (lf 12148056227)) (lf 1008925627905540248) (lf 3539291) (lf 138546787287086)) (node (node (lf 9002857885867424759972) (lf 8117450182627737239578) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510321753) (lf 1106020) (lf 1008908577555513402)))) (node (node (node (node (lf 548875) (lf 9298167931624653324364) (lf 548875) (lf 548875)) (node (lf 7010591510958326464662) (lf 8117414157129253093408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13134604257418382426148) (lf 138547525828732)) (node (node (lf 5435957263) (lf 8191020978444014092300) (lf 5435957263) (lf 5435957263)) (node (lf 104466222612640) (lf 8117459209618201296958) (lf 104466222612640) (lf 104466222612640)) (lf 8121147481) (lf 136347495727132)) (node (node (lf 1269787) (lf 6936723447322287325198) (lf 1269787) (lf 1269787)) (lf 48933972369429) (lf 3391797) (lf 835668)) (node (node (lf 1384613) (lf 855765298430066708) (lf 1384613) (lf 1384613)) (lf 53332555816989) (lf 3359091) (lf 98961684283444))) (node (node (node (lf 303109) (lf 1135043453861691470) (lf 303109) (lf 303109)) (node (lf 16711622839) (lf 8191345248612301635616) (lf 16711622839) (lf 16711622839)) (lf 7315693645) (lf 5234868252)) (node (node (lf 12013707411) (lf 6936696424625011425292) (lf 12013707411) (lf 12013707411)) (node (lf 109964519030918) (lf 8191345279398627213400) (lf 109964519030918) (lf 109964519030918)) (lf 16980541660) (lf 819246)) (node (node (lf 51131384569883) (lf 972855590743834638) (lf 51131384569883) (lf 51131384569883)) (lf 135804653084887) (lf 3473723) (lf 14630764634)) (node (node (lf 1466419) (lf 720658409120333846) (lf 1466419) (lf 1466419)) (lf 139103322218715) (lf 3506557) (lf 1135006070466183220))) (node (node (node (lf 1187975) (lf 1135024762298269782) (lf 1187975) (lf 1187975)) (node (lf 105015911276699) (lf 8117450189224807006246) (lf 105015911276699) (lf 105015911276699)) (lf 2023603) (lf 102261292744732)) (node (node (lf 98966248267908) (lf 8117423153333391573004) (lf 98966248267908) (lf 98966248267908)) (lf 6107537483) (lf 3211529) (lf 138550679928886)) (node (node (lf 15100813465) (lf 693635711844433940) (lf 15100813465) (lf 15100813465)) (lf 66526963769429) (lf 3490133) (lf 98961684070446)) (node (node (lf 33538661720085) (lf 8191075029336124031002) (lf 33538661720085) (lf 33538661720085)) (lf 69825364418639) (lf 138547525812252) (lf 981884782781349942))) (node (node (node (lf 10403045515) (lf 7010402336126691033100) (lf 10403045515) (lf 10403045515)) (node (lf 16980091067) (lf 990893079265935416) (lf 16980091067) (lf 16980091067)) (lf 16980549813) (lf 138546787237916)) (node (node (lf 2214797333) (lf 8117234003248553295886) (lf 2214797333) (lf 2214797333)) (lf 44535523156041) (lf 3293463) (lf 123158993305676)) (node (node (lf 56628540203047) (lf 6789140490831622602772) (lf 56628540203047) (lf 56628540203047)) (lf 1794139) (lf 3391845) (lf 1135030259721961518)) (node (node (lf 1499191) (lf 999883785980477466) (lf 1499191) (lf 1499191)) (lf 53332287299617) (lf 16912539772) (lf 963872583295090746)))) (node (node (node (node (lf 1204359) (lf 1135019264605732940) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651826838) (lf 8117423164328507850784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13208400238163494748198) (lf 12482723868)) (node (node (lf 3288604689) (lf 6125012663782550487052) (lf 3288604689) (lf 3288604689)) (node (lf 4765294659) (lf 8191246189211708604484) (lf 4765294659) (lf 4765294659)) (lf 13872496543863466033208) (lf 138546787434524)) (node (node (lf 119857170497674) (lf 78070694674446) (lf 119857170497674) (lf 119857170497674)) (lf 102762974726248130400632852) (lf 3522869) (lf 119861129461846)) (node (node (lf 12617810060) (lf 8191237155624174780436) (lf 12617810060) (lf 12617810060)) (lf 51133398229021) (lf 3506547) (lf 98964502855732))) (node (node (node (lf 1351813) (lf 1135026961187029076) (lf 1351813) (lf 1351813)) (node (lf 16711622825) (lf 7231970443788607258660) (lf 16711622825) (lf 16711622825)) (lf 958515) (lf 8456093724)) (node (node (lf 14161207443) (lf 7969714092754625363980) (lf 14161207443) (lf 14161207443)) (lf 5436416071) (lf 8523800671) (lf 100067638165556)) (node (node (lf 33537319477261) (lf 8191345238716696985614) (lf 33537319477261) (lf 33537319477261)) (lf 122609976631447) (lf 3547567) (lf 138553498501216)) (node (node (lf 12282405043) (lf 8117450180428713984022) (lf 12282405043) (lf 12282405043)) (lf 138553499295962) (lf 3408255) (lf 1135006070600597556))) (node (node (node (lf 1253521) (lf 119855223980122) (lf 1253521) (lf 1253521)) (node (lf 103366643826842) (lf 8191327237512327004198) (lf 103366643826842) (lf 103366643826842)) (lf 8389599349) (lf 981896874993221660)) (node (node (lf 84023517546404981246148614) (lf 8191246158425383026700) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 100344827939109294114947140) (lf 3260685) (lf 12482936890)) (node (node (lf 2617548835) (lf 6125039689778361270292) (lf 2617548835) (lf 2617548835)) (lf 123709622509769) (lf 3227993) (lf 1116992771199516718)) (node (node (lf 103916265447573) (lf 8117315074638915878938) (lf 103916265447573) (lf 103916265447573)) (lf 15034212566) (lf 12214919222) (lf 100064014680118))) (node (node (node (lf 112709673787531) (lf 5903624713299868942348) (lf 112709673787531) (lf 112709673787531)) (node (lf 1564735) (lf 7231979464182001549372) (lf 1564735) (lf 1564735)) (lf 8121147479) (lf 6711574556)) (node (node (lf 5972959257) (lf 6789077437138304417806) (lf 5972959257) (lf 5972959257)) (lf 12396644407632502259728) (lf 3178785) (lf 688206)) (node (node (lf 100066833784966) (lf 8191093040436098662420) (lf 100066833784966) (lf 100066833784966)) (lf 104576584816600607743361050) (lf 3539301) (lf 136347495743534)) (node (node (lf 93696104730989123407855638) (lf 6125057710773940551712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123710025212065) (lf 1135007170716205110) (lf 1008908579568877626)))) (node (node (node (node (lf 1335435) (lf 117656200593486) (lf 1335435) (lf 1335435)) (node (lf 11511025036863824265240) (lf 8117450185926272122912) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 893027) (lf 14630469660)) (node (node (lf 10805715087) (lf 7010456379322219577356) (lf 10805715087) (lf 10805715087)) (node (lf 1613893) (lf 8191345268403510935620) (lf 1613893) (lf 1613893)) (lf 1121531563521802424) (lf 12080021550)) (node (node (lf 18143888236557) (lf 8117414147233648443406) (lf 18143888236557) (lf 18143888236557)) (lf 1761367) (lf 3522871) (lf 136353804124246)) (node (node (lf 12617810060) (lf 990873288056635412) (lf 12617810060) (lf 12617810060)) (lf 53332555767837) (lf 3473785) (lf 1116991671688134708))) (node (node (node (lf 319495) (lf 136347495727188) (lf 319495) (lf 319495)) (node (lf 33539064422427) (lf 846767993437683750) (lf 33539064422427) (lf 33539064422427)) (lf 811091) (lf 98962757812252)) (node (node (lf 46732801122323) (lf 7010510422517748121612) (lf 46732801122323) (lf 46732801122323)) (lf 5973352521) (lf 8523849849) (lf 119858847760436)) (node (node (lf 51129237020685) (lf 8117243013746342936596) (lf 51129237020685) (lf 51129237020685)) (lf 8191327264458147414166) (lf 3457357) (lf 16912449636)) (node (node (lf 12282388643) (lf 6125039693076896153626) (lf 12282388643) (lf 12282388643)) (lf 53332690034775) (lf 3539327) (lf 1008906378532208694))) (node (node (node (lf 1646745) (lf 1135030259856408672) (lf 1646745) (lf 1646745)) (node (lf 68723570860085) (lf 999903577189630000) (lf 68723570860085) (lf 68723570860085)) (lf 8389566565) (lf 1135019264605519900)) (node (node (lf 819738705199775878) (lf 8191345237617185357836) (lf 819738705199775878) (lf 819738705199775878)) (lf 13758922892) (lf 3326223) (lf 12483084346)) (node (node (lf 97867676287139) (lf 7010483405318030360596) (lf 97867676287139) (lf 97867676287139)) (lf 136903762043033) (lf 3391835) (lf 1135019264605519918)) (node (node (lf 103915996881045) (lf 8191183115727181119514) (lf 103915996881045) (lf 103915996881045)) (lf 53332690018385) (lf 1106004) (lf 9298077849736501100602))) (node (node (node (lf 9961448974183116652550) (lf 6789068428839538032652) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 69823216672815) (lf 8117423179721670639676) (lf 69823216672815) (lf 69823216672815)) (lf 8523800631) (lf 117654589980700)) (node (node (lf 12416393367) (lf 5903651735997144842254) (lf 12416393367) (lf 12416393367)) (lf 6107603027) (lf 3260709) (lf 819278)) (node (node (lf 3288670247) (lf 990873288056373268) (lf 3288670247) (lf 3288670247)) (lf 122610245066907) (lf 3457383) (lf 819754096684089396)) (node (node (lf 101717107957911) (lf 747685502295261216) (lf 101717107957911) (lf 101717107957911)) (lf 1013431976714764448) (lf 138547525812302) (lf 1116994970625966138))))) (node (node (node (node (node (lf 286727) (lf 1135019264605585484) (lf 286727) (lf 286727)) (node (lf 105015642841239) (lf 7969822190140798730272) (lf 105015642841239) (lf 105015642841239)) (lf 827491) (lf 9060728932)) (node (node (lf 1187857) (lf 666609716033650700) (lf 1187857) (lf 1187857)) (node (lf 12819308705) (lf 999902477678149692) (lf 12819308705) (lf 12819308705)) (lf 16712130743) (lf 123152013983772)) (node (node (lf 12416458905) (lf 8117288046444081840142) (lf 12416458905) (lf 12416458905)) (lf 14698569923) (lf 3244337) (lf 14630469716)) (node (node (lf 12416524455) (lf 8117414150532183326740) (lf 12416524455) (lf 12416524455)) (lf 122060489244826) (lf 3506539) (lf 918833286741590068))) (node (node (node (lf 7158066364012550996100) (lf 138546787418190) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 136901614297269) (lf 999887084515360800) (lf 136901614297269) (lf 136901614297269)) (lf 614443) (lf 16912449564)) (node (node (lf 1812127763) (lf 6125039685380314759180) (lf 1812127763) (lf 1812127763)) (node (lf 56630687948871) (lf 990910671452045392) (lf 56630687948871) (lf 56630687948871)) (lf 2072701) (lf 688174)) (node (node (lf 51129237069845) (lf 8117450176030667472910) (lf 51129237069845) (lf 51129237069845)) (lf 103367511432038939215151174) (lf 3359035) (lf 14630568026)) (node (node (lf 34637770711055) (lf 5903651740395191353366) (lf 34637770711055) (lf 34637770711055)) (lf 68725718556701) (lf 3416479) (lf 9298167918430513791028))) (node (node (node (lf 1630343) (lf 138546921832532) (lf 1630343) (lf 1630343)) (node (lf 94905178124557991190806554) (lf 8117414160427787976742) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 2007251) (lf 100064014286876)) (node (node (lf 83572884127876) (lf 8191201122429109239820) (lf 83572884127876) (lf 83572884127876)) (lf 1646789) (lf 3416479) (lf 102266795671606)) (node (node (lf 1318945) (lf 6936669407425293664276) (lf 1318945) (lf 1318945)) (lf 1777753) (lf 3342673) (lf 138555109113976)) (node (node (lf 33538661834773) (lf 720660608143589402) (lf 33538661834773) (lf 33538661834773)) (lf 52232909938767) (lf 117656804573212) (lf 100064014532662))) (node (node (node (lf 1812062219) (lf 990899678416175172) (lf 1812062219) (lf 1812062219)) (node (lf 16980091067) (lf 8117450199120411656248) (lf 16980091067) (lf 16980091067)) (lf 7852433461) (lf 123151745400860)) (node (node (lf 2214797335) (lf 6124985643284297842702) (lf 2214797335) (lf 2214797335)) (lf 52232238784527) (lf 3211543) (lf 13690896460)) (node (node (lf 12148088997) (lf 8117288049742616723476) (lf 12148088997) (lf 12148088997)) (lf 1117015867454570648) (lf 3318163) (lf 8456405038)) (node (node (lf 9002857885867424759956) (lf 8117459189826991996954) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6510321745) (lf 1106022) (lf 1135009369000935482)))) (node (node (node (node (lf 286739) (lf 1008918475173527628) (lf 286739) (lf 286739)) (node (lf 9076653869361651925158) (lf 8191201133424225517600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 107598678076771388835266596) (lf 376860)) (node (node (lf 2214731789) (lf 5903633720499123699724) (lf 2214731789) (lf 2214731789)) (node (lf 12752224416) (lf 990896377800818750) (lf 12752224416) (lf 12752224416)) (lf 8121147449) (lf 138546787418140)) (node (node (lf 50031738724379) (lf 8117315068041846112270) (lf 50031738724379) (lf 50031738724379)) (lf 48933972254741) (lf 3424565) (lf 16643981396)) (node (node (lf 1515689) (lf 8117423157731438084116) (lf 1515689) (lf 1515689)) (lf 51133398294605) (lf 3391859) (lf 981883680853704756))) (node (node (node (lf 565253) (lf 136347898544206) (lf 565253) (lf 565253)) (node (lf 12416622761) (lf 90165322580004) (lf 12416622761) (lf 12416622761)) (lf 8389501005) (lf 5637521436)) (node (node (lf 14161191059) (lf 7010483400919983849484) (lf 14161191059) (lf 14161191059)) (lf 117661167575174) (lf 16980541628) (lf 16643981358)) (node (node (lf 18143888187405) (lf 990869989521752078) (lf 18143888187405) (lf 18143888187405)) (lf 122610110881943) (lf 3506491) (lf 15033204832)) (node (node (lf 3691421747) (lf 7969714098252183502870) (lf 3691421747) (lf 3691421747)) (lf 139103053766861) (lf 3539325) (lf 98964503035956))) (node (node (node (lf 1253511) (lf 9298167939321234718810) (lf 1253511) (lf 1253511)) (node (lf 104466222637234) (lf 972868784883367974) (lf 104466222637234) (lf 104466222637234)) (lf 1728691) (lf 102263037575196)) (node (node (lf 1237015) (lf 8191210129628363997196) (lf 1237015) (lf 1237015)) (lf 6107553867) (lf 3227913) (lf 12214845494)) (node (node (lf 15100813457) (lf 7969687075554907602964) (lf 15100813457) (lf 15100813457)) (lf 66526426865689) (lf 3408215) (lf 981883680853491758)) (node (node (lf 93091568025198314593337380) (lf 6789140494130157486106) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 123710025195735) (lf 9060728860) (lf 1008906380545622070))) (node (node (node (lf 1155085) (lf 8117206980551277395980) (lf 1155085) (lf 1155085)) (node (lf 1548469) (lf 999900278654894136) (lf 1548469) (lf 1548469)) (lf 138555110105268) (lf 8456355868)) (node (node (lf 3825410069) (lf 8191020979543525720078) (lf 3825410069) (lf 3825410069)) (lf 53331750412365) (lf 3277083) (lf 136353133035596)) (node (node (lf 88858040197222780681601030) (lf 7010501419716539875348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 104576584825608357357961290) (lf 3424613) (lf 123153758814254)) (node (node (lf 34638441930775) (lf 8117540254620284813338) (lf 34638441930775) (lf 34638441930775)) (lf 6510288929) (lf 1089662) (lf 9150566947541339553850)))) (node (node (node (node (lf 1335431) (lf 123151745450062) (lf 1335431) (lf 1335431)) (node (lf 9076653868811560468630) (lf 8191210140623480274976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2040009) (lf 13690830876)) (node (node (lf 5436088337) (lf 693631311650439180) (lf 5436088337) (lf 5436088337)) (node (lf 13356277955) (lf 990899676335702084) (lf 13356277955) (lf 13356277955)) (lf 16712130777) (lf 8456552476)) (node (node (lf 119859250946194) (lf 990869989521489934) (lf 119859250946194) (lf 119859250946194)) (lf 102762974708232082422267924) (lf 3408183) (lf 123159664394326)) (node (node (lf 1540260) (lf 8117459186528457113620) (lf 1540260) (lf 1540260)) (lf 68725718605853) (lf 3252619) (lf 981883680853753908))) (node (node (node (lf 1613957) (lf 119855223881812) (lf 1613957) (lf 1613957)) (node (lf 9150418326558640242840) (lf 8117450188125295378468) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 974947) (lf 918833285130780700)) (node (node (lf 12013756563) (lf 8117288045344570212364) (lf 12013756563) (lf 12013756563)) (lf 5973286983) (lf 8523800639) (lf 102266661453876)) (node (node (lf 51129505521677) (lf 5903633724897170210836) (lf 51129505521677) (lf 51129505521677)) (lf 122609976533143) (lf 3227975) (lf 15033417824)) (node (node (lf 12550840499) (lf 972859988790345750) (lf 12550840499) (lf 12550840499)) (lf 138553297944780) (lf 3441023) (lf 8264979114614571089974))) (node (node (node (lf 1384593) (lf 1135026961321525338) (lf 1384593) (lf 1384593)) (node (lf 104466155454618) (lf 101160438923312) (lf 104466155454618) (lf 104466155454618)) (lf 8121131109) (lf 1008918473160097820)) (node (node (lf 10256777044238889312262) (lf 990868890010124300) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 100344827939107644646129676) (lf 3162383) (lf 119859250413626)) (node (node (lf 3422855203) (lf 720657307461222420) (lf 3422855203) (lf 3422855203)) (lf 136904298930391) (lf 3277145) (lf 1008908577555300398)) (node (node (lf 134702859493557) (lf 990876586591256602) (lf 134702859493557) (lf 134702859493557)) (lf 14967062742) (lf 12483354682) (lf 1116992771602710582))) (node (node (node (lf 13758505101) (lf 6051198665889813790732) (lf 13758505101) (lf 13758505101)) (node (lf 34638576148527) (lf 7305766440476973973564) (lf 34638576148527) (lf 34638576148527)) (lf 8121147447) (lf 136347495596060)) (node (node (lf 5973155865) (lf 7305586271203111387150) (lf 5973155865) (lf 5973155865)) (lf 12396644407632368042000) (lf 3211553) (lf 14362001486)) (node (node (lf 100066766635142) (lf 6936723450620822208532) (lf 100066766635142) (lf 100066766635142)) (lf 104576584825607806998102042) (lf 3359079) (lf 1135043453861691438)) (node (node (lf 93696104730988573316399126) (lf 738678303040503840) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 123710025179297) (lf 102263507894330) (lf 1135009369001066554)))) (node (node (node (node (lf 1597579) (lf 1135026961187029070) (lf 1597579) (lf 1597579)) (node (lf 94300641405253634983526424) (lf 8117459193125526880288) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 893003) (lf 15033171996)) (node (node (lf 10805715085) (lf 693631313797922828) (lf 10805715085) (lf 10805715085)) (node (lf 55531042086981) (lf 990900775847329862) (lf 55531042086981) (lf 55531042086981)) (lf 1024123) (lf 12214255662)) (node (node (lf 33537319477275) (lf 8117423154432903200782) (lf 33537319477275) (lf 33537319477275)) (lf 52232775721031) (lf 3227961) (lf 138552827412566)) (node (node (lf 26941189349391) (lf 999880487445594132) (lf 26941189349391) (lf 26941189349391)) (lf 68725987057741) (lf 3187075) (lf 98964502904884))) (node (node (node (lf 581639) (lf 138546787418196) (lf 581639) (lf 581639)) (node (lf 94905178124558541550665770) (lf 990883183661023270) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 811059) (lf 98964502642716)) (node (node (lf 46731190542357) (lf 76971183046668) (lf 46731190542357) (lf 46731190542357)) (lf 13490512069) (lf 8523849825) (lf 123157382692916)) (node (node (lf 51131384569877) (lf 5903651739295679725588) (lf 51131384569877) (lf 51131384569877)) (lf 9076798002144061571222) (lf 3490125) (lf 1032292)) (node (node (lf 12282388627) (lf 720660605996105754) (lf 12282388627) (lf 12282388627)) (lf 53332690034767) (lf 3277185) (lf 1135007169977630774))) (node (node (node (lf 1646761) (lf 138546787434596) (lf 1646761) (lf 1646761)) (node (lf 68723570860061) (lf 990899676335603760) (lf 68723570860061) (lf 68723570860061)) (lf 8389566549) (lf 112158642372636)) (node (node (lf 963853893275631750) (lf 5534689832924518449166) (lf 963853893275631750) (lf 963853893275631750)) (lf 14765629580) (lf 3178773) (lf 136351925076026)) (node (node (lf 1351717) (lf 7231844334202947633172) (lf 1351717) (lf 1351717)) (lf 136904298930377) (lf 3440987) (lf 112158642372654)) (node (node (lf 134702859460773) (lf 8117414153830718210074) (lf 134702859460773) (lf 134702859460773)) (lf 6510338137) (lf 14362402902) (lf 918836587021303866))) (node (node (node (lf 9961593089371192508422) (lf 6936642381429482881036) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819325111) (lf 8191210156016643063868) (lf 12819325111) (lf 12819325111)) (lf 7986798679) (lf 1135024762163740700)) (node (node (lf 14563877015) (lf 8117261024846317568014) (lf 14563877015) (lf 14563877015)) (lf 5704933395) (lf 3309861) (lf 16643981390)) (node (node (lf 3288670245) (lf 999880487445331988) (lf 3288670245) (lf 3288670245)) (lf 122060556427474) (lf 3539303) (lf 837768495193604148)) (node (node (lf 105015777091735) (lf 828750296124882976) (lf 105015777091735) (lf 105015777091735)) (lf 1013431976714764448) (lf 123151745449989) (lf 1135009369135480890))))) (node (node (node (node (node (lf 155659) (lf 112158642438220) (lf 155659) (lf 155659)) (node (lf 105015642742935) (lf 8117396142730743578656) (lf 105015642742935) (lf 105015642742935)) (lf 843875) (lf 138547525812326)) (node (node (lf 2214731791) (lf 7969660049559096819724) (lf 2214731791) (lf 2214731791)) (node (lf 12685090977) (lf 8191327249606954909756) (lf 12685090977) (lf 12685090977)) (lf 16577650871) (lf 1135030259721961500)) (node (node (lf 14563942553) (lf 8191075022739054264334) (lf 14563942553) (lf 14563942553)) (lf 14698569875) (lf 3309873) (lf 15033172052)) (node (node (lf 1384615) (lf 8191201126827155750932) (lf 1384615) (lf 1384615)) (lf 1810525) (lf 3285391) (lf 9298077846437966217268))) (node (node (node (lf 106501) (lf 136347495743566) (lf 106501) (lf 106501)) (node (lf 12416639145) (lf 8117540257918819696672) (lf 12416639145) (lf 12416639145)) (lf 13355992207900459745322) (lf 1032220)) (node (node (lf 10134659219) (lf 720652909414711308) (lf 10134659219) (lf 10134659219)) (node (lf 98530627489893313900199942) (lf 999917870841004112) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 114852565098911132447113276) (lf 14630469678)) (node (node (lf 33537051025421) (lf 8191237152325639897102) (lf 33537051025421) (lf 33537051025421)) (lf 103367511432038939215151126) (lf 3391803) (lf 136354072559706)) (node (node (lf 1369121227842846736) (lf 8117261029244364079126) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 68725718491165) (lf 3441021) (lf 1008905281033994292))) (node (node (node (lf 335877) (lf 9150566962934502342742) (lf 335877) (lf 335877)) (node (lf 105016045559963) (lf 8117423167627042734118) (lf 105016045559963) (lf 105016045559963)) (lf 2007219) (lf 102259816349724)) (node (node (lf 810731505810817156) (lf 7305766414088694906892) (lf 810731505810817156) (lf 810731505810817156)) (lf 1777865) (lf 3514795) (lf 123157516910646)) (node (node (lf 1297089471455625232) (lf 7010456383720266088468) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 53332287348821) (lf 3375445) (lf 16644030584)) (node (node (lf 33538930286613) (lf 7969714100451206758426) (lf 33538930286613) (lf 33538930286613)) (lf 69825364451415) (lf 9060515868) (lf 963870382661222454))) (node (node (node (lf 9597722763) (lf 5903597691702104670220) (lf 9597722763) (lf 9597722763)) (node (lf 12685107381) (lf 8117459206319666413624) (lf 12685107381) (lf 12685107381)) (lf 16980582645) (lf 6711525404)) (node (node (lf 3825410071) (lf 7010429358823966933006) (lf 3825410071) (lf 3825410071)) (lf 52232104501263) (lf 3227927) (lf 117661435084876)) (node (node (lf 810740302977712260) (lf 8191075026037589147668) (lf 810740302977712260) (lf 810740302977712260)) (lf 1117012018962432152) (lf 3514795) (lf 119855223881774)) (node (node (lf 9002839869819446395028) (lf 972862187813601306) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510321697) (lf 16643981317) (lf 102263037788218)))) (node (node (node (node (lf 1138821) (lf 112158642569292) (lf 1138821) (lf 1138821)) (node (lf 9076653869361651925142) (lf 7305766425083811184672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1612353544697692230) (lf 12080021532)) (node (node (lf 3288473613) (lf 8117243009348296425484) (lf 3288473613) (lf 3288473613)) (node (lf 12752191648) (lf 891820483728162884) (lf 12752191648) (lf 12752191648)) (lf 66528440164409) (lf 8456536092)) (node (node (lf 10404224881745549475850) (lf 8191102044336818536462) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 102762974726248130400632900) (lf 3473717) (lf 16912449620)) (node (node (lf 3959808043) (lf 8191210134026410508308) (lf 3959808043) (lf 3959808043)) (lf 68725718605909) (lf 3424627) (lf 1008905279020580916))) (node (node (node (lf 1155205) (lf 1117010363385823316) (lf 1155205) (lf 1155205)) (node (lf 12416622745) (lf 7231952429390097743908) (lf 12416622745) (lf 12416622745)) (lf 958563) (lf 119852807602204)) (node (node (lf 10403111059) (lf 7305631306099873546252) (lf 10403111059) (lf 10403111059)) (lf 1646665) (lf 16980345020) (lf 16912449582)) (node (node (lf 33537319477269) (lf 8117540248023215046670) (lf 33537319477269) (lf 33537319477269)) (lf 135804250415303) (lf 3522875) (lf 15033221216)) (node (node (lf 3959857203) (lf 8117288050842128351254) (lf 3959857203) (lf 3959857203)) (lf 139103322218701) (lf 3359103) (lf 9298276004821570879540))) (node (node (node (lf 1384583) (lf 1008926171754922074) (lf 1384583) (lf 1384583)) (node (lf 855787295844221082) (lf 990883183661285414) (lf 855787295844221082) (lf 855787295844221082)) (lf 135256306499762) (lf 112155421147164)) (node (node (lf 10256632912558071889926) (lf 8117450174931155845132) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1679437) (lf 3260681) (lf 112162668904506)) (node (node (lf 123156108083344) (lf 8117261028144852451348) (lf 123156108083344) (lf 123156108083344)) (lf 103971162662587912732344344) (lf 3424599) (lf 1008905279020367918)) (node (node (lf 93091568025198314593337364) (lf 8117306067439661121562) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 123160269373654) (lf 1105966) (lf 100064014663734))) (node (node (node (lf 9887580933094851559428) (lf 8190993956846249820172) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16980091061) (lf 8117540271112959230008) (lf 16980091061) (lf 16980091061)) (lf 8523817079) (lf 119852807913500)) (node (node (lf 5972893717) (lf 6051207674188580175886) (lf 5972893717) (lf 5972893717)) (lf 101553310987325458780586000) (lf 3375389) (lf 138552156323916)) (node (node (lf 92370185240710) (lf 7231862348601457147924) (lf 92370185240710) (lf 92370185240710)) (lf 104576584825608357357961242) (lf 3457381) (lf 138546787418158)) (node (node (lf 31339772698647) (lf 8191327230915257237530) (lf 31339772698647) (lf 31339772698647)) (lf 6510223393) (lf 1106046) (lf 9298140900131284402234)))) (node (node (node (node (lf 1597575) (lf 138546787287118) (lf 1597575) (lf 1597575)) (node (lf 1515577) (lf 882793493264105504) (lf 1515577) (lf 1515577)) (lf 2039977) (lf 688156)) (node (node (lf 5436219409) (lf 6789095450437302304780) (lf 5436219409) (lf 5436219409)) (node (lf 14161584323) (lf 999906875724660804) (lf 14161584323) (lf 14161584323)) (lf 16712114393) (lf 136347898544156)) (node (node (lf 119859250946186) (lf 999877188910448654) (lf 119859250946186) (lf 119859250946186)) (lf 102762974726246480931749908) (lf 3424567) (lf 14362116182)) (node (node (lf 1343628) (lf 8191246162823429537812) (lf 1343628) (lf 1343628)) (lf 53332555767885) (lf 3424633) (lf 1008905279020630068))) (node (node (node (lf 122887) (lf 1135030259721961556) (lf 122887) (lf 122887)) (node (lf 1531963) (lf 8191246171619522560036) (lf 1531963) (lf 1531963)) (lf 974931) (lf 98961281417244)) (node (node (lf 14161240211) (lf 8191075021639542636556) (lf 14161240211) (lf 14161240211)) (lf 5436416069) (lf 8523604031) (lf 112162266251316)) (node (node (lf 51131384602653) (lf 6789077440436839301140) (lf 51131384602653) (lf 51131384602653)) (lf 135804653068439) (lf 3260743) (lf 835684)) (node (node (lf 12148170899) (lf 999881586957221910) (lf 12148170899) (lf 12148170899)) (lf 138553499295948) (lf 3473791) (lf 9150422830154240180278))) (node (node (node (lf 1646737) (lf 1135030259721994336) (lf 1646737) (lf 1646737)) (node (lf 1548349) (lf 990895278289027120) (lf 1548349) (lf 1548349)) (lf 8121131093) (lf 112156897542172)) (node (node (lf 118209782161559) (lf 999876089399083020) (lf 118209782161559) (lf 118209782161559)) (lf 121509793800333) (lf 3244303) (lf 123157785346106)) (node (node (lf 11208532131) (lf 6789122476433113088020) (lf 11208532131) (lf 11208532131)) (lf 123709622509721) (lf 3342681) (lf 1116994970222805038)) (node (node (lf 134702591025317) (lf 7231952423892539605018) (lf 134702591025317) (lf 134702591025317)) (lf 1843297) (lf 13691314252) (lf 1135007170112225334))) (node (node (node (lf 918813498284261508) (lf 6124985642184786214924) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 69823216705591) (lf 855787288662622268) (lf 69823216705591) (lf 69823216705591)) (lf 8523800679) (lf 8456405020)) (node (node (lf 10268893333) (lf 8117243010447808053262) (lf 10268893333) (lf 10268893333)) (lf 1728595) (lf 3195173) (lf 14630469710)) (node (node (lf 1384489) (lf 7010510426915794632724) (lf 1384489) (lf 1384489)) (lf 122610379350227) (lf 3408231) (lf 136347898544174)) (node (node (lf 105015777091763) (lf 6789140497428692369440) (lf 105015777091763) (lf 105015777091763)) (lf 123709890961569) (lf 112159246417996) (lf 102263037919290)))) (node (node (node (node (lf 1335443) (lf 119855223881806) (lf 1335443) (lf 1335443)) (node (lf 11511308765289750265880) (lf 8191246169420499304480) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 892971) (lf 819228)) (node (node (lf 87970662170764) (lf 7969687071156861091852) (lf 87970662170764) (lf 87970662170764)) (node (lf 109964384813188) (lf 8117540278809540624454) (lf 109964384813188) (lf 109964384813188)) (lf 1040507) (lf 12482723886)) (node (node (lf 51129505521691) (lf 8191210130727875624974) (lf 51129505521691) (lf 51129505521691)) (lf 65427317923927) (lf 3277113) (lf 14362329174)) (node (node (lf 34637904994343) (lf 8117540251321749930004) (lf 34637904994343) (lf 34637904994343)) (lf 68725987057693) (lf 3219847) (lf 981883681524891700))) (node (node (node (lf 1171591) (lf 138546787434580) (lf 1171591) (lf 1171591)) (node (lf 94905178124558541550665754) (lf 999890383049981990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 679987) (lf 100060793061404)) (node (node (lf 46732801187861) (lf 990868890009862156) (lf 46732801187861) (lf 46732801187861)) (lf 14564270279) (lf 8523817057) (lf 136351522422836)) (node (node (lf 51131384569869) (lf 6125012668180596998164) (lf 51131384569869) (lf 51131384569869)) (lf 9076770979996205891734) (lf 3457359) (lf 16643981414)) (node (node (lf 12550824099) (lf 6789122479731647971354) (lf 12550824099) (lf 12550824099)) (lf 69825498701915) (lf 1105948) (lf 100064014483510))) (node (node (node (lf 7379454317793767374980) (lf 8456552548) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 68723570810909) (lf 118753162035248) (lf 68723570810909) (lf 68723570810909)) (lf 8389566517) (lf 5637783580)) (node (node (lf 963870386017198214) (lf 5682263785514463297550) (lf 963870386017198214) (lf 963870386017198214)) (lf 120960037978252) (lf 3195157) (lf 138550948364346)) (node (node (lf 10773132748219717271556) (lf 7305631310497920057364) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 136904298930329) (lf 3473755) (lf 138546787237934)) (node (node (lf 134702322458773) (lf 8191201130125690634266) (lf 134702322458773) (lf 134702322458773)) (lf 6510338129) (lf 14630838362) (lf 1135009369000886330))) (node (node (node (lf 79174434898054) (lf 7010429357724455305228) (lf 79174434898054) (lf 79174434898054)) (node (lf 12819316918) (lf 8117450201319434911804) (lf 12819316918) (lf 12819316918)) (lf 7986798647) (lf 117656200593436)) (node (node (lf 10805780629) (lf 6125039686479826386958) (lf 10805780629) (lf 10805780629)) (lf 6107619411) (lf 3227943) (lf 16912449614)) (node (node (lf 3825541157) (lf 7969822183543728963604) (lf 3825541157) (lf 3825541157)) (lf 999920078253867162) (lf 3359083) (lf 918833285667848244)) (node (node (lf 135802505339063) (lf 87966299324448) (lf 135802505339063) (lf 135802505339063)) (lf 123709958095008) (lf 123151745449991) (lf 1135019264605536332))))) (node (node (node (node (node (lf 286731) (lf 1008918473428697164) (lf 286731) (lf 286731)) (node (lf 135802505322647) (lf 8191183119025716002848) (lf 135802505322647) (lf 135802505322647)) (lf 13134604257418382426180) (lf 138546921832455)) (node (node (lf 3288473615) (lf 8117234002149041668108) (lf 3288473615) (lf 3288473615)) (node (lf 12752224440) (lf 8191345264005464424508) (lf 12752224440) (lf 12752224440)) (lf 2039929) (lf 123153758814236)) (node (node (lf 14564139161) (lf 8191093037137563779086) (lf 14564139161) (lf 14564139161)) (lf 981902380672499858) (lf 3375413) (lf 819284)) (node (node (lf 12416524453) (lf 7305766418486741418004) (lf 12416524453) (lf 12416524453)) (lf 53332555817045) (lf 3482023) (lf 918833288486420532))) (node (node (node (lf 172037) (lf 8456552526) (lf 172037) (lf 172037)) (node (lf 12416639129) (lf 8191327234213792120864) (lf 12416639129) (lf 12416639129)) (lf 8389501029) (lf 98959536537628)) (node (node (lf 10403094675) (lf 6789122472035066576908) (lf 10403094675) (lf 10403094675)) (node (lf 963880284776317062) (lf 999920069864292432) (lf 963880284776317062) (lf 963880284776317062)) (lf 139104664395965) (lf 15033172014)) (node (node (lf 51129237069837) (lf 8117459183229922230286) (lf 51129237069837) (lf 51129237069837)) (lf 119311441748119) (lf 3440955) (lf 138553095848026)) (node (node (lf 167129056083984) (lf 6789122477532624715798) (lf 167129056083984) (lf 167129056083984)) (lf 123709890977997) (lf 3473789) (lf 1116991671688265780))) (node (node (node (lf 79791760605869320014184452) (lf 1135024762163871830) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103916399648923) (lf 8191210143922015158310) (lf 103916399648923) (lf 103916399648923)) (lf 2023635) (lf 102260219002908)) (node (node (lf 98966046916740) (lf 855760900383555596) (lf 98966046916740) (lf 98966046916740)) (lf 5302231115) (lf 3383707) (lf 136351656640566)) (node (node (lf 10625756950164750401552) (lf 7231817312605183361044) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 66526426882133) (lf 3424597) (lf 16912466044)) (node (node (lf 31339638464533) (lf 8117288053041151606810) (lf 31339638464533) (lf 31339638464533)) (lf 69825364451407) (lf 9060532252) (lf 9298122883533751631926))) (node (node (node (lf 10403029131) (lf 6124958620587021942796) (lf 10403029131) (lf 10403029131)) (node (lf 139100906021045) (lf 972878680488017976) (lf 139100906021045) (lf 139100906021045)) (lf 16712114357) (lf 136347495546908)) (node (node (lf 5972893719) (lf 7231790287708884205582) (lf 5972893719) (lf 5972893719)) (lf 12322848423038629232654) (lf 3277079) (lf 119860458373196)) (node (node (lf 1368103) (lf 738671705970737172) (lf 1368103) (lf 1368103)) (lf 1117015867454455960) (lf 3375461) (lf 123152013983790)) (node (node (lf 9002857885867424645268) (lf 990876586591518746) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510288977) (lf 16644104312) (lf 9298122885732774887482)))) (node (node (node (node (lf 1138823) (lf 1117004865827815500) (lf 1138823) (lf 1138823)) (node (lf 9076626847213796245654) (lf 855771895499833376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1612353544697692198) (lf 12214255644)) (node (node (lf 5435957261) (lf 5903651734897633214476) (lf 5435957261) (lf 5435957261)) (node (lf 12617973920) (lf 8117459212916736180292) (lf 12617973920) (lf 12617973920)) (lf 8120901689) (lf 136347495743516)) (node (node (lf 102264984453258) (lf 846754799298150414) (lf 102264984453258) (lf 102264984453258)) (lf 102762089264516544363790356) (lf 3506485) (lf 1032276)) (node (node (lf 12684927117) (lf 8117450179329202356244) (lf 12684927117) (lf 12684927117)) (lf 51133398294557) (lf 3473779) (lf 1135006070466002996))) (node (node (node (lf 1220741) (lf 1008926169741606996) (lf 1220741) (lf 1220741)) (node (lf 16711622837) (lf 8191183121224739258404) (lf 16711622837) (lf 16711622837)) (lf 958547) (lf 123151745138716)) (node (node (lf 12013723795) (lf 720652911562194956) (lf 12013723795) (lf 12013723795)) (lf 4899528773) (lf 139104597278908) (lf 1032238)) (node (node (lf 51129505521685) (lf 8191327224318187470862) (lf 51129505521685) (lf 51129505521685)) (lf 119311441649815) (lf 3350935) (lf 136354475212896)) (node (node (lf 3959873587) (lf 8191093041535610290198) (lf 3959873587) (lf 3959873587)) (lf 123160135155916) (lf 3383707) (lf 1116991672091082804))) (node (node (node (lf 1646727) (lf 119855223963738) (lf 1646727) (lf 1646727)) (node (lf 104466222637210) (lf 999890383050244134) (lf 104466222637210) (lf 104466222637210)) (lf 2007157) (lf 112155823800348)) (node (node (lf 10256777027746147745798) (lf 8117459182130410602508) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 44535388872717) (lf 3293449) (lf 12482887738)) (node (node (lf 1335331) (lf 8191048004439824875540) (lf 1335331) (lf 1335331)) (lf 103972048137830297584074776) (lf 3473751) (lf 1008906378532012078)) (node (node (lf 101716973740197) (lf 8191093043734633545754) (lf 101716973740197) (lf 101716973740197)) (lf 15034212570) (lf 12080701492) (lf 1116992771199909942))) (node (node (node (lf 9731940491) (lf 5682263784414951669772) (lf 9731940491) (lf 9731940491)) (node (lf 2072765) (lf 8191327247407931654200) (lf 2072765) (lf 2072765)) (lf 8121147495) (lf 123151745450012)) (node (node (lf 3825475609) (lf 6124994650483552600078) (lf 3825475609) (lf 3825475609)) (lf 12396576851988690042896) (lf 3490077) (lf 13691240524)) (node (node (lf 819747502366670982) (lf 8117306064141126238228) (lf 819747502366670982) (lf 819747502366670982)) (lf 104576584825608357357895706) (lf 3506533) (lf 8456536110)) (node (node (lf 93696104730989123407855654) (lf 8191345245313766752282) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 123710025212121) (lf 138547525812270) (lf 1008908577824047162)))) (node (node (node (node (lf 1204363) (lf 8456405070) (lf 1204363) (lf 1204363)) (node (lf 66524279136309) (lf 7969876233336327274528) (lf 66524279136309) (lf 66524279136309)) (lf 16644636840) (lf 14362001436)) (node (node (lf 9731956877) (lf 6936669403027247153164) (lf 9731956877) (lf 9731956877)) (node (lf 115462010077379) (lf 8117540277710028996676) (lf 115462010077379) (lf 115462010077379)) (lf 16711884985) (lf 138546921832476)) (node (node (lf 18143888236565) (lf 8117396132835138928654) (lf 18143888236565) (lf 18143888236565)) (lf 102762974726248130400518164) (lf 3473719) (lf 14362132566)) (node (node (lf 1540236) (lf 972858889278717972) (lf 1540236) (lf 1540236)) (lf 68725987057749) (lf 3449251) (lf 98962758074420))) (node (node (node (lf 188423) (lf 123153758814292) (lf 188423) (lf 188423)) (node (lf 33539064487963) (lf 999889283538616356) (lf 33539064487963) (lf 33539064487963)) (lf 974899) (lf 98961684070428)) (node (node (lf 1220629) (lf 8117306059743079727116) (lf 1220629) (lf 1220629)) (lf 5973286981) (lf 14093884496544902398014) (lf 12080283700)) (node (node (lf 33537050976269) (lf 7969669061156398088212) (lf 33537050976269) (lf 33537050976269)) (lf 9076798002144061571270) (lf 3342663) (lf 16643981412)) (node (node (lf 12550856883) (lf 8191327228716233981974) (lf 12550856883) (lf 12550856883)) (lf 1826911) (lf 3506559) (lf 837769594705231926))) (node (node (node (lf 1384601) (lf 123153758863456) (lf 1384601) (lf 1384601)) (node (lf 33539064504349) (lf 990896377800671280) (lf 33539064504349) (lf 33539064504349)) (lf 8121131061) (lf 1117004865827602460)) (node (node (lf 118209782145171) (lf 8117540246923703418892) (lf 118209782145171) (lf 118209782145171)) (lf 14765629636) (lf 3260687) (lf 12483067962)) (node (node (lf 12013838499) (lf 6936696429023057936404) (lf 12013838499) (lf 12013838499)) (lf 136903762043081) (lf 3359067) (lf 1008918473160097838)) (node (node (lf 134702591025301) (lf 8117396139432208695322) (lf 134702591025301) (lf 134702591025301)) (lf 6510338141) (lf 1105998) (lf 8265060181606887161914))) (node (node (node (lf 1171471) (lf 666609713886167052) (lf 1171471) (lf 1171471)) (node (lf 69823216705583) (lf 7969849227131725791292) (lf 69823216705583) (lf 69823216705583)) (lf 8523800663) (lf 981902372551442460)) (node (node (lf 10805780631) (lf 8191029986742780477454) (lf 10805780631) (lf 10805780631)) (lf 5839167571) (lf 3227941) (lf 15033172046)) (node (node (lf 2751782949) (lf 81369229557780) (lf 2751782949) (lf 2751782949)) (lf 122610379350171) (lf 3424615) (lf 138546921832494)) (node (node (lf 101717107957927) (lf 8117306070738196004896) (lf 101717107957927) (lf 101717107957927)) (lf 123709958095064) (lf 112159246762060) (lf 1116994970223165498)))) (node (node (node (node (lf 1597587) (lf 123152013983822) (lf 1597587) (lf 1597587)) (node (lf 12416639157) (lf 972865486348484640) (lf 12416639157) (lf 12416639157)) (lf 811083) (lf 835612)) (node (node (lf 1543675923) (lf 8117261023746805940236) (lf 1543675923) (lf 1543675923)) (node (lf 112163609419908) (lf 8191327255104513048646) (lf 112163609419908) (lf 112163609419908)) (lf 1007707) (lf 13690830894)) (node (node (lf 15944730714125) (lf 7305793436785970806798) (lf 15944730714125) (lf 15944730714125)) (lf 48934106488855) (lf 3309881) (lf 123159932829786)) (node (node (lf 26941189316623) (lf 8191327227616722354196) (lf 26941189316623) (lf 26941189316623)) (lf 68725718556749) (lf 3375485) (lf 9150566944242804670516))) (node (node (node (lf 1237127) (lf 8456552532) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 7231952430489609371686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 111830139851395718072385586) (lf 1008906378532012060)) (node (node (lf 83417800140907063963435012) (lf 8117396131735627300876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1646791) (lf 8389599329) (lf 138550545711156)) (node (node (lf 85837127663781805736280084) (lf 693635709696950292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9076798002144061472918) (lf 3178833) (lf 16912449638)) (node (node (lf 12550824083) (lf 6936696432321592819738) (lf 12550824083) (lf 12550824083)) (lf 69825498701911) (lf 9060335644) (lf 1008906378532257846))) (node (node (node (lf 1006739467) (lf 990869989991612430) (lf 1006739467) (lf 1006739467)) (node (lf 12685107381) (lf 120952453726256) (lf 12685107381) (lf 12685107381)) (lf 7852564565) (lf 117653516173340)) (node (node (lf 1253401) (lf 5903624714399380570126) (lf 1253401) (lf 1253401)) (lf 52232238784583) (lf 3277077) (lf 12483280954)) (node (node (lf 10773348921001831055364) (lf 720657309608706068) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1117015867454570696) (lf 3490139) (lf 8456355886)) (node (node (lf 6936804533563976614036) (lf 8117423161029972967450) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510338081) (lf 15033491552) (lf 102263037739066))) (node (node (node (lf 9664848006) (lf 7231790286609372577804) (lf 9664848006) (lf 9664848006)) (node (lf 12819341497) (lf 8117459208518689669180) (lf 12819341497) (lf 12819341497)) (lf 7986667575) (lf 119853479051292)) (node (node (lf 12416393365) (lf 720654008926339086) (lf 12416393365) (lf 12416393365)) (lf 14698602707) (lf 3260711) (lf 1032270)) (node (node (lf 3825606697) (lf 8117396136133673811988) (lf 3825606697) (lf 3825606697)) (lf 122060556427418) (lf 3441003) (lf 8043699249423435006004)) (node (node (lf 135802102669479) (lf 990879885126139936) (lf 135802102669479) (lf 135802102669479)) (lf 123709958062240) (lf 1135024762902249558) (lf 1008918473160163404))))))
set_option maxRecDepth 524288 in
private def p15869 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x129259ac58b0b612cce163855e9663007c154406980d20202573c42915cd2ba657484a49653119c0f14b2580d201f258cc47b0b6a15e42064b15880e0c342a4856e96270e9c1bd455f8936063412d855e961f0be4586c2cb06d52c2e2a3855a960713145574af5808e14140d3430186720cdc18080d895df0f2c576c2ff06f52b9e14d840695a3109c2524acb831a090a2b5c2c90ad50a8624e82a0934700ec4d1495189422c3246fc49b159516be0dd88de8647101419145a388f62c0a2cbc12f165116560968b188b2712844a84591806e2c3a2c7c1b7162916262408b248b0f00a45854585807e2b9a2b9c27315dd15ae24f8af48ad3019c568423f894208fa203c403080d02fe01380be881b1014206415f8052057a0aec02902b901b6012806c81a300dc06840cf806e033a069c03701a5033601b80cc80f300d403c407b806a01ea0b5c03902d50a9601d82a4881f101420745658b4615a2267c5af099d14d62d7857289ff161427f44f98b0a13e2268c58509a1135e2c284d68a67161429a44fd8b2613f2272c59309c914c62c985328a3314c428c45118a6214422a4c5650a9114ee2b2853a89df159427745578b0e155a2b1c5970b29142e2cb850a8a8f165c2a345558b2e15aa297c52f0aa9150e29785428a6f14bc29b45058ac6141227dc56309f510fe2c8843e8aff163c21f44cf8b1210fa212c57f0849011e267804683330a6c214845f05a601ac0cc815b08152aee13b849d0216063455d452d8a5a14c42dc84b68ab316c42d1855906e508ee250823a84871284121423d894208f2120c4a10481129624d84a4896f127425b436f893e0dba1b9c49f06e50dae24f836a86db127c1b64371893e0dc2204c4030811102e201840a95bb00fc5764ad5807e2b72017c02f15a905b6020816c82df01040b74173808205ca154c04305510a9e02182a68557010c1554171808205c203ac02d00e9031e01780c6818700bc0614081807a0202563c02f158d036e01f80da81bb00fc06e407f807a01fa03ec03d00f9031601780c481b300fc06c40c9805e03220b2c03102c90a76019829c853f00cc14f47ed89361fb2429c49b10a526560188994857700cc15d49a3812a0ac4589488b911624cc08f89a28fdb127c25087ec965f1bf41e4871a90a7127c24e8852965b010c19c484b8806101442d482188ea11dc423481b90420f041de881a904320841e3884a96570d6c200459d9192262c0958a1086b70d6c2ce4b29822e04ac44f4b2781f603e424c4b2586b20cf246fc8df003a02b40b68212932b0134009816491f322ac4ac8139142123ae4cd88eb05c2265246fc03f0082084a432c8f910ca047c46f4b23801e00440884b21931e278408f88cc963f101423e8169081d2c76018802d03292ac61658aae937326ec4a9811f114925460c68ab0914726e4451811f12a114f62c3853c96372c64454811f137d2c6608b812b112d2c5e250818d04e608ea564cac9087d2c56114827b041515b62c3856c8997164c265804696270bc42a8c551008d132602384c902b92c462b585970b49166e07c805c89c3166c270459d86ba01722c5c5a30b1610fa26ec59d09b92c3e04f80ce8fab146c28145158b2e1452301c4610b1b165c2c6843e8a13168c28444d38b36134a150c475067a0cec1db82a1096e2be4206454f84e61f52191c47b0646153c206460184b21a2a27ac5450621132627a84c8899b011c26685528aa3180426542f385e61544300c5930a8113de2c984f6822b1804301805c8227045400b8112961b08fc5848372961705ec0ae4b098a5a14c42b0454d8b2e1532583c5310a59145e28b85798b0e15e2578c4a104ea2bc2582cac30b3d2bce2028af296070a8c2064b018496111425545a1836e09ec1294581858601722bec4cd008d146e2c9851a8a3f158c28f45578b021092261c4c30b410d8e2d7855686bf015402c814c867f0d7c02c836286730cfc22383388823101420844c7898e15f4212455f894a10942cf85af0af91316262855e95ff168c2ac4ac19582156257ec01f02212bee1388abe95f315dc2d945398b0e14e257bc3ad09592bd617c838b06d515de2cb857695e70a8c208454f8af2161c2a74abb957612da578c1af04752bbe0c681af04852bb607d80d895d70bdc1914ae98aae16bc2cf4ae7810201fc00b805101b52b9604c828c899b161426641e7806206040aa816483bf077c22281e695c70bfc1be4ae1815602a42264adf8366092a56ec0d9090a036a060c02f036206ec0604adb805e119c0644ad983c6077c2338189082d2b5e0c0819293e305e40bd89f095ab029c07f80c095a7010c15f805c95a3091408744f58b3a13d2567c181008205540b744318936148c1b7823d0aae10c4263859f0949148e24d85230a56131c262859f0abe0db41b7842f08361292566c45b093a11dc17b8acb959612942cf84c70a46162411d8421087d2b2e20c841d087e08ec564c58d0b2e149a563c0a5018d2b1602883608b0714ec21284c50b052b0e2d785229583130c2d84aab95560e0a55fc261049d2af6137819695772acc11f4ab989ca164c26a4ab7890a113255ac22f03c52ace2d885258b461492558c1ad047514fe269859b0a7d2abe24f82f9071a0daa15dc29305760a722d6c5af0b592ab61c0844b04a12aae18183050045) (q (ReplayFast.packedGroup 6 0xc617c803098bf05540b644e389c60332287c5490a1d31765d08c5698b7152421f4c5182163144584cb09047d316617f844c97570f2c5d54c5787162dda0ddc1bb004531561b88423047d2d5617b8b5498a7108c1204c5182160642627c11713ad31362938371083e1632624c2f902163122625c10b0e51312661a8190988f047c18a4c45868e0c4261ac4a10ab615842c68b070842090a0c8c38b186900c61658370805b00c40168190803f006c00f810e864b11c41924c43930623040958a08988304dc09c8a0884cb06cc132825086e70b2c1b94c3f889609421fcc36507f130f639f86c902d21ab261dc97913a6047c45e4c3585f230d261cc9d7140a046445f4c378ada14e40cc4c3585920dc2619c4cf0acd23e66198c35025e23e257ec01b15f923e661a8123137516762ce88f9025e04cc43e4c35927e04744a94c3393fe25e408b89d2986325fc4eb811f117d30be0c1816c985b0be41b84c2b803601f20dec1bd1842094a614c49f05f2162a613c44b04a5309621384590811308e6108b94974f0bfc5d34c21803200740884c1f893a063413b85570a521574121843d06e130763c982c90ef9306e10a8286882310142084bfd85820a7a150c40505412e460c58b908a3311f428c4b4787262d1a031c08900c52e660be8b9897cb0b041b24bb983122ee25c3c18717c923fe0c58bfc8b2302245c3458f812a23fa2b9c0e10b211406241858e89a712842b941a5810e06942698500983303f41004c17878e0dba5eccb09048114fe162836681ff03fc29f4bb98586105a29fcbd917d90c6e18d83d90a7e2ee41a6453f86360b7c15242ed8a7e0bb260ac10502990b4616382d09827119459c4c118886111c24c4c0b8e3a1bfc1e1872895732e140518ab8980f301c6058704953f120c54f4c0f86fe0e0417f83d09817301c60583a30e6130360db827b16d92dd607b8b7501b60c141bd4c0b980e186a604c1b704f62a7a603cc07072e0e643114b7581ee02c45ba8380980f1c341ce8614815703f4061820101560e02602c01b003e0c0c0878380953f08a410647ff8ffe19bc1cf86528fff0e941d187fe925f24bc55282e1153d300e2be8553069d192601582b50af9018e031864898030b145ff4ab9957203325ffc10517bd2ff6083849704652fee0838497058a0d925fcc09b00e92fde160836097eb0ac41524bf38e661cc425c872e97e3147c2744207972e036a101c203040e11325f7c1fd03ea11322f5c5ed0bd601725edc0a717b50036006800f00b92b6e56d80c297db2b8406141cf83aa073c2264beb80a201541b344118b1615d42084be9818a2b6e56d8ae097cf12041534be5839e05925f1c18b082d2f86161829c8c930b8403d46018c92180431c4bdf805a026c02e4bdd8072011e023851f04310cc602a8053053a00840b240b1866202c406d4add815a2b725edc10101852b1602a8ac497b3075c5e045958b2a21bc08d887a97af189430882770c152f56234816497a715942ba4bd185820a7207ac0f5014a030a264c15109912f3e007804900e92f3607e80c889df13bc2954bcb814e031a269c4d300f10bbe16f82ee9793038c0674bc788460dc25e2c18902c92f0e0c48194962b10a414d8b14978303fc0644bbf87921bda5dec18702c9268e17089a297771584583823c976f0afc5db44cd899a0d325dcc5330aa50cbe07d832f057a0d925dbc185082d28e60d18a38976b06f41254bb381360b6a592c0991649112e225838297470a6c5d14bb1803a05925d7c15b0811099e1338b688b4710142d14bad88ca12aa5d5c2ff066d2ea60b6820a974f0f2c5894ba58ada15725d1c40705a22e8629d856e973f0b0c14f4b9d8356133a2bdc3cb066d146658f81690af614640f94327973a03ec06d8add064e080c5cd4b9d815e02c45cdc495092611325ccc1c702b92e5e05880af089914de29b84d8972b06f41284b9381fa030a5c8c497171f0b1420b400b819a002c0b544af857e0aaa108c469095d0826108844904112e362bc857e9717055c0b24581802a0a72100c0a7018507e610081f90899025e033807480cb019404b807c806700cc2c0479988be1184229879897132b242c94b87810e02144fe4b8580c601ea47fc093011223fa5c1c10101912e061318b73088a09420dfc1bf04a12dfe04c807e89c702fc26e84e296fb019c0884b7b817a07325bcc26316f12d5e22d8b5696f306dc13d824c96bf10a45af4b7785920b4a183c0bd062902d605a8307003604425b1c48316c52dd605680da9653088c5944b6388ce2d8a5b9c26f09552dc621b84b696df09642c94b2983622ca25b6c26104952dae114828896d311a42554b6788d209b42554b65837205b25b1c22309312d8620e84a496bf0a6c20542e785960b9a5aec24708992d1e12d810b168d2d6e1a98b5886d7107c1b54b5989022d4a59bc45d166d2d5e21584a4864b0d1c1924b55868e0c325a9c467045e12625a8c0f501b12d3e23e851782d22c7c28b81ee969b101423e858c9697016c02b8366956b119c55a4b49835e08f25a3c52304792d16029805702991f563ea81a6968706cc0f14b41848a044a59fc0f701b115460d9844c85df1544177416182c2064a56fc10300b9150612f8ade8a6314c42a04b3d898a0db259dc5490b512ce61d684a895ab02b456a4b3784ba) (ReplayFast.packedGroup 6 0x14ac0cc84c503dd07c60a884b90c4507be21c8370839b054425c84bd15aa08d411588308333054425c827508e6149c58385b9033220c40e5cc89102906660a884bd15aa11cc0d784a1046a115411582f90b19057e25c8151097a2b5411a836904561c320a8cad516d2054425e815f04ce1e5412b866e82bf2b5457b815104ea11cc25084ad070a0ea40af819904ae19b4338864f080610a4164865d19120f1c2da85b10aae2bfc11c836e833312b41d4838515ee18dc3c98c1d0efa1e5c08584290806307c3a4415f95aa12b41d484ab089e2bdc0a8827508e606bc250815f04ae3214201819905f213bc5ce8567091619320ccc403095a0ea4255844f15ee128433f86510ace10a431684c70cc1057e25683a9070a12ac2278af70942057c2018c9503320be42c6857f0ab615b4317848b0c65066620184ad075212ac2278af709421dfc64984290ace1d2c263878a82bf18e43ce8c490f05054656a8b69192212f413a847302a2099c0af85b1105e322c337415f905e3224409415199222b5413a81af0c4e085c22b815102be2d2430a810b0e05057e293850b0396056c0c941518c4e2b5457b8c9104ea05442c9860b15aa13d4286856d0a7209d45a4810b15e2108c57b84ad070a1c840cc86e682a3115c10b8c91035e14a4293856d0a1607340e584f504ea06bc239851503de05440bb81f10942158c33f82f90b1a15cc201815f09d119fe33f8ae70ca1189e648827508e606bc31386370f26042c11e8ab30f11189e56a8af7192209d423981af094211546288c9516922bc40c6862702161ae264ac5290a4e15b42c682f9192531462018c510c71324e3bf8ae70f39324625e8c9104ce1c12648cad5191b0ea42564c8b8a4a322a56ac4b915aa09bc3864c8b82162d22229c45308ae1e5a3c4c7890f2632261e384b6990b1994277867e98a3100c210879d18a21e0a2b1c56308aa0d1c2484ad5897209bc56a4c4d879212da56ac62304d6095413a86bf09ea141c64786ac89eb11540d78c8a845712e420f822b15aa07a42438c4d051e085413a81af08e6115435f84f5076e188c64485070b5a12da27ac4f5051d319e12b86be95ab08ac0f4841f090e2b54626c14918ce07a46264ad5883e2dec11581e9090e0a3c56a8c67831608ca56ac3cb06aa0ffa116c05300a208ca115c22b045913d65fd83fe845b09d424e871b0c461ab442584f484572dec20f81e9189a08b4115827d0516052c01685e907960bfc02e8351057e0ce41808ad50705315e13e828a989b09f41434b7b89721c9a564c405171a2c7a20fc41f04ce1b1242bc38f186a313431747a588aa2dea28bc18d1609099e62b847318ce09c45648c8d0ed6099c3d282170356145c42b4ac998ae2b2442c4c57990a32341318c5718462d9c5e2819298af32146468263090e12b41d58b81157a315c04b4c8f9586164a646cc67083e09f2641cc830951322e10b8c89817a095c0e644f5831a06bc239845505ee163429384d3047604a409084f497a72c7c5e9848a960b08ec58284a4988b11546224c5780aa315a580c26316012dee10b81ab04ba2dea643c1030299321625c87309907110c1bd4c67890e107c63e8c1b96ce09bc1458287020608cc5e3c18703252d861d5884d84de12b2405c5b3096d1d3600e810e89df09d40d783c709dd0dae2d2859f0b1a0d8c1b546e98a4a130c5b0823a898f0634263462f82162f1c12144ef85f212dc2d88aff18ce31cc12a83850959122e22a8ae6887f06140b8441f981a1b54277861b071e18bc24f841f08da10fc35d441f871e127c3d2825709150dc620f83708cc703f40a6462f96ce31f22b8c06717f1144613d854089df1cac405871f09de303436a44ef98fa09bc24e840308aa12b45b383ab0c5e13bc12b87810e9a10a4573818d0ace131c3c644ef88aa11b463e826f16ce12b41d584ab088618bc1c28663017a1ba40d6845505362b9c2b785710a92144427746638f021d345738277031a159c2d68ac3096e08fc1db8109070518be24e84030ca618bc2148ae7031a159c263866290171cac426880b181a1fc2405cc7d08aa09bc5b387a5035a1a1c12b80bd095a0eac4058ae70ed6159c2b8818d1586144411d81cd04e2306a277c317091e07320a0c4ef0281320610a849088e311c427ac45505ee0d1c26784f498ff131c2b34c7d95921cc2263c2c7098d2b2625c87328a1f0b2c2ab448b85f211540d6843f017a122424583110a1e073221fc2f9017a11540d6810b04ae10fc1b88423083e2b241204b7596ea082263dc3c50e2512360d6818d048110fe0d684550ab6158426285470a162c1c18881cd04821234210843e98f3026403e41bb837206ea63bc7ff10120e843424c75875612b2639c3c7161d319e250852518cd2efe5df871295832b0458643678e661c7c1e386f685830b041b34c71857e0ce24a8c10b12a1319e633858a89c7027c07084e298df04dc4474b9d88e62e722c1c58305a1311617b8c44864b0bdc1924c6d82aa0652635c39f0746196a623c59f06c6064417c85a50a8e169c29c8c4698af014c20b4c47988e315a27fc1af08b613fa634c10b06e1319e210843b047513fe17b84fe985b0e346164c65871a0e8c3404c63823e22ca630c29b05a12cce2158b3289ff11fc46f44fb821600c20afc4fb02bd05ae0b584ff09cd))) (q (q (ReplayFast.packedGroup 6 0xbec3a04309889e075405f8515084e1d7c288825f0f7a209c17dcb1f0aea15943284153884e100c39486ff0d5e18940a986de85d3099457e81dd857e0aa20edc42908460e540ee41d78942131a0e9c2bb17fa08da0e7c3a705ad054e165855e828f240c1f9892c817f11a40ea8746817700b41c282c70a2a0a6c21481d5089e108c05f857f0ace15bc29a853b0a920b4c63082df081a1a4c05d8137188a0c5c24783430a2a10a4211856f0a76318417482c705360b4c0478025059a11a41d98147026e04940988b9f0882054c07f8a01183227520a9c95b128e0fc44c882e3164a239a0a3c515053610a40ea846708d2113c2bf8607109208dc15d8bb70382051c0e981db147e132451641478382110c2208a611482073c2648a308143113c28a802d017e0a6c21484230ade14ec16382d30a920b345cf80a1028e123c0eb8a63062a074c09b8a7c828f113c28a84230ade152414d8317026e09ac53e40bf886a122458a40a18a2a0a6c16684430852108c2b7853b18c22e7c43182c705a6023c2b685990a92159c01684030382113c2208147162a0c541a5848f14c6073c51984cf014202fc26f84f902a6161c52d414787aa00b423381c1089e0bdc17d81d7062e124454b80eb017e136c26e84e109e6051c50c83f315320b7c547832f176e26c452481ed01a1075e016848f0612298c0eb898e8487075437740bb869602ec18b4239877e1f9a0f7c35502920ffa0eac1ef06e60cdc0ea83b7005a11a422182390d9212f420f8b13084107be01684b906e60cdc0ea83b7093a00b428a840308d2110c37e81ef0a22107c36e8b130dda090c21482c70aaa10940c686ac86e700b40ea8373078e11a425c86fc86e700b42348b7a86931f840a887be868f1f740a887ba864b0e541cc865886270d2420f41d58472075423486dd005a08e423684690d5a14443648279096e16d42bc8b1f0e7d090e24586ec846f110c220857a83ab11a40ea82390d59075628a802d046e11b413b84b70b6212e40c68525047e04242da856d03aa0cdc20f84690886188c55d87270a72108c3764237847211a40168151066e075420f84fd08da070422786ad096e16cc2d885470a9a2bfc121843d046e193c37686fd06260dcc3934313874e2e9c16b871b05320d1c192830d062604ec271464f805a11b425b85b50ada0cdc28a844f15cd090e292818d005a11b424e8515080611a422784430b1a30a417b82430e4e1c6c084862787960e0a27ec2770d590cde234870d047312e401641d5897a00b6313802d097607520eecba1047107562338744805b119c3a284fd0cba193c28a8627084e119c22784450886110413586e70caa064c016814b0292159c0ea81dd02c62ee456c8ad306c60a1c16b82c504e20e141d383f1066e1bec277882d18e62112336ca551232067c5214583859231cc61b855c89fb119c39784fd08ce1c2a27ec65d0a2a189c2138467089e19bc2d385830cda1c8431385150806119c234844f088a1b9c0c9814b03aa077414382710e92099456c82c50cfe0edc25b847509fa203c412868f16661dc2390c4430dce052c3908749812e065a390c38307e20e02373c44308820a3c0e781928b0709542c184a48cff0ecc1fb46738ea209d43aa466f8cde113c28a856d15cd0e4614d84270722311c2528125026e0644585862e8cdf119c375465d8b6a15b432e466d8b0619cc1d288008cbb14543138427089e19561358651975e064a327c4670e5d19361e386fa8c730c2c4c0450f831a143a319cab1071a2ba2218c39304b610c2168c29b08520e54168462f85f20a6c1c583148aaf2cd4277423b893a0b1c2ab85290b6a2dc411d42d185d60b42316c26b050d147627c851c8c4f119c23487428b730e945994583873e0e8c32b457f873e108c58884a48a2b119c28a87368ac72ab41f88c3e8a2b145425c873a849b097c1264539874e0e0228ac4690e711436117828e89fb12e43fb84e596b60f4a038c071013913260bb84c88017139427e800a8a17229c09c89548a0f108c14d8c5c86370acc18d44fb85fa0f0c586439187222dda27ac12b188113be23b8c4c89a7117c5af442388be2b9a0abc157170d072e0148bdc8333072c211825b02a20664635845509a610ac25285a70b3e15b4561822b09161dba269c1af101a1d6c21382730a2d108637687390e7e2f4c3564419885208e20e5c1510e8e121c11a81e903950dae1d7884c84cf0be41c6836b094a106420d858d0ab62aba0ccc1510842066426984bf083e099c12c815109de108c5d383a309fe1c72277c1510e51134e0a887470332054426983ab0e51134e1338151095a095421184f50a0e2b0c11586ae84cf099c0a886c084db0eac641426784da099c25f815116ce1d1a136c26d02a206643948ba708460e8c12d871d084213fa211c1510c4906660a88473035e18940cc842184e61aba136c26d02a21d1a1b8c55b0ac216345838421048109b62348b3884730a6c11c421184da0842168c2c70b0508e617582d0845706bc58b41f1831a08ea0f7c3c10df9073621584270ca906660858198839709f460d41998942115417c885682bf32241e38ac082a307c40af81cd0216054425c827508e606bc0cc84d30ec21d7422a82f9071e30d427d4199839a042c0a884b904ea11cc58381990b720e3c0e54199839a) (ReplayFast.packedGroup 6 0x98e390829504c612ac611874a852b098c25682fb052a30342328b010f86210413887630356085c5a7883e85f71cec31283ab0dde0a5405e83a904c6119420d829b070a064c0ad84d30ade14ec2a482fb061e0c4c415429596ce1b020f0c26318e907260c4818b01f105e63cc87a708c620e20b5c2c3052a0a7203cc025011a15f2005c1c9077a2cf2003c1b103c100160bc800b09aa01e4002800702d5193e0808bf6881709dc25b41c9897607241de85b703aa1cfa0e4c84d081611940e4423d887a08f20e4c1c90a5712f4385440b897607241de85b703aa20f20e4c3d506d20ec420581c9097a193c29586d902121a3a295c3bd0a551b662058bad077a16dc25e81d50f9d1a3e5d68b790db5193e2058bad03920ef42db84bd03aa042c347440b87aa0da413783b083930f541b483b108160ef40e482630b6e075436c440b897a102a295c5b708f212da205c40b07aa0da45d683b088170ef42db81d50e7907261c282f9077a16dc29581c904aa0f541b484b7086e11d42368acb07622eb43b841c996e20db20e1c4030392070c619840a883b098c57b4031961200c21c6c38d0596193c018841d17b106060c08c5e8f270094014802b004e25bc43982d512d91e2e033810e86470a8c1e483228f1306ac5a7475584f21d523c1c48117551dfe1e583f687432c741d0440d963a10320ddcb1d03751df658e8b2a86b72c741ad475f963a2aaa0efcb1d15a5008e58e802280bb2c7402e41b588921262006c2810506306455a875103be11240da8b53020a0624209875f001a043a3afc09b032d1d560b487548ce719cc13c82770f691d7622c8ad08eab07bc57c84ee8c672f5425540cd81ca0332218c10b0861099e24d82668a2f06b428b420184b208021a4c41f0691143e24f850e8c5f116c3194325872e0c92283c45f0c5d137e2148506855f0abc26f4751805a2d0a2a8c02d0aa1078601681e083c700b40f1446b805a11aa3a5c02d17891c861308192839705ec0e544c7898e1cba2b5c39505362a4a299c44108860cf226bc2cf14310eee021803f05fe120419e42a5808600f4511890505c228720f2c56b174a108a07cc02d03c902c607c80b103f2036406e8335172d01ee26e836707761ca2004c4d70a6601ec00482a48dcf03ac0e382188d272c74608818b15bd1a1e1048b65041919be30c870307461c9a32eca8912360b84545465587921c4227fc10109fd19460d0819f148910be489890b033a246a18bc0e701ca29b2187c317085e0c3a2cdcb1d007e166a327c45b071a2ba4616451788ba096428b464b838e27ca31dc63b07ce0fac4af463b932e0fb44b046318256045c44944e389c6248449282df123d181e13b818d12a1090614d824088cb11945b9460388b60f1c31945f384ee2dba2bdc1ab0af5161e1c6845b08562ba42b5457f85f2057a2bdc4030c0515a64b088b1023e27121b6cbbb06d915964b18c63138d155643d89570232250a2a6c0ef12f914e61518aea8a6b117c58a451d890a00b40d88c588a2b176c1e485d689ff2e0c0168bec88fb11f456444f988522e8a279c3830761138e2718a9505c22a42271c2e505c62a3226fc291054905ae0b580cc834b062c019405f80be069226ec3c106cd0c5617b831489b712e439240cf8146033a264c1a10349131e20f8704869b005c5c9421b869a0c4c1a7415d843614740ae448998961892234c4670f621dec12d863a88cf119c12e82570ff5119e34b82590c950e661cc86750d2e0e5c3434399873220dc1d1885887330e741cc8842889f07445e0443b88be109c2bf4439830a05b221ac26b051d10ce0568568885b06b4267441b88361cba212c6950f5e02f4420442188420fb41f58aa2884328941f38a208837107c41b441980420aa2206c1bb156d0e86209841500b90e46553893105c22a821b9c26319190d2e58f86d8866f0a6c1d08240837312140dc844c814b02945a8432f8d8e09e435543098e4a0ef43a2424d8366093217dc39508310ba6295841b16050b4e1378af685a309a4256424384ea13fa120c0bd131d08de1e086fa828306b405e8141048108060d6845d160907be23d8af283ab11d425b41d3887210b4219843b11bd06fe1658c1682e3031c5e581be82a70e942158b36817f10f421a82770a5a2b2a05dc40305a1028656b8170805b0754387844f005a14540a9829b017e0e7c211856f0a922d5429d84bf083e02ec05081d510322bbc40e83910cd5054e0a982550176119c121819317720b5a0a9c1d50dde02ec05f81d505b60194135815303a631941748a81123229fc170830883a700b405f84bf083e145421381d5089e073c14c84070aaa169425283a30c49054e01680bf097e107c05d81d50a2a113c0a98c0517c2073a0a9cc6502a502ee17d81d50dde113c016851505360e14211856f0a922d5405f84270afe09542b380bb097e107c0ea8403065e074c2f987e90dce064c0a5814907ea058c569823683a7096c31881d70cd502ee17d81d50dde113c016851505360e14211856f0a922d5429d80bf084e15fc12f8511097e107c19782fb03aa11141a5833701760b1c312871d05a630fc0e981ef026e08021a5c37704a10cde3af87bd17a6209a100c20113210cbe17d846907650bee01680bf097e107c1d383850a2a109c0ea844f02a61abc288825f0d96)) (q (ReplayFast.packedGroup 6 0x12ec3ff81db04820c943ab843b0ecd0c9622d827703a60c9440385b9103d0c96213843b0a2e1e02120c65308761a0a0edc7d708761fba05dcbfd08ca0ed424084ff01761a1440487a3066e215205dc46517fa0ed424084ff064a196c0ed8659048202ec3ac876d05d615aa120c7fd0f1e090441140bb831a09dc24e868b03aa16c429285930f0a02ec3d4468b902202ec42d4659876e2bb440d41db8cb21a2c0ed86688cb71f643f981db0fb90f06559840a83af09ac0eb811506b21de41ccc4bb0bbd075e232835904d617a43bc4153878206b423a827708162acc0f8411584c209ac34784650732120427f835906ae095432d868d076a207408a87e50f36201421581530b3e205c0eb8762822b0d0c08a87da8bef00643a64115892e04543ad85f70f0e10ec3d545f7817a17dc4bc475b8eb610ec3b745f78fa609c40d08ae511d1045620a83a1022a10ec2fb47db8fb61dec0a980bd0b4a151c187829b0fe91f4e28b8783884e1cea346c3590bda1de232dc3590cea172c346865b0ef30e84198c07305b20cc40ca468d88761a32347c4650e8d16062c083a08a9b109c28b427384e609e434e44d381462f221c3c0ad16f901ee03d836709a61bfa074c0e90a99002e1c3800a875f1de41d7427384e61a3a32ac3c70ca91b9e0be86e6848f02cc12340f181d203c23b8c3530f05111e22384fe82bb05f40ae467d848a0a3233bcb5d022500ee01d8035124d19ae4c989e3023e233a1a4c72f0692106a330c19f117102160428091122504ee5058a29027625922cbc80d13e605f44fd43c98ce60f243fc82730fa50f263398774878720c42cb4135826a1dc433083c90ced04d633e8681078619aa094c8390252047409988a08253272409388b4813b0274424411b90c61f9c094896302362532094c135025224ea3f3c8630fce04b4422486390c6255c09a898290c71f9c504811713b51ed643187b51392048c4b247b58f6a04bc4a7486393de268408b8a28907323644f781191451135e26b88b28b2f220409989928acb15942cb8839111e04e449d4839824e048c4384837906e20e44af4837906e04ac09788d290b323a4435811f11f5029e0538b7c85cb0b9454d485782022b6a337c66f071e0e4c38642e585ca24aa420c8410232045c43c4827904e252442c89c2904f209c42c81191105209e413895e90932f0c02e483f98ee1c12123c067048e043a41ec83f141d1f9e09d8135024626fa318c6311371099e22d82668b2f165c2b2811d026621ba328c11f02460484460458f8b1e1f9a2cac131107a28222b2c5950ac910be328842f1092295a421c99911a6047c4f34135825e04d408e8942907f231c0958988800b03940024131826220fc460811913b504f6094813d111d04c608d8135026120964128857026604bc43b4631908618c408c887690b3045c095889a90af22f409589789093068c51d48458242271a002c1ed00091f8601b87e08f77016c02b83648b2b165c4a68119110d15562ca85550f7631bc49d48438c6224fa420c8950256250241fc133023a225a098c131113d20f64598125138d20e6457813914411946328842e906f220c0998998906304ac09788ce904b27fc4128952905f00640b2482d96522e2c0f3820e8b230b5c03a44f5905a164427a8871027a258a416c82d026204b409a8886905b310c097813310f513d609d84f51165164645484f512ad03862c880e085570af41554827823e22ba412c13911492076201840510b9101e2308407191e159a325c9530c9627ea40cc97714a6071c515480f804e00ac012887e8fef1fdc40747e180761f82409c17f02f625a2070c0e1126603944aa47f781221fda407c7f7012a02344574039806e00e22c7c0910b1d1f9e3f3858e8b2303a42c8480d82f605fc4fa47e7812a1f9a01cc039006a23ba400c03511e91d4e1ef87528a9b1f2c2a640e181d603a407089a68fef1fdc045809311751fde452808f13f9164607780e31269163e2c8858f12211fc63d984b68fd301a404e47cf81d21f3a3f3c08712011f8601a88f28f9f03b407089aa81e3038c07889368a6f06740d088e2855f0b840318537055d08665f8821880170be400545958aaa04c42ca47bb82420494438455596361552002c19f000900c60c680308f6f1edc3dd4289845e0a22183c463060d1f2e07680f101e625523e2c09918560a9a3e1c2d5012d1efe4a289c1025622623ddc9c907da27a23dbc3dd07be270a244c4890dbd12ae2558a37146a241c4e789af05c22ae23dac11d022e26823bcc1ad035e1de23d9c47908ea11dc3e24795823e04644ac43b987721e5439947a78f4e2364444812311411e9e3d389ef0272253a3d3c11f024e2682104c03f008208220c2c041030a017223ec1ab08f91e7617b8c5b0629134e1ea84d28f3304dc09889648f2b31ec38f4771878a0f1c32f475387da0fac55246f58caa1bd23a7c2790c151c4646189850256282a1dcc7110e520ee438e4711877e0ef438846d98db21fc43e582730ed51b6636c875304f21eca36cc27704ea1d3a347c2750d5d14ee13b82730d95137608581be84770f0411d44d5977e0f041df86f289a713741de86f4895728bc0758970875f1edc0d5877a8757052c0a483a08103020403f801900a605ba17dc18d04ee08fa07cc1b1044603e214ac3af0959) (ReplayFast.packedGroup 6 0x7fc21041178006045c09cc285032d045e1e78377000600bc41281170b3a17dc426854f033a06840348c2f0305045e14184f481d7165451240e984ba096c359405797d63052001c00306be2d1420b40358b1a0f0c4ae81391159007625f874680070f3c001837700ae0074285882507a20bfc41b87f702fe007c1468abd05b6069c0ee8b9f0a0601a413e880f0a3607a40bd80e10fc2087457a8c7d07c60c9200ec003051a0a3c3c5801d0866091c1e8827d0872181a001c057000618c4388817f079e1594146828f07a20bfc18c87f7104e00d4253827d040606e40708439033203a415b8beb00fe13341f684c681d30f9c20f40358bfa0ed2001c3cf07a20bfc1c0838500ca163c146828f00ae09bc0c783b505aa1e4c13e8117006a069c28184f702f6000c0748b4b171d03a62c780e9099603ac5f983eb0c7505ee2358202822f17ec5f940c98ca61964217839d02a100d62cb817f102605ec08b89ca800700dc01a800311b623b45cc88f0818f1a6c36186b107821b2a054c74309761d1202bcac7179a031c064828d003a02a402b868f07a1037606e86da8d1f09f40b68607890a083a2d7cbcd051d0376085872481b7026c64340af81b6037400e80af175115f6329865904f209dc36143898d3a0e241ce87268677120419c833b008631c4349402980521dea2b4c98d0256284a27ac27f09e90bce15c82f30f01153e303868f0e5d0f261e486d882ef18ec1f580eb02ee15f427385730d6e26aa264c225090a16ba1e4c3c9097a12fc2a7415582aa05b2212c47309910c4e1898424869f123c1a742b7856e15a2346c48118220cf2325cbeb0e99181e32586070ee5192e25e84bf0eed181e25d87748bfb0b645dc81948bf7181c40c83ed0c95165608c88d6899b222c002886487d70fb41f5811713c90e364d0813711b1017e0bf805e83070e3447e416f830605ba264c46f0fa100a60ce87848003009c014800112ce25ac26488e081e30aa419c40e781e2039a0bbc9f113f205dc4f941998332228a09ec8c10ef2276a093caa313320c2c5494123986204f4093812310f104f644a8139128104c62ca8131027a1a3220fc72f083e17ec2fe84cc8ea70ae41588a9c85cb0b9416f82e3124d039e3e7875301ce24ca15bc2b7110a04644a542b78256045c44e4199833221d408c893c833304ac08b889081d703ac50f82b7142903ae15c82b5142d03a607487cb01d503be0cc87de81d7280c07580ef12c11e160d0890882af055c128415582aa064a09dc13b150d133615c84cc8f030ae41a7477b9472243a3bcc11f13051dbe07e8be88edb0f741f38a6e8ed7047c4ce476988ea1d8a29cc47b0a71015602a80748c0f181c25d84bd0f59181e3d884bf0f5d071e0e3897a817f02fc303458b84c21c84099cc2302c904762c5876902660474449476993a6046445e458b937627fc09388a48a2730e42898133023a2252289c513137904be2c58769025e04744a04769989e25fa2c5c9bd140a048c4aa450b8a1625fc502812b117d142e285812f026621e2289c127114d104601082a683e705a413c8405035611dc3b4858b0822144c19081f28ed309e40d58b4d1015068e15181a28a87098414544718a860bc21b8c257035a118c1b842e7880a11c2144c26b0a1907be1358288834707bc0d182e68ecf12840d6846317110d1e1a38828833320ac40b81990f7911c60d6847083a7096c1d281d28ec7095c1e0476196763112238c0bd08e1076e20181da847b08f462a42ed81120bb45c24213985e084a1b8c4a106e113ce17b8b8c86fb13cc1be471190821c422c6c3c31435074e0e985b888ff11fc0d7858c8b2728844f3811911a50f0613b83c10b251d6e3df87951156045c43e471192aa229c08f89bc8a1f23544cd812b144504b63888799116a04b4444438d871a04ac2874005810e00123acc1a1034628f215ec2bd06c11d4e07887cf12c1194e32986aa8e9b1d643a9874c8eb31d4c51383dd143d1d5e2418499088a083a0c2c2c303090e5e0d881e2872b0e5c1ca474d87ce0f6c51146b787ce26a2066c1eb01991a7639883930e3d1a3e3b584b90ed11a364548127137d1a2e2418c088d0b07b452846838976189209dc13b025a2682330c60b0c4a09e4307446788ce1dec12d87b089fb120c34343458f8e0d143e0444988b6116422e879687372d4c2248ab4872f0e5c1cd86e2884311ac22643e5844e089402e43e189fa1b720a8c1510e850f7e1f0842087af0f5c34183db07be28921f0c3e307ca0f8450f43d787ae19821cac6ed072a1c32341caa907d628a22acc2cb0ab23222330c3e107ca289a2c0c4130b01196e25e86208cb31d1436f86cb03321c3a329c6a30d36066434e41518dba0544364454f8eee153c3fd45a79316277c08f88c88ad701cc16c4537842e06ac13c8b4e866f0cdc4b288b5023e2722287c50f033a0684433450f8cc221a21c6c53712ea067c4724337866e253c08c8888866f04ac08b88a0864b0ac415a8a8e812302444ff808d11650246048808b11790b0608082c0848312ec2f54031821600c211dc1ad0719076e3ae84270a1e169a0ebc6d10d6e1b8c351842b0a2d0456213862e80bf068402f40bb84c209ac0eb811504aa02ec38284bb08ca20d440187e31076212c2148761102a09dc0c6823a8177075c08a82550176)))) (q (q (ReplayFast.packedGroup 6 0x7e422887c910661a044288765163e15d42bc85090b321e9424887a1042a10d21e1c3ef06f10e761bc81d70f762e3a1cbcbfb051d082e222820a86630bdc19140b5816a19da112cc0b072e1bd20ebc379092e0a3c1308379092e075c13e828c83af0de424b8493051a09c4147885704f60c9c0eb81b101f206060c0820e83af09541ae83a106a60cc41c281d7044a0e7421d86d6837706ec5c5806f03290e7622482250876187437c81d30d510e5e6058655078a1bca174c4b904ee1af42f982e90a2d0e5613d8b6a86f3031c1bac3ad08ca09bc1478193032e2f1c319801900aa2f8a029c26918462e040c9863300a61d221b6c4650e150d2623286da839b2d9c3cf401f803e073219ec17f0faa0872192c4db0e510c5633e828e85f70f1c37e42d182161b72121c9ed091e2762118c4b90db507be25c86ea82cf09ec1f2828c818f031c0b381ef074e18620f7c1670c46059c121823102ce031c1c283ff03de0be4312824516b22f5c168815f08ea187a168c6450c5219942a6863483df0e9c1c286750c8e19c4315842704ee13940f7423182ce188c0b382310487084c3124231818e0e9c118827b05a108c60b380c70c2a0be41ff83b7070a09145ac86250c1e11e424f874f02be12dc2d986350af6199210bc2170f11059e06383a704621c9c121823102ce0e1417d87430e1a1bf423682f907c2057a17dc2430462059c1c287430e1a1bf423682f902be09c42a142438462031c1d38727048608c40b380c7074e214c1ff83b716b60e1417d870d0d7e1b7437e82f9161e06b4085837104ae12cc1b642fb87fe0edc5ad83850e1a1bf417c8b0f0ab6303436484790d7e15ec39c42d18a0209ce0de8438847704ac46242318462059c06383a709720ffc1db86ab0e161c9437d8ab1098a16dc39e847503aa102c13885430db508c6063824302ce0e9c1c28b5b07fe0edc11881150d721b4c35287690e4504560748273022a042c29182fb0d4208ec34c41158d9e045436b42738de21b4438381db0d4508c65ad83a70461059e3a380c7074e1ca41ff83b7018e09cc1d383850e1e1bfc587855d0ac215e458387450d5e17f43a0806508de2c7c20786cb02ce303424486df04b612340c6823f0d8209ac01442b790ba2c7c3e64273818e090c1d383ff0e520edc5ad870f0d821bfc12e87830c5d08c6130858b04620a3a122c3a707a5090e06383a707a60ffa109c4b90c41073600d80210ebd06be5dc872082af097c3a840c787660b441d980c707fe18941c283b706ee188c25c8621039a055c0d78b6317ae18440f786130426090c0ea84ef0cf1090e2da85b10ada130c211860116ad084e332863504b210ea0f7c6370a2e18aa0d7c61503de185c30782f708ee116c24e86110c3a09d40d784030aad07be32f863d0c8a090c12a82590a1a18d2063c0c703de0ffa063c3b3018e0e141ff83b706ee0dd4109824504aa09ac18a849d056e09cc25c86db0d560f0435e4315862a1d12109c54304c230341388251051e06a410a82130d5e1d045a786ca84271fc410985b5097215e438c86fb0b461cf218ac70f0e3a1d1c37786c1017a1d845ab4245851e0a2c13e846b17dd0836135824518ad07ee0d8820e818f0ffc06381ef87960eca063c3ff076e0e140f78325041a095413587470dda07ec06341ff84261d1a0f7c3ff076e0e1419281ef062a07fc112c6ef0d3e1ad436686e30dca09dc112431584aa0836106828a83ff10ac22484a50b4a167c2a385ad062a031e0638229051a09c40ea81ff096d031e3d980c70fe107be5b1827d03dd0c961ff83b306ee055a18ac6c10e1e1cec38e80bd05360c520abc72104c2055c147423d821608f2173cc6d02d909ce3a1871b0d7e1c3436e82e70e7d031e13980c685e3097c28642d187960ffa15bc46d08ee1c62122c21f072d089e2b488ca844b06b456641b5888a06d2109c6fd0e361ab436487550e7d07f637781fd0e1d0836147822904f907fe23b871683fb1cec21d874683f716d42d8856d0af2130c0fd84230e2a1cd42d186f883f71c1c3ae870c83f311b421241f784c2065a0fac4831059070e23081c283730e2c2c14199872a20fa05dc3530175060e056878a818700440614177843e001a061c04b0185046e0a88746822f235c3b589ea8003000408b8b810039045e0008117168a098400e82d106ee30840b741178002150c122805b095a0072073c0e708e611e43a240e78d8e11b436540c989761b22054c2130419016e1bb83ce803b2fcc05484bd003901161ef84c6807314c4178400382161b6a000c1170006036c5e0811b18ae045c137818f000609fc08d805b045a03241e78c0f087e062c47f80650b36039c2c783d100720c6400083b505aa05dc1a44001808a000202dc05900b608ca0bdc6ad0d5e12e4355411b879e000c08b80c90236303c1ba8227044a0a2c13783d10a7e05ec03983b482f712140ef833d08d607e208dc3cf0192000c13f811b06ea07ec0fa81fd044a064c22683d10e9600845c781dd0a6505be0b281928193045c3c580110bee0f3c1bc801f01920a2c13e806703261d2c0bd40c9822e1e2c2fb83cf06ee000c13f826f030605bc03280c90691060e26483d0822f000c09c80031782045a0bdc40d07a1045e08b8003079e1594318855506ea09fc137854f0eb606741e4819903ee) (q (ReplayFast.packedGroup 6 0x2743418622813b189404e81a308ca196a04ec84d075a0ea430c81bd0139003e30e86250426189430a84bb034602d412a8051002a01c430b8613073e0a6c095860d045e003a095c62508ee0bdc12a842708b2100c24e8259038618443ce83950356183a05ac625097602d40d180150c25003e00782688063003c018410f801e06ea00fc00f003d030e007839c80e3003c1d5405d801e0692027c00f17fd013600783a08097003c5ef4049801e3002019c00f0065010e007835a8047003c0114041801e017201ec363158608f2009c251050606d2007c043007a003c112801300820fcc1fa82070bad01060fd8355044a0f540258049009a013c03885ea807f123c48b401189fe078a007c03f1646003c2de8043007a004402080c30bae23ac152850f02562344170886c8083054c28a822500861dc40fd40358976068a008c225001e2f3c025804f074e2bbc00a83f8801f00fc1bb8225079607ec00a800f0b7a012403a8043002200fc087804b0bae176c2f182a3006a03140d9804104462db2009c1fb0b7a004c1d283a3044a00542fa422582a60e64009415380960124026804f0bd500fe0258049009a013c2f5803f02a601c2111c1f704f901c600985d1034612e42f380510bc6176c03885d682a7004c0258049009a013c120403f83f6054c01f868a82a7012c024804d009e054c12a85eb0bc6174c0fd84750082173c1aa85cd017614541e0415382a607ee009804b0092013402781fb0bd5054e00985bd00960124008804d009e01040628555179e00542eb81a30bd6178c2e985cf01d2054c2e64013802617a2104c4bd0389004e009804d16e609bc5ea819283f712e42f340418906010401f822303f5081e172839083bf1cec39b84b90e71075e1f883c280172e040848b0104e20da400581bd0e5d068e399813b898e075c38f861b08ca1cc40d186f7079e0d9c395842702762d6435d825d0c061c1209dc4810e3e186c1c487310bbe02ec27f835706b21c141d8813b0c062d145ef838c83471cb40eb871f0c3611941c4871307721bdc17e847509f6057c2ae853d0af2068c35341d783ae1c4c0ef86f7181a1b1439687550d4d077e36a81d70e261cb435382770dee13bc1518b1883af120417f81d70a3a154413e822f0c59075e23287310c361aec12e81d70d76186c1308c0d0e421b14567872d0d4e05a4382817182e202f44b941d788ca1cc430d825d0daa1cb423a86a70be60f0458383b70b562bb41c2875d0e5503e607c84ff16a5071623284c6815b02b459f41a997d602ec562416b858202ec3274167857e104421c401b80361642059c14d074e044408980b3049504d60c581de825b29bc0e2899e822b0fb453540b5873e2d5a028c05107560d4c054405186a600540b383bb076e17542ec85dd03ca178200ac12d0902124c00a83ff048a100200ac3ab002a026c096848109260144609804b065e02d42c081ce816b0f4c11283f7070a0b5406180b5022a09ac1cd412d825a304c1f18135002a026c0d483f105ae0aec2c0816b01ee16220d4c135025a059c1d54135825a04d41d383d307fe005416a8385182605241128413082a2f7c2f480b516a604564ca87210bda04542ee4135825a0fdc1e981cf002a100404d81490b0104b600a835306ba04b40e783a702d616045d983811736091c1cb412d802a1054209805106a6304c0968bff07a60ff41ce81fe825b0d4c02885d70bc617b42ed85d100e31d542e64015982601c41f183ab002a082205ac1670186010c01e81350b820f1c2df407185b60e9c1a18353092612541fa84ff07de01c41748225016a0cda038c3a71826214c028860b025a075c03885c30b8e16fc2e5843d064504b632086970cf619a43aa869080a30b640d48483082a304c1e283c907c601441a18353092a125c27f82db040e0e9c0eb83ef044a1c34343812d0d2e19ec33483310d2104b619b8b4102590b6600a81a904132f8416c41a987ca0d541f28041002a00fc2418c1306860d4c5fd8bd10412083c0e78271035206dc0d887ed0ba601c42f4844904b60b5c1c286e90a9608942eb85e30bb214e42ed40718b92170c2e385c50b8216fc22c807087cb0f1420a807307910f8e06384008793304c3be835b018d0f161e283aa878f138c475830b125d0f1600a835507ea2f8416b4355845200fc0208756865f17fc2f786090bf218143aa85f085d30894096426987560a3a106c9b514d607b452741f986f20fea0eecb27040d06f61348af700a5060e1f883ef018d059e01f8b2c81530de4200409d96ce127c23286110c1a185431086130c4a115c0d682f908da187c20284cf0ace122c30e4071880a11ec27985a280130224170800880630de41ce835506a20fbc0fc848503ae128c1c2809d074e01c424284ff06a208342fe807307ca0a34147827104aa02a4312870f0dbe1ca435780310dfd02a625c87250e161bec35586db078e0ba204ec3b305fe0e0c0348c0d05fe0e0c242801f013901c60db827b02ce06f42d080a915fa01a405680710045027604e81dd03060d020fcc379073a0d441f781d703f20bfc1c183c517c60c520fcc0e7070a0f240fc87250e8a1c2c37d832f0afd07e61a184b908a2126c36581f90e1e1abc3a082f908fa2c7c360857904be1664640828e879309f45f1828c878b09f45c8828c83f3) (ReplayFast.packedGroup 6 0x9c412a81e9090e01fc0d180c909aa1b0436f87410e3a2074387847b0ecd03262c7811509560cf40e3815c81832e2c2258247032902366068465011a014400a83b307a60ff2046c113076203041e7808c8183120c27f80bb079a0ee43da800e809f1064346404b801a08a4147807109061dbc5a2804b01ee07d40c9404b968a0d7c0258196806b08a41478071168a0d7c0278196801b08bc01a800d09060302006c22f006a0a3c143800d04fa06cc128403580d6097c12a80b7006a0334365403584be01ac05b822f04fa0a340388465019200d436e40c984aa097c03580b7045e09f4146807108ca09dc01a813b01921ecc0688b1f0696211c11583bf0a5903462ba85770a4a16cc11582390fe103260358465019202de117802d090606c405b81dd030103360668575163e1d02066c52504561b7a062ca4714b2067c48e40c1836200445a940b7890603e205ac303052d02ae250847e80c3042c03040a5802a17f2051c0f3069d027e00b8858813307840054093837a05e2047c49d03e5022e2b2800e8103190c31f84bb0c8101ee029873a80bf119435640598db6119436e4025804a29ea023c373001500ae220820a804b29dc53a898114e629c4076807b05220c6a00dc2930035005e0328b7f002e016407a89a5113e271c098802b038207640e889cd13ae017c04081e913ce05f404580e3006e009402382b913d613fc0be808b01c600dc01280470562278c196816680bf005c02c8131005607444eb81d9139a070444f89c701ea2694071803713a207b402f89eb09fe279c04782ad05620ad44f189e1065a0a4c5f380a2811f05f40458025008d017e4d289d103da227c4e3808b01c6279c15c81cb13a500ae00b89c713ce00ac4f583e90802068a015cb8300b1005e00b805f026209fc055805f005602d2046c3d7034500ae02c805f09fe0404055802b016e0cb415e402b80be0164223801709fe1104052808d0156144c015831906420f44094402b8b2604c40b58099056a0b7401580e5006e13fc04988b309ae023c37283290252027c177409381ca00dc04984d309ce027c32440b79436046446740ab80be0ff402f840100b2111c27f832907020f4a051c10117c9017e02c834d18f1005e02c8017119204645088bcd002e2324092826b14f1005e00b80590262017c22785128133286408c88cc80bf005c02c805f158e023405181eb01ca0334274851f0132087404fc17f0239026600b805900be123c5c180ea80bf005c0988059038207640e88513013205f402f80f5011902664fb8119116d02364468119135901f624080bb093101ae05d8b5880bf028c0f580e50432033200bc05901fa0264331805f002e02ac244806b01822a7c03e802d179901f606e84b900fa12a4168407d89521c9a035c06b00e219ca03cc2d10e4d005e04c80fd049a005c062406b890e12e40a882111799017e07a80598aca026402c806b050a0a0461d81230b4e01e402f80f7011a07a406c8017802e01f2046c56500b202640358c3b050a048c14085a700f2017c07b814d07aa05fc0468117091e03cc10e85210a5e210c3c083190b0902362b28059013201ac61d828502460a042d3807900be03dc0a683f30f4e0dfc25a84890d9606dc129407982fe028c06684e90a0a210c04a81a680d704f43288125110d017e49c811f1119016602c894d113e04dc09e805f0aca02641428c3b024601ac16282c3022e2c8416e884306160b3c371406b82fe02340208189139a1f543734059929a227c02f856501be03dc08189a5024600dc04f805901a2139c0358079187501ae2b28105022e0ae44f340598aca041408b80f7134a016418c831f0f8a19aa02fc0b700d604dc09e8565023e04342d3805f134a07ac142812280bf02dc035805f0aca07a407b80d9002e31e2086c2810ac9017e03580b710b202dc0358137027a01ac2b28285050230ec091805f0b4d0026158800881ff19bc00740a58406029205cc17f180501e60bf807880f718e453840578382110407f826f0b5d014e1b480530172003c387838f0912070c08680010836044c03d87b7179a015c4a7831313d9043602982d300a601b400780b908ce0da4387838f0912070c089810d129225340eb894f0bfa24fc03286af00d62374171819b0fbe05043c841c38226005423283b1079e01ec4f7410d8e1e02f436040b986d21c841308c23178901b65c18bcd07c501861b18ac318a60be41c78c6880a71c3c37782f90d821184201849f05920a6c1c584df03ca108c29a84f90ace15bc15c83d906c615240c8850700a60c1c03080b9038601b42a984eb04360c74216810c83871b04211856f0a92137c2b383630322018414d838b05f20c1c0f285350592118427c83d906860edc1b4806d0b7619fc25184c080db023c268806c80a70be41c5829b0a0e03b4186400b88ca014c20e84c704c6119429584bd04c611940058724837b115422941bb97062f341bc41a5877a068a001c00313ba095c36d41638226250a08ac115140d04b60968a84800f08840b1800682a70bfc313412b8f161fa205ac3df034502761d180bd061d003e00783b7013a188c31284b9097618840d1807100620ff2007c12b016a068c04e8623001e167c2d686250972188460680510cc21fc2095c09d0c46003c2cf85ad0c4a2f5c0ea861e816b))) (q (q (ReplayFast.packedGroup 6 0xe1c016803900d60abc54e8069132501b60008183065600b4093805c80d700040308143005a0024032818311d2051c034c30b00b900e64f588fb13c6279c4f082b301120b8401c406180020cac1f1405d80020cac19a870d0e1e017425c8b530e15017e0f786ee80bb0004386870f09720144005402d8796000407f400980020cac1f18009002600b40584009800201740c1812300020174199832b03060c641ea80570726210c04f866b022e00243a98553014501761e58113181a02b202dc48f14c90166000806d172600b4570405780021d1c028874308da0f2c39386fd03060edc07f870d05f2015c0af82d7035e0f82011c2f708be02aa00cc4bb046a128c0118469046a12ec00c8023075e14ec0f88b070b5614a42bc84bb07aa128c603875d056d008e25183d5001a007200cc3d50946008c00e40018032000201cc2910071015610f8286803311941698b7304de064c0cb874b0312006402a841680af077c37681e50e19014e39382fb0e8d013e04280650121000e0018742803f147400f404791ee075c47a402580d2005a00fc0250796054c023804f0672007c15f80f0808f00941e5804700a62b8c6138c3f0502031a029c053004a1dfa029c025174e011c063857103ed00960a98aef00a60fd4012825f00ad00961fa8053004a015e47f831480a70f2c00f835105fe014c0a9804f05520d02029c05315de0fd45c8828e80a7014c13e828d07ea2bba029c3530afa113c142827f065a003c1a983cb00b2015c029405986a62e9c0a9809704d608b202bc59d044e0ea441e82df00620d1c077403980722fd2029ca0d0476261a027c0ad15ba07e2010c021018900060018209001e013c00083751099000600081c4809f2af402782cd17f209bc5b980190e96064a000c04f059a11941ea8b6700022af402980570e9a15c41c1844316e5015e5f5833f012e0bfc1c14053859a0daa027c6ef009e014c5b3807a80a72d84427404f88ca2d9c377805305a6003c000826d0e51000e232804f16ce026402b826f15ee1cbc00780010226037435e830913ba095c00187ea80af2d84027c057008e013c1a44057809e128c02c846516ce003c000826f0e5e2e040fb80050c96025a027c465009e003c426805b00ae1cba02dc23508ca0ea438181cd04de2d9c12b80bd037603740b1405780ae11943a2405787aa003c2328b670d7a000412b826f16e6015c11b8985017a1c2a027cb6706da013c02d838f02160be41b484650d7a024c0d680bd00c213b42a2813f0622050c1a1826f109a0de414a405b88ca195c344869504de06e4333404f88ca013c5b386bc809f095c007404986a607e2022c02505e202a402280250366094417880a9098e016c3a6402585e206cc1288bdb03922e3a010c759121a067448a400b8042213401283690d7a002c08980dd00421b6c1d681d703761c2c37582f9017a06444a784b106e1008601086bc80170da400580218e860da40108049086e039c2598c0d168e1b6a024c74304ba0e4c37d80490b3e1d7439b404986c616b426e81bf19121b6c0848afa804b1af40d28001003a0da4251800b0226037402c825704de2772009c10305060a140098139013615c403380b300ba0b5a009c13901b601c404d828505062afc0c5804900ba04d40278013004a03a463386dc802704e406d809b050a2bdc009882f00e9013e04d8591003205ba012cbc1030600940328155005205ea009c285032500160c98005176a15045de8286800b065c025804f0026026c0c982830492306455a8c11181a2b3c056857100ca01ac02f837b0f8601bc0d183dd07b6297453389b312520014525406f86761194257806f0d62083403e8705078e1e3203ec3e70eda1a144db406f825a01bc040807d07ce0d1412e8a8280fb1c141e387b880df04b410683e7034501ae0c4824918322ad409940138026093a027c04f04ca2e545e28720809f064c0c48193009e30640ab8bb1032e019c2b8804b022231d400e805f874e0fda027cc0d02060a0c0c385410465012e0c981970312012201bc0371001010e038805117f602a201ac26104f900ae25c86bc80431d1432687248023004401181a280230044232807107c500460118229090600d420a80bb03460d7400880af09f900460088035082a008c0108c0d0c1602ec0d1804301060aac00a848309fe0b1411481e908ca121c140808d053e02d4193810f01c22e6c182812b009e030c35640238042017c25d86ae802308a42418b630362004403580b68043012c1148415004201c414084fd01ee120c057814d00fa026c173802a80430034025841504aa3034114848303d21194243828d04e202340108051002a008c27f804317fa0aac04180b5021e0c9c5cd80e105ea0c14095800f03fa013c06186bf1096208436e87670e19013e097833d11f1008e010846507c50086006804b082a0234114828d181a11940608c1100420df42fb816502da1d5c2198194804308a4060804b001a10540278ac7051a08142098c11036a303423283d101aa0ccc06b804d004205940ca807300de2e7c14b8022804300840ac85f7053a063c2b583b50115013e209875702da013c1e840c1809602ec1e88229001a012c20a808d08ca303405d82c506c203ec241801f0182083c0b685f706fa06a417a814f03ce0a9c06f84ff051a) (ReplayFast.packedGroup 6 0x1c02e801f04e215f401081db064a073c1d38185085d00861c2839305ae0c940c28aef16e9007e213818d080e080414c838505ad005e001800f002a00040118061000e017c02e845d08560e9416384030abd00260078003002a000401180610062001c22e8009002e017c1d281d30b72009443081a110bd005e0c580a500e6010420040098002000c0038061002a00c4007828d04e2005c02f83fd05ae1004004829906862dbc29485270a8e02742bc87090b461c0200bc42b074a074c28b84510d79001e01586c0800709ac0018007086a0a2c10f827c800f000c1358161002a00040a5807f0872001c13581610872052c03f800f00060004011805d00c2064c12d842708b2056c5dc80290812073c16b8567064a0e1401e4007801e008c02e806100be096c22c802903a5000e135802f03ee099400281af0ae2075c16b4001801600041358003005e15040fb80510366099414180a703c5000e005800100ba011400f826b002a000c236803b007e015410f8007001e09c40308435096e00840a4814b0b6a00cc2bc803905ae073c2d18385002e015a000c049007e002c01b8045000611b402e80610042003c3b18063174e0002010c02108520054022849d031a01a40234049806e01140058003181a014c0308279042e00e200fc063003e0002013c027005e23fc130828e804f0b1413e803b051a00c408383fd001e00241b2402384621b7a00ec28700ce0a2a005c023003a016401081a30022012400580a1002a0bac0138a4c803b012c00e801100d60d6413e81f700e60132025c01100b501260248023034601ac02280bb00ae11dc1df8261001e00fc3b1804e809300dc006804e80470044035801d04fa008c0248289006d01260358049008a013c1a98057008e0bdc231808f0071008e130804a803b01ac00e849704c20a1a00ec01d092e01aa00ec03f00220124143825500d602ec02780570456149c0238023003901ae022806b00de00fc13a806c80df01bc0358271036a2db2037c06b008a08a40248279009d01ae035806d80220122035c045007201ac036805700de07542da85790b460052037c063008901b66088045007212045ac82a1006e032c0d58519009d01ae01c8215045e00dc0d58b4f009d01a62018c7f08450146288801b003e016a00ac0510dfe12ec0d184b90df601c400a86e10de2010c147825508761be2011c40300450156135805480cf004c00740538d96012425c86c680830b14083804080030004029406380022cba030c00102f5017600081de80b700040ff40598002066202bc0010e35014600086fc809f0004356404980021b22023c0010e1901160008746807f000436e403980021cfa01bc0010d7d009e00083b480430004376401d80021ce200dc0010039005e00080210226002400b8037003627bc01c83f503be00ec19284270596009c3a286df0486096c14289dc8077000408d4039800200c408d403780120d4c24080490292052c180833b057e2cc406c401780a2000424280210226002401b80170036077c01c87430486087c009403980360c9422c842705960dbc2ae84c50ada16a461284a502b609540bb80e88037000424480790972037200bc14b00120fd41a8801700b2081c3d3801b055100de0008021006e00c403c87270e8e1d0c386846d05f20f842ac403780120ff2010cc0d006e00e40008b7f00120084028817a80430084140800480730004004804902f600bc1fe80310e8e1cfc36487430a6e1afa01bc17304c2308a005c001187900261e5805700a200240008183076e05ec1928393004a10bc01b87450df6002c5db85410cba09dc36d40378726009421784b904e6044c244803913a6068447d400980a2015c00486fb09721bfa004c00100ae0f2c028832502f6002403b8271076e0b2c0168037097200e413d802f01ce1b2c360825d0356099c38740398726122436f825b031a148c11f40378e8a002c01780dd0db6096c05f402f84be0112016c001064a0b2c1c9817b04e2060c1db814b05020a0c0ef8427086200b425c800b0db606cc3a88c1904a100b636f8c2304f605cc336825d0d8207dc0d7826500ce1642004c05100ae00241e583190002060c1db83d5064a0e4c01280371226011c0168903009e038c0a284f109c2034c067857303d223ec474827d16820c54022802e805b00040c1814307e60a0c0a3892b062e245c15c8095091e05fc2f28af4804f12e433984310db5002607a80090796009c01684b90e5100b60008726804f00241e580510e49002600083330656060c1e583d5001201941c3802d00c203dc04d8039007627ac47d89e3129a279c4e9802701da268c0ba8032807700040308009005a0194199832b03060edc18c83d500ae00ec54d8a9d124e264c044812101da017453f8587050a016c179403b80020184004818300ca0ccc016803b06560c641ea803f154624ac4cc8a5f0566021c013812101da2a041428a69091e02e201fc00100c2015c0048143005a0194199832b03060edc18c83d50ea6018c48988e9028e025409080ed00ba24642c38285007e0bca031c08905c2018c23884d88073000401683cb00120e1c03283330656060c1db831907aa00e402b806d0ea601a44918a8f131e0b8409082ed0b0e1bc2034c00100da0f5418c818306560ccc00480650796)) (q (ReplayFast.packedGroup 2 0xc00d800d0d5d001602280010007068c00d84bb00150006000801100e2010c1468035051d00060038c0d0002009c0544001800e0004004801303ee01940018261003a00540028571001e158c0164013835e0b5a004c2610062075c00240078006005400080090292052c00780e900262dfc00b802300c2) (ReplayFast.packedGroup 1 0x2000c008801a8007000c00386cb0e82002436f872104c22b3c3578169000a1b04007825d02e21c3a004c0030346001400c86ae800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15869 : (runProg 6 (evenMask 217) (s15869,get4 s15869 0) p15869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 45] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h86 h96 h104 h106 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u96 (R u86 Z1223 86) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u119 := (R (R u120 (R (R (R Z2909 u88 88) u104 104) u118 118) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2911 u88 88) u104 104) u118 118) 120) u128 128)
  have u52 := (R u116 Z2666 116)
  have u113 := (R u119 (R u117 Z2742 117) 119)
  have u125 := (R u119 (R u117 Z2743 117) 119)
  have u101 := (R u119 (R u117 Z2744 117) 119)
  have u85 := (R u119 (R u117 Z2745 117) 119)
  have u55 := (R u119 Z2806 119)
  have u115 := (R u120 (R u119 (R u117 Z2833 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2834 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2835 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2836 117) 119) 120)
  have good : Claims4 f s15869 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5669 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1377,Z7436,Z1377,Z1377⟩,(R (R Z2506 u104 104) u128 128),(R (R Z4690 u114 114) u127 127)⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z6741,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u96 Z1635 96),(R Z7755 u104 104),(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R u121 Z3028 121),(R (R Z4882 u78 78) u127 127)⟩,⟨⟨(R u68 Z587 68),(R Z6940 u104 104),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u121 Z2125 121),Z3545,(R (R (R Z5012 u15 15) u79 79) u106 106)⟩,⟨⟨(R u68 Z999 68),Z7128,(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R Z2346 u101 101) u125 125),Z3806,Z5356⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5736 u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1422,(R Z7475 u104 104),Z1422,Z1422⟩,(R u53 Z2732 53),(R (R (R Z4748 u15 15) u78 78) u79 79)⟩,⟨⟨(R u1 Z395 1),Z6776,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1765,Z7827,Z1765,Z1765⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R (R Z4926 u15 15) u79 79) u87 87) u103 103)⟩,⟨⟨Z658,(R Z7010 u104 104),Z658,Z658⟩,Z2207,Z3587,(R (R (R Z5030 u15 15) u79 79) u114 114)⟩,⟨⟨Z1137,Z7167,Z1137,Z1137⟩,Z2366,Z3874,(R Z5396 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5787 u106 106) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1472,Z7589,Z1472,Z1472⟩,(R u121 Z2930 121),(R Z4811 u78 78)⟩,⟨⟨(R Z487 u78 78),Z6844,(R Z487 u78 78),(R Z487 u78 78)⟩,(R u68 Z1859 68),(R u64 (R (R Z3288 u32 32) u56 56) 64),(R (R (R Z4951 u15 15) u79 79) u127 127)⟩,⟨⟨Z677,Z7057,Z677,Z677⟩,Z2241,Z3691,(R (R (R (R Z5050 u15 15) u79 79) u115 115) u127 127)⟩,⟨⟨Z1288,Z7298,Z1288,Z1288⟩,Z2409,(R (R Z4012 u78 78) u106 106),(R Z5471 u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6477 u88 88),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z7689,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,(R u57 Z2955 57),(R (R Z4851 u78 78) u103 103)⟩,⟨⟨(R u4 Z548 4),Z6887,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1984,Z3422,(R (R (R Z4991 u15 15) u79 79) u103 103)⟩,⟨⟨(R u86 Z895 86),Z7077,(R u86 Z895 86),(R u86 Z895 86)⟩,(R Z2290 u106 106),Z3741,(R (R Z5275 u87 87) u106 106)⟩,⟨⟨Z1336,Z7373,Z1336,Z1336⟩,(R u64 Z2466 64),(R (R (R Z4100 u15 15) u79 79) u114 114),(R Z5544 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5691,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1388,Z7449,Z1388,Z1388⟩,(R Z2582 u52 52),(R Z4732 u127 127)⟩,⟨⟨(R u4 Z341 4),Z6745,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u96 Z1655 96) u128 128),Z7778,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R u64 Z3058 64),(R (R Z4891 u78 78) u114 114)⟩,⟨⟨Z599,Z6961,Z599,Z599⟩,Z2140,Z3564,(R (R (R (R Z5016 u15 15) u79 79) u106 106) u115 115)⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R Z7139 u104 104),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,Z2352,Z3833,(R (R Z5363 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5750 u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z1427 96),Z7483,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u53 Z2759 53),(R (R (R Z4773 u78 78) u87 87) u103 103)⟩,⟨⟨(R u65 Z421 65),Z6783,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1814 u103 103) u115 115),Z7843,(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,(R (R (R Z3205 u118 118) u125 125) u128 128),(R (R (R (R Z4931 u15 15) u79 79) u87 87) u114 114)⟩,⟨⟨Z662,(R Z7022 u104 104),Z662,Z662⟩,Z2221,Z3594,(R (R (R Z5035 u15 15) u79 79) u127 127)⟩,⟨⟨Z1235,(R Z7196 u104 104),Z1235,Z1235⟩,Z2377,Z3878,(R Z5406 u114 114)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5816 u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1485,Z7608,Z1485,Z1485⟩,(R u121 Z2938 121),(R (R Z4820 u78 78) u114 114)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z6852,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R u53 Z1879 53),Z3352,(R (R Z4964 u15 15) u79 79)⟩,⟨⟨(R u96 Z803 96),(R Z7062 u104 104),(R u96 Z803 96),(R u96 Z803 96)⟩,Z2254,Z3713,(R (R Z5198 u87 87) u106 106)⟩,⟨⟨Z1305,Z7304,Z1305,Z1305⟩,Z2418,(R Z4044 u78 78),(R Z5487 u127 127)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6722,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1535 86),(R Z7719 u104 104),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u121 Z2979 121),(R (R Z4857 u78 78) u103 103)⟩,⟨⟨(R u4 Z557 4),Z6897,(R u4 Z557 4),(R u4 Z557 4)⟩,Z2031,Z3428,(R (R Z4995 u15 15) u79 79)⟩,⟨⟨Z935,Z7084,Z935,Z935⟩,Z2295,Z3776,(R Z5296 u87 87)⟩,⟨⟨Z1341,(R Z7385 u104 104),Z1341,Z1341⟩,Z2472,(R (R Z4116 u15 15) u79 79),(R Z5558 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5700 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1392,Z7457,Z1392,Z1392⟩,(R Z2639 u55 55),(R (R (R Z4737 u15 15) u78 78) u79 79)⟩,⟨⟨(R u4 Z351 4),Z6766,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u1 Z1663 1),Z7800,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z3076 u52 52),(R (R Z4896 u78 78) u115 115)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z6976 u88 88) u104 104),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,Z2159,Z3570,(R (R Z5021 u15 15) u79 79)⟩,⟨⟨(R (R u86 (R Z1123 u85 85) 86) u88 88),Z7149,(R (R u86 (R Z1123 u85 85) 86) u88 88),(R (R u86 (R Z1123 u85 85) 86) u88 88)⟩,Z2357,Z3840,(R (R Z5372 u103 103) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5766 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1438 96),Z7523,(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u57 Z2918 57),(R (R (R Z4783 u78 78) u87 87) u127 127)⟩,⟨⟨(R u65 Z428 65),Z6788,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u4 Z1825 4),(R u64 Z3217 64),(R (R Z4937 u15 15) u79 79)⟩,⟨⟨Z666,Z7031,Z666,Z666⟩,Z2228,Z3620,(R (R Z5040 u15 15) u79 79)⟩,⟨⟨(R u121 Z1265 121),Z7268,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2397 u78 78) u106 106),Z3882,(R Z5417 u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5831 u115 115) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1498 u85 85) u125 125),Z7624,(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,(R u57 Z2947 57),(R Z4841 u78 78)⟩,⟨⟨Z517,Z6866,Z517,Z517⟩,Z1945,Z3376,(R (R (R Z4969 u15 15) u79 79) u106 106)⟩,⟨⟨(R u1 Z814 1),Z7069,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2273,Z3727,(R Z5219 u87 87)⟩,⟨⟨Z1326,Z7328,Z1326,Z1326⟩,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R Z4064 u15 15) u79 79),(R (R Z5502 u115 115) u127 127)⟩⟩,⟨⟨⟨Z258,Z6733,Z258,Z258⟩,⟨Z1553,Z7733,Z1553,Z1553⟩,(R u57 Z3002 57),(R (R (R Z4862 u78 78) u106 106) u114 114)⟩,⟨⟨(R u4 Z564 4),Z6906,(R u4 Z564 4),(R u4 Z564 4)⟩,(R Z2055 u56 56),Z3469,(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106)⟩,⟨⟨(R (R Z968 u87 87) u115 115),Z7092,(R (R Z968 u87 87) u115 115),(R (R Z968 u87 87) u115 115)⟩,Z2320,Z3783,(R (R Z5304 u87 87) u115 115)⟩,⟨⟨Z1364,Z7398,Z1364,Z1364⟩,Z2484,Z4364,(R Z5571 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5724 u103 103) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1415 u32 32),Z7464,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u53 Z2722 53),(R (R (R Z4743 u15 15) u78 78) u79 79)⟩,⟨⟨(R u68 Z365 68),Z6770,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1712,Z7812,Z1712,Z1712⟩,(R Z3101 u128 128),(R (R (R Z4921 u15 15) u79 79) u87 87)⟩,⟨⟨Z654,Z6997,Z654,Z654⟩,Z2189,Z3579,(R (R Z5026 u15 15) u79 79)⟩,⟨⟨(R (R u86 (R Z1127 u85 85) 86) u118 118),(R Z7159 u104 104),(R (R u86 (R Z1127 u85 85) 86) u118 118),(R (R u86 (R Z1127 u85 85) 86) u118 118)⟩,Z2361,Z3862,(R Z5379 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5776 u106 106) u114 114),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1455,(R Z7568 u88 88),Z1455,Z1455⟩,(R u57 Z2926 57),(R (R Z4793 u78 78) u114 114)⟩,⟨⟨Z450,Z6809,Z450,Z450⟩,(R u4 Z1836 4),(R u64 Z3265 64),(R (R Z4944 u15 15) u79 79)⟩,⟨⟨Z670,Z7049,Z670,Z670⟩,Z2237,Z3675,(R (R (R Z5045 u15 15) u79 79) u114 114)⟩,⟨⟨(R u121 Z1276 121),Z7294,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2402,Z3886,(R Z5457 u103 103)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5852 u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1507,(R Z7657 u88 88),Z1507,Z1507⟩,(R u57 Z2951 57),(R Z4847 u78 78)⟩,⟨⟨(R Z540 u79 79),Z6878,(R Z540 u79 79),(R Z540 u79 79)⟩,(R (R (R Z1973 u101 101) u104 104) u118 118),Z3390,(R (R (R Z4974 u15 15) u79 79) u115 115)⟩,⟨⟨(R (R Z859 u85 85) u113 113),Z7073,(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,Z2278,Z3735,(R Z5256 u87 87)⟩,⟨⟨Z1331,Z7350,Z1331,Z1331⟩,Z2459,(R (R (R Z4084 u15 15) u79 79) u106 106),Z5530⟩⟩,⟨⟨⟨(R Z302 u15 15),Z6737,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1571,Z7737,Z1571,Z1571⟩,(R u57 Z3012 57),(R (R Z4871 u78 78) u115 115)⟩,⟨⟨(R u68 Z580 68),Z6917,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u57 Z2089 57),Z3493,(R (R (R (R Z5006 u15 15) u79 79) u103 103) u114 114)⟩,⟨⟨(R u4 Z976 4),(R Z7114 u88 88),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2334,Z3789,(R Z5326 u127 127)⟩,⟨⟨Z1370,(R Z7411 u88 88),Z1370,Z1370⟩,(R Z2502 u104 104),(R Z4548 u103 103),(R Z5585 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5670 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1379,Z7439,Z1379,Z1379⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z4692 u114 114) u127 127)⟩,⟨⟨Z334,(R Z6742 u104 104),Z334,Z334⟩,⟨(R u96 Z1638 96),(R Z7756 u104 104),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u121 Z3029 121),(R (R Z4883 u78 78) u114 114)⟩,⟨⟨(R u68 Z589 68),Z6942,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u121 Z2126 121),Z3547,(R (R (R Z5013 u15 15) u79 79) u106 106)⟩,⟨⟨(R u68 Z1004 68),Z7133,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R Z2347 u101 101) u125 125),Z3808,(R Z5357 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5741 u103 103) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1424,(R Z7476 u104 104),Z1424,Z1424⟩,(R u53 Z2735 53),(R (R (R Z4749 u15 15) u78 78) u79 79)⟩,⟨⟨(R u1 Z398 1),Z6780,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1782,(R Z7833 u104 104),Z1782,Z1782⟩,Z3158,(R (R (R (R Z4927 u15 15) u79 79) u87 87) u106 106)⟩,⟨⟨Z659,Z7012,Z659,Z659⟩,Z2210,Z3589,(R (R (R Z5031 u15 15) u79 79) u115 115)⟩,⟨⟨Z1146,Z7173,Z1146,Z1146⟩,Z2367,Z3875,Z5401⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5788 u106 106) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1473,Z7593,Z1473,Z1473⟩,(R u121 Z2933 121),(R (R Z4812 u78 78) u127 127)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z6845,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R u116 (R u68 Z1860 68) 116),Z3331,(R (R Z4952 u15 15) u79 79)⟩,⟨⟨Z758,Z7058,Z758,Z758⟩,Z2242,Z3696,(R (R Z5054 u15 15) u79 79)⟩,⟨⟨Z1294,(R Z7301 u104 104),Z1294,Z1294⟩,Z2412,(R Z4016 u78 78),(R (R Z5472 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6615,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1530 96),Z7708,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u57 Z2956 57),(R (R Z4852 u78 78) u103 103)⟩,⟨⟨(R u4 Z551 4),Z6888,(R u4 Z551 4),(R u4 Z551 4)⟩,Z1986,Z3424,(R (R (R Z4992 u15 15) u79 79) u106 106)⟩,⟨⟨(R u86 Z901 86),Z7078,(R u86 Z901 86),(R u86 Z901 86)⟩,(R Z2291 u106 106),Z3756,(R (R (R Z5276 u87 87) u106 106) u127 127)⟩,⟨⟨Z1337,Z7379,Z1337,Z1337⟩,(R u64 Z2468 64),(R (R (R Z4104 u15 15) u79 79) u115 115),(R Z5549 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5692 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1389,Z7450,Z1389,Z1389⟩,Z2585,(R (R (R (R Z4734 u15 15) u78 78) u79 79) u87 87)⟩,⟨⟨(R u4 Z345 4),Z6749,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),(R Z7783 u104 104),(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,(R u64 Z3059 64),(R (R Z4892 u78 78) u114 114)⟩,⟨⟨Z609,Z6967,Z609,Z609⟩,Z2151,Z3566,(R (R (R Z5018 u15 15) u79 79) u106 106)⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),Z7141,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,Z2353,Z3835,(R Z5365 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5751 u103 103) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1431 96),(R (R Z7506 u88 88) u104 104),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u53 Z2761 53),(R (R (R Z4774 u78 78) u87 87) u106 106)⟩,⟨⟨(R u65 Z422 65),Z6784,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1816 u103 103) u115 115),(R (R (R Z3206 u118 118) u125 125) u128 128),(R (R (R Z4934 u15 15) u79 79) u87 87)⟩,⟨⟨Z663,(R Z7023 u104 104),Z663,Z663⟩,Z2222,Z3595,(R (R (R Z5036 u15 15) u79 79) u114 114)⟩,⟨⟨(R u57 Z1239 57),Z7197,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2382,Z3879,(R (R Z5407 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5821,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1495 u85 85) u125 125),(R Z7618 u104 104),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,(R u121 Z2944 121),(R (R Z4825 u78 78) u127 127)⟩,⟨⟨Z493,Z6853,Z493,Z493⟩,(R u53 Z1885 53),Z3353,(R (R (R Z4965 u15 15) u79 79) u127 127)⟩,⟨⟨(R u96 Z804 96),Z7063,(R u96 Z804 96),(R u96 Z804 96)⟩,Z2258,Z3718,(R Z5200 u87 87)⟩,⟨⟨Z1310,Z7309,Z1310,Z1310⟩,Z2428,(R (R Z4048 u78 78) u127 127),(R Z5493 u127 127)⟩⟩,⟨⟨⟨Z228,Z6727,Z228,Z228⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z7720 u104 104),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,(R (R Z2998 u106 106) u114 114),(R (R (R Z4858 u78 78) u103 103) u127 127)⟩,⟨⟨(R u4 Z560 4),Z6898,(R u4 Z560 4),(R u4 Z560 4)⟩,Z2032,Z3446,(R (R Z4999 u15 15) u79 79)⟩,⟨⟨Z938,Z7086,Z938,Z938⟩,Z2316,Z3778,(R (R Z5297 u87 87) u127 127)⟩,⟨⟨Z1347,Z7388,Z1347,Z1347⟩,(R u64 Z2473 64),(R (R (R Z4118 u15 15) u79 79) u127 127),Z5563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5710 u103 103) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1393,Z7458,Z1393,Z1393⟩,(R u120 (R u116 Z2709 116) 120),(R (R (R Z4739 u15 15) u78 78) u79 79)⟩,⟨⟨(R u4 Z352 4),(R Z6767 u88 88),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u65 Z1689 65),(R Z7804 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z3086 116),(R (R (R Z4897 u78 78) u115 115) u127 127)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z6978 u88 88),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,Z2160,Z3574,(R (R Z5022 u15 15) u79 79)⟩,⟨⟨(R (R (R u86 (R Z1124 u85 85) 86) u88 88) u118 118),Z7154,(R (R (R u86 (R Z1124 u85 85) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u85 85) 86) u88 88) u118 118)⟩,Z2358,Z3854,(R Z5374 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5767 u106 106) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1444,Z7542,Z1444,Z1444⟩,(R u57 Z2920 57),(R Z4787 u78 78)⟩,⟨⟨(R u65 Z430 65),Z6789,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u4 Z1827 4),(R u64 Z3218 64),(R (R Z4938 u15 15) u79 79)⟩,⟨⟨Z667,Z7038,Z667,Z667⟩,Z2233,Z3645,(R (R (R Z5041 u15 15) u79 79) u127 127)⟩,⟨⟨(R u121 Z1268 121),(R Z7278 u104 104),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2399 u78 78) u106 106),Z3883,Z5424⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5837 u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R Z7637 u88 88) u104 104),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,(R u57 Z2948 57),(R Z4842 u78 78)⟩,⟨⟨(R Z518 u15 15),(R Z6870 u104 104),(R Z518 u15 15),(R Z518 u15 15)⟩,Z1949,Z3382,(R (R Z4971 u15 15) u79 79)⟩,⟨⟨(R u1 Z819 1),(R Z7070 u88 88),(R u1 Z819 1),(R u1 Z819 1)⟩,Z2274,Z3729,(R Z5228 u87 87)⟩,⟨⟨Z1327,(R Z7339 u88 88),Z1327,Z1327⟩,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R Z4068 u15 15) u79 79),(R Z5507 u127 127)⟩⟩,⟨⟨⟨(R u86 Z270 86),Z6734,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1564,Z7734,Z1564,Z1564⟩,(R u57 Z3003 57),(R (R Z4865 u78 78) u106 106)⟩,⟨⟨(R u4 Z566 4),Z6910,(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z2056 u56 56),Z3470,(R (R (R Z5003 u15 15) u79 79) u103 103)⟩,⟨⟨(R (R Z969 u87 87) u115 115),Z7097,(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,Z2321,Z3784,(R Z5310 u87 87)⟩,⟨⟨Z1367,(R Z7399 u88 88),Z1367,Z1367⟩,Z2487,(R Z4418 u127 127),(R Z5575 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5730 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1418,Z7470,Z1418,Z1418⟩,(R u53 Z2724 53),(R (R (R Z4744 u15 15) u78 78) u79 79)⟩,⟨⟨(R u68 Z371 68),(R Z6773 u104 104),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1729,(R Z7819 u104 104),Z1729,Z1729⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4922 u15 15) u79 79) u87 87)⟩,⟨⟨Z655,Z7005,Z655,Z655⟩,Z2194,Z3583,(R (R Z5027 u15 15) u79 79)⟩,⟨⟨Z1132,(R Z7160 u104 104),Z1132,Z1132⟩,Z2362,Z3866,(R (R Z5381 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5777 u106 106) u114 114),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1469,(R Z7574 u88 88),Z1469,Z1469⟩,(R u57 Z2927 57),(R (R Z4798 u78 78) u127 127)⟩,⟨⟨Z453,(R (R Z6823 u88 88) u104 104),Z453,Z453⟩,(R u68 Z1848 68),(R u64 Z3267 64),(R (R Z4945 u15 15) u79 79)⟩,⟨⟨Z671,Z7053,Z671,Z671⟩,Z2238,Z3677,(R (R (R (R Z5046 u15 15) u79 79) u114 114) u127 127)⟩,⟨⟨(R u121 Z1277 121),(R Z7295 u88 88),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2403,Z3890,(R Z5462 u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5855 u114 114) u115 115),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1510,(R Z7663 u88 88),Z1510,Z1510⟩,(R u57 Z2952 57),(R (R Z4848 u78 78) u127 127)⟩,⟨⟨(R Z541 u79 79),Z6884,(R Z541 u79 79),(R Z541 u79 79)⟩,(R (R (R Z1974 u101 101) u104 104) u118 118),Z3412,(R (R Z4976 u15 15) u79 79)⟩,⟨⟨Z864,Z7074,Z864,Z864⟩,Z2285,Z3737,(R (R Z5257 u87 87) u127 127)⟩,⟨⟨Z1332,Z7358,Z1332,Z1332⟩,(R u64 Z2460 64),(R (R Z4088 u15 15) u79 79),(R Z5531 u127 127)⟩⟩,⟨⟨⟨(R Z303 u15 15),Z6738,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1580 96),Z7738,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u57 Z3013 57),(R Z4874 u78 78)⟩,⟨⟨(R u68 Z581 68),Z6928,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u57 Z2093 57),Z3495,(R (R (R Z5009 u15 15) u79 79) u103 103)⟩,⟨⟨(R u4 Z982 4),(R Z7115 u88 88),(R u4 Z982 4),(R u4 Z982 4)⟩,(R (R Z2342 u101 101) u125 125),Z3792,(R Z5339 u127 127)⟩,⟨⟨Z1373,(R Z7423 u88 88),Z1373,Z1373⟩,(R Z2503 u128 128),(R Z4561 u106 106),(R Z5586 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5671 u106 106) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1384,Z7440,Z1384,Z1384⟩,(R u57 (R u53 Z2518 53) 57),(R Z4704 u115 115)⟩,⟨⟨(R u4 Z339 4),Z6743,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1644 96),Z7760,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u121 Z3041 121),(R Z4887 u78 78)⟩,⟨⟨(R u68 Z590 68),Z6943,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u121 Z2128 121),Z3550,(R (R (R Z5014 u15 15) u79 79) u106 106)⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),Z7134,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,Z2348,Z3823,Z5361⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5744 u103 103) u115 115),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z1425 96),Z7479,(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R (R u53 Z2736 53) u55 55),(R (R (R (R Z4750 u15 15) u78 78) u79 79) u127 127)⟩,⟨⟨(R u65 Z415 65),(R Z6781 u88 88),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1787,(R Z7834 u104 104),Z1787,Z1787⟩,Z3183,(R (R (R Z4929 u15 15) u79 79) u87 87)⟩,⟨⟨Z660,Z7013,Z660,Z660⟩,Z2212,Z3591,(R (R Z5033 u15 15) u79 79)⟩,⟨⟨(R (R Z1207 u32 32) u56 56),Z7184,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,Z2368,Z3876,(R Z5402 u127 127)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z5793,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1476,Z7601,Z1476,Z1476⟩,(R u121 Z2934 121),(R (R Z4815 u78 78) u103 103)⟩,⟨⟨(R Z490 u106 106),Z6849,(R Z490 u106 106),(R Z490 u106 106)⟩,(R u116 (R u68 Z1864 68) 116),Z3337,(R (R Z4959 u15 15) u79 79)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z7059,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,Z2243,Z3707,(R (R (R Z5055 u15 15) u79 79) u127 127)⟩,⟨⟨Z1300,Z7302,Z1300,Z1300⟩,Z2413,(R (R Z4028 u78 78) u114 114),(R Z5476 u115 115)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6716,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1531 86),Z7714,(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R u121 Z2973 121),(R (R (R Z4853 u78 78) u103 103) u114 114)⟩,⟨⟨(R u4 Z554 4),Z6892,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1995,Z3425,(R (R Z4993 u15 15) u79 79)⟩,⟨⟨(R Z914 u114 114),Z7079,(R Z914 u114 114),(R Z914 u114 114)⟩,(R Z2292 u106 106),Z3763,(R (R Z5291 u87 87) u127 127)⟩,⟨⟨Z1338,(R Z7383 u104 104),Z1338,Z1338⟩,(R u64 Z2470 64),(R (R Z4109 u15 15) u79 79),(R (R Z5550 u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5697 u114 114) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1390,Z7454,Z1390,Z1390⟩,(R (R Z2634 u52 52) u55 55),(R (R (R Z4735 u15 15) u78 78) u79 79)⟩,⟨⟨(R u4 Z346 4),Z6760,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),(R Z7797 u104 104),(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,Z3062,(R (R (R Z4893 u78 78) u114 114) u127 127)⟩,⟨⟨(R Z620 u15 15),Z6968,(R Z620 u15 15),(R Z620 u15 15)⟩,Z2157,Z3568,(R (R (R Z5019 u15 15) u79 79) u106 106)⟩,⟨⟨(R u53 Z1038 53),Z7142,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2354,Z3837,(R Z5366 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5758 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1432 96),Z7514,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u57 Z2916 57),(R (R Z4776 u78 78) u87 87)⟩,⟨⟨(R u65 Z424 65),Z6786,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1818,(R (R (R Z3208 u118 118) u125 125) u128 128),(R (R (R Z4935 u15 15) u79 79) u87 87)⟩,⟨⟨Z664,Z7027,Z664,Z664⟩,Z2223,Z3596,(R (R (R Z5037 u15 15) u79 79) u115 115)⟩,⟨⟨(R u57 Z1242 57),Z7198,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2388,Z3880,Z5415⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5822 u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1496 u125 125),(R Z7619 u104 104),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R Z4838 u78 78) u103 103)⟩,⟨⟨(R Z514 u15 15),Z6859,(R Z514 u15 15),(R Z514 u15 15)⟩,Z1924,Z3355,(R (R Z4967 u15 15) u79 79)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z7064,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z2264,Z3719,(R Z5201 u87 87)⟩,⟨⟨Z1311,Z7316,Z1311,Z1311⟩,(R (R Z2450 u79 79) u127 127),(R (R (R Z4056 u15 15) u79 79) u87 87),(R (R Z5498 u114 114) u127 127)⟩⟩,⟨⟨⟨(R Z249 u22 22),Z6728,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u96 Z1539 96),Z7723,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u57 Z3000 57),(R (R Z4860 u78 78) u106 106)⟩,⟨⟨(R u4 Z561 4),Z6903,(R u4 Z561 4),(R u4 Z561 4)⟩,Z2052,Z3451,(R (R Z5000 u15 15) u79 79)⟩,⟨⟨(R (R Z966 u87 87) u115 115),Z7087,(R (R Z966 u87 87) u115 115),(R (R Z966 u87 87) u115 115)⟩,Z2318,Z3780,(R (R Z5301 u87 87) u114 114)⟩,⟨⟨Z1349,Z7389,Z1349,Z1349⟩,(R u64 Z2474 64),(R (R (R Z4120 u15 15) u79 79) u127 127),Z5564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5715 u103 103) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1394,(R Z7462 u104 104),Z1394,Z1394⟩,(R u120 (R u116 Z2710 116) 120),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106)⟩,⟨⟨(R u4 Z353 4),Z6768,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u65 Z1694 65),(R Z7805 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z3092 116),(R (R Z4902 u78 78) u127 127)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z6979 u88 88),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,Z2161,Z3575,(R (R (R Z5023 u15 15) u79 79) u114 114)⟩,⟨⟨(R (R (R u86 (R Z1125 u85 85) 86) u88 88) u118 118),Z7155,(R (R (R u86 (R Z1125 u85 85) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u85 85) 86) u88 88) u118 118)⟩,Z2359,Z3860,(R Z5375 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5772 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1447,Z7549,Z1447,Z1447⟩,(R u57 Z2921 57),(R (R Z4788 u78 78) u103 103)⟩,⟨⟨(R u65 Z431 65),Z6790,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u4 Z1831 4),(R u64 Z3221 64),(R (R Z4940 u15 15) u79 79)⟩,⟨⟨Z668,Z7042,Z668,Z668⟩,Z2234,Z3647,(R (R (R (R Z5042 u15 15) u79 79) u114 114) u115 115)⟩,⟨⟨(R u121 Z1271 121),(R Z7280 u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2400 u78 78) u106 106),Z3884,Z5428⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5841 u114 114),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1500,(R Z7648 u88 88),Z1500,Z1500⟩,(R u57 Z2949 57),(R (R Z4843 u78 78) u114 114)⟩,⟨⟨Z529,(R Z6871 u104 104),Z529,Z529⟩,Z1968,Z3385,(R (R Z4972 u15 15) u79 79)⟩,⟨⟨(R u65 Z840 65),Z7071,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2275,Z3732,(R Z5232 u87 87)⟩,⟨⟨Z1329,Z7345,Z1329,Z1329⟩,Z2454,(R (R Z4076 u15 15) u79 79),(R Z5508 u127 127)⟩⟩,⟨⟨⟨(R Z276 u78 78),Z6735,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1566,(R Z7735 u104 104),Z1566,Z1566⟩,(R u57 Z3010 57),(R (R (R Z4867 u78 78) u106 106) u127 127)⟩,⟨⟨(R u68 Z574 68),Z6913,(R u68 Z574 68),(R u68 Z574 68)⟩,Z2083,Z3489,(R (R (R Z5004 u15 15) u79 79) u103 103)⟩,⟨⟨Z970,Z7098,Z970,Z970⟩,Z2322,Z3786,(R (R Z5311 u87 87) u127 127)⟩,⟨⟨Z1368,Z7400,Z1368,Z1368⟩,Z2493,(R Z4476 u106 106),(R (R Z5576 u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5731 u103 103) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1419 u32 32),Z7471,(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u53 Z2725 53),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114)⟩,⟨⟨(R (R Z384 u88 88) u104 104),Z6774,(R (R Z384 u88 88) u104 104),(R (R Z384 u88 88) u104 104)⟩,⟨(R (R Z1762 u106 106) u114 114),Z7823,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,(R u57 (R u53 Z3116 53) 57),(R (R (R Z4923 u15 15) u79 79) u87 87)⟩,⟨⟨Z656,Z7006,Z656,Z656⟩,Z2195,Z3585,(R (R (R Z5028 u15 15) u79 79) u127 127)⟩,⟨⟨Z1134,Z7163,Z1134,Z1134⟩,Z2364,Z3868,(R Z5391 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5781 u106 106) u115 115),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1470,(R Z7575 u88 88),Z1470,Z1470⟩,(R u57 Z2928 57),(R (R Z4802 u78 78) u103 103)⟩,⟨⟨Z459,(R Z6825 u88 88),Z459,Z459⟩,(R u68 Z1853 68),(R u64 Z3270 64),(R (R Z4949 u15 15) u79 79)⟩,⟨⟨Z672,Z7055,Z672,Z672⟩,Z2239,Z3684,(R (R (R Z5048 u15 15) u79 79) u115 115)⟩,⟨⟨(R u121 Z1279 121),Z7296,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2404,(R (R (R Z3976 u15 15) u78 78) u79 79),(R (R Z5463 u103 103) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1519,(R (R Z7673 u88 88) u104 104),Z1519,Z1519⟩,(R u57 Z2953 57),(R (R (R Z4849 u78 78) u103 103) u106 106)⟩,⟨⟨(R Z544 u79 79),Z6885,(R Z544 u79 79),(R Z544 u79 79)⟩,(R (R Z1976 u104 104) u118 118),Z3413,(R (R Z4977 u15 15) u79 79)⟩,⟨⟨(R Z885 u22 22),Z7075,(R Z885 u22 22),(R Z885 u22 22)⟩,Z2287,Z3738,(R (R Z5266 u87 87) u103 103)⟩,⟨⟨Z1334,Z7359,Z1334,Z1334⟩,(R u64 Z2462 64),(R (R Z4092 u15 15) u79 79),(R Z5540 u103 103)⟩⟩,⟨⟨⟨(R (R Z329 u79 79) u103 103),Z6739,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z7744,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,(R u57 Z3014 57),(R (R Z4875 u78 78) u127 127)⟩,⟨⟨(R u68 Z583 68),Z6933,(R u68 Z583 68),(R u68 Z583 68)⟩,(R u57 Z2095 57),Z3501,(R (R (R Z5010 u15 15) u79 79) u103 103)⟩,⟨⟨(R u4 Z984 4),Z7123,(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2344 u125 125),Z3801,(R Z5353 u106 106)⟩,⟨⟨Z1374,(R (R Z7428 u88 88) u104 104),Z1374,Z1374⟩,(R (R Z2504 u104 104) u128 128),(R Z4563 u106 106),(R Z5661 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5687 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1386,Z7441,Z1386,Z1386⟩,(R Z2581 u52 52),(R Z4731 u127 127)⟩,⟨⟨(R u4 Z340 4),Z6744,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z7763,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,Z3052,(R (R Z4888 u78 78) u127 127)⟩,⟨⟨(R u68 Z592 68),Z6956,(R u68 Z592 68),(R u68 Z592 68)⟩,(R Z2131 u106 106),Z3563,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114)⟩,⟨⟨(R u68 Z1010 68),Z7138,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2349,Z3830,(R Z5362 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5746 u103 103) u115 115) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 Z1426 96),Z7480,(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u53 Z2758 53),(R (R Z4768 u78 78) u87 87)⟩,⟨⟨(R u65 Z418 65),Z6782,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1813 u103 103),(R Z7837 u104 104),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z3203,(R (R (R Z4930 u15 15) u79 79) u87 87)⟩,⟨⟨Z661,Z7018,Z661,Z661⟩,Z2219,Z3593,(R (R Z5034 u15 15) u79 79)⟩,⟨⟨(R (R (R Z1208 u22 22) u32 32) u56 56),Z7191,(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,Z2376,Z3877,(R Z5405 u114 114)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5809 u115 115),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1479,Z7602,Z1479,Z1479⟩,(R u121 Z2937 121),(R (R Z4816 u78 78) u106 106)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z6850 u104 104),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u53 Z1874 53),Z3341,(R (R Z4963 u15 15) u79 79)⟩,⟨⟨(R Z784 u32 32),Z7060,(R Z784 u32 32),(R Z784 u32 32)⟩,Z2245,Z3710,(R (R (R Z5056 u15 15) u79 79) u127 127)⟩,⟨⟨Z1302,Z7303,Z1302,Z1302⟩,Z2415,(R (R Z4032 u78 78) u115 115),Z5479⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6718,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1533,(R Z7718 u104 104),Z1533,Z1533⟩,(R u121 Z2976 121),(R (R Z4856 u78 78) u103 103)⟩,⟨⟨(R u4 Z555 4),Z6893,(R u4 Z555 4),(R u4 Z555 4)⟩,(R Z2003 u55 55),Z3427,(R (R Z4994 u15 15) u79 79)⟩,⟨⟨Z917,(R Z7083 u88 88),Z917,Z917⟩,(R Z2294 u106 106),Z3775,(R (R Z5292 u87 87) u114 114)⟩,⟨⟨Z1340,(R Z7384 u104 104),Z1340,Z1340⟩,(R u64 Z2471 64),(R (R Z4112 u15 15) u79 79),Z5557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5699 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1391,(R Z7455 u104 104),Z1391,Z1391⟩,(R (R Z2635 u52 52) u55 55),(R (R (R Z4736 u15 15) u78 78) u79 79)⟩,⟨⟨(R u4 Z347 4),Z6764,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z7799,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,(R u64 Z3071 64),(R (R Z4895 u78 78) u115 115)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z6972 u88 88),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,Z2158,Z3569,(R (R (R (R Z5020 u15 15) u79 79) u106 106) u127 127)⟩,⟨⟨(R u86 Z1119 86),Z7148,(R u86 Z1119 86),(R u86 Z1119 86)⟩,Z2355,Z3839,(R Z5371 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5761 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1433 96),Z7519,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u57 Z2917 57),(R (R Z4777 u78 78) u87 87)⟩,⟨⟨(R u65 Z427 65),(R Z6787 u104 104),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u4 Z1822 4),(R (R Z3209 u118 118) u125 125),(R (R (R (R Z4936 u15 15) u79 79) u87 87) u127 127)⟩,⟨⟨Z665,Z7028,Z665,Z665⟩,Z2224,Z3613,(R (R Z5039 u15 15) u79 79)⟩,⟨⟨(R u57 Z1248 57),Z7212,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2396 u78 78) u106 106),Z3881,(R Z5416 u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5827 u114 114) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1497 u85 85) u125 125),(R Z7620 u104 104),(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,Z2946,(R (R Z4839 u78 78) u106 106)⟩,⟨⟨(R Z515 u15 15),Z6865,(R Z515 u15 15),(R Z515 u15 15)⟩,Z1937,Z3357,(R (R (R Z4968 u15 15) u79 79) u103 103)⟩,⟨⟨Z811,Z7065,Z811,Z811⟩,Z2267,Z3721,(R Z5215 u87 87)⟩,⟨⟨Z1316,Z7317,Z1316,Z1316⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z4060 u15 15) u79 79),(R Z5500 u115 115)⟩⟩,⟨⟨⟨(R u86 Z257 86),Z6732,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z7724,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,(R u57 Z3001 57),(R (R Z4861 u78 78) u106 106)⟩,⟨⟨(R u4 Z563 4),Z6904,(R u4 Z563 4),(R u4 Z563 4)⟩,(R Z2053 u56 56),Z3456,(R (R (R Z5001 u15 15) u79 79) u127 127)⟩,⟨⟨(R Z967 u115 115),Z7091,(R Z967 u115 115),(R Z967 u115 115)⟩,Z2319,Z3782,(R (R (R Z5302 u87 87) u114 114) u127 127)⟩,⟨⟨Z1363,Z7392,Z1363,Z1363⟩,Z2481,(R Z4248 u87 87),(R Z5566 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5716 u103 103) u106 106) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1398,Z7463,Z1398,Z1398⟩,(R u116 (R (R Z2716 u114 114) u115 115) 116),(R (R (R Z4742 u15 15) u78 78) u79 79)⟩,⟨⟨(R u68 Z361 68),Z6769,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1706 u101 101) u113 113),Z7808,(R (R Z1706 u101 101) u113 113),(R (R Z1706 u101 101) u113 113)⟩,(R u116 Z3098 116),(R (R Z4903 u78 78) u127 127)⟩,⟨⟨Z653,Z6988,Z653,Z653⟩,Z2162,Z3577,(R (R (R Z5024 u15 15) u79 79) u115 115)⟩,⟨⟨(R (R (R u86 (R Z1126 u85 85) 86) u88 88) u118 118),(R Z7158 u104 104),(R (R (R u86 (R Z1126 u85 85) 86) u88 88) u118 118),(R (R (R u86 (R Z1126 u85 85) 86) u88 88) u118 118)⟩,Z2360,Z3861,(R (R Z5376 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5773 u106 106) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1453,(R Z7554 u104 104),Z1453,Z1453⟩,(R u57 Z2922 57),(R (R Z4789 u78 78) u106 106)⟩,⟨⟨Z440,Z6802,Z440,Z440⟩,(R u4 Z1833 4),(R Z3237 u55 55),(R (R (R Z4942 u15 15) u79 79) u106 106)⟩,⟨⟨Z669,Z7048,Z669,Z669⟩,Z2236,Z3651,(R (R (R Z5044 u15 15) u79 79) u114 114)⟩,⟨⟨(R u121 Z1274 121),Z7284,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2401,Z3885,(R Z5430 u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5846 u115 115) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1506,(R Z7656 u88 88),Z1506,Z1506⟩,(R u57 Z2950 57),(R Z4846 u78 78)⟩,⟨⟨Z535,Z6874,Z535,Z535⟩,(R (R (R Z1971 u101 101) u104 104) u118 118),Z3386,(R (R (R Z4973 u15 15) u79 79) u114 114)⟩,⟨⟨(R u65 Z845 65),Z7072,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2276,Z3733,(R Z5251 u87 87)⟩,⟨⟨Z1330,Z7349,Z1330,Z1330⟩,(R u64 Z2457 64),(R (R (R Z4080 u15 15) u79 79) u103 103),Z5525⟩⟩,⟨⟨⟨Z281,(R Z6736 u88 88),Z281,Z281⟩,⟨Z1568,Z7736,Z1568,Z1568⟩,(R u57 Z3011 57),(R Z4868 u78 78)⟩,⟨⟨(R u68 Z577 68),Z6914,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u57 Z2086 57),Z3491,(R (R (R Z5005 u15 15) u79 79) u103 103)⟩,⟨⟨(R u4 Z973 4),(R (R Z7112 u88 88) u104 104),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2325,Z3787,(R (R Z5312 u87 87) u127 127)⟩,⟨⟨Z1369,Z7407,Z1369,Z1369⟩,(R (R Z2501 u104 104) u128 128),(R Z4512 u127 127),(R Z5578 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5732 u103 103) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1421 96),(R Z7474 u104 104),(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u53 Z2731 53),(R (R (R (R Z4746 u15 15) u78 78) u79 79) u115 115)⟩,⟨⟨(R u1 Z389 1),Z6775,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1764 u106 106) u114 114),Z7824,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4925 u15 15) u79 79) u87 87)⟩,⟨⟨Z657,Z7009,Z657,Z657⟩,Z2198,Z3586,(R (R Z5029 u15 15) u79 79)⟩,⟨⟨Z1135,Z7164,Z1135,Z1135⟩,Z2365,Z3873,Z5394⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5782 u106 106) u115 115) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1471,Z7580,Z1471,Z1471⟩,(R u57 Z2929 57),(R Z4806 u78 78)⟩,⟨⟨Z461,Z6835,Z461,Z461⟩,(R u116 (R u68 Z1854 68) 116),(R u64 Z3276 64),(R (R Z4950 u15 15) u79 79)⟩,⟨⟨Z675,(R Z7056 u88 88),Z675,Z675⟩,Z2240,Z3689,(R (R (R Z5049 u15 15) u79 79) u115 115)⟩,⟨⟨(R u121 Z1280 121),Z7297,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2407,(R (R Z4008 u78 78) u103 103),(R Z5466 u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6085,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1527 96),(R (R Z7674 u88 88) u104 104),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u57 Z2954 57),(R (R Z4850 u78 78) u103 103)⟩,⟨⟨Z546,Z6886,Z546,Z546⟩,Z1982,Z3417,(R (R (R Z4978 u15 15) u79 79) u127 127)⟩,⟨⟨(R Z887 u22 22),(R Z7076 u104 104),(R Z887 u22 22),(R Z887 u22 22)⟩,(R Z2289 u106 106),Z3739,(R (R (R Z5267 u87 87) u103 103) u127 127)⟩,⟨⟨Z1335,Z7366,Z1335,Z1335⟩,(R u64 Z2464 64),(R (R Z4096 u15 15) u79 79),(R (R Z5541 u103 103) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z6740,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u96 Z1633 96),Z7750,(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R u57 Z3015 57),(R (R Z4877 u78 78) u114 114)⟩,⟨⟨(R u68 Z586 68),(R Z6934 u88 88),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u121 Z2121 121),Z3503,(R (R (R (R Z5011 u15 15) u79 79) u103 103) u127 127)⟩,⟨⟨(R u4 Z987 4),Z7124,(R u4 Z987 4),(R u4 Z987 4)⟩,(R (R Z2345 u101 101) u125 125),Z3805,Z5355⟩,⟨⟨Z1376,(R Z7430 u88 88),Z1376,Z1376⟩,(R (R Z2505 u104 104) u128 128),Z4616,(R Z5665 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15869 ok15869)
