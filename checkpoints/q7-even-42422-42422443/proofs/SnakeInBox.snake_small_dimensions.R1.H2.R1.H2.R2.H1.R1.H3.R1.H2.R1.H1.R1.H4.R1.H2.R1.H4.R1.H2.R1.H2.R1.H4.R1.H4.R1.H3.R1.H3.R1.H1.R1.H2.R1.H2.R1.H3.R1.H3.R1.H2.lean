import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s39009 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375405) (lf 8191020979543525720078) (lf 90117)) (node (lf 55528894341157) (lf 1080962874132037637) (lf 127554355527716) (lf 55528894341157)) (node (lf 4765294659) (lf 9150368781461153497132) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227497) (lf 9372063014101892137072) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1646725) (lf 3342673) (lf 7674728318260832927758) (lf 1646725)) (node (lf 12550791339) (lf 963882479503720524) (lf 12751192124) (lf 12550791339)) (node (lf 42336231399437) (lf 8855247898978539700270) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484269) (lf 1022407285701640218) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456909) (lf 9059926021) (lf 6493947550754970746902) (lf 11879456909)) (node (lf 97318524526761) (lf 1144039658604183652) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775720983) (lf 8486529193584326639668) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114405) (lf 124807723647036) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143888236565) (lf 963864884028997637) (lf 8560117997202043240474) (lf 18143888236565)) (node (lf 66524279119897) (lf 1035926877187244060) (lf 66524279119897) (lf 66524279119897)) (node (lf 14966988961) (lf 9150611983537613340730) (lf 14966988961) (lf 14966988961)) (node (lf 14093884496544902529086) (lf 693631314603229196) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597573) (lf 3391797) (lf 6125012664882062114830) (lf 1597573)) (node (lf 8412526040113556504708) (lf 112159246352438) (lf 11140562982) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 1026915279751790636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388457) (lf 1022435872064864268) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624254603) (lf 3391845) (lf 127552879132686) (lf 13624254603)) (node (lf 95119232770189) (lf 125351037091845) (lf 114361960628286) (lf 95119232770189)) (node (lf 936861435992506508) (lf 9150422825756193669166) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194287) (lf 124805307924512) (lf 16175194287) (lf 16175194287))) (node (node (lf 83417800140907063963435012) (lf 98964972404764) (lf 7305658333195195957270) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 1135039055815114757) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068439) (lf 963872580610506806) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800631) (lf 1022435875957178438) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537050976269) (lf 1144008872278605868) (lf 90170691190816) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 102259816349724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1859747) (lf 8855401037858544992332) (lf 1859747) (lf 1859747)) (node (lf 3449251) (lf 90169349013516) (lf 3449251) (lf 3449251)))) (node (node (node (lf 565253) (lf 3473723) (lf 6494001589552452780046) (lf 565253)) (node (lf 2751782949) (lf 136347495350277) (lf 936845484885508144) (lf 2751782949)) (node (lf 1646665) (lf 8855355984270085161004) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 1022435872199081998) (lf 614443) (lf 614443))) (node (node (lf 774698310208405636) (lf 3539307) (lf 8191075026037589147668) (lf 774698310208405636)) (node (lf 34637770711055) (lf 139646433083397) (lf 127556503011396) (lf 34637770711055)) (node (lf 62127843434573) (lf 8486529190285791756334) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587536) (lf 15235055652) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963853893275631750) (lf 9060335644) (lf 936831191234347030) (lf 963853893275631750)) (node (lf 93091568025198314593337380) (lf 1144052852877934716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384969) (lf 1035953265466703926) (lf 14564384969) (lf 14564384969)) (node (lf 13872496543863466033208) (lf 1044959923018727518) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228079639) (lf 963865983540641797) (lf 107762877497376) (lf 4228079639)) (node (lf 33538661785629) (lf 125351037091868) (lf 33538661785629) (lf 33538661785629)) (node (lf 9003074083391570215076) (lf 1080981565829988430) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326221) (lf 855760899175579660) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598023) (lf 3227975) (lf 7305739393590442262542) (lf 598023)) (node (lf 15637749925) (lf 1035930177937129530) (lf 127555160834096) (lf 15637749925)) (node (lf 14564270277) (lf 9371972904725949218860) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 124804502618132) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 3187075) (lf 81370034962452) (lf 1187857)) (node (lf 105015105872015) (lf 1144031961552699397) (lf 122060286967896) (lf 105015105872015)) (node (lf 1080978823225868432) (lf 1144013269854765108) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 111830139851395718072385586) (lf 1022435874480783408) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393367) (lf 136348502523932) (lf 999881586957320214) (lf 12416393367)) (node (lf 34638441930791) (lf 837765192095219740) (lf 34638441930791) (lf 34638441930791)) (node (lf 1654938) (lf 8412634134196832010298) (lf 1654938) (lf 1654938)) (node (lf 1007675) (lf 6493920523659648335884) (lf 1007675) (lf 1007675))) (node (node (lf 1297054836503805968) (lf 1144009971924451374) (lf 8560081973902582349860) (lf 1297054836503805968)) (node (lf 12819325103) (lf 1144039658134208540) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 9372062999808240975958) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408159) (lf 936825694481678348) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 5903633721598635327502) (lf 155655)) (node (lf 88255274414894044227608580) (lf 1116991671687872519) (lf 792724800056721446) (lf 88255274414894044227608580)) (node (lf 13624729795) (lf 6862999537914772619308) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642281) (lf 1022398488668962828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1384601) (lf 3211609) (lf 891790797719519246) (lf 1384601)) (node (lf 1417261) (lf 1035940073407561804) (lf 13288128572) (lf 1417261)) (node (lf 51132458639373) (lf 837765192095285294) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 1022431474957811738) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027202705) (lf 9060335621) (lf 84672461881366) (lf 14027202705)) (node (lf 11879702697) (lf 1080990363466727526) (lf 11879702697) (lf 11879702697)) (node (lf 52232641372183) (lf 9371972909123995729972) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072821) (lf 15234465852) (lf 2072821) (lf 2072821))) (node (node (lf 15944730714125) (lf 1026915282100977708) (lf 999883785980313626) (lf 15944730714125)) (node (lf 11511308765289616048152) (lf 1144013269854748700) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14899937440) (lf 9371981919621785370682) (lf 14899937440) (lf 14899937440)) (node (lf 140204310388927) (lf 720652910220017676) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597575) (lf 3359031) (lf 693632414114856974) (lf 1597575)) (node (lf 56628003282983) (lf 117653515976709) (lf 118758396592166) (lf 56628003282983)) (node (lf 47834057990211) (lf 1135001672419295276) (lf 47834057990211) (lf 47834057990211)) (node (lf 136905372803241) (lf 9396051980) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476885643) (lf 3539301) (lf 675621314140225556) (lf 11476885643)) (node (lf 792728653582860428) (lf 126452763508814) (lf 12751437886) (lf 792728653582860428)) (node (lf 44535523139655) (lf 7896125293534955274286) (lf 44535523139655) (lf 44535523139655)) (node (lf 1144046262788341934) (lf 15235022880) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 99516071190675) (lf 3624108039) (lf 7305703369191469744150) (lf 99516071190675)) (node (lf 12148170915) (lf 1144046255204073477) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568621101206) (lf 1116994970222805046) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 17114800375) (lf 1044943973456347206) (lf 17114800375) (lf 17114800375))) (node (node (lf 85837127663780156267462668) (lf 810743593928343559) (lf 792721501521838112) (lf 85837127663780156267462668)) (node (lf 105015911211163) (lf 1080966172666970140) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280612) (lf 8486529206778466173004) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3383707) (lf 792710504258076684) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1613957) (lf 3277117) (lf 7231871352502177021966) (lf 1613957)) (node (lf 3288670245) (lf 138547391594550) (lf 855780692398161968) (lf 3288670245)) (node (lf 7047028807) (lf 1026915279751987244) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 15234875406) (lf 1941707) (lf 1941707))) (node (node (lf 918828891648401540) (lf 3441009) (lf 90169885884436) (lf 918828891648401540)) (node (lf 91277957943849737030778894) (lf 1026938371710943318) (lf 118760544075846) (lf 91277957943849737030778894)) (node (lf 62127843418129) (lf 9371981913024715604014) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367650955440) (lf 1022421580158320678) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1677910037) (lf 125351036682245) (lf 10066821142) (lf 1677910037)) (node (lf 101716973740197) (lf 837764092583575580) (lf 101716973740197) (lf 101716973740197)) (node (lf 136903762043033) (lf 1144039658134208566) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238745) (lf 6124958620587021942796) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6375858203) (lf 1035923578652311557) (lf 114359947362336) (lf 6375858203)) (node (lf 11658617006051033448476) (lf 138546787237916) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 108203214782563847118798886) (lf 1080990361923141710) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178773) (lf 1044912086343712780) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204817) (lf 3391821) (lf 101164599672846) (lf 204817)) (node (lf 8560118009301034123428) (lf 1116994970222804999) (lf 12348522552) (lf 8560118009301034123428)) (node (lf 15638143177) (lf 9298239971626505338924) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 1022405086409916438) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957263) (lf 3416479) (lf 107762072190996) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 1035953267547095140) (lf 127558247841886) (lf 8781505959783715651726)) (node (lf 14564237461) (lf 8855274923874838855732) (lf 14564237461) (lf 14564237461)) (node (lf 2023651) (lf 15235153968) (lf 2023651) (lf 2023651))) (node (node (lf 14563877013) (lf 139646903238684) (lf 127553416003606) (lf 14563877013)) (node (lf 34638307581975) (lf 1026916379263352860) (lf 34638307581975) (lf 34638307581975)) (node (lf 191323345494044) (lf 9298077849736501100602) (lf 191323345494044) (lf 191323345494044)) (node (lf 14020088513050675347548) (lf 7674512144379207122956) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2617548835) (lf 918833288956182580) (lf 7674674287159932289060) (lf 2617548835)) (node (lf 139650796044462) (lf 1144040757645852700) (lf 139650796044462) (lf 139650796044462)) (node (lf 1908841) (lf 9298240002412830916708) (lf 1908841) (lf 1908841)) (node (lf 3211553) (lf 118756651761676) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548875) (lf 3506479) (lf 7010438366023221690382) (lf 548875)) (node (lf 125905692565667) (lf 1135006071204577332) (lf 7305739406784581795878) (lf 125905692565667)) (node (lf 11953940559313576148996) (lf 8855247897879028072492) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835916005) (lf 1022407284762116108) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1138699) (lf 3342681) (lf 936826793993306126) (lf 1138699)) (node (lf 33538393350181) (lf 1117004866700378188) (lf 122052099670076) (lf 33538393350181)) (node (lf 114912724082885) (lf 1116988373153005614) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 1022407286104293408) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 136348368306183) (lf 720658409925640214) (lf 1812111379)) (node (lf 132503030833321) (lf 1135033558256893957) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038389123694614) (lf 9150666023434607001652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007221) (lf 1022431477373730878) (lf 2007221) (lf 2007221))) (node (node (lf 51129237069837) (lf 1080958476085460997) (lf 8191291202118238208026) (lf 51129237069837)) (node (lf 136901614280873) (lf 117653515976732) (lf 136901614280873) (lf 136901614280873)) (node (lf 1859683) (lf 9298276008120105762874) (lf 1859683) (lf 1859683)) (node (lf 140204243271870) (lf 720652912367501324) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1335443) (lf 3178809) (lf 7010483402019495477262) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 125351036895239) (lf 828759092486406192) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848774) (lf 8412553061706957799468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150634525732254580904) (lf 1022407284896333838) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42334217805837) (lf 3457383) (lf 693635710502256660) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 131950455947342) (lf 8191246189211708604484) (lf 1062944631225090188)) (node (lf 43435743043599) (lf 9150503890549486485550) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488510992432) (lf 1022418281489170468) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 810731505810817156) (lf 102258473926663) (lf 828744798835245078) (lf 810731505810817156)) (node (lf 837768498751226002) (lf 1135043453861691399) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526426882121) (lf 1026932871938015286) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114783959) (lf 1044959922079203408) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375612443) (lf 95666571755566) (lf 855771894291857440) (lf 6375612443)) (node (lf 102816283967642) (lf 112155421147164) (lf 102816283967642) (lf 102816283967642)) (node (lf 130307766132933) (lf 9371972922318135263308) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260681) (lf 792710506405560332) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3457347) (lf 6789194530728616263694) (lf 319495)) (node (lf 7046832169) (lf 139647037456438) (lf 7969885249331675054128) (lf 7046832169)) (node (lf 5973352521) (lf 8412679162496524402732) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 1022407285298987028) (lf 1958059) (lf 1958059))) (node (node (lf 5301723147) (lf 3424627) (lf 7010555462912068419604) (lf 5301723147)) (node (lf 105015240155303) (lf 1080981565829988357) (lf 127556637229126) (lf 105015240155303)) (node (lf 12396716465226405969936) (lf 9298276001523035996206) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958547) (lf 124805710577702) (lf 958547) (lf 958547))) (node (node (lf 2214797333) (lf 126450682527749) (lf 7674737329858134196246) (lf 2214797333)) (node (lf 134702591025317) (lf 1026915279751708700) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711885001) (lf 1117024657037197366) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521933528) (lf 7010402336126691033100) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6375858191) (lf 1116988373152940037) (lf 10738171936) (lf 6375858191)) (node (lf 69823216705591) (lf 1080981565829988380) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777063) (lf 1144046255204073550) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293461) (lf 8191237151226128269324) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605869320014184452) (lf 3359055) (lf 999877188910546958) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 1144016568389681157) (lf 108863999754296) (lf 3959808043)) (node (lf 1679563) (lf 9372080991117006307372) (lf 1679563) (lf 1679563)) (node (lf 16175177957) (lf 1022425977131155478) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288604689) (lf 3539325) (lf 114359142055956) (lf 3288604689)) (node (lf 62125695688749) (lf 1117018059967332357) (lf 62125695688749) (lf 62125695688749)) (node (lf 14497120404) (lf 7896125296833490157620) (lf 14497120404) (lf 14497120404)) (node (lf 2007157) (lf 1022421581366280248) (lf 2007157) (lf 2007157))) (node (node (lf 7969822190145161576596) (lf 810742499852582956) (lf 8560009910810986151962) (lf 7969822190145161576596)) (node (lf 93696104730989123407757334) (lf 1135002771930857500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8523604055) (lf 1116994970222968890) (lf 8523604055) (lf 8523604055)) (node (lf 114852565098911132447113276) (lf 81373255860236) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013838499) (lf 963869282075574277) (lf 855774095328395300) (lf 12013838499)) (node (lf 12416589985) (lf 1135043453861691420) (lf 12416589985) (lf 12416589985)) (node (lf 57731273498665) (lf 9372081021903331885156) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195173) (lf 122055186694156) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 8191029986742780477454) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1144013270459334708) (lf 101166210285606) (lf 125906229502117)) (node (lf 13758963909) (lf 837764092583657516) (lf 13758963909) (lf 13758963909)) (node (lf 136904835915977) (lf 124803965485068) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5033271307) (lf 3342685) (lf 999877188910809102) (lf 5033271307)) (node (lf 90673421238059478307651620) (lf 1144026464464650316) (lf 15570108476) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 837765193437495342) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 124805307662368) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 95660598853637) (lf 738672806287671318) (lf 10403111059)) (node (lf 16174686377) (lf 1144040758115811430) (lf 16174686377) (lf 16174686377)) (node (lf 119311441649815) (lf 9372062981116543303732) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 1022431477776384068) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129505521685) (lf 1116987274648551468) (lf 8560289133987883630618) (lf 51129505521685)) (node (lf 1116994424494424216) (lf 136347495350300) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 811043) (lf 1080976068271784012) (lf 811043) (lf 811043)) (node (lf 3162371) (lf 6789140486433576091660) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3309881) (lf 87970459942926) (lf 1089541)) (node (lf 1035920284480454790) (lf 131948911968261) (lf 8191183127821809025072) (lf 1035920284480454790)) (node (lf 1035937878814244998) (lf 9297996777246626889772) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893003) (lf 1022425976594284558) (lf 893003) (lf 893003))) (node (node (lf 81000834017453136196747268) (lf 3260777) (lf 720657308266528788) (lf 81000834017453136196747268)) (node (lf 26941189349391) (lf 136348502523982) (lf 114362363281476) (lf 26941189349391)) (node (lf 100949364644900102929432590) (lf 1144009971320078382) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057856721) (lf 1022425978070679588) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838659603) (lf 112159246352412) (lf 8560117995003019984918) (lf 5838659603)) (node (lf 33538930286629) (lf 1144050653250650119) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691900403601495359512) (lf 136347495546934) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66528305946681) (lf 15235481688) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4228128783) (lf 918829990421299246) (lf 1044923081459990560) (lf 4228128783)) (node (lf 68723570860085) (lf 1117004865827602460) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229124) (lf 9150666036628746534988) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195149) (lf 7231952416195958210572) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3260741) (lf 7674638246268285353998) (lf 1368199)) (node (lf 12416524455) (lf 963872583764852794) (lf 114361021104176) (lf 12416524455)) (node (lf 14027399367) (lf 8486529189186280128556) (lf 14027399367) (lf 14027399367)) (node (lf 1071986468854513834) (lf 124804502355988) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 783705509597364358) (lf 3408249) (lf 101165002326036) (lf 783705509597364358)) (node (lf 131404458762415) (lf 1117010364258517078) (lf 13959397456) (lf 131404458762415)) (node (lf 14027432081) (lf 1026919677798301748) (lf 14027432081) (lf 14027432081)) (node (lf 974931) (lf 124806381404208) (lf 974931) (lf 974931))) (node (node (lf 5972959257) (lf 131950455947292) (lf 7969930271034297679894) (lf 5972959257)) (node (lf 9002839869819446395028) (lf 1135001672419213340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14966939803) (lf 1144050653250650166) (lf 14966939803) (lf 14966939803)) (node (lf 1121531562716496056) (lf 8190993956846249820172) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10551960982613441822734) (lf 1135002772535476270) (lf 747687702123823140) (lf 10551960982613441822734)) (node (lf 4228309039) (lf 1035953265466703900) (lf 4228309039) (lf 4228309039)) (node (lf 135805726941351) (lf 9150666042126304673878) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227927) (lf 891789698207891468) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646727) (lf 3490127) (lf 855762000700489742) (lf 1646727)) (node (lf 11611234467) (lf 112159246368844) (lf 12348784696) (lf 11611234467)) (node (lf 1679437) (lf 810743595673223214) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 1022439171270885398) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715087) (lf 3441023) (lf 122055723565076) (lf 10805715087)) (node (lf 91882494582086001678942224) (lf 1135032458745249797) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 1116991671688085556) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 999900278990553144) (lf 8389566565) (lf 8389566565))) (node (node (lf 3959644171) (lf 918828890909671468) (lf 91269800181786) (lf 3959644171)) (node (lf 66524279136309) (lf 918833285130780700) (lf 66524279136309) (lf 66524279136309)) (node (lf 17114587351) (lf 9150548933142830039098) (lf 17114587351) (lf 17114587351)) (node (lf 2072812) (lf 7674521151578461880332) (lf 2072812) (lf 2072812))) (node (node (lf 8338730055520019054755) (lf 1026919677798285319) (lf 114360215797796) (lf 8338730055520019054755)) (node (lf 12752126112) (lf 783720896786710572) (lf 12752126112) (lf 12752126112)) (node (lf 66527500755017) (lf 9298276032309361573990) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162407) (lf 5903624714399380570126) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 8559955861018387841038) (lf 155653)) (node (lf 88253503491431971867082756) (lf 1080962875541815348) (lf 6789194543922755797030) (lf 88253503491431971867082756)) (node (lf 5570601027) (lf 9297942734051098345516) (lf 5570601027) (lf 5570601027)) (node (lf 66527500738633) (lf 9372081028500401651824) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1253521) (lf 3424599) (lf 8191237152325639897102) (lf 1253521)) (node (lf 12550758563) (lf 1026932874152804428) (lf 13153894460) (lf 12550758563)) (node (lf 51132727140421) (lf 9150395804158429397038) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906480301) (lf 1022413882771505178) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 95666571689989) (lf 693636810013884438) (lf 14026940557)) (node (lf 11879702701) (lf 1144039658738401380) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 8855464075059188760628) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 124807857881148) (lf 2040053) (lf 2040053))) (node (node (lf 18143888236557) (lf 963864887183458348) (lf 101165404979226) (lf 18143888236557)) (node (lf 11511025036863824265240) (lf 1080962874132037660) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564335777) (lf 9371972912422530613306) (lf 14564335777) (lf 14564335777)) (node (lf 14093884496544902398014) (lf 8191048000041778364428) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1138823) (lf 3424565) (lf 6493947546356924235790) (lf 1138823)) (node (lf 8412526040113757855876) (lf 5234933765) (lf 855775194840023078) (lf 8412526040113757855876)) (node (lf 1630279) (lf 1035922479140749356) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 124803965747212) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403045515) (lf 3424613) (lf 5903633724897170210836) (lf 10403045515)) (node (lf 97318390243469) (lf 125353251864654) (lf 972881979291402302) (lf 97318390243469)) (node (lf 1062963875027697804) (lf 9297996778346138517550) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718439) (lf 1022439171941974048) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182728842672787832836) (lf 98959536390151) (lf 747680007689912342) (lf 10182728842672787832836)) (node (lf 3959857203) (lf 1135039056419192944) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 1026922976333217846) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 124807858061382) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129237020685) (lf 1144008872412823596) (lf 8560036935707285307424) (lf 51129237020685)) (node (lf 94905178124558541550600218) (lf 963872580610506780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 9150548943038434689100) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 7010510422517748121612) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155205) (lf 3522875) (lf 6789149494732342476814) (lf 1155205)) (node (lf 3288670247) (lf 136348368306230) (lf 96763197751344) (lf 3288670247)) (node (lf 4899528773) (lf 9150503889449974857772) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 1022439170734014478) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918813498284261508) (lf 3285391) (lf 87970862596116) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 139646903238734) (lf 936857580318883910) (lf 91277957943850287122169894)) (node (lf 44535523155985) (lf 9150611976940543574062) (lf 44535523155985) (lf 44535523155985)) (node (lf 1085498367919587504) (lf 1022413883576811558) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117657945956486) (lf 117653515763717) (lf 972859988790181910) (lf 117657945956486)) (node (lf 93091568025198314593337364) (lf 783720896249823260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711885015) (lf 1080989262411497526) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456473) (lf 15571116136) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375563287) (lf 963865986829303854) (lf 891800693324169248) (lf 6375563287)) (node (lf 68723570810925) (lf 126450682937372) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 1117010363385823310) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 891789696731414540) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204805) (lf 3260743) (lf 7969822180245194080270) (lf 204805)) (node (lf 12416589993) (lf 1080966174076698682) (lf 882806686598266936) (lf 12416589993)) (node (lf 15638012101) (lf 9298194935630231552044) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 1044959918052671508) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140973581) (lf 3219847) (lf 1044916484390223892) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 1144031962022789206) (lf 127557845188696) (lf 7010555477762724118670)) (node (lf 5839151171) (lf 7527109350565335220276) (lf 5839151171) (lf 5839151171)) (node (lf 2023669) (lf 124806381666352) (lf 2023669) (lf 2023669))) (node (node (lf 14563877015) (lf 138547391594524) (lf 10067083286) (lf 14563877015)) (node (lf 34638441930775) (lf 918829986595848220) (lf 34638441930775) (lf 34638441930775)) (node (lf 14899822746) (lf 8486421110491804434490) (lf 14899822746) (lf 14899822746)) (node (lf 2072701) (lf 666609714691473420) (lf 2072701) (lf 2072701))) (node (node (lf 1319065) (lf 98964972421172) (lf 96768029491236) (lf 1319065)) (node (lf 17114325179) (lf 1080990361923141660) (lf 17114325179) (lf 17114325179)) (node (lf 8781695141208057757862) (lf 9298194966416557129828) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490079) (lf 8191291194421656813580) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548871) (lf 3408175) (lf 6493929531958414721038) (lf 548871)) (node (lf 95119098552483) (lf 1116991672695062580) (lf 8560081975002093977638) (lf 95119098552483)) (node (lf 1017924579749298371) (lf 810742496161595436) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 108807751456828358694338600) (lf 1022399588180606988) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1646745) (lf 3227993) (lf 8191246159524894654478) (lf 1646745)) (node (lf 33538393350187) (lf 1035940073541779532) (lf 114355383959612) (lf 33538393350187)) (node (lf 100344827885064449117683724) (lf 918829986595913774) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523751535) (lf 1022435873004388378) (lf 8523751535) (lf 8523751535))) (node (node (lf 7674638256168252850316) (lf 117656804573189) (lf 720658407778156566) (lf 7674638256168252850316)) (node (lf 11879702673) (lf 1117019159478976517) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215151174) (lf 8855473082258443518004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549813) (lf 124809468690492) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537051025429) (lf 1035922479140667397) (lf 10335256602) (lf 33537051025429)) (node (lf 12416622761) (lf 102258474139676) (lf 12416622761) (lf 12416622761)) (node (lf 14899871904) (lf 9150666026733141884986) (lf 14899871904) (lf 14899871904)) (node (lf 140204310257855) (lf 7010483400919983849484) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1204363) (lf 3408183) (lf 84671925010446) (lf 1204363)) (node (lf 56628540203047) (lf 117656804573238) (lf 11140825126) (lf 56628540203047)) (node (lf 56630687948871) (lf 1144008871808253996) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579048063176) (lf 15234859020) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624369291) (lf 3359079) (lf 8191029990041315360788) (lf 13624369291)) (node (lf 1062946280693907620) (lf 126452897726542) (lf 122058542137406) (lf 1062946280693907620)) (node (lf 52232238784583) (lf 8412634127599762243630) (lf 52232238784583) (lf 52232238784583)) (node (lf 1974385) (lf 10738425888) (lf 1974385) (lf 1974385))) (node (node (lf 10268876947) (lf 9060139036) (lf 7674638250666331865110) (lf 10268876947)) (node (lf 12148170899) (lf 1144046255673950320) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270018969750) (lf 1135009369000722486) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712130791) (lf 15235334214) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214813719) (lf 810743599498428462) (lf 96767761055776) (lf 2214813719)) (node (lf 104466155454634) (lf 1116994970222805020) (lf 104466155454634) (lf 104466155454634)) (node (lf 107598382910851810972958756) (lf 8855464088253328293964) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178761) (lf 7010555458514021908492) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3309885) (lf 7305658328797149446158) (lf 1105927)) (node (lf 3825541157) (lf 138547525812278) (lf 104465416306736) (lf 3825541157)) (node (lf 5436416069) (lf 1116987273641574444) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 1022399588717477908) (lf 1941675) (lf 1941675))) (node (node (lf 1171471) (lf 3457393) (lf 7010510426915794632724) (lf 1171471)) (node (lf 97318524510375) (lf 1026938371845161046) (lf 999907975236386886) (lf 97318524510375)) (node (lf 12396576851988690042896) (lf 9150666020136072118318) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1085497268139327664) (lf 1022425978204897318) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214797335) (lf 125353251864604) (lf 855766398747000854) (lf 2214797335)) (node (lf 101716973740181) (lf 918828887084204060) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777865) (lf 1080990361923141686) (lf 1777865) (lf 1777865)) (node (lf 136905641238713) (lf 6493893502061884063756) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4228046863) (lf 1035923580733145134) (lf 118757993938976) (lf 4228046863)) (node (lf 1564735) (lf 139646433083420) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 1135033558256894030) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195157) (lf 9395732492) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335889) (lf 3440973) (lf 891790796243042318) (lf 335889)) (node (lf 1400875) (lf 1135009369000722437) (lf 104465953177656) (lf 1400875)) (node (lf 1663051) (lf 9372026947921477763116) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 1022407285433204758) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731789) (lf 3441021) (lf 891794096254402580) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 1080989262411497477) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443449493) (lf 9150422829054728552500) (lf 16443449493) (lf 16443449493)) (node (lf 2023603) (lf 11812167728) (lf 2023603) (lf 2023603))) (node (node (lf 12416458905) (lf 139647037456412) (lf 720660606801412122) (lf 12416458905)) (node (lf 65424633159703) (lf 1035923578652311580) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 9371864826031473524794) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347516) (lf 666609716838957068) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2886000675) (lf 98961281417221) (lf 101166076067876) (lf 2886000675)) (node (lf 12819308721) (lf 1117024657037197340) (lf 12819308721) (lf 12819308721)) (node (lf 62129454243941) (lf 9372026978707803340900) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244321) (lf 999876089399181324) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3522863) (lf 7305586271203111387150) (lf 286739)) (node (lf 99517413531813) (lf 1144013269854748677) (lf 7674674288259443916838) (lf 99517413531813)) (node (lf 11953940561512800755716) (lf 9150395803058917769260) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136905372803303) (lf 1022408384273760268) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1006739467) (lf 3178845) (lf 8191291195521168441358) (lf 1006739467)) (node (lf 26941055082509) (lf 1135019264605519877) (lf 127550328897596) (lf 26941055082509)) (node (lf 114912724082829) (lf 1135002771930923054) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 1022408385615937568) (lf 7449927759) (lf 7449927759))) (node (node (lf 10134659219) (lf 139647037456389) (lf 8191075027137100775446) (lf 10134659219)) (node (lf 11879686289) (lf 1135033558861054054) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881991) (lf 9298239976024551850036) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 1022435875420307518) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569883) (lf 1080958477495304236) (lf 114359544709146) (lf 51131384569883)) (node (lf 136901614280857) (lf 125351036895260) (lf 136901614280857) (lf 136901614280857)) (node (lf 827491) (lf 9372062984415078187066) (lf 827491) (lf 827491)) (node (lf 140204243140798) (lf 8191075021639542636556) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1597587) (lf 3211577) (lf 720654011879129102) (lf 1597587)) (node (lf 127005338427555) (lf 125353386082358) (lf 7231952435987167510576) (lf 127005338427555)) (node (lf 127008023060679) (lf 8486340038001930223660) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579047833768) (lf 792711606386950158) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 80999653353768227677749252) (lf 3506535) (lf 8191048004439824875540) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 136347495546885) (lf 108864805060676) (lf 1062946280693858444)) (node (lf 52232104501263) (lf 9298077843139431333934) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510795824) (lf 124805576097828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 102263641554972) (lf 7674674279463350894614) (lf 1237015)) (node (lf 1482805) (lf 1135043454599921784) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 1080976068271767606) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 15235416144) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214780943) (lf 837765197128482862) (lf 936836688792485920) (lf 2214780943)) (node (lf 855786745484361882) (lf 963882476215304220) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 130307766132901) (lf 8855473095452583051340) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293449) (lf 8560081960708442816524) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3490115) (lf 792711603769704462) (lf 581639)) (node (lf 7046897705) (lf 918836587491065914) (lf 8191246178216592326704) (lf 7046897705)) (node (lf 7047094345) (lf 8855401020266358947884) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 1022408384810631188) (lf 1859787) (lf 1859787))) (node (node (lf 43433863536651) (lf 3473779) (lf 96766955749396) (lf 43433863536651)) (node (lf 97318524477583) (lf 1080981567239487574) (lf 118761215164496) (lf 97318524477583)) (node (lf 14027432137) (lf 9372062977818008420398) (lf 14027432137) (lf 14027432137)) (node (lf 958515) (lf 1044959919260631078) (lf 958515) (lf 958515))) (node (node (lf 3825410069) (lf 126452897726492) (lf 891795195766030358) (lf 3825410069)) (node (lf 828761849185206420) (lf 1035922479140667420) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711884953) (lf 1135039055815114806) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521933496) (lf 7305550241306580729868) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551960982613844508694) (lf 1116988374025961518) (lf 8560289137286418513952) (lf 10551960982613844508694)) (node (lf 4228341807) (lf 1117010363385823260) (lf 4228341807) (lf 4228341807)) (node (lf 135805324288199) (lf 1135043453861691470) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326229) (lf 107761535320076) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187975) (lf 3408207) (lf 1044913185855340558) (lf 1187975)) (node (lf 3959775267) (lf 1144016568994218042) (lf 7969930289725995352120) (lf 3959775267)) (node (lf 13758980235) (lf 810743594062610478) (lf 13758980235) (lf 13758980235)) (node (lf 16980517101) (lf 1022431474689376278) (lf 16980517101) (lf 16980517101))) (node (node (lf 5436088337) (lf 3359103) (lf 118757188632596) (lf 5436088337)) (node (lf 62125695688745) (lf 1117018060839911524) (lf 62125695688745) (lf 62125695688745)) (node (lf 16376332436) (lf 9150503893848021368884) (lf 16376332436) (lf 16376332436)) (node (lf 8389599349) (lf 1022425979412856888) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269787) (lf 94566925910060) (lf 87971265249306) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 1144009971319816220) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523604047) (lf 1135009369000886330) (lf 8523604047) (lf 8523604047)) (node (lf 16980541676) (lf 5903633720499123699724) (lf 16980541676) (lf 16980541676))) (node (node (lf 11476983971) (lf 963869285364187188) (lf 104464611000356) (lf 11476983971)) (node (lf 104465954111648) (lf 1144050653250650140) (lf 104465954111648) (lf 104465954111648)) (node (lf 66528037642343) (lf 9150666050922397696102) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227941) (lf 127552744914956) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3260721) (lf 8559964868217642598414) (lf 1138821)) (node (lf 6641602578041397330052) (lf 102263507337270) (lf 891803990382575654) (lf 6641602578041397330052)) (node (lf 125907840344261) (lf 918828887084285996) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835915945) (lf 1022421578413490188) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9597722763) (lf 3318163) (lf 9530212366) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 1144026464598868044) (lf 8191246185913173721150) (lf 90673421184014633310388236)) (node (lf 130306155323533) (lf 7896044228741662457902) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449731119) (lf 1022425977802244128) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 95666437472284) (lf 90170020102166) (lf 12013723795)) (node (lf 16174686353) (lf 1144040758250029158) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415255) (lf 9372080995515052818484) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 1044959921273897028) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477261) (lf 1135001673023848492) (lf 122056126218266) (lf 33537319477261)) (node (lf 1531963) (lf 138546787041308) (lf 1531963) (lf 1531963)) (node (lf 1876195) (lf 1144026463994495052) (lf 1876195) (lf 1876195)) (node (lf 3195139) (lf 738667308729532428) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106501) (lf 3359035) (lf 7674584203072756809742) (lf 106501)) (node (lf 1035923583082487942) (lf 131950321729590) (lf 8560118009296671146032) (lf 1035923583082487942)) (node (lf 8486466154191170060422) (lf 9371783753541599313964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 891790799799894030) (lf 892971) (lf 892971))) (node (node (lf 81000834017453136398098436) (lf 3359083) (lf 7305631310497920057364) (lf 81000834017453136398098436)) (node (lf 34637904994343) (lf 138546787237893) (lf 999906875724759108) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 8412679163596036030510) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057856689) (lf 1022431475628900388) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5838921751) (lf 5234720773) (lf 101165136543766) (lf 5838921751)) (node (lf 33538930286613) (lf 1144050653854679160) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549304248486395928) (lf 1026938369496236086) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 66527500640313) (lf 124809468690524) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375612431) (lf 918829990555516974) (lf 10737909792) (lf 6375612431)) (node (lf 33539064438813) (lf 1135019264605519900) (lf 33539064438813) (lf 33539064438813)) (node (lf 9003074085041039229092) (lf 9298239989218691383372) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244301) (lf 7305739392490930634764) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3293509) (lf 792711605917188110) (lf 1630343)) (node (lf 15637749927) (lf 963872583899070522) (lf 118759067680816) (lf 15637749927)) (node (lf 14564270279) (lf 8855464070661142249516) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 1022421578950361108) (lf 1941613) (lf 1941613))) (node (node (lf 79174434898054) (lf 3424633) (lf 891794094777925652) (lf 79174434898054)) (node (lf 131403519221903) (lf 1117010364392734806) (lf 122059750096976) (lf 131403519221903)) (node (lf 132505178579089) (lf 1080962874132054068) (lf 132505178579089) (lf 132505178579089)) (node (lf 974899) (lf 1022421580829409328) (lf 974899) (lf 974899))) (node (node (lf 5973155865) (lf 136347495137285) (lf 8191291199919214952470) (lf 5973155865)) (node (lf 1098977826827436180) (lf 1144008871808172060) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1818826) (lf 1144052852273938486) (lf 1818826) (lf 1818826)) (node (lf 1121530463204868280) (lf 78074720927756) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1318945) (lf 1135002772669693998) (lf 7674593222366639472676) (lf 1318945)) (node (lf 69823216672815) (lf 1080989262411497500) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143297191) (lf 9298239994716249522262) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277079) (lf 8191246158425383026700) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187973) (lf 3211601) (lf 8191210130727875624974) (lf 1187973)) (node (lf 12550774955) (lf 963882476215304197) (lf 122058139484216) (lf 12550774955)) (node (lf 44535388921925) (lf 7896017207143898185774) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 1044959918186889238) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456911) (lf 3473791) (lf 127553281785876) (lf 11879456911)) (node (lf 11216124826914795126800) (lf 1135032459349426276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106587207) (lf 1135006070466002996) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566517) (lf 1044959920468590648) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627475) (lf 94563234840581) (lf 6789194537325686030362) (lf 12550627475)) (node (lf 66524279136297) (lf 98961281417244) (lf 66524279136297) (lf 66524279136297)) (node (lf 17114587351) (lf 9298122885732774887482) (lf 17114587351) (lf 17114587351)) (node (lf 16980541676) (lf 675616916093714444) (lf 16980541676) (lf 16980541676))) (node (node (lf 1351717) (lf 1035926877187244037) (lf 118758262374436) (lf 1351717)) (node (lf 104465954111648) (lf 6862972516317008347180) (lf 104465954111648) (lf 104465954111648)) (node (lf 66527500754985) (lf 9372063008604333998182) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211559) (lf 6124985643284297842702) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3457325) (lf 81373390077966) (lf 548869)) (node (lf 88255274378863047984037892) (lf 1116991671687872517) (lf 7305703377987562766374) (lf 88255274378863047984037892)) (node (lf 97322144410151951708749891) (lf 9371729710346070769708) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500738601) (lf 9372081032898448162936) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1384593) (lf 3473751) (lf 107761669537806) (lf 1384593)) (node (lf 12550758539) (lf 1026932874287022156) (lf 936857579513495612) (lf 12550758539)) (node (lf 44535388872717) (lf 9297969756748374245422) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007367613317292) (lf 124804905009178) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11879587985) (lf 98965106622469) (lf 7010456384819777716246) (lf 11879587985)) (node (lf 97318524526737) (lf 1080990361923141637) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232641470535) (lf 9150611980239078457396) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114357) (lf 124808529051708) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537319477275) (lf 963864887317676076) (lf 855768595756974106) (lf 33537319477275)) (node (lf 11511308765289750364200) (lf 1116991671687872540) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14899937488) (lf 9150620990736868098106) (lf 14899937488) (lf 14899937488)) (node (lf 14093884496544365527102) (lf 84671790792716) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204359) (lf 3473717) (lf 693632411967373326) (lf 1204359)) (node (lf 1368103) (lf 8926117942) (lf 104464745218086) (lf 1368103)) (node (lf 47834058006599) (lf 1080958476085542956) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899561) (lf 1022439170599796748) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476787339) (lf 3457381) (lf 675621311992741908) (lf 11476787339)) (node (lf 130304007577765) (lf 125353386082382) (lf 118760007204926) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 9371783754641110941742) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911023) (lf 1044959918857977888) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836929063844724740) (lf 98965106622492) (lf 91269531746326) (lf 10182836929063844724740)) (node (lf 3959873587) (lf 1135039055815114759) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568621101254) (lf 1035930175722176566) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 7986798647) (lf 1022439174492110918) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384569877) (lf 810743593928343557) (lf 91270202834976) (lf 51131384569877)) (node (lf 94905178124557991190806554) (lf 1026922976333217820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731139018789) (lf 9298122895628379537484) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 7305658327697637818380) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 3195197) (lf 747675607495917582) (lf 1220741)) (node (lf 3825541159) (lf 136348502523958) (lf 1044931877553012784) (lf 3825541159)) (node (lf 5436416071) (lf 9298077842039919706156) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 1044913185855660046) (lf 1958125) (lf 1958125))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 7674584206371291693076) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 139647037456462) (lf 114362497499206) (lf 91277957943850287122169870)) (node (lf 62127843434513) (lf 9298185929530488422446) (lf 62127843434513) (lf 62127843434513)) (node (lf 8892402629997261095088) (lf 1022418281623388198) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117657878806662) (lf 117656670355484) (lf 82469546590230) (lf 117657878806662)) (node (lf 93091568007182266614972436) (lf 810742494416699420) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14564384921) (lf 1117018059967332406) (lf 14564384921) (lf 14564384921)) (node (lf 136905775456441) (lf 5534662810227242549260) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4228079631) (lf 1026916381478387758) (lf 108862389141536) (lf 4228079631)) (node (lf 68723570810909) (lf 131948912164892) (lf 68723570810909) (lf 68723570810909)) (node (lf 57731273252903) (lf 1135024762163740750) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211535) (lf 936825693676208140) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335877) (lf 3342663) (lf 8191183109130111352846) (lf 335877)) (node (lf 15637815465) (lf 1116994970222804997) (lf 891813885987225656) (lf 15637815465)) (node (lf 14564335817) (lf 9371981911925203976236) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 15234924564) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731791) (lf 3375485) (lf 9932603412) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 1144031962157006934) (lf 14898937948) (lf 8781505959783715651750)) (node (lf 5839151123) (lf 837768491972378676) (lf 5839151123) (lf 5839151123)) (node (lf 2007267) (lf 1044959919931719728) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 138547525812252) (lf 8560289131788860375062) (lf 10805780629)) (node (lf 31339772698647) (lf 95662746484764) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718491165) (lf 8855355991966666555450) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329235005) (lf 7231790286609372577804) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319057) (lf 837768495663366196) (lf 828752495416639524) (lf 1319057)) (node (lf 17114325167) (lf 1117019159478976540) (lf 17114325167) (lf 17114325167)) (node (lf 9076843046387410583718) (lf 9371981942711529554020) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522847) (lf 8560226075896518934540) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155659) (lf 3440943) (lf 6789077437138304417806) (lf 155659)) (node (lf 99517145063587) (lf 1135006070465789957) (lf 96768163708966) (lf 99517145063587)) (node (lf 1613893) (lf 7896017206044386557996) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205353373736) (lf 1022401787203895308) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1646761) (lf 3277145) (lf 8560181040999756775438) (lf 1646761)) (node (lf 33538124898341) (lf 1080976069681348684) (lf 13959299132) (lf 33538124898341)) (node (lf 100344827939109294114947084) (lf 1026916379263418414) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211023) (lf 1044959918455324698) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 126452897726469) (lf 7010483406417541988374) (lf 1204243)) (node (lf 16174686383) (lf 1117019160351539302) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151126) (lf 9150620987438333214772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007269) (lf 127558583386172) (lf 2007269) (lf 2007269))) (node (node (lf 51129237069845) (lf 1035922481221517356) (lf 104463939911706) (lf 51129237069845)) (node (lf 12416622745) (lf 112155286749212) (lf 12416622745) (lf 12416622745)) (node (lf 122060287901856) (lf 9298239979323086733370) (lf 122060287901856) (lf 122060287901856)) (node (lf 140203773386943) (lf 7305631306099873546252) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335435) (lf 3424567) (lf 6125039686479826386958) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 125351036895237) (lf 122056931524646) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 7527109346167288709164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063144) (lf 1022398488803180558) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7453250302387237781643) (lf 3408231) (lf 82473304375316) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 131948912164869) (lf 127556100358206) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 8486421103894734667822) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 1022408385884373028) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147925139) (lf 102258473926661) (lf 792716003963699222) (lf 12147925139)) (node (lf 12550824099) (lf 1135043453861691397) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568553853078) (lf 1144016568389681206) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130775) (lf 124808529150032) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214813711) (lf 95661135872005) (lf 828750296393383968) (lf 2214813711)) (node (lf 104466155454618) (lf 1135009369000722460) (lf 104466155454618) (lf 104466155454618)) (node (lf 107598678058756990325784612) (lf 9150611993433217990732) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211529) (lf 7305703363693911605260) (lf 3211529) (lf 3211529)))) (node (node (node (lf 122887) (lf 3350935) (lf 747675609643401230) (lf 122887)) (node (lf 7046766629) (lf 139646432886789) (lf 107763951239216) (lf 7046766629)) (node (lf 5973286981) (lf 1135001672419491884) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 1022401787740766228) (lf 1958115) (lf 1958115))) (node (node (lf 5301739535) (lf 3482023) (lf 91269397528596) (lf 5301739535)) (node (lf 105015240155307) (lf 1035945568885194757) (lf 13288308806) (lf 105015240155307)) (node (lf 101553901283135817486237712) (lf 9298239972726016966702) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974965) (lf 1022431475763118118) (lf 974965) (lf 974965))) (node (node (lf 3825410071) (lf 125351036682247) (lf 104463671476246) (lf 3825410071)) (node (lf 99517816152213) (lf 94563234840604) (lf 99517816152213) (lf 99517816152213)) (node (lf 2040025) (lf 1117019159478976566) (lf 2040025) (lf 2040025)) (node (lf 136905641107641) (lf 6789041407241773760524) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6375530511) (lf 1080959575597105157) (lf 999887084515459104) (lf 6375530511)) (node (lf 34638576148527) (lf 1026938369496236060) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805726957799) (lf 1117024657037197390) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227925) (lf 855760901188861964) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598033) (lf 3457357) (lf 936826793187835918) (lf 598033)) (node (lf 3154485291) (lf 1135009369605242938) (lf 7674737348549831868472) (lf 3154485291)) (node (lf 5302231115) (lf 9298276000423524368428) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 1022408384944848918) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473613) (lf 3473789) (lf 8560181044298291658772) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 1080989263820882020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443285653) (lf 9297996781644673400884) (lf 16443285653) (lf 16443285653)) (node (lf 1859763) (lf 101161714024504) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 783720902088310828) (lf 7010483408616565243930) (lf 14563942553)) (node (lf 93696104730989123407855654) (lf 1080959575597105180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825364418639) (lf 1035930175722340410) (lf 69825364418639) (lf 69825364418639)) (node (lf 14020088513050675216444) (lf 8191020978444014092300) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11208532131) (lf 98964972617780) (lf 936838887815741476) (lf 11208532131)) (node (lf 12819308705) (lf 1135039055815114780) (lf 12819308705) (lf 12819308705)) (node (lf 66527500755045) (lf 9298276031209849946212) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277089) (lf 1044912086343974924) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548883) (lf 3178801) (lf 7969669057857863204878) (lf 548883)) (node (lf 125905692598437) (lf 1144013270325116980) (lf 828753597075750950) (lf 125905692598437)) (node (lf 13758931139) (lf 9297969755648862617644) (lf 13758931139) (lf 13758931139)) (node (lf 132506789404873) (lf 1022413881831981068) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812045835) (lf 3244381) (lf 114358739402766) (lf 1812045835)) (node (lf 33538393350157) (lf 1135019265209892940) (lf 753724) (lf 33538393350157)) (node (lf 112713566560397) (lf 1144009971319881774) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 1022413883174158368) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094675) (lf 94566925828124) (lf 8560009908611962896406) (lf 10403094675)) (node (lf 16174686381) (lf 1135033558995271782) (lf 16174686381) (lf 16174686381)) (node (lf 135804653084887) (lf 9372026952319524274228) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523817079) (lf 12751495230) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888187405) (lf 1116987273641295877) (lf 118757591285786) (lf 18143888187405)) (node (lf 16711622825) (lf 126450682740764) (lf 16711622825) (lf 16711622825)) (node (lf 843875) (lf 9372080998813587701818) (lf 843875) (lf 843875)) (node (lf 140203706269886) (lf 8560009903114404757516) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1597603) (lf 3227961) (lf 8191075022739054264334) (lf 1597603)) (node (lf 783718705347707014) (lf 126450682740741) (lf 7305739412282139934768) (lf 783718705347707014)) (node (lf 127008023044291) (lf 8855274919476792344620) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052578913616040) (lf 1022418280012775438) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 81000833945388945089052676) (lf 3539303) (lf 84672327663636) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 136348368306254) (lf 8191291225207982391364) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 1026916379263615022) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074417) (lf 1022421580024102948) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3691192343) (lf 112159112134684) (lf 828744800982728726) (lf 3691192343)) (node (lf 33538930286643) (lf 1144050653250650117) (lf 33538930286643) (lf 33538930286643)) (node (lf 1549287205854838808) (lf 125351037091894) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1144050661371723990) (lf 1022439175700070488) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 4228128791) (lf 837765197262700590) (lf 87967104729120) (lf 4228128791)) (node (lf 33539064504365) (lf 1026932871938015260) (lf 33539064504365) (lf 33539064504365)) (node (lf 134705812644005) (lf 9150621000632472748108) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326217) (lf 96766418878476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171591) (lf 3195205) (lf 7010555459613533536270) (lf 1171591)) (node (lf 11342766245) (lf 102263507501114) (lf 108863462883376) (lf 11342766245)) (node (lf 7047159881) (lf 9150548925446248644652) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 1022413882368851988) (lf 1859755) (lf 1859755))) (node (node (lf 5301985295) (lf 3252619) (lf 828743699323617300) (lf 5301985295)) (node (lf 131403519221927) (lf 1080981567373705302) (lf 999913472794525776) (lf 131403519221927)) (node (lf 132505178579145) (lf 9372080992216517935150) (lf 132505178579145) (lf 132505178579145)) (node (lf 1007735) (lf 15235072038) (lf 1007735) (lf 1007735))) (node (node (lf 5972893717) (lf 131948911755269) (lf 8191246163922941165590) (lf 5972893717)) (node (lf 1098979476296319140) (lf 1080958476085461020) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711885001) (lf 1144046255204073526) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521802424) (lf 7674485122781442850828) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10551960982613844508686) (lf 1116988374160179246) (lf 122056528871456) (lf 10551960982613844508686)) (node (lf 69823216705583) (lf 1135024762163740700) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805324288167) (lf 8855464093750886432854) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162391) (lf 7674737324360576057356) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253511) (lf 3440975) (lf 9529950222) (lf 1253511)) (node (lf 3959775243) (lf 112155421147141) (lf 114361557975096) (lf 3959775243)) (node (lf 1663171) (lf 6862999539014284247086) (lf 1663171) (lf 1663171)) (node (lf 16175177933) (lf 1022435872735952918) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 3383707) (lf 999880487445692436) (lf 5436219409)) (node (lf 62125695688721) (lf 1117018059967332359) (lf 62125695688721) (lf 62125695688721)) (node (lf 134154915709076) (lf 9298077846437966217268) (lf 134154915709076) (lf 134154915709076)) (node (lf 8121131109) (lf 1022431476971077688) (lf 8121131109) (lf 8121131109))) (node (node (lf 3959660571) (lf 94567060127788) (lf 90170288537626) (lf 3959660571)) (node (lf 1515577) (lf 98959670804508) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 8486466146488078221370) (lf 1827031) (lf 1827031)) (node (lf 16980541676) (lf 6124994649384040972300) (lf 16980541676) (lf 16980541676))) (node (node (lf 12013854883) (lf 1026919677798285317) (lf 8560181053094384680996) (lf 12013854883)) (node (lf 12752191664) (lf 1144052852273938460) (lf 12752191664) (lf 12752191664)) (node (lf 62129454243913) (lf 9298240003512342544486) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260709) (lf 5534689832924518449166) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 82472901722126) (lf 1204357)) (node (lf 8412490009117514285188) (lf 102263641554998) (lf 936839987327369254) (lf 8412490009117514285188)) (node (lf 15369576645) (lf 94563234922540) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803301) (lf 1022425976460066828) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403029131) (lf 3514795) (lf 8560289127390813863950) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 117653516173317) (lf 108864402407486) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 8412553062806469427246) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 1022431475360464928) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 95666571690012) (lf 6494001593950499291158) (lf 12013756563)) (node (lf 8855234388183685070992) (lf 1117024657909678192) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804653068487) (lf 918836583665713206) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 15235317828) (lf 8523800679) (lf 8523800679))) (node (node (lf 51129505521677) (lf 1135001673158066220) (lf 127553684439066) (lf 51129505521677)) (node (lf 33539064422427) (lf 139646432886812) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892579) (lf 8412679180088710447180) (lf 1892579) (lf 1892579)) (node (lf 3227907) (lf 7674584201973245181964) (lf 3227907) (lf 3227907)))) (node (node (node (lf 172037) (lf 3391803) (lf 8560027918612425900046) (lf 172037)) (node (lf 1035923583015338118) (lf 131948911968263) (lf 101166881374256) (lf 1035923583015338118)) (node (lf 1035945575462789254) (lf 7896125292435443646508) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909355) (lf 936826794463068174) (lf 909355) (lf 909355))) (node (node (lf 112711552835723) (lf 3391851) (lf 7969714097152671875092) (lf 112711552835723)) (node (lf 26941189316623) (lf 138547391594574) (lf 13154091076) (lf 26941189316623)) (node (lf 1712209) (lf 8855401021365870575662) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 124805576359972) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84023517546404981246148614) (lf 8926117916) (lf 855766396733718550) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 1144052852273938437) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777879) (lf 1080981565829988406) (lf 1777879) (lf 1777879)) (node (lf 13872496543863466164312) (lf 127558583386204) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375858209) (lf 95662746484741) (lf 855771896305139744) (lf 6375858209)) (node (lf 68723570860077) (lf 1144026463994478620) (lf 68723570860077) (lf 68723570860077)) (node (lf 8707908163813707907236) (lf 9372026965513663807564) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260685) (lf 7674674273965792755724) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204807) (lf 3342661) (lf 96766553096206) (lf 204807)) (node (lf 11879653541) (lf 1026922978548154426) (lf 11811913776) (lf 11879653541)) (node (lf 15638012103) (lf 9150611975841031946284) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 1022425976996937748) (lf 7584194661) (lf 7584194661))) (node (node (lf 95667176464518) (lf 3449251) (lf 936830091722719252) (lf 95667176464518)) (node (lf 105015105904807) (lf 1135024762163740677) (lf 127557308317776) (lf 105015105904807)) (node (lf 16174948553) (lf 1116991671687888948) (lf 16174948553) (lf 16174948553)) (node (lf 811059) (lf 1022425978875985968) (lf 811059) (lf 811059))) (node (node (lf 10268893333) (lf 136348368306204) (lf 114359276273686) (lf 10268893333)) (node (lf 1098979476296204436) (lf 810743593928343580) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1818778) (lf 918836583800078394) (lf 1818778) (lf 1818778)) (node (lf 1024123) (lf 5903624713299868942348) (lf 1024123) (lf 1024123))) (node (node (lf 2214830105) (lf 1144009971319816197) (lf 91270471270436) (lf 2214830105)) (node (lf 8523341879) (lf 1117018059967332380) (lf 8523341879) (lf 8523341879)) (node (lf 135805189808295) (lf 9372026971011221946454) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293463) (lf 8560181039900245147660) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253509) (lf 3244369) (lf 104463134605326) (lf 1253509)) (node (lf 11611234443) (lf 963882479369502796) (lf 127555697705016) (lf 11611234443)) (node (lf 51132727140427) (lf 8412526041208705155118) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906676909) (lf 10067140630) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940559) (lf 3506559) (lf 5903651740395191353366) (lf 14026940559)) (node (lf 11216124826914795094032) (lf 1135032459483644004) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106587159) (lf 8855401024664405458996) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852564533) (lf 15235219512) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627467) (lf 94566926106668) (lf 7010555466210603302938) (lf 12550627467)) (node (lf 66524279136281) (lf 963869282075574300) (lf 66524279136281) (lf 66524279136281)) (node (lf 14967054545) (lf 8486529196882861523002) (lf 14967054545) (lf 14967054545)) (node (lf 2089087) (lf 82472767504396) (lf 2089087) (lf 2089087))) (node (node (lf 29140078338083) (lf 1035926879268028468) (lf 11006607396) (lf 29140078338083)) (node (lf 12349472928) (lf 7527055302971760164908) (lf 12349472928) (lf 12349472928)) (node (lf 66528037642341) (lf 9372081023002843512934) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227943) (lf 666610814203101198) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3522861) (lf 5682272792713718054926) (lf 90119)) (node (lf 88255274414891845003001860) (lf 1116991672560844852) (lf 7674638259462424887334) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 810742494550982700) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642313) (lf 1022395190134030348) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1646737) (lf 3178841) (lf 7674737325460087685134) (lf 1646737)) (node (lf 6862972516324592599178) (lf 1035940071326973957) (lf 972886377069330492) (lf 6862972516324592599178)) (node (lf 51132727140365) (lf 9371756733043346669614) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 1022425977399590938) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 9060139013) (lf 8559982887014198624278) (lf 14027071633)) (node (lf 132503030849709) (lf 1080990363332509798) (lf 132503030849709) (lf 132503030849709)) (node (lf 47834326425623) (lf 9298185932829023305780) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549861) (lf 124809065988156) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129505521691) (lf 1026915281966759980) (lf 84668569845786) (lf 51129505521691)) (node (lf 11511308765289750265880) (lf 1135006070465789980) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122060287901856) (lf 9298194943326812946490) (lf 122060287901856) (lf 122060287901856)) (node (lf 115457101795695841518534718) (lf 6493974566855176880140) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335431) (lf 3522869) (lf 7010456380421731205134) (lf 1335431)) (node (lf 30239724216359) (lf 9060335670) (lf 108862791794726) (lf 30239724216359)) (node (lf 56630151028807) (lf 1116987273641377836) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905372803273) (lf 1044959917515800588) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 3506533) (lf 7969669061156398088212) (lf 13624270987)) (node (lf 130303739076749) (lf 126450682937349) (lf 1044939574134669374) (lf 130303739076749)) (node (lf 1062963875027648652) (lf 918829986730311726) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718383) (lf 10738229280) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182836931263069331460) (lf 3624108037) (lf 7010555464011580047382) (lf 10182836931263069331460)) (node (lf 12550840499) (lf 1135039056553410672) (lf 12550840499) (lf 12550840499)) (node (lf 999917878962077846) (lf 1080966172666970166) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 7986667575) (lf 1044959921408114758) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569869) (lf 810743599364210734) (lf 792721499374354464) (lf 51131384569869)) (node (lf 105015911276699) (lf 1035930175722176540) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280644) (lf 9371909871923351961676) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 6789194529629104635916) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3244349) (lf 7010510423617259749390) (lf 1351813)) (node (lf 7046766631) (lf 138546787041285) (lf 11811651632) (lf 7046766631)) (node (lf 5973286983) (lf 9371864818334892130348) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 1044959917650018318) (lf 1941731) (lf 1941731))) (node (node (lf 918828891447050372) (lf 3408241) (lf 8560027921910960783380) (lf 918828891447050372)) (node (lf 91277957943850287122137102) (lf 1026938369496236037) (lf 972886377337913414) (lf 91277957943850287122137102)) (node (lf 62127843418185) (lf 9371972905825460846638) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919390896) (lf 124805710315558) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1253401) (lf 117656804573212) (lf 999881586957058070) (lf 1253401)) (node (lf 93091568025196665124454420) (lf 94561624227868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136903762043081) (lf 1135032458745249846) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775325369) (lf 5903597691702104670220) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375563279) (lf 1026916381612605486) (lf 936836689597956128) (lf 6375563279)) (node (lf 68723570745373) (lf 136347495546908) (lf 68723570745373) (lf 68723570745373)) (node (lf 108203214782563847118798918) (lf 1135032458745249870) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293455) (lf 76971988451340) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598021) (lf 3375437) (lf 8560117990604973473806) (lf 598021)) (node (lf 15637881001) (lf 1116994971095728186) (lf 936849882932019256) (lf 15637881001)) (node (lf 15638077641) (lf 9150666019036560490540) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 1022401787874983958) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473615) (lf 3391869) (lf 104463537258516) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 1035953265466703877) (lf 15570108508) (lf 8781442908838841073806)) (node (lf 16443449541) (lf 8486340042399976734772) (lf 16443449541) (lf 16443449541)) (node (lf 2007219) (lf 11811971120) (lf 2007219) (lf 2007219))) (node (node (lf 12416393365) (lf 139646432673797) (lf 122055857782806) (lf 12416393365)) (node (lf 34638307680295) (lf 963865983540641820) (lf 34638307680295) (lf 34638307680295)) (node (lf 191321264979996) (lf 9150503897146556252218) (lf 191321264979996) (lf 191321264979996)) (node (lf 68726792364093) (lf 7305577262904345001996) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1335331) (lf 918833285130780677) (lf 7231952429390097743908) (lf 1335331)) (node (lf 140200551866543) (lf 1135033558256893980) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870067985174806694) (lf 9150666049822886068324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178785) (lf 114358605185036) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3457327) (lf 675618013457858574) (lf 286731)) (node (lf 99517413499043) (lf 1135006071070359604) (lf 828753594928267302) (lf 99517413499043)) (node (lf 11953832472922519257092) (lf 8412526040109193527340) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789404901) (lf 1022405085738827788) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7379454317793767374980) (lf 3293529) (lf 108861181181966) (lf 7379454317793767374980)) (node (lf 33538124898317) (lf 1117004865827602437) (lf 14496235580) (lf 33538124898317)) (node (lf 100344827939107644646129676) (lf 1080959575597170734) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584210991) (lf 15234973722) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 131950455947269) (lf 7969714098252183502870) (lf 1543675923)) (node (lf 11879686313) (lf 1117019160485757030) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215052822) (lf 9371981916323250487348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443547829) (lf 1859644) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537051025421) (lf 1035922481355735084) (lf 108861986488346) (lf 33537051025421)) (node (lf 16711622837) (lf 5234933788) (lf 16711622837) (lf 16711622837)) (node (lf 14497218720) (lf 9372026955618059157562) (lf 14497218720) (lf 14497218720)) (node (lf 140204243271902) (lf 7674566187574735667212) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1597579) (lf 3473719) (lf 720654009731645454) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 125353251864630) (lf 127554489745446) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 837764093925867564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855486620552901755048) (lf 1022399588314824718) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 3424615) (lf 5903651739295679725588) (lf 1155085)) (node (lf 1062946280693907596) (lf 131950321729614) (lf 7674737355146901635140) (lf 1062946280693907596)) (node (lf 52232238784527) (lf 8855355985369596788782) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992464) (lf 1022413883442593828) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147957909) (lf 102263507337244) (lf 96767089967126) (lf 12147957909)) (node (lf 12550824083) (lf 1135043454465704056) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 963882476215304246) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 1022439175163199568) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228128795) (lf 95666437537838) (lf 101165807632416) (lf 4228128795)) (node (lf 104466155389082) (lf 1144016568389681180) (lf 104466155389082) (lf 104466155389082)) (node (lf 107598678076771388835266596) (lf 9298185946023162839116) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227913) (lf 7674638245168773726220) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3547567) (lf 91268994875406) (lf 188423)) (node (lf 3825606697) (lf 139646903238710) (lf 7674737344151785357360) (lf 3825606697)) (node (lf 7047028805) (lf 1144008871808450604) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 1022405086275698708) (lf 1958091) (lf 1958091))) (node (node (lf 43433863553039) (lf 3391859) (lf 792714902304587796) (lf 43433863553039)) (node (lf 97318524510351) (lf 1035945571099918422) (lf 122059079008326) (lf 97318524510351)) (node (lf 12396716465226540187664) (lf 9372026949020989390894) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958563) (lf 1022435873809694758) (lf 958563) (lf 958563))) (node (node (lf 5972893719) (lf 125353386082332) (lf 107762206408726) (lf 5972893719)) (node (lf 101716973625493) (lf 963864884028997660) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777817) (lf 1144040757645852726) (lf 1777817) (lf 1777817)) (node (lf 136904835801273) (lf 639588116927201292) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375858199) (lf 1080959577006932014) (lf 1044923081460252704) (lf 6375858199)) (node (lf 4228341815) (lf 1035945568885194780) (lf 4228341815) (lf 4228341815)) (node (lf 131407277777095) (lf 1135039055815114830) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277077) (lf 104463000387596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598057) (lf 3490125) (lf 78071500079118) (lf 598057)) (node (lf 3959791659) (lf 1135009369739460666) (lf 7969885253729721565240) (lf 3959791659)) (node (lf 13758980291) (lf 9372062976718496792620) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 124804636573718) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 3506557) (lf 108861583835156) (lf 5435957261)) (node (lf 1450033) (lf 1080989263955099748) (lf 1450033) (lf 1450033)) (node (lf 16376332484) (lf 9371783757939645825076) (lf 16376332484) (lf 16376332484)) (node (lf 135256306630834) (lf 124806918275128) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 14564139161) (lf 783720902222528556) (lf 8191075029336124031002) (lf 14564139161)) (node (lf 93696104730989123407855638) (lf 1116988373152940060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376054863) (lf 1080966172667134010) (lf 6376054863) (lf 6376054863)) (node (lf 14020088513050138345532) (lf 8559955859918876213260) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11476967587) (lf 98965106835508) (lf 11006345252) (lf 11476967587)) (node (lf 12819243169) (lf 1144046255204073500) (lf 12819243169) (lf 12819243169)) (node (lf 57731273498697) (lf 9372063007504822370404) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178789) (lf 9395994636) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548899) (lf 3211569) (lf 675618015605342222) (lf 548899)) (node (lf 125906229469349) (lf 1144013269854748679) (lf 8560118003799113007142) (lf 125906229469349)) (node (lf 15369543875) (lf 9371756731943835041836) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404841) (lf 1022418279878557708) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885787659) (lf 3277149) (lf 118756785979406) (lf 2885787659)) (node (lf 33538124849165) (lf 1144026463994478597) (lf 14898937916) (lf 33538124849165)) (node (lf 130306155323589) (lf 7527109347266800336942) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735119) (lf 1022418281220735008) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 94567060045852) (lf 87970996813846) (lf 12013707411)) (node (lf 132503030833297) (lf 1144040757645852677) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881943) (lf 9298276004821570879540) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147495) (lf 15235268670) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477269) (lf 1116987274514333740) (lf 10335518746) (lf 33537319477269)) (node (lf 16711622809) (lf 131948911968284) (lf 16711622809) (lf 16711622809)) (node (lf 811075) (lf 963882476215320652) (lf 811075) (lf 811075)) (node (lf 1148553160883421374) (lf 87970325725196) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 8560009904213916385294) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 126452897726518) (lf 7674674293757002055728) (lf 8486285992611741450374)) (node (lf 963880284776317062) (lf 9150422824656682041388) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909421) (lf 124804099702798) (lf 909421) (lf 909421))) (node (node (lf 81000834017446539126980612) (lf 3178857) (lf 6789122476433113088020) (lf 81000834017446539126980612)) (node (lf 26941189349415) (lf 136347495546887) (lf 8560226106682844512324) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 1135002771931119662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191877809) (lf 1022424878559035428) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5838675991) (lf 112155286536199) (lf 8191183113528157863958) (lf 5838675991)) (node (lf 33538661834773) (lf 1144050653720461432) (lf 33538661834773) (lf 33538661834773)) (node (lf 12691900403601495359512) (lf 131948912164918) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2039929) (lf 1044959922616074328) (lf 2039929) (lf 2039929))) (node (node (lf 6375612439) (lf 918829986595848197) (lf 999887084515196960) (lf 6375612439)) (node (lf 33539064504349) (lf 1080976068271767580) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108474179749) (lf 9371981929517390020684) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178765) (lf 828739301277106188) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1237127) (lf 3227973) (lf 7305703364793423233038) (lf 1237127)) (node (lf 11879653543) (lf 963872580610506757) (lf 7969930285327948841008) (lf 11879653543)) (node (lf 13490512069) (lf 9298122878036193493036) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 1022418280415428628) (lf 1663147) (lf 1663147))) (node (node (lf 81605370723237347941498886) (lf 3375481) (lf 7674674278363839266836) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 1117010363385823237) (lf 1044949469739319376) (lf 105015240155279)) (node (lf 16174948557) (lf 837768490630168628) (lf 16174948557) (lf 16174948557)) (node (lf 974947) (lf 1022418282294476848) (lf 974947) (lf 974947))) (node (node (lf 3825475609) (lf 131950321729564) (lf 108861718052886) (lf 3825475609)) (node (lf 1098979476296319124) (lf 1116987273641295900) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711884953) (lf 1135043453861691446) (lf 16711884953) (lf 16711884953)) (node (lf 9187586568371679461560) (lf 7969633027961332547596) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10551960982613844475918) (lf 1135002771930857477) (lf 127554087092256) (lf 10551960982613844475918)) (node (lf 8523341883) (lf 1144031961552699420) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 9298185951520720978006) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211543) (lf 7969885229540465754124) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384583) (lf 3457359) (lf 7231979438893234110478) (lf 1384583)) (node (lf 11745468587) (lf 112159112151116) (lf 118759604551736) (lf 11745468587)) (node (lf 1663115) (lf 7527082325669036064814) (lf 1663115) (lf 1663115)) (node (lf 16175177901) (lf 124804636835862) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956877) (lf 3408255) (lf 9932865556) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 1117018060974129252) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16376168596) (lf 1080962874132250676) (lf 16376168596) (lf 16376168596)) (node (lf 8121131061) (lf 124806918537272) (lf 8121131061) (lf 8121131061))) (node (node (lf 3959644179) (lf 837764097616855084) (lf 7010510430214329516058) (lf 3959644179)) (node (lf 31339772813353) (lf 837768490630152220) (lf 31339772813353) (lf 31339772813353)) (node (lf 2089183) (lf 8855401027962940342330) (lf 2089183) (lf 2089183)) (node (lf 2072820) (lf 7305586270103599759372) (lf 2072820) (lf 2072820))) (node (node (lf 12013887651) (lf 1026919680013271092) (lf 108862657576996) (lf 12013887651)) (node (lf 12752191648) (lf 6641611587432091074604) (lf 12752191648) (lf 12752191648)) (node (lf 62129454243881) (lf 9372026979807314968678) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309861) (lf 5682263785514463297550) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 5903651735997144842254) (lf 1335429)) (node (lf 8412526037914533249156) (lf 112155286749189) (lf 91265639612454) (lf 8412526037914533249156)) (node (lf 15369609413) (lf 963864884029079596) (lf 15369609413) (lf 15369609413)) (node (lf 132506789388489) (lf 1022431474018287628) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 3375461) (lf 122055320911886) (lf 11476770955)) (node (lf 97318390292645) (lf 117656804573262) (lf 8191291221909447508030) (lf 97318390292645)) (node (lf 1062963875027697860) (lf 8855274920576303972398) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114734831) (lf 1022435873407041568) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220629) (lf 98959536390149) (lf 7010510428015306260502) (lf 1220629)) (node (lf 1466419) (lf 1117024658043895920) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 102259816349750) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 1022431477910601798) (lf 8523800663) (lf 8523800663))) (node (node (lf 51131384602653) (lf 1144008871808172037) (lf 6789140497428692369440) (lf 51131384602653)) (node (lf 94905178124558541550665770) (lf 918836583665713180) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1859779) (lf 8486466156383682871372) (lf 1859779) (lf 1859779)) (node (lf 3416479) (lf 738667310877016076) (lf 3416479) (lf 3416479)))) (node (node (node (lf 303109) (lf 3440955) (lf 90169483231246) (lf 303109)) (node (lf 1384489) (lf 131950455947318) (lf 855780690384879664) (lf 1384489)) (node (lf 1035945575395639430) (lf 8412634126500250615852) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811051) (lf 1022431474152505358) (lf 811051) (lf 811051))) (node (node (lf 112711552868493) (lf 3457387) (lf 720657310414012436) (lf 112711552868493)) (node (lf 34637904994319) (lf 138547525812302) (lf 122058944790596) (lf 34637904994319)) (node (lf 44535523156041) (lf 9150548926545760272430) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506789224625) (lf 1044959919126413348) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 83573018345606) (lf 5234720775) (lf 891795194289553430) (lf 83573018345606)) (node (lf 33538661720085) (lf 1144052852743716988) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711885015) (lf 1117010363385823286) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466164280) (lf 1859676) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812127759) (lf 95666571952174) (lf 104464342564896) (lf 1812127759)) (node (lf 68723570860061) (lf 117653516173340) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003056068993060733092) (lf 9372062994310682837068) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293453) (lf 101164465455116) (lf 3293453) (lf 3293453)))) (node (node (node (lf 335879) (lf 3162439) (lf 828740400788733966) (lf 335879)) (node (lf 12416524453) (lf 1035930177802911802) (lf 122057602613296) (lf 12416524453)) (node (lf 14027399365) (lf 9298185928430976794668) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 1022431474555158548) (lf 8389533805) (lf 8389533805))) (node (node (lf 95667109314694) (lf 3473785) (lf 972858889278554132) (lf 95667109314694)) (node (lf 105015105904783) (lf 1135024762902249558) (lf 14496268376) (lf 105015105904783)) (node (lf 16174948497) (lf 1135006070465806388) (lf 16174948497) (lf 16174948497)) (node (lf 679987) (lf 1022431476434206768) (lf 679987) (lf 679987))) (node (node (lf 10805780631) (lf 136347495137287) (lf 118757322850326) (lf 10805780631)) (node (lf 31339772796967) (lf 95661135872028) (lf 31339772796967) (lf 31339772796967)) (node (lf 14899822746) (lf 7896125300132025040954) (lf 14899822746) (lf 14899822746)) (node (lf 1040507) (lf 6051198665889813790732) (lf 1040507) (lf 1040507))) (node (node (lf 2214830097) (lf 1144009971790233646) (lf 6789194542823244169252) (lf 2214830097)) (node (lf 8523341871) (lf 1135032458745249820) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394310) (lf 9298276023513268551766) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490077) (lf 108861046964236) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1384581) (lf 3260753) (lf 7305793436785970806798) (lf 1384581)) (node (lf 11745452195) (lf 963882476215304199) (lf 104459779162172) (lf 11745452195)) (node (lf 51132458688581) (lf 8486313017503677579310) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980484301) (lf 1022405086678351898) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715085) (lf 3539327) (lf 6125012669280108625942) (lf 10805715085)) (node (lf 11216124826914660876304) (lf 1144039658134208517) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232775721031) (lf 9150548929844295155764) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980582645) (lf 124807320944700) (lf 16980582645) (lf 16980582645))) (node (node (lf 102264984453258) (lf 94567060324396) (lf 96767358402586) (lf 102264984453258)) (node (lf 66524279119913) (lf 1026919677798285340) (lf 66524279119913) (lf 66524279119913)) (node (lf 14967054497) (lf 8855464078357723643962) (lf 14967054497) (lf 14967054497)) (node (lf 14093884496544902529118) (lf 693631312455745548) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 55528894308389) (lf 1035926879402246196) (lf 122056797306916) (lf 55528894308389)) (node (lf 1597507) (lf 8412499018511429255212) (lf 1597507) (lf 1597507)) (node (lf 62129454227529) (lf 9298276037806919712880) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309863) (lf 7010429358823966933006) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p39009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa140be83b0a7ef4fc466e53f58d2e1e129f9c69f0f294fc63908782a71701c49c58388a7df04640a253e7a7ce33fc2b78cf8a7cf4f9c68c856b0e624fb61f18792a7d71a643af872107b61e029f4c8dd11f14f9e2b98cf8a7cb1d7c3b493ab27c71d7c38e86910f014f862ca85caa7bf0f9c3c853dd84b609542dd53db8b3a168411b53d98f5222ec32153cd8c86239447a88ba8b230ae42c8835d03da281c12a821b102609ec50593cd27af0cbc9e9c4770f454f365058a0707624f2e055817b0f4711d401b447388e611bc01b4591844a33e42c8827b0502304c641868b0ebe15cc1ef8785272a4e622c8ccf90ae64f3467986610f46304c345875f057208942c893d310264db468286811a2e1be49e588f30f5223943b4856517094f4e9e68cf30cc233e426087a318261a2c32493cb11e61ea446286b305de0aaa9e6c7a3182633e415c82250d0615cc2c8935c8f471e8c67c47a18bd617222c8c68b0b22166c2ce8d051a1a1c742f587a0a78f4e9447c47a38f4633cc2b986630d161d7c15c8a0b140e11c49e9817b02fa2e149ea86590cfe345c1e393c7279a23929eac59f0b4200da9e3c67f0cf6345c9e38d04a7a71e8c9848cf28f470ae43d153d18e3e15b43bf53cf91da21b6466886c8f4715cc26086630d161e8c35988c5279b1ea447993cb8bb21dfa3d1c46d09821a2c17782f119060f8417480cb096e337443b87210f4623ec3bf53c98cfe1de29e3c6f90ed54f1635893c391ce23a446353c1a5de23129dfc68326d94ef634593bb8ebe1e029dcc3e119054e9e14082e89027166c33e936c85730ae44098d19273b0f7466e483d87a2337215cc6450c9a0ae412d8255273a345c9d3866510794eae9cd88f2a74f191432682b904b609549ce8d17274e204c68c85d90eba095c34386510f0223cc3d488e50ed60aac60983c717094e9e37886f90b76341241ed3a71a09204e9ce8d170572095412b86870ca219141128a0b0d3e1a9c3518cf91a22320c686865f19ba08f40fa83d9102633ac1f192f290271c943ae8271064a12c41cf83bd275512c62ca883d10821e7c3d1880b115a22fc16485cb0962190a3d3c7a710254ede2e493ad901a4e9646e88aea73f09c4161539984da0bc416147a18f421722979c6510755203e97986428bb710ac2e545d98e42337215cd39f006200b4343822514164e9468685d10bb61764352869d0d46320c6888cf91a3233741ef875f0e424eb42b5878711e623ec3d487a3118a203c43b857519fe037c0a280d50276406c9cc82c90d5a0ae29dac325073d0ae631d86410d660ae425b53ada75a15b467f853d0a494eb666e87210ebe0f7c343878711fa1e943f193aca76705cc9d953ad99ba193c2b18173275a33fc9d9c0d5276304ec0ec53af84e20c941d253ad9416149429693a982c604fa9d2d3a50e4a33729d2c5c3273e07b43268645274a4eb468293a90c66118c38685c0a75b4e7468b93a51a22197c2ca939f03da1a1c11285eb0df2172445587a9113e231447285a90cbe1d7434386510c8a1dac358829105de4eae1558c12a7534e7c0f6864d0c8a4e9e38685baa74b170c50586a104754e8e2b5855aa74334643bfc75f0efd4e7e50593928f431d7c3d0539d8c8a4bb23d0c8af0f4223e43bf539b91ea23929ccc75f0f0e4e541635397919a203a9cac80f119a23ea9c9c2350d4a08e29c8c059046a1a949a5538f80864e04098538d870e01c49c5c8372713230c3d85387880e10e216ac0590ba20b5411b435d808e09540f6821e86a70d4c373835ca70b016412b82d104694e0e47187e8a703045c377537f864e0eaa9bec45909c14dee3758524a6f3160436345158a2a1bba9bbc04502ce023a9bac1ed04394dc602d9370a6e7095c12a82aaa6e3102421b536f88ae116424f536d84f619629abc27726ad00060088001081d4d6602c9358a6d7016412c808ea6d304540985367801e00041258202a6cb05fc1d493638ab219629b0c11502ce04c29afc2770d064d762388658a6b7238c40b5359847200d421d451d8a3a1bba9abc6a505cd4d5602d845d011d4d4e8eb86ad23914d4608a834f02614d3e06080c3269b1a0c15540c1808603023f8c8e30fe14d2e12a805903da08e29a4c2d1268f016412b823a90bf238442f53458e524cf29a1c4d3011d4d061d281d9267f20f447487e0a67b1a9c1f28790a6770f4c06a81d4a67319e43838774a66f0e541cb808ea66b1d7c39083dd0f0d4cce233808ea66315342c453178ebe0f5c98b93050f0d4cbe2b1932d88ea10e2995c8f510754ca63af83250e420e949828780a64f140c25a53258dce1dd2991c6570ac54c8613d83aea5fb164c37e866925f94c7e32583aaa63b1a04976531b864e0d6a98cc59b0b714c5e3af83d702ea0eec13783a2a62b0e3c1ab53138dfe1dda988c13b03a54c3e3408774a61b0864985c59b083e1702984c4710ac14c1e37d866d07861daa980c75f260d4bee3af93010f52239497d883d0f3e23dc983c7830f0a1b3431b876aa5f70e8436992faa60b23dc981c8e910794c063af883b11e60e8436d8782a5ff0c8c1cf52fd840216ba97dc3a30c761daa97cc2ab07d60d5297bc75f0d3209b43c092f58c8623dc979c8e911794bc6379866b0ed54bbe47a88f2a5db1c243bd52eb8f4a23f2316c409087d18ae315808d0c59) (ReplayFast.packedGroup 6 0x35499a9395059137162b985711b89534e380861d0ea10a6633482010531534602d8526a99f1a5438e8786a99b1c0c2a98754a99741f415e9224a9931cb4381853f0ea91d6e39685288eb31d64371875aa98f51f42c754c588b61184205547d8aaa51f2a61c7030ddd3db6a618199033a3db2a61d0f5032a3faa94fc077004e087a94dc5550b1d41ee83d929f095a4a6aa60c7030aa21d42a5fc8e511ea20ec9fb54bd808a012427b54bb82e61582a5cd2ef113d52d62ca86950e4a52d2a5bc6f904e252be1ea94aea96b08ac2e454b38e5252c62bb9416a95f1a649cdc75d273552b69d682c2a957011402494a0a9531be4332876b8eba1daaa4ec59d2939529e18a827b055947663948f6ea233479488c836523b152964128805919a2012a51d1ef21ca0cf493454a18a9a13c2a4fc0430092135c253476d8eba1db297fc27125fd5276309872b2911526e17782c2a7cf1a74361539b8ed64e6c9f34877919a21daa4cc3310ddd525e3b08271079a0e7aa48c045008e5242a4ac043008e0c1c13b82aca927283ca48c38f06a5523e18a82b2a76f194436342c78d2a1c9411593b7058d202647a8808a91b0804759548b84823b4aa38c07128e202ea7b7c69f0f213d96022804300923dbc2d28f64a9131a742f054878e5a150c3a848af8d420c3436145b98b3616e243ac8af11ba21d22dcc7010c3a16e2a42c53f0a49229646688a4a9071a442e3548191aa1ebc03844cf899e5106a208070a89701c4a258202a8ff228c46e88eaa8c305840474539a8c214e2a2ad45728aa1d523eac8e10fa951f62ab808ea8ab05aca2a48cf91d2233c370547b895a140c54f547991121f2e47187caa6b711b424547b98f724d6c17f5477902e0bfaa3acc17077230eaa39c44d0a7551c6a2d87ac9117222c46a946f8fd60782a36c365136151ae41a8818a7074e0c3dc54698aae519e26f808ea8cb0dbc47c882d91ba20b2468c8dd11a21b82410c8e91041518e46a888a8f8723843e15461911623543f5545f8e3a1a4429585290ad6108c3c393c70b8d5176a188840a8b7238c3dc545986ca4e32a2bc16d28ab0414047545387a20f546495451877a0ee44b8544f820e023aa26c071040a512e3f887aca8934c0c41554478a764e2603893891119511603884d1288351043d754439116510646a887c8fe723543f94b0396022c0c047543f82de023aa1ec5430a5150ee18d8319011d50e6183941f8d420ba29efc40709dd4e8e35393dea7431cbc3518790a73b1d841e893f08f3f1c9c3cf48bba83e1e42441c8dd110517662ec82b919d517662ec8d170cfe33cc45d846d19f122ee32493a30bb2345c3398d110cf2341433f8cf319f21304346865b0b261a04609826f0ec2190c45d88f5118a1abc2f58d0d0bd222fc46688fb0c8e191443984230bbe1c4c39793a090e71a34260864310e612d2421c89d10f11ea6084808e8f03213c42145d9a8161ea4a05856b0f02304c33e8d050df219dc68887610cb61a2c2ec877f11e623d4472939d0ed550de18182e4a86b20bca18c8cd1161502e324855a8f0319243c08d19107b15dc2ad4781907a502c47a88e504de0ef43b0865b0ed61b3436986f9073e34144218671109e344447f868b0f01502e1de883b28154ed63b083d12769502e1378cdd27ef1d8419283cf073d4f9e479883b0ebe1e0436d839ea7af4cac472539d877e2e12992d3d50cb121c637287748f5315dc68c42b9857234642bb940a8f0b10ac79545db91ea21c22c8c5950bb50ae69eb82b90c8a4c9468b878519060a045c283e10f520f1c60983030cee0b942c88d108f534f9c9928d1728620ae432d875f0ede23943d488f3273a4fdaa19c71d0d221dfa9fbc75f27ed50c615c8645264a345c3c28c830502282c1f08b850aca33cc33a817d1a22164417682e5285f03ec06d53b98ca615823cfc13b06e51b6621585c685734c9468b8b8527ae0ae4679856527721b6215cc2b917091b6666e83dd25510ae60b993251a2e1e1464182810ebe502c9f38a0b140e4ee41d586e70dda0cb4197847319ba196415c86a10d4a344468686d9063e1c84a0e859511ee1e7c46786e10df234143d2c41f093e15f427746d9a64a345c32f878519060a043af93e70da21b64a0e88f311fa1ea43d288e50fc61dac3b4819f078e304c18183dd03aa032c17153b98f0a4ee2a15c6e7065a13bc20a8036a7af1e14a028c82a64b1e14641828114160f841d783ab0dce4ecc6888591264a191417682e501f6028c06d53258f0a320c14083e1264a0eaa9d9c6730ee91e161ef86990ebe4f9c9d987e30f4a23f43c253b3a7ae0f7ca158cff27ce33e49d98cdca85b1c243bb542b8aea502aa14c463011d4f5e5058a07263f50941d88561065a4f5a3bcc7770ef21b9c98f5427a71201c2a12c6570ac1508e3f5883591aa20d245ec2610c6521ce45e88e910e5223e4478839913620e2a10c53d0a51507e37583aaa83b1a2c3bf541b8d421b1aa0cc8bf0c85505e34f878ea817502c68b94158ab619243bc540b970a4f9ca0592e4a82704ec8b354118e621e3aa07c42b259d1e8e196832f0f46158aa06c4512719502e2b28cf3281311c42ad48e78f3e239aa03c4c10d65501614083e1075d500e1408658a803107c24f53e9a7d2220a9ffc6e709e54ff60be84770ac54fee3af8784a7f3)) (q (ReplayFast.packedGroup 6 0x1cec970538f880e10ea71dca3f25da09a23bdc6ff0e521d4c2f48d3d1a96323c34a85950ef6196c33c867f0d0218bc6998c25010a09b421e8d3701ba10ac06a86d908da38ec97bc80f11594b5e51f82691a9634f46478d550ebe15c41ef88d311f64bdc23fd2ed08f735444528d4b0d2a165432d86790cfe1a043158d431a66309437a85ed04da169c44c847f08f64b5a97bcc8f1aaa0f7c69e8d4b147e09a439185950dfe1dec32d867f0d0234cc61292f708da34da09cc13702721e643ce53518ebe517a9a7c32f285512c634d84b0a683014ca78532f80a653a2994c03b28e121ce2368872a5ff1d849a052eb80aa539a47ac4dd28d123a60b2938e91c7010c9a748e187b25352163c595058d1b6639186d891bb016c99748db87a24ca246ac59525d5234e3af94ce919b1d8497f48cb8b2a520a461c677291d230633b94a691731a3c9cc48ab879a4eba451c75f27e122860b3935087471d841d145a78b26169a090c03d0241171e2ca85c6840b00fc1024207807e081a101c03f0405103e020840e8823010420840b7807602da05cc03b017102ce01d80b2816b00ec05a40bb807602ea09ec04f0279049601e812481af013406b422f80a208ba118c051046108b6028822c824f00f409344138082104a104c03f0411048e01e8122885f014c217442d80a610b2218c05308611e0e3af87828b9316542e4480391d2200a434c8e910d1227647488a0913723d4455482991ea20a242cc8c310b11fd646187f48f7b230c3de487f918622e240dc8c31035218e461887e90c3230c431401991aa006242bc8d510ad1ff646a87fc8fb323543ec47cd91aa1f32427c8d510c1209e4278826900f213c40347e5909e1f923d9c89d0f6521be44e886e8fc722743f147df913a1f7a44cc8cd28311016466840491232334465488191ba236a411c8dd1045219646e88a2909b213444c485d909a217242ac84d1121214e426888090a32134432484b9136212a40ec89b10391ffe44d87fe8fef226c3fb479b91c61e6a422c8e310a91fe647188448f3323843cc47b591c21fe2370c8d30dc1190e4608642880b214420247b390a61012038c7b500e11eb63d980708f571eb4038479d8f5601c200cc79d00311e6e3cd80188f431a242ca87a0a7eb1d7c9fa439f8ec20e7a1d2c76107490e863b083a08ed31d743b447718eba1dc23b7c75d0edd4bc63ae92f08f0f1d7c3c345a98b2616a22d6c5930b5916ae2c985aa8b5f164c2d7532d80b64cb2a4ac05529b152262cf94c4a753015c9d4542f80aa50baa1cc59d29114fbe33a949ea7bb09dca1c42d584ae0b529c8c25527214e4e02c9392a7b7166c9ee538780b64e1a9e8c05727dd4dd634b93d0a6d309549ba5361808a4d82983c04526d108d602c8234846f016411b423980b208e211ec059047910ee02d843a887f016c21f443980b610e221bc05b086d10f602d843c8c5b016c316423b80b208ea10ec0470439031e02180c68187010c06141f98b4207e2205c59f081504c6022813081bf015406f45e78b3a179a0a0c0570281051602b81448287015c0a140dd80aa037206cc05501b1036e02a80da818b010c06240c98086032209fc057027d16ee2cd85ba8b7f166c2df45e58b3a17922f1c59d0bc517862ce85e08bbf16742ef421b808e086a111c0470445087e023821e8443011c11044218092108294fc75d260d16f62cd85bc8b83166c2e048f380aa5372458c047253d16e633885b88f6319dca4a45cb80b24f6a134c1431aa6352c69e8c8f04d2172c45885e929d6354421e8d3729ea10ac042925504761ec491348b18b9623cca7a8085116218cc93048f3991e34f46a594eb087a34dca7a80d50856021492a908f0c5e03dc33e85b31fbe309414991f691630214a7145cb8cb6352c69e87230b2a1d746478a3b028635541ef94f711e623d447294fb0bd2172c11294ef1aa21bcc2f687691a8619ec33e82171a66309404792f70f6211f492c45cb91f6233445887230d2a16542e594fd885634daa7dc75d1a9616546478d550e461a54a7b88fb119a22c4a7d4f2b852a0a447d0426984d23caaa72c54d0b1d09a6a7e86a8842f1d741348217042a5392a7ecc8f1a7a352c21e8d3729ea15bc215808524aa4b3c11d878d244e0aec94e54fb8db234daa7cc1e507f95396612930719b522fe9f188fb119a22fc47988f5113e16543ae86650df2169c9f28643081a11fc235849f1a653cae6478d3d1a9610f469b80d50856423c79594e501bd53de1ef8571299d53d66478d3d1a9610f469b80dd01aa53ce215908e8f331e6400c54f181ea53a2a77c5e929db15343ac54eb8e5220ee38187528f5f1ebc07880f523911ec66a585f91a7a094407085c5057a0aeca7594ed0f5e055c09b91168f5f28f451c80710f5e1ec446a88c3103220dc41d54ed81f210f4847483b8eba0bfc1c183fb260e0f0c47288f5107623cc97f93e31a4e0f8c6aa54eb887a49c2a71c23b0c66538c647922f057a428407c83fca9d3111426754e3847618cca7154e781b2539605280a70cb1538e917927d06ca45a49f7814302be051404191d700560364a70d0a1035a4672a6fc5f3245d02b632a8653015a4f52975c6910b9121e63af8697096e1e1c9758878a9bb03f4a6c54db8dca1ba43a854d9814e036aa6bc05500b20b9aa6ac6990ae6) (q (ReplayFast.packedGroup 6 0x50cc47d88f928622204a8054198f66548a51ec6f50b4d1ece10b808b0aea34f40a187b31a6e15ac6a586930a9615dc6aa943311f623e4a18888128321c3420e84ee8f6715ac6a585751a7a15dc6aa943311f650c443b88fd0d22085c2aa87230116050c3ae84410b2a28e451e8d3708561b649f082470e0654942778d33081a117c22b866b08da4b249629157113212ec26184fd03d603443d98138aa53226c46b5527871e1d62a92c41909dd23768e591c50a06445a2a3c21714761cb42a3808d0116021c38194c126aa118c46e54fb8cf6106c98c54f386ea0d52a73c0a301b1154638185510ea9237627a852b0ef7044c09f4217842e1dec23f8d548ef7085c46e877aa94f239c46c48dda9ce533a10bcd4b11ba354438b94e7042e0dd4a6c94f3294e3554a1988f911024ce46a986f30e8214bc2ad85890b0a11c4a7d48dda9ce549446e94f2aa4b1dec46ed4e7042e150c46e5521823253d60b0813e91bb1cb43ad816111b9529ea7a8d37191e529c06a808301ba427aa73c21706ea352c2b595211aa21c5c2bb8d55286623e447b888111ce546c6a193391aa61bcc39f94e72a0f34cc33595070ed154862b582171a9616542ba8d3d0e4615dc6aa8691286623ec47b88772862239c69b843d08561b649f082472a42548e9898d52aa4328fc51c8a3d14760e3c1cb93372a3e336c0a180e1238a4a7c8ab814b184a06cc99784b924aa114c45f551f83ca4cdaa8ec2670c5d546e37a85ed0e7d546613d83b0aa2f0ba4175827f0471545640e87acaa27059c098551185020eaaa87c0a301bd54369c08130a9bb475c8e5873b235d4e663d6881d05f9463e10c8354842f463c10b808929ba53cc2a485451aa218cc9cc92e8a9bb537469b518f842e020c0448d4b1a6e54346a886330aea34f421e842b24e24b4439d92c902da058c8e29157036606ac8c7550d842e155c04487590c5e1c040418a3f1476078ca6384e12a07107c277545f827a1f543ce45498e5a02242a487af8eb2517c3aa4217842e540ca788d550f5e34f42b894f28f5f085ca8194f11aaa1ebc23f94d92672354ca85d2e50ab611c4a84cd332a0f15945cb5505883e14f438684ee8f5f1ebca81cd4b0b2a15ac2ba8577028634f46aa8d37087a1a44a19842b11f6455c938887728621b642f494ed1aa21cec964857f29ce471469981b308da12eaa80d339283335446a58d430c561bd42f69418a80319eca0054ff814650ba8c7d08f231e53f605180daa9f7041c27047af8e5a1eba46ec525027e046446e54f78e4623eca7b88f8a9f30c2c184808ea9ef50c444188cb0a1617a42978758a9eb1a9ca0854f39a6e352c69e940f887a503aa78c3e50d4e1e52a34c277050251a461254eb86aa336aa74c66b0ed1539e2f485ed1a860ade33d82b6a9c71cc499e4217842e538c69b426984e209a2a71c56b29bb15bc2b98d3d1aaa533ea679410a9b335446a58d430c5617b49744269877e1dc49eb83a2842f085c25e8c8f1a9634dc06a82691aaa531484f85791a7a10f4a7954c581fa037233fc67f0ee509a61ef88d311f621dc38e869501aa21e425c846b085651c469e421784d2085c39894c50ad653563c794cf8c9e156aa62c269042e15eca53cc8f1a6e035484f80dd01be03e401580a323aa04fc8cd81ab22cd527e81c81b52039523e0ed83faa907097411153af84ca18ba997c313061e023a71dc11b027d1ebe2a185250eb610e42fcc033027d085e6aa821708ff15cc69b447b8a5208a608c813e842f323c6aa83df0ebe09a46a588d311f6520c10b934727e208a423f8d52845335446478d5507be234c47c888111f650c49cb86f3045215d46478d5507be234c47d93970d2a4ebc9cc922d0a32171496742299aaa1c7464783df0d2a28e493e92dd0b92171c956873d04520fbc0ad8e3b23ae428407980d5265d085ea418d51191e35541ef8d4b11a623dc47388fb114a1d7c10b86450c8e192432d847b1aa61bcc3b593e50bf219f461283c7172d17e66a88c8f1aaa0f7c6a5862b1a8617b42d385a925ba4ab4930848305220fa469993bf1849085e10b92ed1aa50ade386841f2631085e6a594831aa2323c6aa83df0e3a234c47d943111f2220447b88e704d2523c15b8d430f5e17e42fd82170e1e336c94f949f0aea4e62a4fc6f3147228f42978741070215d492f92db01ea22fe3d6881d05fd085e6478d5507be352c46988f711ce28fc51d85bb2696085ca7c808e8f5f1bcc34a8a3f147649f496e85c90b8e1cf4930824f088a08940ad82bd0f5e085c85080f9011d0ade38e86950bda22fc2e482b724c1523e6a886f307be352c46988fd0fc623e444088fb28621c7434a85e90b92171c39e84230a5e0f7c2ba852724be163409982bd03b6075aa41d4c904d151c62ba855aa8bf1c04317477b8ef634f2134d45f04d151a61de8d26a8bf352c6478a3f28be10f469b94f501aa03ec847545fa9fa34f2a15c2710749506639185c70e7a140c8b453f184ca18ca9d7cc8f1aaa0f7c95591671c760fbc84f81b323a941ae21580d520d54b5e07d80dc9e5309b444c4e3b85de28fc51d80cb01f60b14047826d061e30923bdc56f1a6d09a651f826925ae1dec6a88d4b191e1a5471d865b0cf219fc340862b1a8634cc61285ed04da34f46a58595087a34dc21586d908da3ca497b5399a4f6) (ReplayFast.packedGroup 6 0x88ab21c1110302048a445c88b0a69589623186752c4959063388630a89b100420745ff8d461e5a17cc7ad103a0be2102c051007e07a4a26822f0f6a1fbc3ce85ff04092176207885d0f81004e009822cac7f117421e563d8dc613cab1dc6450c9e128ab1cc85d0fa5513601f85f50bd65132b1bc74f0c6558d608c93a8ac67046c1d853c58cbe4f12b18c449290158be09d95e722bd58b63248657055558ae34095c4ac53124c24d8658ac4f092c01f804f029a509a273c4e70ddd58962d88420ac4704743775621821e048ab0fc34d0261587612a8234ac3716dc31a56198242003405956178a3205023fbc74f07311efe3fb87beac2b578409156138222062409156118a3e10dab07c41f0c5d583604e80c2ac171cc43c856098126035ab03c09b01ee036ab02d3bb2c074c141cf5601813e040c06155ff84ba087a9e2d3c50ed150a6024942890a3509c03887db10a204f400a842cabfb220439f55fb8e2213d2afcd47f0b4d57de36d839eabeb1c749f193c711954f9637993e4a71f115c9c755f3910223e2af8c1e904054cfe151821ca6770f4c138933b267e0e8aaf7c22b11c157b637383b0abd7108c25c55e981fe0322af3c15f0285579607c80dcabc703dc0645031837e40c21a1c823068557863de87ceaaaf1c543c143e787ce555aaefc6ff0ea1577608c8140abb70c841b755d984da55c2ad7c7152b5d575e38886eeabab07ec2d455d384021bf42d455d187ba228aae7c3df0f05572e1ef95caab9b0ee446655cb8d324feaae4c5e90b51571e38b88d0ab8b1c2c3ba55c3877e0ee45c155c184ee0abaadfc27705d156f61008340ab7710ac25d55b98cca19b462d55b78e525502adac22b0f3d56ce06a846d05921e9c32155b1903220d41c4518f8e1e463aad7c76927561e0a71dd4c90a521bbc1cb8e3aab5b035425d55ab8276050c8b355a98a865652979c7930f2a1bac97955a78e661bbaad2c70f2631336e3808cdaab471ca43c955a187c6562c3ca559f81aa0b1aacec5b70c5d566e395958cab330f84ab9559787c20c0c1fc55958e5a5632a91c6fb2a45564e10c92f90755564634b9334ab1f1ca4ac65569864a55a2ac6c705071e1d52ac5c65126fd562609d842b0a21561e0ae813eab0b0c9c1d85583843216ea469c8d32b034f1ca5a54358e4a08aca5a943506d955fe19383acaafb0f3c6c74f298d363ca2abdc285075d55e62f485e0a61b1c34986557784321702abac2ef2ae155ce140937e8edb0f1437d876ca7ef09bc1de93f6aae3035434d82c4aadf05149e8811b075955b6192879eaad708ac9125569864233a2ab3c7052629559632b82aeaac7058c0a1556187b20f3c64f555faabe344c1db8d8caabf0f141df8ce8aabb096411d555b8bd216eaaacc6e30dce4bcc3c855578d4e0a0445d4c1198220f141e08c689823344c1e38c10a64b05f40bd83a92649555627984f12aa71c342105551882a13baa35d46b05fd553e0ba83a0aa970c9c1ab554782be04faaa2c2192a7319f42e0553787c6323aa99c4f306ae14bc1ba8740a69f4c240be934eaa2309ec1d5550b864e1bbaa84c8f711ce1da2a83c6650df21da2a80c0a501bd323e13d937e88ff027c0604217842e323ca348d5508fe5404647950b2a6d540610b8c8f28d2355423f8c8f2a02354ca058772aa03323ca8554eb841e0aaa66dc72b19b551a639786a30f1d4fa62f485de9a7b0f84a88450da7d2143269bc5e90ea1336e3089538991f34dc2bb8d55191e54dc37885751a7a4dd447b88e70e1a1c446a18cdb0cca54043b54c8faa8e34dc2bb8d550d2e15acaa28d510e2a1dfc47b88e70de6541c6a186650ed25424aa28d510de6085c69b85771aaa1a5c38a856b0efe23ec9cb88f9110223dc47395071a86199445285751a7a1dacaa584ef081a169c2f485af09e6167451d847126124f44a9986eb2a4a105421b94eb0e8255340b38c8f0d4a51a42f1865926d6125c0f2858e991f34dc647950f01aa4074281908eaa9b49c4281913aa9d707ec1ba833929d5552e51f8a3b0a5e15fc2a5854f2a9a1d041e5837507fa0bbca7c932f2a9554ce10b856b0aee3554aa28d510e2a34dc34b877f11ee23e4440857511f6239ca8393090de6350c33288a50b3a1bbca99954d2a4a13bc20684150b4e10dc2f485df0d4a323ca8783df01aa41f2aa6c52f0afe1d041ba83f6aa0f354437987a52a0d552e6478c2501aa09b416247a588e219ec3d255398bbe179432286a527b654e411a55498a5e1cf2aa2d5452a8f1ddc6a955459a6e15dc6aa85751a7a4dd447d88a5042e55142f486111a86199437c85a7081a15342775545842e550e39595418a9a1d42a9fd3ab0ed554f635285deaa7707c410d553983da16eaa9bc7091aa554d62038436aa670c7c1e5930902e60e9c6939531077e2e5aa98c76b27ae0e82a97c0d520d154b60d5914caa5710842775501878a2e5aa6cc3e52741352e8e491c5095a40e23d9c25b0469151e9c0834b0261085e3d98217011634dc2a3856f0ae634f46aa854128221cc432795008a8f34dc3d982171a96151c69e842b259e116c22c85848a8f1ecc10b85410a8e53642ad85850c92117c22c846726321b8c2925523878a1dc2a80c5290452158aa0cc40f10ba01c23d9c217011615d40a18d3d0f66354c2b58d4b1a6e1a4ca0c85771aaa)))) (q (q (ReplayFast.packedGroup 6 0x2d8c21584c108da12d265ac40d0eca1abc2d3967498f350b45b8865f2d322d942b9875f0eca5a745b3871f26ea23e447b888111ce1dacb4f86eb0e562d7c5b796a109e613bc65a8b5d064231e41bc9361260e1d0477c815d11a213f489b4cb5881a197c3b288f711ce1dac47d889110da1a2cb5185fd16d2107c5b184c108da1acc245855b015e0a543248cb516855a8e47d88910eca2fec357967596d21304b3a56a18eca23e4440852f0e7a5a1c2f485fd06ea0de45b48b5d06ae13a4a059318ad3f50b45b8865f16ca1a2cb4c969d16ce4dd447c888111f6224438f859d0dde2d7c193832d065e2d74b4f852f0a9a2dbc1bc9686ad3f13cc2778131011602240b29535046a161c2f284bd0bd21abab4ec59d0e661bbc193832f0a7a14a4279815d02615a66b4c857316c95a66a168b710cbe1a2c3b2966b0efe23ec47c88f7114a220447396990ed55a6e2fe873cad331d9438187110e1a2dbc5ae8b690bfa1cfcb4bc3390b515a561f18790ad2710ac8ab5691881a169ab47c8f911021cf2b46c78111fe4eea985c70d26155a2e2ba855cad1315d4a0456878eca1d02b41d42d16e159b63dd80b2acd303b417b80b328b6205ab30d6770e7957d639e95290b8d565639f88811191564e39985deab13183c34e86c0aaef1a7ca0855198e2e2dac38c871516ce2dcca7bc57928d153ce2bb878ea61b098411147658de21d945b486f90eee2dc2660c46308411d96660859b0de21bcc5b7854d09de2d9420e876526194c4621593750ada23ec43b84b4a61b1bcc5b7854d0da21bc43ac94c90eaa18445b3872916d610ac5b9856d29ee4dd23b2cb650de21bcc5b7854d09de13cc37d8b5d06961bbc396872b16ce54d45b5842b25121d9496652f98ce218742dd834f0eb1330699c8b70997709bc1cf4cb5843216ec1598cad8bd20bbc3584ca7883e16e2645c68b0e2a17f4b3093ba98fb0aac1588313018531ee2c98b6898f30ee494f8b612a322d0a63bc68326192ff623889ab88ea10820e9c65f03a652a437c83c7078a0efc3b485650326067c4d58c97281232642b5857519364dd447e87e3195632224d5c6ab0efa31e44d58711064e168c3558c7717fa30041c7854d2b360d543ac952504c218ba63bc27b26fe0f2c63b8ca7196215cc9fa8c8b2b5223f465487e3195531de13d937f07960c9c37c865f0d1650242b5857527f623ec47e88a50fc631dc65f8cab192131de388854d09de10342d781fb2d0526ae4d589a717ee31dc641931f04f611c4341854d02f605f49a793d50cb2530c39586a898f31be432f868b0bfa1c5463e8c7718f250242b985750efe31ec47e87e318e632ae1ee931098fb1c54193871117f64eec3bf83cb0ad64dfc32b855a97f723ec47c88a5110216a439f81fb29e5074e0e9865f18fa0f1c1e283bf18ea32745fd8711043219f42e0841f192e15943b486f3194215341c7958d18ff1bac1aa4c7d83a6197c3b7876b0aca1bc436886f30df631f463f930908e21e940b9855b193a15ac1eb92fa98ff32c42a6838f194e56a4acd8ca9195a4dd4215856d29ed271eb3688fa8edb15d429241d38cbe1a2c3b6856503a61dac37886d10d9a1bcc37d8c7d064e271c2cd832718fe26e44dd8cb1263e05ec2a694c3194e13bc279872d0e561074a9a9587191632a4656813b085644fa63fc327083e19ecabb847127f2129424f81030181271e4e389c51956330c984817b27f2502465a93d50ad615d4377877f19761cac47c8c8d1982220cac441d38aca0f1c1e28193033e31f41938c7f17fe32aca889409079632d42b58575191a4fd465d88fd02761f8c0e94c7f98fe1c3c1938bfd2cd2544413d867d25f131fe38787a498fb31f463b89a98e1a1e963d294088edb197c3b787690eda0f1c37886cd0da61bccac996791356269c63e8bf70cfa09ec4d482ab0b8216ec15882650626107c20e80c328524cdc04e94cd0dd60ec24d4c54d13521bac19787550ea2544c2db84f493532fdc13d8c730a9a1a2ca8883b107964eec47c882d13521d643a883750e5a0dbc09d8c7a93531a2c9dd88fb112250c44d489a50cbe17a430885b70d5e1ac463f80f52bea2354222824305ee2064a509481028e4c1aac9c3272b2656545ff854d071e0d543ac85b709dd565632f868b04f64dfc1e593bb11f623f444887e32a4e17a435882ef2b2a5a1610c867d0555565619383b102e64dfc1e5854d071e56541fe8c8d1976076c2b89310aa4f1534a935683871e0d52ac9c3271802330c13d867d2b255a0644e88c6acff57f447c567d8bfa16a4b3b873eacf717f42d356798de61bec6415677913a2362aeac8a52ba959d620f8b62ace719ec24f84a52632040c3128623011d59c615982af041e09f401b566f8bd6169ab36c8910d6159ae3908b5eacd332ac10c8bfcaccf4bbc3bf56658df60ee43b55663a7821dfa98ac703064e4c52ac1c67d2b0559869e086aeacbf18a4a55808e8e931d243a186ee8e9b05843a687470282597608d86eeacb709fc11986a505c959660bf959901b1585e0b19616894f043c09244a1894e19242505657865a0a0c1d8565582420e0cb29c8390fa159462e2822eac9f19f42dd564d82c209641cc422d8f6a08b415a80d88b6316c424b8420ac97192c32b84a2ac93065405d5647832a048ab22d45b108a02dc20982890b46) (q (ReplayFast.packedGroup 6 0x5b6618b86c6adaf16742cf8513087524864908925011d5b4648d891d011d5b3e22f8420ac2f0c4413386c293f301144fc55838b3616745f2cbdd17d617ac5f25515893213ba9c4c8f726060e829acc79b102d388e9ac8e23032a39829acc199033a38229a0d51505ed3cd61ae82e49cf3097c10f4b399e4a3cd42818e78956f08941734a09895a4d024fcc115013a4f52488c08b011218ba447c68b0e2a4eea3a6c70f2b050176027805d203917769c485348a470e1c447853689cf191432582e880c32184446405d9c92014c028908f209e148c2eb85dd09ce01743a887530a321d3202ece4900a2413c029908f0a461774273965d00ba585c84b405d93f2168c02e8051209e59348348e4900a6423c29185dd09ce59742eb90a10b86018402f873b0c1621fc44689112da205024fcc05d00a2413cb2690691c92014c84785230bba139cb2e85d721420d7481f89f9212e1cec50496cf067a04c480249f980a2413c7248053211e148c2ee84e72cba585a273c053211e014482785230bae42842ee805d1c921b9c381870d2c9a0d74834903f156e425c27384eb210a27e48024af58cfa4c62291c051209e014c8478e490a4608e401881f515ea2ce49ac814095eb014c8478051209e148c11c80312c2e425c9a5903f00ba1c0c386964d20d22adc850845d0c612ade386870315ea1cec8428a0909da0cf4802452380a2413c9a5903f00a6423c04680890a46425c28c843b00660502291c051209e0964834825b2142022402e852f0e761d64504833d200a0d2e089813080bb014c8478e4900ba1c44291965d027e01448278e4900a6423c388805d167207d428c8089156e08e202ec051209e014c847805d069605840b1935920d2425c2eb873b21410176199800900ba0d2c09796d1200a22243e5812486970d2c3888051209e014c8478e492dad5b4602e806102c614ec84b491180a6423c02e806109f2146429b909686970d2c029908f08b6115cafd434b81161c44029908f1c92044c488906906965b42488c053211e116c046808b010e1c444884af58e76169457a49f9867a16944fc56d7828200ccb2e85dd08752446028904f00a6423c7248911047200c40fa96d196720502488d09700a2413c029908f00ae39242eb85dd2da24284b2e873b02822444219808e9673148c3774ab780a6423c28f909f1c92148cb2e909700a2413c2eb96d128d2428455b873b29ea41a255bcb390ae62ada9acc08b01124d62b6ac25904715b4e089815d02815b462eb85dd0ea15b3e0ae81612d9b401419e9068ad9707b410d56c9865a0a0c1d547b38bce1ecc2ef56c78b82098498c534fa69e4c22b62c68305614d3e01083270dce4d3c20a84f72d8705a4983567b8dea59eab4ac7292d295b06083810907f15afe33a84db01fe128aa37c0f929cd31ee35e86b70cb131e663c8b6d18f651bc5b396bb16e615c4a378b6718f615745af93d128255af6238855ead770f8c9f956b98d920fc43ac56a9a66e023c3148758a8df2d94b548b7318f631e45b686970ae614f4a3788fb10ee16142c484bd09ae2d8c23684b50aba108c0bd81e3027e149ab5bc57328655ad639093baaccf599c46b546f8d2e51bab59c7112a155ac6018821ead5f1bfc9874c7b98f615d45b355c98d9207ecae456ad8bd20adab55c59d0e66575ab54c73118f22db4ae2c69f2d2919ce33995c4ad4f54fc3bf46cba8761b2636586450d915a8634b8b6498f750b45b8875d18f22db43b2891b123a15dc5b98b650d2e4dd447d88f72862239cb508b6308da19ac3b4876b263e15640bd817d27aa5aa4b558c7b2d4d5aae27c8c7916da19c433b8b691686031c5af93d10b2604ec44c828f1ef95aa6236869709f231e45b6869d16d62d7c9e8842b262204ec8ab8483271e453ab53c17b123a246c0be93d50ab231e45b6942d16e21b04992936d0d8613742c08b4328760fdc94f838d16b931eea1885e90db22dac34e865904d622643078c7aad4331e45b6942d16e211c433a84d72d421b2c36385e90d3a2dac36cc5950db15a9637f93b2ad4719cc97656a198f22db433a831b062a2d0c94f8b5d064e4fe406084a2ad3f1cc43c94205849a0812b43c3e3274131e663c8b730aee5a1ab4ec16102855a6644d88e4ad0f31e45b9967587c64bcaa67c57b299d59ae47688910d5d54661f195a28f47158c23b87a2996b15c4a094c7996ca32d463c546facd61dfa77cd48128dd32d6a168b710cbe1a2c3b28cb50a5e153429e857f16de2d9ca8c937511f623e444888810e7a5a1c2f485fd06ea2da415b8b6309821acc17783fc996b50b45b8865f2d3215cc3458765123624742778ef9081a2dbc38a877f11f623dc452886d1122239c65a876b0bfa2da420f841716c6130423686b309164c7c0bd817d05de02bc14a803716860a0c89bc67d055d3be6a168b710cbe5a642b9868b09e613bc77c8b6b0b3a1cac377938116be0c9c39095130efe1d5c47d85e9114a224465a4ef9ad3213bc279942d16e2197c2b9868b286623ec4528877112232d477c85e90bd659d263cd42d16e2197cb4c8b650ae61a2c63c8b6b0e3a50cc47d88f9114a21dc4488881226e13cc2778cb51df217a42f985eb16de59d65b487570b361bbc9c083272a2544de3b2852f0a9a2dbc2f9873c9df332d42f985eb16de2da4396841f16ce) (ReplayFast.packedGroup 6 0x21460ad8850aefb1154bda57498e2a5df297cc0eb2e911f962b887e48e0b1c1497c4cab8ae232aaac3c1132b0d4c4634b93108a93022c2a457d9864a5f62b5ac68b2d695ec622a97b0af57054cbd5544f80ae513a2e8c25b0ba15cbe074972eaf1711d4bc5570984825c22b0bc6772c2d591e0a89646af73053c2535651848e5942b1bc2672c6d546e38b951a880b165c202442d84c210b2bd0c2612f7116c623385b0aed71174bd055fb825a57eab9bc25f2e6d586e130961a8fef099c3fb573388c65ccab3dc25b2ed557c612095f0ac231974b3d4f1b8c8e3c6a36cc6930db15626338958888b31164b08560981c6582299fc25d267d56e632f95b8ab2315ccac857db8e1a540a46ac71d11a9232e38e88ca91571d8445548a1808a22825b0cc7916c15cae04d972a80bb013402e45ff8e5e17faaa2c70f2a894cb622c932ca72307b49c8538788ae4e1a9b4c04726d15a361e8968d27695f6613783d1073d5f5e2ca92f527c55426a8496b4af3f0cacbcf57d5aa7e5ad2be9d3952ae15f46995839ea9f7187ca7d48bb87c622eabe7c57b2aed5f3631b863b2c095f2e06a869b07be15cc3c388fb272e21dc1648641097550fe131943eaf931a942f157c7884200bc06257c584ba086abe1c4670d7e099431a57c182060322bb6c70d0b7d10b6231976c80c313fc21680610a6910b627f84ab0859214639d83868fb7014c281885110c2000c3ed813caf7f013c0a79480ab4b086cad2821caf7b1c042dd57bb81fa53f2bdcc5b7043d5ede0888155031a048abdac2532f67056ca4057b182b61cec29d400b8082215ca40800b081d5ebe0809784af5b03eca7357ab867a049a9c1d38303c15ea63de8896af4f191432882aaaf4b206c3f6533384ca4cca054c0ab01521962bd1c10904ca1afc18e57a18b9e10e2bb7c1032edd5e7e1948036ac3b07b4b0e579d8ac605ec01b544f82be513aa24c32506e651241cf579b8e623dba47fc0fb25d519fe37f867e8daf116421c42eb89e213bc388930685c70bac32882e28dab1a3c16246438dae1b5432147e599561f9447f9334ac43588424f578f8ae25e3abccc8ed114a16ba0ead78d03a95e5e0af8228acdf1974b37579581f253f2bc9c15f2bba1582bc8c57b0ab55e3eae88cab2f1b1f8c47e541f861a507abc5c02f00665e260bf8560af0f03fcbc2c09d01815e0e06a9094af0319d413286bf2852127abbfc65f2cc95df637996a6aef709c446d56218d06030425055358292588228ec51d2a69050628f8140aef3121c0d1977581265dd2bbbc0e31f514c2e33d930aaeeb038c05a42a185421962b14d62901855dce020844b284d5dc622d808eaedf126406142b381fa036a154c2a90c960aca2e8c5d1046e1a84319576d8b6e18c23fbc16f0fed4e4e11c93930bbd5dae2eb8238aed3116421b576783125d6abb2c45d08755d8e10d8af5043d14e629c81e0aec303fc061575f81fe0302baec0ef090a02d2badc09501695d66133808eaeaf20e43ee57558c3a19c4361536b82de4daaba9c45b086d5d463f481e0ae9f120c207574d813603dc061574b84c24d52ba4d45b108a12240ce840f002202d2ba3c09d11c55d160299630ae870074012808eae8307c419843518036008c047434986a20d243775619a8b65862b29d653024d5cfe24480b4ae7b003405a573b82621c0c9c0573980a61004a0c57378692087ab21c1512c85027e04f80a10cb15cd628b972c801300f40f087e90fd61f2ca40800902455cce2db8420ad970954b655707807a5c1ab98cba516fe0ee45ef572f8126121405b56d98cee5b62b96c1632bb95cae07b80c0ae53010c07f808eae4f1bcc3b542cf859e0b6c32c47bf8206124c05080c4817302e43df95f0ae4b022404585d70c65586e231961aae4716d41ae572182c6145c0a0571f8f5a1ffe41c83828463014422485c50f5a1ffc118571d82220634a3cc155024651e429a4207848207a4103571b84ce097c2dd57198a7e1c0c27a486190c2509c002842cae2f115ca9a533382124ccab8ac041089a509ab89c70b0e0e087ab88c68110e15c3e2818e7aae1b16a444ec89d115959260759648ae17028c9ea4f1b8caa3c6a758d6fb1d623bbc19f8e56a917039471f4f1b856257fc1574db58676054c0904d038bd636d2680c59b0b3a340468285f31a05113e2278f1b08963cc278ccf1929163afab84c33f2be15bbe32a859d0b425bbab83d4270f9e048ab78c0f72de15c16777819b1c2d5c0e023804305615bf632a86ed0b36168437282af055627e4b7e5701a84e1cec41b8388adff025405955ff8b361684aff56fd86ae087ab73d6e71a195beeb7d8e5906723942b7dc33b067a3aca78cc24d048e3ab275bc041007e3ada227c453089e3c62a25c1e928953936b7d8197030a3932b7dce5903023a12b7bd6f70f555be607580f31c3d58663e59618adef1f2c09356f5804601cc06156f3869e39e2b78c09b01b15bbe9b98238addb5bb477282431da55bb612882471d855b5e22d96d6add7560c7a156e9857a391ab6fc6ad1dc5322e32e8c8aab07166c2ce95832dbe2f662f985fd17b15b9e2f58d10869705741a54e798b36168473c56e580a6013c73856e38dd216742cf84390a555b867a18f390e763bf2b6fc59b0b3a2f8c2f68bdaadbb166c2d096db84c2087a156c2610559))) (q (ReplayFast.packedGroup 6 0xde4a97411b82360512c8dc6770d85637634e98dcb23305cc45556818bfa5a02bdac68b2f696186351872f30c160662fe9818b22f208c1a059158cbe1da2c89c26326ed6446041831cb1570f0cc55590f8092010c2524343868623aac86c3db316d642e18198f2b2130a54246590787765f62c18c30330614c161e883250ab615842b58173260a1e0ac82c26f2d19585e12f97a72c2d640e115883f105a0db2c80c5e9115d63fe018817ea7c317cc38d93a5110262041b0873e910b4f8444258fda9d24eac9ba545d91565174a5a58fb8ce21b02c7cc3c32a7d63de13695eeb1eb581cbdd84a2b1bb19c4c6e55098d165422c79c2772d0963c62bd987eacc317f4b309610b0bb1d84137846d30b94c1698283a4b1df58d429653ada75a0b22c76c25b047563ae1159880b1d30de493558e78e2a5072c72c59d0c563d0abb0c09d2ec1638e1ef93baa7131a5c0ba83d70ae64e243c3580d897a6032a0dc30d283558161ea869904e25812c70c17507ae4e249dd58df85e2271ac6ec60f0d85636e34d846d27b1636618a83f8b1af0c3417158d58cfa0d72c69c651055d601ec0298070ab5634634b85730efd633e33b82aea95f0ef4137866d295d633632e8898b19719b4bf058c987a65f82c63c0f901b56316372859b26d20d52c08c2773021630e94792990e7649a2c60c65708ea11dcb818036b17f193cc5d5871818e60a40508560b0875f04c2186c6af231cc42bd97910aba194c23b9870b17b09bca5f58bb8af6158ac5cc047008a0d6ac17c2770cee0c1cc1758b78d324eeac5ad2ef111d62ce350935eb16341d40dd91baa8071a84a0157f58d425fd23c9c7310af61e4a99dc175267562be2bd9410b15b4a5c83a81cd229162ae06a9074b15341e48a581b3237910d621a87b2b14f1a8c2ef58a58092011c2e058a383860dbac50c4d7313f19d4c4ec4710945571e2ca95c69b6f17b46db589b813e031ac4cc0b11f8d4f4e19493d2b12f5e7c37746dd8c7e1b741cf582b8e0260aac4ac4532901624e2f4840d26315d8e2069762b12331842f58c64b11f1cac2ef588d8dce1bac3ab588b88da2262c44c4ab0b8d621e02c805b0bcd61f6c3e89c4b10b2edcb448bd097b708645ed470f8e1e542ac41c1ed046d620634485f30e2e1722c3fc7310a4961f633e85bcb0f705cc0ec587982220482c3bc5f30e2e1cfac3ac5e90ead61ce34686b0a93300cc01a9498b0e3588c0bf586f8b2a1a4c44c586d91921ac2c35c68d30cd61a604580890c69619e26086aead035844b4086aeb06309dcc18982f27220aaaabcd39711220b0c35882252af16196351872f0bc140de8e99037039a4452c31c04700860aa2c30c2250bc15af62bb96bcb0bf00bc019817ea6bb19d49ae51b58e6650e2868c46d091d3eae868917d03123eaa870d0e11f8e06548da585d8cde2262817d02f221607348db585b8342068c8da5147a06644440e691cca0e341c48a381bb201d41c60db81b320e13dce85190c1039a3fe27a3cf931e8e07347b9558584f65612a03c68d280d61661159528b0af17cc163532385020eba3d1d3230f460ec2c2acdff1bd217b46fa58538bfa37e224ec495093a1962c28c82b06dd613e0fd8344acfb1974b3e584dac1a0abac25c09f0185612663e809d0561611e32e85fd2c226116b4086b0b087040406458418c8a193c24f5145a0de46d40d99144b07f01c4c1ec853099510d602d8435006d60ee2f58dfcb073226c4625837a9fa0b8ac1ac5f31bc960ce055809d094560c6157974d05c560be157974d2b7d58eeb9594fd01fa58ea9bdd37b275214b2c16c02f01b55b1eb638633263154a638b86890be61724a94873eb0571704b63821aa7c350c49f05829813a031ac13d3d9118957562fe86f50cba271c44782ef11f657541555825862a608e33b86c6b04309c4192981f84560db4161981da72e20bac0dd1f3052e3f3a63fc6e318fd53ae13c94eab033229444885a905221ac2c0bc5e90d616056834969d20390296a8780df014a0ec2c09d69d028605741ab58118d420c1c33b86c3055617a40fd980ab01f11c433a9324b01b0bbc364580b8cca1be42d453d386564f4c2b15809864e4fe40bd93d52a15601e23b8036b00b11d42ad53bf88e24efa9a1c4d92685600e32e85fd114a2244b0884830d5d52fea5f876ab0034c0c1d257ff8cee5ff613d82aaaff717f4befd67f111d52b611594ad2fbd271e345865d111e17f44e357f98e521e42bfbc5ed29695f46472863d2fa15fd613b86770cb15fce22e8436afe31dac9d595d0afdf4a7c9d595caafdb1bf42fe97d683ab1a642b980d503aa1e1abf5c6450dc61e42acad5950d615fa6016827918f959de33486fd0bfa5f5cb3b95d2afcf17f4bf2570d8cba17acb8697deafcb0f6cbeb95f3111d54fea9f93baa8cf1374a3357e38cbe1bec38a888f0bfa23ec47c88f7114a220447385a90e7e0ce43b557e1acca4f5cae657df8bd652d2beec323076e553a65dc323076a32eabebc3790e361cfaad9c69b2b6504e6027813880130544004452382b6148ab2fc6272cbd59ce3809672a6a316549a857d58ebe5f5aa84c65f2a115ed632f97d48fb7111c3ed451d88ae1472b9cc4432e7102e612080b88463091c11856fd8c8e5bf2430c05310c15bbe32396eeacab054cb2a48738cc221cab46c7212d19) (q (ReplayFast.packedGroup 6 0x5d8a46ccc8b2baa13043418cf4891b0f4444788f7260664245ac97dd1829077624688d903b92ade2248ef891b3656c1df99830de61c6c5aa95c311b22db4181871107a21c6c5e28697277623e44168881156e04b41959532956f0e6cbc5827712ae25641928b250c8a19242b0947102fe2f440518ab70f3d2c9615582af041e00dcc60809d0ac1246627984f70a96108246cd77b02e6643447d827126124c145db864908d6195c23b81df17b631f2246c48d03b91d9e0f697a0891b656c1dc83bf33061bcc24686a1061a1d9c33b8277102b64ccc1282ab055e022404181e309ae581c06183fd05ce00b41c6934b31ba087a3b3c71b122a245c5a28b4d2b2215cc47c88810ece0ff40ed81e3102a2d3c0a1978f027605cc8b385610c924de2414c66b311520562ba99628ecf0dd41c5838d11b11236cad83bf33061bcc1e8877d0e360c941cd848d062a64d41ba961707d24aa478a924b07f21d9c0f181e501ba41f4073881511f623e4cc2882d11022464b6882fb06da0dbc3a084411032090cbdf4815a7766434b50448d87a21df41cd8b4304e2643498288fb08e22d2c33583e91e2a66120eec82903b9077e2c9866732fd077638d83d1285a655447b930311f2208c192839b17da641c63481dd1bd219f4c9c830304ee63cc1558d132abe07ec1bc86f706810776a16871b07a2655447b930317da641c63488f9105a373c34b8b2516420c943b085930dea2344c9c82b5060605d4c7083a504ea09cc0ee96892612376c9e884e309ca04ecbc7879906de077c0cf881506f60bdc89641dd864a0f4438d995511ee4c0c5f68175074a09cc13a86410c760e6c6e7869731c2557cc838c6911f220b447d886d114a2c945908dbb164e15d46ed84e309ca04ecbc7879b06de07740ef819f03360dec3d584bf091920a6c8b88290e360f44a168dcb11ee4c0c47c882d0e1a1df439b839b1b8a1e9418a98dd0ce2166cb00995d04220864a3885610e6a1bbcb1183309b8b50b43be871b0e6e0c945ac984d08f24e72414c82911f623e447b882d11024c0c452942d0e361cdc6e2984d062a19dcc80847109ae6094cb786c8b20319dca16871b1b5e5804cae86f503f64c1431d82710b526404659584d96b23114b44996a9b8b0e6cbc5871b08f23714388984d062a19dcc31960132ba083c982856104d60abcb7a960d013a00dc0438115084213dac26c479285a1df438d8737064a2d649ced94d32d615d4cb44dc588f250b438d83251b8a1bdcbeb85e9273a0c5433b995d0d921b0c2b084df0ca261329ced9273299371623c88a5285a1c6c60a8d070cee58042c986f50cce07eccc285a932023212414d42d07a21c6c9dd939d0c7a1a5cc9d8dc519f60de437b88290e7e17a4ca98c4cb22f50b438d991707a2372c19283d104de23dc98183a502e6641cc9693091775372e9dd93e30d2e64ec1868dcab22f661c137942d07a20c94c8b88f72606641c1d28bbb331305cc9845987a85a645cc96c8fb11ee4c0cc83992d1791645ea1683d10e364eec9ce86971b8a33ecc8b8dc69b8b15accb18dc49b9763746e5598584e265fc2359304b3070ef4cad598191023f32cbfc7610d3209c444c470b8e161ddac8bc6f5064a0de41008cbb076a645c41f597d8dee5f5acbdc20f2fd146f63b0826f0cc622627e6d6112d36103429784ee9f173f340d3819f1f153f368de819b1f995a6e37a969ab0331bd4c0c597988c213dacbbc325074a22ac1378c02b2eb099c3645973825e023a593c71116462c9c2ad855d0c92195c23b817318fa0e940fd820f043218ecc038de9022a1bd42d7840d09ed65c637a86670b5164b634b896512c60f443be8325073609bcc84985d074a164c2ca817317be2f9c2ae98dd2b120c642c09467071a64b2cb7c69d2f4e10b424f596d871a519acb5c3d10efa0c941cd8c4d18ae1a5c0ba87e50276076c1b78375325965a61cd978b0aba156c0b986490cae193c329847732ba22acc93899b133a300c38899632f3e0c34a0d88af0dde23cc39a85d505cd657633b83150cae193c23b995d055d659e33b9600b2334c0cc8c5601862a0aa4bd39600b2cb09dc155560185565804c12593f89ae64facb1c53d0e22162427984ef03c604b409f852732c314a43999386b29b65345ac595fa70e13d2caed82509be030acadc71b0de6648acacc5f30db1655e0b9855cb2ab223c9dd86971b9d654e33b88aeb2a31a5c2b68786b29f6094361861728cd65369c48c4cb2771a64c9d5923864a0f44be6876b32466492ca5c6990fc9652613b82e6b28f192432786c2b28b0edc6425943ae9a0b9aca0c08501060e62c9fc675283564f614f82a50cb164ee34b8cb6b2732fb466681752ef564de1f483f8b26709dcc3186770d42506c45782ab29ae64ca46cc8d90e7d64d61f483f4b2670984a33593187fa4e141fb592f89ae1b22c51c69d0bc523662f494670d9110ce30a87330d3a10cc2ef482987a20c9446c88d726064bbc41483a531464e72c96c3fd07ee64ae18683e8b2530bbcb425927982a0edc5ac590987a2641c65d8b86afb32eec5ac8661098211b4a0399092fb15dee34c977aabb30bc4aec513784f644daaedc3792bb562fec5f98aeb24b5f34a9f592391ca18f499593b4b24305d4a98591f84da0bc414d55a78b3a569aac9c6a52b256476a87909aaa5f) (ReplayFast.packedGroup 6 0xef4a5f56a18bd61b6297fc13b25fd5a6608484e0acff622435756378e42648a35dc6bb0cb14e7e177939eab5719d4a0153f58d4e1e426f6c65f31025a643b44d898aee56826c3c7152cfe639a65cc68d0d1e32e26c2c5f30bd637b26bec54d1aeb1c0c3aa4d6d8d1615c438f877e9ac704ec06a90169a4b028c0bf4ce7862a633a619d5e91f092e9e09d916294c315cc9fa4a5f8a9a563a3fdd5ab2c6e361c2ba85771aea36246b6937511ee239c5d396a1078a0f1c6738c330ff6358c98489a902e635f4a83819f2f1e34923fdcba714be29842b294e92a0e1bcc6be8d85071e1feab50d4a91afa26a46b1866b0aca1dbab00c4ad22b956aeb008d89299e58046c496a11a4a35d4ad5813b0a9e459caf38588ab5735d4ad58d24ada3119cbac56a19ada15bca678d74ac0335b42b994091ac658dcb008d86ad23427c0d99166ac6f4bb499c93c90c921c24385978b0ac22464983808b0a9e54aab0bc71f283958065d395d58aca4b92ae9c7150efd570e23898baab6f21dc25d544b8482512aac9c4610092015407d943eaa9f15742c3954982ca4c1aa99c32f076554263e78124a5ef4bdca5a4285818e60a414283b0a92f020c0984061888e0182a05c6a104ee0c1cca182ae99eb19d467a5407821e5c1a9d6c3112c2d4e762cd98e4a6bf1bb4c62534f832a616a428c25310a14c16014934ea37b1c7cca8470f8b361c3a8c7c6692ba544b623496369f271c0cadb41f183e25cda5fdc6f517f53db618199649e2b021431a4de98bda37aa6ebcf6d239a43040d18f929b970c94c8188988ee715dc6e387730ab61b8c32794f29b8f15dca054dc58c9e51c26d7c3fd0d8e0e2ccb64d078e5e629a67ac4d70d8d331633a86c12f021b1a65bc57728112c9e0458b269967135c656c69f304931f612e83fc98c715dca784c578d461cbca7943a5879e0e92627c325079e06ac1d246798cf262925edc0b1189d2d8e18a954504325a14bd388c304fa5dbcc124b438c1e16f2593c08309c12bd619283cf2a9d25262fe8be091b308ac9d697f691330c94a4b489384e20e7a3fec661280d1fee10c95450cfa31dc20b918f2fd20cacbcf98c104fa61242b047a5880e10823cdc70d15e918fe2f499528b331a2c3574597b3125dea271c59d0d4a4d7a246d60705cd0e86362849f073b17a4b48422f8e1a0adc20f85e92a9213ba0eec6af3126122a0bcc74d195a5a120bbc71109de13cc20c9972803307741d0848d0de60f44bda83bf0cbe223c47b88e72cca23e441688fb11221a2c38d876107365e2c00c8173073a4c24b45855d0ac215ac324846b0cae11dcaea97d5113231f42cb859902ee1c441078219129e246409698c082ef0f44192891f12462dec5bc8b7d0982501c0bb81790f3e21e43cd82bd04861fec117401983ba0e8424686f307a25424bda83bf0cbe223c47b88e72cca4c0c47d8891114a23e4345942d0e360c943b0839b2ef60e94135863f0c8209d413988d10f4a1c44cc087fd08f25a2463b8567179a25244a6889509ca138c00c47fd8e220e6cbc5882d07a20c943fe83033216618c5e0894f12322ed409684c10ae62c9443c86450c92032c1739471044a1e7c5e647fd96c62da45b29929280d1e9648f892316f62d7418187a50ace2de4449968916fa139427187988f4b1904135889110da600cb98870d0cfa0aac1578211042a02bc593448d8de60f44bda83bf0cbe223c47b88e72cca660c47d88a511f21c6c1928b450e2266045a68b510f4a2d2c260846d0ffa05cc2ae85610ad6195c43c848d01aa2d0a3fec6f307a25ed41df9983169a197c44788f711ce59945a28711064a1c6c47c88fb114a66045a887a5169611b4981977b074a2d0c135848d969a223c47c882d11f6224443b868b0e361304a0386af05de17a42f98b530d4a15cc43c84b50196108c1739593044a1e7c5a743a187a2077444788f9110223ec44888a50d1650b438d848d0e221ff41d08fcd17922f7c63b874d177617a43309866874305d43fe81dd091a0c941e8888f11ee4c0c1d2863b04d60e84bbd871111f2220447d8891114a50b438d839b1f9a5e2c46c830332161c6c44788fb114a23e444087111f9a2bf4c31826b17b65a2498486831bae4f44592813b2f1e04b40cf819721512f6e38d888f11f6229447c88810e223f346e3857315fa618c320863b04d620b444888770d1636bc48c84c1025a1abc43c84b5164a17a42f980cb084619146f182e72b2608943cf8dd691b3331465b8c772d0a32cc17794068ffb0f440ee888f11ee4c0c47c882d11f6224443b886d0d1650b438d832511b22d6413786631792236c982817308d611c42ae968b237a2eecbec856b17aa166426094070ad21e7c35784b505e222543fe965091b3123438883d1111e23dc98188f9110220b447d889110ee2294345942d0e360c94c838fcd189a317c0ba9977074a18ec320857311b213043d28c4491b31abc25a85e90be6108c63197c92b2608943cf8c56891b50b424688d90dee0f4444788f9064a1c6c1bc88812fda208cbeb87410bd214bc5ed8bdf0e1a19f427985bb023e613a5edc8f726065f7246cd42d091a0f4444788f7260623ec448886d0d160c9467d8b8702ea5dec1d28c8504d618ec320830311b2341c386867d05560abc1088215015e2c9c3d28cf4964f1304357848b0bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6c2f68b3a9be360ec6f859d1b39a31c4ce7c3b51d6567366f8820118e167262cd859d3391672e34786891991672668485eb1a1d5b7eb6f8f3cb38f096c2e559c58b361674ce1c087010a18bac9ac59d0b3e64d2c1ac59d306962462cd859d312160d6c1a85fd0bd637eac1ac59b0b3a60d46f759c18d5a3ba2cdfc25d043952961008c6a85330c8c37e826f04020a64a528340b37b0034b2359bb8bda4e72cdcc59d0b3618ac37486e507fa66de3aa8469275d5c2e08c970aadd31ba42cd859d0dca18ac12d875508d218ba769d6e91da566d6233998689b74c242388675093e129426d9784b3672fcc5f085ed17d1577e2a195deabfb57f447548039006202acd8d25923f347e41498fe6b35f258c1e08a0eb35b0f0c1e38920b35719f430897bcacd719ac37985f32cd653a2cd4c6270c52023acd3c17f005a601acd2c6d90ff54b2e96a9099095a4b2acd1d095334312cc962599da5b64b3c256909eaee31cc4bb8596388da4c42ae9c6972ba564962f587fab21f10ac3fd59038bc61feac7ac6a30e5e621aa70d4e123ad63c6309988eb1df0f142f0584d8cda6132ba5c0472e955fa60d180b52f535ea42b3554f806610da6c5c67d04225fa223dd54f1b1611eabb8c05700b614b2558cab1155e00da23dc47b2a9e5dc4c4cc5710ae63702bb8cd8b28235dc46ee4d8b8ad6362c3888db8a6f71bac9bd4d8b8ad614f46dc84f309de0c9cb5595871b1536e62ae855b0a7a504427984f10e1a36e2bb8c56f1ba1553e23d8d8f0ae635baa08c53d2d120d2c983954f0a4e020c9be4db98a7a5a2cb4489ab0116115c983990309e511eebb8856b1ade15bc6bb873128d2504432798bb30be36e421c808b08b611eabb8c3e32ee15f769ea95d6aee35f74bb8581d8ab6193c3ca57dd8ad64bcabb8d7710ade35babb8c7931aed5d8e1ef81d4abab13fc2819166aa47030c0648677013d4c7602d9770a5ff195c325990e9c0303e46ffd94107e537ce1ee83df1921379e1ef92aa9bb31e7cc0e82c89b9b0c9497f4db98e6263bcc784d8ba70e149a688d4630a75332e9cb82c898cf0ef413783d517d71a649cd4b1f84c60c7258ec66d31f118b63168e01333a332c6ff931d2baa332c6ff862d1c0215ac2ba8dd90e3e373434b8beb237a23dc9818db91b161c2c6888b1f163a319c1e08779263e05f4cd04db9a62e5f746f94ccb8c5a3804aea856b1996362c5f58d6387ae35460ba92fa999718b470095d51b9a15d45f598992ec623dc47399630ab205f4cd18db913521a0c6f398f50cca332c0be817304f6373434b8dd9163e2c74c928d513342067c3f24ccb9bb25d8c47b88e72a463444acc8d5127a2358c66559a39bb23734bb188f711ce1594cae8d112b3235449e88ccb01be358acb1d58526123444cae8db8b1332fac58f8b1d18ce0f1ccb186f91bce26a46dc8565263e319c5f598991b71658e5f58c67078e19b43168e012baa373434b85751bb21c7ccb15925a61205ec0be83ab2d926492cd0cdcd1bb20f846a893d11996037c09d999f81aa403accdc3c32d4d5756a0a8dff0c5a3804ccd8beb281257546dc599d87ba354297dc3bf25f5666e2b98dcc9be7319cb158d108c5b20f46e68577299e51a46ec8df30c5a15746a8842b27a215bc09d9154aadb0f3cab6557b81b2539cabd5999a7c64f1c46a59978e3e15c43c359958bd21b62cc9c6d30ed5664609d94488b231c8c2c858978e22194c23b9896b31f1c743c34dcb8e4a372acc6c2f10ff963362c998cca79b164c33293cd2951662e0728ef8874709c41d159878b3a166c318434d869a13dab01d91711c94e6e9cd99870da6580acc3d3bb0d9a4e6acc2c3d12d69178632f876a8813179c2f084092fe5660e32f97e0a86f09dca1b598184ce0e62cbbc7112c3a08d412c8354b2e7098410e596f865a0a0c1d9596da29206cc83a596ba0be06cc8985899b0526262cb4c41709ed65961008eb48b231a4c2c859638ad65a9a45dc69f117565762b2866b2a4550de3539436b24b4c1401b57d1813a00dabe6d7cd324a5f443b5595b8e22011c022835891274f5c449534d84f64d32caad069227606cc8d7595180a2512aca7c5ed0db109a60ba856504d15deea34977aabeb1c6421586932be9605606a813b3029653609d9926b2430efcc9058678d1a619aca1c4d7062a5e04c1280bd017e1b24327869d085a5882c9dc3150d9164e634e87b2b26b117421c592d8d2a171a794c5931e5164a633a84d72e4f11c424f54a7a94e5c9ac93c0d52039648eacc8ba0abeb17b4afa539f844a4e7ac8bd2ef27d564361ed953eafef5fdc9f558e38d32638ac33c5fd30cd642696d858323a95fde9e397f6b20f363400c8d529e5319a479457cb8e760dc28dac69d236a177c11297cab2071b8c3b6542382ae0784a118382b2031a7433b9863329d63961dd8c28b18b00645cd58c18d06127ac53d59918f1624e38a98e72be65a6abe5c4232f95622e38f8bd2a7574eac9fd43a387a60e8ac44c3bd3245616e921906f057a487ac27cc9107a23282c26c26d101d572618a95c92f015fb65b793eb173157de9fd87830c7a57da6d7c677062a36babecc7210f0d5f5e31886c8afab23ecae557818cee5e9c3634885910a144236dc3bf02ea54fc36d9530aef718ac9745763ab223542bacc68b27f51b5617886d4ae6f) (ReplayFast.packedGroup 6 0x1354376887118ca34f46638d1b19de0efc5c44cc7998e0f141db8d94998f2fd41dc8bae98cb335464383c516e52cee26a80710dda1b941aa8c650dca191c59d8cc71b060efc1dd877518e1360e6c18c05078e36c6a168cd49b071b9437686471a7a30ec3ba8240998f1bb46638baf1a7a2dca664ce6d1cf617147384cc79676331c37286470eea2fd2663c3bd16b52cee2ce86e500e21bb41aa934b03f60d5ccad864d0caa191c2d0859f2e22084c59d82af2dfa0ec466382e7013604b401b4cc799aa32941df8b7296775c442cd859d05de0c0c18a8cc719aa333c6fd866533962cea632c59d2696193432a859b0b4201dc02a89e1043a0c0c1734b3bb08a602a246c59d10e237f426a8cc900e21bb43728b3b1dde1234632835726be3556ac38db09a1f0d947374c658b3a31942cd8de50b420884a468d0e891b167432686550c8e0c0c15582af2696123259dc59d0dda34f46aa87fa90e3191c43844d58b3a168415a823d1daa2cec26a822b0b3a0ad46f880710caa1bb432386e50eea0ff41d88dfd28de2fa46c18ed9057a38da6c1c0710dda167437283c5078e343c632835504265bf259dc4d5056a01c437486550dda191c2ce86e5167637c41158d8307de1dd41d88dfd17d23acc1b28ead1b6e1d4c3aa99b92c6a0c5473783c718c93ace7778e97032e5c144fc8e569d5b16745f486ed0caa0ec403886e506ca0de4687954b2b0e27e47378e690336382a59dc59d0b421e1226acb3b0b3a168415a823d09aa3b5273cc9f900e65e126d8ce6f06ca3b1a6c1c59d0b36379432a86ed0b424dfca888d0f18ca0884cb24b3b8c8e16743728b3b04561dd47878dfd0b3a35561df8be8967716742d082b50f0b08f476a44d58ff608ac652429984822d6a038c0711e863adc038864d0caa166c323859d0f0a0a6426a86c31bd237dc6aa838f045639e475682ab2949135614c878506ea1954376859d05de0fac1d58b3b09aa37dc6aa8d8f14331c9434a83cd3041135613184d502de0e64376865507d60eac17786e50c8e1dd403883750c9a166c3608315063652ac232943b16062d044d199df14312cee13184d502de01c432686ed0b36191c2ce86e5071e62e46f486c106361194a1d8b3b16050a663c284d502de01c432686ed0c8e1b946c1826305320e3cc5c8de90d8222bc18d846513c2023a14cc6ed0caa0fac1d5826305de1b94323877509aa05bc1ba859b2bfe3c1c1cc8db11bd6333c6c78d1506060ee414c8c6a9b63191c26a80710c9a1b04457831b295611944f093369b071e1437286470eea01c432686550b3616843618de92a2a333c1ca838f1b62087c68a8d8f05560ee4a528eb28f0b1b9432387751d6e193432a859b0b421aacc1a8395071e087cce48d831bf636c43c282e505560f2ca3598908f0b1b9432387750f0a0c0ca3a4d83b06a0e3cce485a10b360e5410f86e50c8e1dd43c286550dda167478b83eb07563c3c1dc99251b0551d6a3a8f0e9e2f195432382ab312252841e18ed89e033b547808f16aa2b1e1470154a185e262426fdc59b0b3a332466785eb198d135603886e90dca1d4426a99d09b6f37ec6ac822b19a536c63768d3c89ab1bb403886550c8e193436183eb07561b04084831506321b949d988af0dd21d442cd859d33d213d4a8a94a109aa3d0c6db99b31b6202c41208e18a9433adc9bb805b294167a603886470c9a1b043618109063222bc75b859d0b3e1b9422f84f326ee10e4a5059e78a9a536ace8cde91e8567362f58f0caf335e6474d4de9b06a166c2ce862d1bd237dac9ac449088e3cdabccce930b8a3a9294dc6650df25e64a834eb78b3a1684b6a4df194a22c6c11589e08f0b166c2ce8df080e364d4038838f2dba166c2ce87852a3a119c32a86470dca1dd4155929b1d6e3c3aa52cdeb294a345275bc59b1d6d4a6e32a86ed07560fb494d59358f0a01c42cd859d2a3a119c3a7945587e2163a783c59b19aa346c6ca830333a11e16038874f1e0e1e141cb831b2cbd1e16374859d00ae016c58d852b158a1e145724f0780e2189c3a7859d0b42099c11c99351e0e5154a50c59d00ae294458d89e12dc608ac5728ecf1cda140c765545580e2166c2cf86270c9a33d421086470d8e137c133937729413c1e326864700e21b1c26f865529ae0e5cb2f4f0185763ba2760c2670dd2166c2ce86e52a3a5154cee4eb7b39a3b02038c59d0b3618ac13399b50c62022c1cc867308d2117422086ab33b6168411c864d0caa1bb432398250d8e65cc1f883eb075601c4539c24118e22d6c1df8c3a848329cc6ca83c7175d01c675b8e991e0e3c147598ec71e0605640798051048201c42678853095a134471b972b1e0129ce1de83bb17e9286650c829914e567961a880c0b3c711a4c1dc265330d36de2cd859d307631826d8c59b0b3a36dc6d859e18b361684cdf59cda8ea673468d5475a8ea677e1e183bd19dd676e2cd859d04ce676aceec64d0c8e1b1a780ce191e02121478259db88c618c2cecc7b11341529ea53873eb087096c11b4e839d023a0c1498e0caa2b193432386e52a2a610ace7c59d0b420c641868236a8d7166ca358d95339a673aa35c59b253e0f0c4728eb32656080465d8d82870b51ac1c259d78932108228cc59d0b3e146421d4db79b6e36faceac73b2719674e1e1948cb07731bc2f68c649677)) (q (ReplayFast.packedGroup 6 0x118c0658e1f1dfe2504b94826504b63a5476f82bd1d99123676c8e2a81af167c2cd84630842032c72a8e9301ae024c74c8e9481af032c7498e550b36167c231842108f2013406b87c70f8a2074a2d80b51d2a3b6470a8e210d560bf424682431c2538863e6859b08c61674317951d047e098470b8e11007e5eac7488e0909d2388274cc6e90b36167437284d70b063a5e315951d0ea93a56231864d0caa387c4a08eff16ca3c34b944e9388c63a6272ac463056a671c72a8ecd057a3a6476f4e55856a671c2318ed91cfe395401d8e13057a385273fc59b0b3a39fa72ace55056a671c0268ec3057e3b241f68ec5049e3a442c18ece9cab1f342cd859f08c6108415e84d71ca93a4622397b29cab166c23186e90b3a1b94317862b2a3a4ebc1308ed71d5e5eac72a84e90ea910c62cd859d0b3e3a7422f8ed90842383c23c803b0126038c05a87bb0f6e1f0c06b82b50862671c74982bd1d2a39fe35f93ae88631f34427804d1d4a112473f8e9f09d2393ca9a8e6908623a5c0a98253290110c675b8ea50892108cbcc843109f25a7273fc449009a1b94297977d09e63a5cb798e91049a5efcac38e68899b133479f4b398dd2149476385cb96722efa266c44513aa3c7478785cb099933966728cfb077a302a73cc59b0b3e1b9473c84208b97194c32684bd1e3a166c323859d0b3e2f045e185cb094610845d88463090e389c712c5eb0d822f122e5c6530ac225044fc86531d5a156a266c0e9009a166c2ce859f1cfe3c5c7598e6917822f0c4a089f90b96393c08681491c4a118421084792a6a5c1c3e7823f0be2218c75284cd0d5618ba78bc0e91c1e024c24380b5307a1f02787c65329753c3612d82e69e1716749c34f078c9a191c3604eff8092166c2cf808b011201d4041816d1dfe10824eac9d527713bfe0bb8efe9e031ba4326859b0c8e16742318e9926f254746be862a9dff1b9420c84f302ca5d0c0984efd9db23cca777c64d0b36191c2ce862b30761b1a76cc59b0b3e117cceb4ed59e5e12b47924b3996723b5427f85011ce13b5679085091ce93b1e0af95dc93ab27547424eb380ae04642e549d593aa3aa4756c6e51d4315fc2794e998dd260ec1f88d7c9cf311842794e258dca13ca4eacf1d09d23ab47128e8513aa3a8473c89f91d32383a73cce9d1d3e015c02d8e191cd251ec74d49d5822a13a437486530b36191c2ce859f02ca4c1c7598421094660cc73c89f902fe323cacc83ed2b1a650c31596e1157203544ea4eb382ca13a403c8457083227e42ba95dd1e723acc70e8f23034e3c0a759cf3f1c56069c7848f051cde121c25685031b2d38962cd859f08be108424c8eb31e7638940d38f0a9d6716047544e99834e3a62756c56b1d0b194c2ad4e6d895e12cc78f4e37aa3a35f270cc6e91bfb015c02d852a9bf70da44d84de982264f5259dc0551675172e2d0859f00865f42169c25705a6172a6f2c09501da02ca6dbc7e90f965eaa6cac2512e89360e16b94e69aab121c05d4017aca2171400b842e9a1f099c3a799b49a131bb437283572bfd21c637e86fb18bd12363268647339e1234ce386c2891b123432388af2836096ccda448d8dd21b9475b848c8f0b1ba437296e90ea517be2f685eb0c5912362f7875280e301c477e8d09091a0d842ce85a110e21e1266ac6b127861782438c48d079601c44388f430c9a19542cd859d0bde0b941868cd50c553426687848d079616742d08d09047a3c0464a4d0980e212341e586e90c9a195432386e505ca17bc3a986c31a1112362468d551b2a1ba437280710ea61d542348a510b36352432a86ed0c8e16743ba83fd1ab605b46db8d830c5d36de32686470d8e041cb2f4d959aaa166c2468d4900e2193432a86ed0c8e1b943ba8d5b1a121b0c36399b51b07098415583551856674c6704d55891a343e5278a5100e21ba4376859b0b421b9468787530eaa33541328627062a0c6c047821d02d20d547588ce09a1f1b9432387751ab6166c03886ed0b423c3c6848315063230ac10e83c306aa3382684c59d1a9e166c6a499bb1ab13356374859b0b3a1b94cdb875298cb16742d0825704712cee02285a10b3e028c08a8036942f197c3328dea90e301c437486470dca17a445787531bd117be2ce85a109ab096c11c448d89aa123459d8eff10e217bc3768655076201c47778a1706f21ba42ce85a10dca34f411e8cd30eaa3b1cb1a8d0e942f01c450b86ed1a7a321a50bc6ed1dde1674372835506ae4d2c6aa45ef80e21bb43728cd51cde17bcac383568bdf31946438d831db217bc07380ed1c6e581c70c45ef80e23bbc6328c8719aa39bc6c18ed9049e346c2cd8d090cca1be467785ef103262f417b45ef80e23bbc6438d831db2093cac38e5902a6285c509859b106a1f342f7948107123c342208737330e0494044810d027d360e2cd8d0900e20fbc18699b9339a34522f7ca131a1217bca404cd598ca01c477786ed0b3616742d086e5009e0d940a68ec7047208f41709349269608fc12d8e371db20d5478680e714263424ce485ef27313196038859d0b420ccc6328ec7047208f4170934b011238dc758877b1cde06fc9838e8498cb01c477783330b3616841b28e6f18ca04fc044815d043e5bea632c33300e23bbc2cd859d0b42167c08996fb2dba087c786808d0b8a10e47814b3b9676) (q (ReplayFast.packedGroup 6 0x17c43e38b69015a05442d0859b267e13a47588cc9824e31963e597508f8f3c742f884e90b42166c99f87c702023b645b48461015a012472f80f318ca015c0b18519287e023c72e8e57047e014c22281571df131960568f1d0be213a476c8e5f01e616842cd933f1ca22da47258cc91d62395c632824b1ca60d94a114cc9815a3c742f884e92b2606cc7164b699e3a17c427480ad16d239840cf8e5896d302b40cc81971e112cee78e85f109d2393405649d581f6360a3dbc1832eb51dee75b8cc48dd3060437447579e163c72374c1112e0d19569c38f1e8be317c40568655033a39a232ace4f1c5517c671b8f1d08be17c42cd86e90b3a1b9474b8f1d08be166c2cf84d7084117c62cd859f1e3a38dc22f842109b202b472081590b36167c78e8e3708be108423c86e509e6393c374859d0b4217c470f865504723adc11f87571cea39b43bd96e3271e383cb728e8116762da23bdc6e50caa16742d0823901121dec27946558be21b9478e8e3708be13cc2cd859f0842393c05686e90f6e385432a8e7500aa032c3ab8e2126ee0e441a547b7adda02b47278e1f1c8205642cd859f1e3a38dc22f842108f21b9427980490b3a168401d95872dc64e3c7078cc50f564ca4a2d8289016a5dd404880950f6e4f54096811504423a0a3dbc59b0b4201dc02a821d13a917c67208e4f0b3616746328e8b00ae016c70c8953129e251c66487b70a0617c472d8e1c9d1731943728f1d1c6e117c279859b0b3e108472780490dd23a2c72d8e7532261d5a72dcc65015a39040ac859b0b3e3c7471b845f084211e437284f31c9e167401d80eb2b0e5b8c9c78e0f198a1eac994945b051202d4bba99e1012a275459d8e5b1d1939b67368ee49d17166c2d0823f1e3205dc10f4e818076166c994948105120a4c3dd93692eb63a0273ace271cdb135cac14b698076166ca4093290f760a24149977526d238c232ac6550c9a0bbc173859b0b3a389c7038e13057a2da45b585eb09ae2db2720c6e509e602b473a8e41036639b273ac6e509e602b459d8e751d153a3e13394289ceb06ac736d5871ce939a60cd8f089c6f38dc0564e679e5a066472f4e5b8b3a3a2c7408e67007e093402785dd09f2140c9c78e869bd3015c6f44e5588a2132ca2185349c9f3c740568ed91c6f076c2c74e2583c25e9417b4e219c0e382c59d8d0a9c3f03c40758e149c1f64d479084551e4d342e0d58e0c93ab2754b728e471c8238c47038e2f1c7211540ac824d01d6340628185dc998b014c0288eca9673121cbba49d5807e00ec708481d81e6522a3e3c03d007e39423dbcf372e1e3c9a3cbce7b089239c22e5cb9100322e8a06bc59d1a02172c2f785fd1a1502b605680d71d5110c6133937681af3c7406b87b7086239242c28eff0c9a194c02a80f90f2e5d34780809b2e56331406c830329b6193432a8efd0f8e18b4b7083ed2dde0b923e3d9c11e851e5e32386e50ca6166c2cf84a30f2e24623dbcf1d01ae10c437284f31db239243cbcb3b1e7e38ac0c88e8e8863160c2748e790ca6191c21845cb8b3a5b9c68040d79e3a035c2e58e4908be1b94279859b0b3e108459d93088b97160c06bc6530c8e035c2748e790863128cb038e4881af1934323843108c6035a218c6530b36191c2ce859f0842161425187970f6e18acac196071c8d02b678e89d5015a172c21845fb8cba5a022e5cf1d091a172c2ce93871cda3b542cd87970bf61ede374859b0b3a38dccf347978c8e193478086c08b9716749c384630b961e5c78395828f2f1ba4a6045fb8c56560c2e5cf31095a3c9a29bc93312c2006449544cd8cd20ef4a5b448d8b023a12218c59d270e1ba42cd859f1d3612b42598e9d1d46117c76c84211c1e11e401d80e32eea1eec3e69463086213a474f84472b0e39a429585032f7e053c5e7823f0a6e17ec39b99871d4910c632986e51c9e13cca9a8e692e6a1582056c9d51e3a02b42188f0b1d3510c678e859b0b3a167c218845f08423c2c26b8e9917862f04cf385ef1e4d10c678e859d270e166c78e843108c60124374859d128212343188ec1299a3c74231859b0b3a18bc4a0859f0842194cb5f9428891b032c326865504ca096c76e8ecb05ce0af45b244319e163c9c326859b0c8e16745e18e251781035e36094db2dd502b64ea8f1d099a10c406b8f330b36167c22f842108f21234bba87bb0f6e1f343e19609015a172c3cb881d0f8e0fbc77447c79db6396c7788d092f563ad23cbc6e90c9a0f2c1ef879100e1172e246859b0b3e117c21084792eea1edc3e196090dd219342e583cb07be01c42c087968b9702b42e587c7103b0fc41f68eda8f8f3b5c1f78ef08b9713a4056848d0b36167c22f842108f25dd43dd80e30076108c02487c7289e172a3e3c04d047e3a4477083ef1e2502b6246859b0b3e117c21084792eea1edc3e19609056a1eec3e6945b01c600ec02680cb0b3a168415e80ad1da608dc12c8255047e3bec75f8e912f563cdc2748e62815b108c372844904a21eac056811f0b0613ca056ced9009216742d0881d0f8e015c0568113047a394a3e3c7c709d2172e22f96e30b02172a40ec14704521f1c274858116711f1e2ce85a11ca6392c11b8259029a395a3e2c149280d035e23180d701c6039c3e28ed91cfe385206bc59b0b3e118c210847901ae1eecbba8e990f8b) (ReplayFast.packedGroup 6 0x17a4bb64b698cbe1dba59dc7c726792ade0e381bf222527e681a81c3201127be0228047216e467c19f91ac903b011402487ef8e2213da3e3c04500921b8c27b47b7a2da40c488647a58e0254e23cbc29712e11e1652e867914d91dee517867914911d5e5248a0f06f22cba296c4390a591c1e581856d15451ba618198628dcb0114024853d09e119e638386788d8b15c42b98a9e8cab115c3d245f18d5a114c9cc44eb89d61bba2d0d8c517e1146619e90e283d307a45d782d38dc608b62bb94d483d307a43818baa824f17f434586650e2a049ca0e41e983d21c345d28709175a199438a871116ee1bc45d0869731a215cc47d9749114a0f0c5a498112b922d8425e84d707be03545cf846d10f107a63848bad0e1a2e943888b7717525f8c1ee8b8a824f23ecba48d87114a5a5a06bd417175102b605692b5095a4ac2056c4b3095e4aba04dc025026101ae004840d0dca13ba034c0eb01ca01a4b7c8e0700d6382cbdd8d0a80d703ac03480ad2df2035c71380e51c0e0b4c70981271c3a171404d80552e1601aa04dc0090b3616740238ae90b4a3842035c0eb00d202b40728e072df238340d78e1b05ae5312034c0ad01e6038428c881d00aa026c1698f051d9a01a40358e891c1e06bc788406b8b42166c99f8ebb13f2397cb8482892f5d01a607985190b4202b42cd933f1d7620741698ecd03d20154021809b27aa0434034806b01c21fbc3fa87cf0caa39cc11685f106ca3c441f58ef48cab3c140218eb31bd2393472f833f024117c603580e106d208b228cc0e51c925eec9dc41278b3a167c36b40d788ce39fa056c0f11dd1002605689ef02a200f406b8f1d0be213a473c847900123b6470f8e23024e1d5c32a87e90fd6146470a8d951c3919560568f1d0be213a40048ed91c46035c70f89ef02a20782093c0ad1e3a17c427480091db2388c06b8e1f13de054432a86c52ea202b478e85f109d2388c06b8e1f13de054473c84790f9614640938e1706660cf4b6e8e108d8b02b478e85f109d2002476c8e2301ae387c4f781511cf211e471385192ea119562f880091a1e3d0a28cd45b0f9666f405a400981ae3c742f884e91cf2194c32384a30f2e1e1436280091e623b9428c824f1df5002636280d70caa002412982511dad195678e859d08a6112432a40098dd21e5c4f7800901591ba63c287970c8e3c742f884e91cf2194c25180ad13de054401e80d708f22cec73381991d66114c77196df1cee0944268804f28811b1632380d70f0a1e5c78e85f109d239e432984a3015a27bc0a8803d08f216743e387b70a32114c362853d03324e3cb6f877b288914664f780ad1e7a14640cc8053088a1ba23dbc0d70b3a168411f82392dd91ba605689ef02a21ba43e28e8d1d6639ea362c7b70c9a191c06b87850d8a560a28ccf1d0be211840568f272dae146471547c78f6e17c4326864701ae1e143628f1d09d202b473395831e611ede2a685f08f0b17c478e87850e9e676a3c2c7970c8e3c742f884e91cf2194c25180ad13de054401e84610b36167455b862b338a18bc29f8785047e09849c78cc50f6e1f1c59d81992f0a3bdc75e8ed11e460a2419e844528951f1e05689ef02a2078400487e9088a1f2c3e347b793de3c742f884e9015a399c77a8ebb1b6e1eda55bc0d733b91f1e4f780ad1e463ae477981992f551ede3cb80ad13de054478e85f109d2399c0f0479781ae02b407980f11dbd035e78e85f109d239e423080490ca6191c3e384a3021239fc06b8e630eae39743cb8253048e395c9b58e528f2f02b406b8f1d0be213a43cb8e5702ae1f1c70480eb007611843238e790ca6128c73f8e6316d2014c55b4797815a1f1c78e85f109d2035c70480eb007611843238e790ca6128c73f8e6302122da423c80492b2650fc71680570096016cbba8e4b1cba1eec0a5963081af3c742f884610c8e13a473c86530f8e128c73f80ad0dda1b943cb80eb01ca389c70395931a120d6470b8e11067a135c2a680d68f2f2da43cb80ad02a24e0a3cbcf1d0f8e16747188d830f2e4e1c70e47979c62360c63280ad02a23c742f884610c8e13a473c86530f8e128c73f8b6908f201243db9775016a0244003800d2e0e38dc0db879700ae14649ea81191d0d1e5e2ce93870f2d38de2f88f1d0b3a38dc9c397bb1d0d38de71c96d71c8538c678e85f108c2191c2748e790ca61f1c2518e7f16d211e40568e270f6e5dd474697bb1c8d38ae7a081b71cf5360e02980ad02a200f43238f1d0be213a473c86530f8e128c0848b6908f21184024844918ca1f143d597070f96003409380b50666382caff80571c2250fcbd58e1698cb191c78e85f109d239e432987c709460424230804904a609341238c651c2e4dac7094c659e3a17c4230864709d239e432987c7094639fc5b48479015a5dd4b24828933c23c641698e308f6f03acb2195e10f6d27be78e85f109d239923e3c1010b42166c99f8f1d1db22da42f8846109d202b402486ed0dca0d6c3e38d832b2650fc40e805700b638ac6328e711c5e39ac73784ad067e27ba632c0ad02a23194a9a4e2b815a38fc0d98e729c431114a134e198892509a707c2d701b1360e78e85f10f8e2da405681510b42166c99f84e91d62049c3e8883902023b646c1806b01e6207477a809b05a60e0c766836101b20b5c7884d839e3a)))) (q (q (ReplayFast.packedGroup 6 0x24be33987fd118209b448dc69906822d0c524968d14d919be37a80470cde477c2d2873e91830d04b518043008e230c4cd47fd80e20d0468489d88a330ce428c47b187721332383c043008e09ecb6244cd87aa2faa1a0d4bd0e1a1c0c3d88341008a012427886e50a5e1ff447284cd25de1c1a3fec07f0d560204381870d0c6a1c4437880450086011c2f099150ffa63bc0d381a51bd227da3fec045009213c449a8a7d28111ec61a0807d00f601fc04087b1297a1bc438887030e1a64542b286e5124224f44a2894b12ba15b409347b191ca4bbc0228049295652f438684f10dca14bc266870795b24dd455a44cd91ca4bbc475888106821df403e807b00fe020438a98e72d361c1a1a0c4cd06821b94569434180e213344e783410ebe52f43868aaf15da1ec4236937513263ca447d44cd9b2a1334460834100e21ff44d3896d138a0804038896d1a16246a3fec8c1099a24bc4c389710ffa52a447292ef27d625ca497c4cd125e382494f88e525de4fac517492f80fa01ec03f8081335a09b434c83410ebe01f403d807f010252a49e688ed114a24bc058848125fa2482497d4a911ca4bbc9f588ed100a0d04136866b053a08044f144cd918201c46ca8b43099a2a444b644cd91820d046ca8b430cd61a64266898714ba09b41de8e0c899b2d0c26686f9295e25e41e3892e92f31be4a5794a911ca4bbc9f58a1a9183010c02388c2868301c4021804706822b2470993ef137227a44bc8a5307aa2302529cd951506199403889b90086011cbf088c19182294a70ac69d31e1384e5648341008e2a34501899326161a0c57686651c2601c44e783db1475384e03889cf2fc2298c708c27b2e052b261a084cd15912fae1388bea899b0114021804711860d4c266897295930d04022804714760d4c266c38f15910d060388047068213344e78a8d26162bb437c94af1686298a706c3d5273513366ca807116861334548c9c5136626bc37c8a58899b36541448a910999382e1de939a9523012426d44cd9506133452943418cda01c470887210682273c50183db0d321becc7c4341a95601c402380491c162a44706929f06420de41e188eb11ca208c44092ef068265f49f582010bd25db44e24a91a7de2a42708d4ab1476383494f88e525de01c49f78a911372383e38a98e29c1b19b4038807d00f601fc04089a7140e27a434c8a99335a5d22705c6f30df6281a704cd9513ed2ba63388ae89bd33d947af4b43808a011c580c71126352ba6023804916852b2638880450086011c5648019263625dc4618a629593010c023862d1186265a53ec043009224d42be84a094ef266c33c898694b31c84c444a25808e012433d85c0931b1a2c35847a5808e01243d2498380922bec2dc8b228f8b013c3e2497d871e1bac6be47078e0e2b224b1c72b0c261d42038d4ab00e1245638195408ffb0f1448a46e987762572337c043008e01248f38fb9052648ca038c6e9297a01c4574870d1a122bec100871114ee258c058807d0086011c03f83990eae3e62038c6e914ee19bca5e86f10e2229f43fe897d11ca4bbc38686e500e125f694f876b077a2792038c07105121d7c4be869708da4dd452c8ac904de51449e6497d944a01c23fed4bd0dce34f23e3cafb0bfa2c8a3d8d37511ee239c47d8891297a1bc4a74856530c60bbc3fe89568dd334240388a7d0e2a0114010804901021ba435087b11b2a266c4c386f312fa13c43e386e50a5e260c21b93752bea2c049f4898c8dd338240388a7d0e2a1ba44c989870bfa2c044be86e526ea260a53ec045009229f4579870d09ed29f653e8d09165d29f653b86670b4611e403886f914fa1ec44cb86e515b21c7c022802112322ad438886970ada666c5034a7d8dca2b643e38a7700e2008403f80810c5a18d455a843708da1304988953d161929de0228043009229dc53e8a9094ef01c453b8de91506382638694bc9bd31df403e807b008a010c01c8021008e012403f8081261613c425093ef0dca12f42be863515da2b2421b87071fe2642497490f9257e4b3c0a880eb0c125ce253bc0450086012453b8a7d89e212842be940894ef01c438a8de90a5e14f453b88d711ca5a6c54687b12d4625e454a929f103a27a253bca7d00e24bbc9ba8a769bd3011402484f09b6f0de419083409b07013ca2f4b3b808601247f992c1090a4b72580c6f5008a012447c88810e7a14bc2784ae98e221c245074a2594aa00645124ac38be62ba254cc56b28111fbe379833f067a529a038c045008e01fc0408b3b29562cdc0388b2b1a1e1fbc54c930b160218d437a8ac327922cfca5e8711142a43ec900833f067a57f4a5447efa85a1fba561cb3b2956360c59b47ef967601140248ac30fde28526c1c71b149d343e03e807b008e012403f80810bd217f4bb68b0295872cec0388b2b29562cdc59f86f3008e0124687991511d62204561976d0bd265f45274ac3966e2cfc3798b2b1a1e645447688910cc22c04c338ac29a1f11e45958b3700f60114021804900fe020427b870d160218d456184e10bfa130495b84891fc901c659d86a100e2343c6c18a989a1f2cec6ca8d0f1601365602380490e1a19c42e04d83a5fe4d72687cb3b1a122cfccec8045009213dc3888a15040225a4685c043008e15940588f9e9a130114024870909ed331637184f498cb) (q (ReplayFast.packedGroup 6 0x1ece3d980390ffa3424591866b04025f8453180d50682006c03d807101b20f8c021804920ee12147a847fd807201ec040847909c2006c03880d92f051ece03d8081007211e4270801b00e2036402384c10f66035481d47b3808a43c4100833f25191b960228043008e3da419f8f9c86830d0401c8b2b04021ecc47588811a120d0459f86fb0682011402494ab0dca13c459b8ae30a5e343c38c873c8f670d0401c8b2b1a122cfc10086fb31de25a23ccc6fb32291e5e32f98c88de3197c201c3cd2fc1080603889a70682285403d801b003e01fc06c89ed090208dc4fe80d513c608ac82741fd8aee5aea01cd4ab0086011c4618d0900e201f400e801f00fe00e45038997165e0f0c11a8399148636545798201027e446201cd4bd0086011c46183410f2e00e44d08d0906822cfc1e1807113be01f403d801f008e01fc0408235149e0e641bc91e5241e08041158b0315d22c6201cc043008e230c3cb86f10dc6342403e807f2b8a0e6401c8a6d12ee286c1e1837924d100e6038801f0086011c4618f6f079601f400e813f00fe08d46848039149226bcc6589728073006c038807b01b234241bc871b0072266c4b683b932d6483c82f89ef057a0fbc918403986461d841e58045008600e40238049076a32ec88c8fb724c64354776920f20be44c441f81fd052623440288093021e48c4201879907de1f24b2391ac8f2f1bc43718d09068201c450a8a0f134e25c4ae2866d04da278cb9b89e48f0b3ed414b91e28ef701c400f807f046a6192374c519158519e637e95bc8cdf08ac2c840ad815a420484184ab20fd14662fe85ed160d1206038801f00420204351872f28d215e421b87b28683120428c96af06821ba450386812e0609ec533866f076e2572337c7fd09021464b5783410d025c0c13d8a6707aa19e457988c10c5a1974328826b30c60bbc3748a070d3225e446687130e3a2104abc8b0c8a330d0428c94ab132d14663fe88c10dd219bc3bd84810a32080449a477b94060bc44b8466f91821ba403d807100fe0c7402180470cde25c4383d1e31f6a0a5c923466f80f62304038807f063a011402391e321a60cfc923451980f601c403f831d0cf2011c576898713ee0bc48f1892f248d0d0637484810cf223043fe807100fa01ec021804700fe1cdc28c839906820c743378aed130e27dc17883792462477c14b8fa68cdf23043fe86f50cde1c1c17897e712e11c1e03f807d0e6e0e6402180471406264c100837923ca0a547cc466f80f62304038807f063a1ff49f588f9110201f439b839907b61c544e38a0313260de433743418a3200643fe83db0dd212041a0868130c65c0c177827b0e0e271c3c24519890214643bd86811c211dee24083410ffa1a64374871500fe230404086790e6e18d4407807b00e20c7448d87970ef524be0228043052e0cfc7b047978086011c37a865d0bfa4784aca8fb3248a0ce43cb491b918228ea407c8c114760bbcc3187fd05e225ca28cc07f1182020424086790e6e18d438a86e90ffa0d0402280470e0e146417782f130c629dc4bb89710dea17f41ea89792fbe0ce419d90c68e0f1c5446087fd14c6280c4bc83b712ad146624086790e2a1ba43fe83410a321e144fb8979076e252a28cc07f1182020424086790e6e18d438a87fd0d32011437a865d0bfa271c358959507aa23244f288650a3216a2374c48111821ff434c8341008a011cb158b4306a60dd437487150e0e28ec3bd89730dea19742fe82f12b291c1e46087fd06820f6c00c8a6312ee637c3c246e989022d0cb1594910ffa1a644cb8a4314ce1ba4c82448186820114023893d0682283c4078481118201c403d804700fe1c1c18e91e28e0f0d043838b2f0dee230459187fd008e01245298afb0cfa29742de4707890201140238707125e4322383c34100f62304038807f12360c743d28afb0dfa2c8c32e880f09021ff434c8043008e292439093eb12f223ec53688a511221c1c2d786b31f36121454a492f923612043fe8341008e0cec4a283eb14920f6c8f9491b901e120402391e2901f0d044608b23101e1ff2240c34111822c8c3fe8481101f0bbc17889e88903246c1a08045008e524c1a088c11646246c240899b0f4a2bec32e80450092260c462898d0b4a43a419f92828903246c1a088c116461ff434c875f00e201ec021804900fe0a24136866304020c7457d924d1f6a3b9c38089c5144a231c54a8481101d246e1a088c116461ff434c80450086011c0248b2f0e2a24bc8698fb5145e618c4cd826d052e246c50786f7067a0804aca8c6515f5246e48d87fc925f0d044608b230ffa29f457d892f138d29f603d88c100e201fc18e834116461ff402380490cfa55142e085bd141e1bc452ec5e92fca2922529c6f706825f9c5244a2f86822304591866313d3618c4cd49c5808e0124c5285bf0cb6605a4c1c3410ffa645c524492f87b62922460c92f1182010c4c189c505263f2a4e2c8c1125e24d649a89838086011c7954945808a011c8f5833f21b124beb518341008a011c4978a0f127b1c441a9931b14920e3c5368019165d24be1a0892f11820ccccd7492f8ffa230413686ab068224bcb51893d13062bec5748945162525e61919604928b0d045978715141e1a64524875707b60c84c0f493d86825a8c4978a0f1182080449ac04723dd) (ReplayFast.packedGroup 6 0x39c12787370d56561c6539149029a0e2441b881b05fa0bfc15e828924425e1c9b48a5d9f960a4c8f74a55b09e0f6c1ea8d2894a716449e391bc949f08ecaae825b0eb129262a18584919f164c37e8321119d290e9d585e08eeb5c4c3ba47a9803611943d44a3ba93e072c0dc9116945f053c28184ad1ca928961e78dcc943703ec7004a15862a640246cc69511b1283e334981892e704544b9496980a625a2503c3d92b69280e0298e9093fb1d74c2649f78aea36e24f7c03f32a127b632e986693d319dca0540d38982034a204c64f0811279637d98ee93c71bcc6f649df879a372a4bcc6f512f1007e0a4801e8eaf04443ab49d9864e01c24e9c3e5286d273e3458cb893971c44aa5435b8e220d6a4e2c57b2ee126e60b381690eb126ce18a97fe874319d41d049af8e222fea054c0a926c9269e183993293431a24a56499b8e22604a4cbc4f92c5d0d5e388835690531d7441449938dea59824c3c6f52cf9260e38a97de92f31c54bfd47db829e1f6a4bbc0412e71048600d846904ca515a00fc10f0241001e242800b0f7602d40038011003d25ce0b293072b3205fa4b8c7112e4525b615197ae92d303cc710495d92ba46fc8ea81d1207125764ae92ab0372427a4aec1bd037641f24abc3c707862e2231dc8e726060c8cb32863b073d252e39695d6928b580ca74493d877e2bd21d1c175074524d68b1909b03664742497d163037e426a48dc733310d2336c7394b92c21230629f823691331a84a0d830d0c96535a43ac13b103b10ac8aa47c780b6015c3e3480f88e250023fec56529d11fbe02d80570a7e1f1e396852a8f6705640ab8740898711b426180cd096d1e9638a968f31a11dee8aa84ad22b51d5e0c58db486b31c441ac46e98a2e558a372c161027e050c290965c8d0f11142288fd68cf3185c9f345ff852a063c6f245bf80364cda17cc01b2da10816121804f029e115410282f8817703ac0ce80ba8b7b3efc7f9873b1fd1169632e865f1a8d104620084430821146601d80ef0f5912c6bb784f0894b03ac0798fe6892b1cb4a424481864e5aaa1b6c087010a18ca1aac5c710ea12d21a0c55d2a9213ca11bc70309e508062b6989283ab2204416871b06f265f41b685e930c1034e236868d0969033e15f82bd244502b682d904d057641e2040c54d00360274381978701fe583434181db02e613cc277811502ca103420c8415092a107cb57817f0262002413d959926da5a249bf950b064e0e3c1aa958f0d0e0f2c1f787130e5607ec1098759164a17a404080ad16822c0c58d8ac515ca602c44e86d8815b075451381d50fca2a7a040c9e113861f944d8407f860656fc17193912f4d01f619083790cf101ee87281951f9501c6388835480931c44195835a808f5a24b06404585020b92021c6710c3a5ef201cc01b00ae5182010c6150d81007e02084850896506200ec89927ae4bc200dc81d015a0d041008d0900e201140238021003a4e8401c801f00f6006c4ec89b91396197c02189d30e2e43ec3f79200803f011c02485bf2fd616f200dc039003e01fc0388341003a4e8411b807d003500e61a0801d274200e400f804900fe020431786330bfe5fe4322982a80fb4ab4160922e80f70d0400e93a1004202b401c86e900f6010c58685eb15e5010e00e8043068101ee54485eb1505006e038801b00f603641008045008e40f4801833f20e50076056801b00f601c406c80391a1201f4023807f010252ac1cc801d019e2af454a8b2f0eae035498587c70c6a419a067c01d00fe01f41a094ab0732033c1f1801b00f601c406c820101a62954a978a6681a7008432f801d019e100c100401d80fe01f41a094ab073208040678321003a04fc1f183cb0042006c03d807101b234244ec89d32cf226cc32f8379077254c483481bf2275033e1a083e3004208046848071149226bc3cb8a1a804300e406780211475033e01c80cf0b4a2bb41a085e90ef6146431680ad151a010e02180492ff2191432784a4804301c401c89cf0682033c2f4877b160e08ac3928d091646169457686650eba007c00d801d00422ac410083cb07c6298c13884b12b99033e01c8d09164616945768665015a2a3400f801b003a00845588071139e0d0403f8081090210e43178b07019e5a2456940cf84021bec056801b00f601c406c80450086011c36c842b115a3f74876908d23ea239c19f80d3019e5fa43b845a5815a00e45468047261502b60568039155e01ec040847909c20d0403f8481155216943728ab50c6617cc59d46e580720d0424085ff003e0124394982b0c8a53ca2ffc047009201fc04087a50cfa18cc2de45a5815a2aa401c8aaf00f6020423c84e100fe18bc55185eb167502b603d8081007211e427080710086011c03f80ad139e13042d2831d336225b22d2c071007202b44e784c10d1a34244ec866b08da01ec040847909c20d04100801f008e01fc2ff856b0f661b944768877112212d435784230bd216946838237139617148ed47b380924ae2372c66b0df61dac3b484890dc916960388047009217a42d2987c8bff01c401c80ad139e130403d808108f213841a0802128d210e42ff99a125b517fe038801b00f6036484a40ad86821ff43d983cb01aa15dc03d8081007211e42708341003601c406c8043004201242ff8439015a12147ac84ab1ea5))) (q (ReplayFast.packedGroup 6 0x6092574ca87154e11b42ed831508062c2c37989c901aa01045748b170e2a15cc1ef8879097a5e04c1286c9085a193c2b0950f21092ba6543866b154e32b45838afb279e1da22edc40316162ba4582865f13922a9c06a8b130bb62a1c5818b19a98a00ec020908509323d6a2edcaa701aa1a6c01d804108da122c43385db096e15bca678acc96072a9c4e4869b160a100c585804115d22c4c2fd8ae70cfa2c0a589caa7097a13045898a8695d32c1432f89c9154e2c5c354871515d223ec4528aed15ce2c6432f8aa715d223ec4528aed15ce22441ef857301aa1a6c43c86af08d617a4409874d0ff663244fd4b19954e1304486c9a9150d100e4e48aa7121a2c1432f8403097a13045438b13162e2ba447d88a515da26a45734b138d062c0e4e48aa701aa6274b4485772de22b342b7909e88072c1432f8aa713921a6c2018ae715da227c43292ef11921abc2f48ae91f262c5a201cb050cbe2a9c4e4869b080617a435788c525de28d458b8ae98ae60f7cbac4a358e5208b2201c67d160a197c4e48aa701aa1d344fd8a3508060f643fd8ae907c64c8483e92a12d8253f2574c9c907b22a9c06a804100122c5c35485730e424db42358878921b2434574866500862b9a574c90d007e01040218b0315d12c3601d804121a12c1e5838a8696072a9c4868677062a010c5738aed114e21bc581862915f660943278b07150e128c05f965f03c6205a583c56512a12bee01d8041097a135c57d4b0380760104364992f097a2bee9ad8a8680870c54021861d042a1b242918a8915e70e5c3ac4aed807e010437c85ae95d34a6c5734ae3807600fcc8f4ad9877e2542569c24306ca2b2619d96548037006cbee4ac38036625a55ec01b26392ad600d99a68d97006c3654aaf803636ba0bbc01b02ed10d600d84348f47006c3d14aa98036601a551c01b26852a5600d93d29523006cc074a8d80366022544c01b28cd2a0e00d944e94fb006cbcf4a6d80365e72533c01b2665298e00d96a892ef006cb3948f5803653e245fc01b2a3d20e600d93249033006c99748178036531a3c2c01b28f916e600d94568a47006c47a4519803650ea239c01b263d0e1600d93ca86a3006c23942ff80364f5205cc01b26a900de00d8036811f006c04740b7829e3402040c71107de0fb4040956713960d4c3758329065656343a9816d04c2189c30e99730cee02dc1a8817e816f006c03980ff30be59c2040c3ed07de05cc08a8165299202e40bf959907c60e9c03880b701020e1436481e50036076ccd48ac5144e26fcca58a9e816f045405c817f2b320fb41d3807107c60fbc1998081016d0bf61158a52816f5874a3794c91d8e059439b83850d9202dc02982fd05fe1114256900b20a23d2c82085b9048a0e2441c851885ff014c39b8edf246e44ac9038faf20b21d24122814d06ca00ec0719257088e4e3217ec6ab05fa148c3c282ff01ce03b47aa47858486093c90942ff8d561e147de92671dea00ec14a874905fe49cc40c84472f7d1e1600d861d0e6e1aac0a68389106e206c17f828932e6009c0f299a88a4744cc7bc91411ce6093c01d80ed052a1d2417f91591406206217ec0530e6e03d422284ad05fa205c291900d1e8a38bc3c2874902b6405240bc243049e410a291c5b900a61cdc3c28e071e923d343a483651eae140c291478580760a5445f45b9829e05348318e350e910bf6807905f1e9e4114127814d0076516205bd61d293a53241c286c90c4e10f4a378ec70e6e1aac17e85b90f0a03d405b8f03227e3f0c90d92650e92013c01d8365029a50349434785a50a16e4843915101ce1e121c2c165022a160c1c287588f0b3f549368295029a56c417f43858036187408386b93352298c0139972816f527439b86ab097a03d43648627087a0e1405b8f7722420af48a981a718f102de2dc804d01ea02dc70e8fbb1f4a1d240a68365057a1a1c4d69398816f0a5405b45b98486093c90840b7812600ec02680f505fe206440b945b016e5cbc25f80092f7e22fc3a4814d24dd0e1682590611ea6404c1218365052a0e1217ed49d29923b1c3c286c90b72189c17e843d01d2415a3c2c01b29923b1c0b28583020e16043ac99a92e96494c3628ae52252140492845b98d92493c313843c85fb527439b84bd0d92189c21e8edd246a48148948fad0e9209140288365029a00eca06925081730fb41f7801b014600b404e8a670ce219dc2dc8c7f2b1a160c38887530c2600bca64976502ca008ccd480e10c5208e427486472d660244763867306660bf405c897714da29dc795878494ef30bc62683bf169925de96c915d24ea4ae47f39259029a093c244897694db1114256901d20d2417481f8f5b209e053414a89ee81734b349598fdf24aa47dc91392c5090a069c14a80b88b7316e4cb9875894cf00b408a8a6314da16e453387588b7313a42c185b932e61b22536cc7f1af9298e157827d04f605fa17ed24714c649a4127873706661aac53695872ec245247e5814d01da0e2441b881b05fa0bfc15a829328de47bc83a82bd2c3a4882536d269049e1cdc38883330d564394ab3835302a61bac19483890ea620dc130861d1036087414482ff2ec203b47e54a63803649a49238711066619d4bca907514c6559c4e583530dd60ca4195817f30be1d4c011809d2ce2299e30e997294c7) (q (ReplayFast.packedGroup 6 0x108c2158ac70a861412031c1a90d221c74030803b00820d9c215856d26ea23ec43688772862171c2f480630a9a0adc50f866b08da123c069848b0aca12f42354063835201841b3842b0d221c749ba88fb2862171c2f488f91106208c43b856d000a018c069803f007a153415b875906ea0e3c4f386fb121d018e03380650c1a21fc446813b00c6019c29d850e85fb0f6c17e43678a9a0d9c348871d0eba199c1c78759145217a430e8ad10cbe5adc47d94311122171ca5a86af138212a4acc990b30de295c13789808ccf0d9c348871d13e219bc3338ad08cdf1bec48580430c3a19c45148981115e19b41e1990d1381199e1b389f12d6e23dc47389e5128517ee38086910eaa1d441ca83970c4617ea1b3c5430f8e150c39695a929a61c043aa83750ea217a41b38623072e0e5434885fb811e22fc2fd8041001200ec01e94330ad616340818f712702544a2fdc65f11f6224435784bd0b1d0d9e01f803d1472280437d8321068a207c977959080c300140d48af100c22b5c1b385fb16690d9ea168b2d0eba1654a7197cf0f262acc52089d10c5a0f2c1f1822b0cbe299413895b306cd17ee56b942d165a1c74a828a8f0cd619bc43392ef31a22aca1b3d689151d01860028af103522acc03089a9151d0186349942d165a1d742ca866b08da0184435886710da4e949ec88ed0db217a44ad995d140a1d342fd899480c319ac1b34005800a0184333942d165a2bb4453886f0cdf2acc1b3cb0d0aca256a030c0050cce11e42d181a900c22bb4453886f06ce153438184ef0caa141454e8b0d0aca250a282c72d0ed90d9e3338aed114e21bc44f889b035200ec020836708da2c34b5086d9091615942f484bd0a9a11ae3ac858f07e21b244aa43679446199c57688a703520d9c437889f25de00ec0208ac10d221414235848f0b57159449d45058ab615ac99a44038ae24cd21b3c66715da227c44d86f9007e4d143948367144626f4b8694b115590d9e36c85e91f250186333942d007e010452380610dfa28341c795a90a9a1d6456e85e90b56227c44d83478db22aea030c54d0cce010401f85af1152209c030889f11361d642f494b513ae4d1459e94c90cde232a030c03f007a0dd41c7890f141900160d4942d0ede00145498403148e01849a28b3d327e2c842f5865d068e227c44d88cb0e3a1e84454882725de2294348875f0b2a0d9c3c38505141a56a4337cadd08562aea282c4230dfa0c843708505092a2b721b3c03f007a0d9c1e8836114d6566450686fd0689100ea168061327e2c849a28b3d0e3a19741a3889f25de1a442b5878707ba291a030c9d7196e2cf4b448add07be2aec529822b148d001620187df0cca2bb444f889b03521534482800509ae163c0f281e314c61fbc4858903120e19bc48440058cca1be4576889f10ca24142a688c91152209c44d92ef0b4606a40028063007e23bc48189cd135a243434485eb0e4a53246be87590b8e2704394862f13ba098403049058e061534a9248ef8a9a00fc01e88ef0eb20dd41c7890d120a241c487c321068924361cb8395117e2a8c2c748ef83521a542a6800500c600fc2f4951d0c5e52d4a648d7d04c228e451487130e5264b45268061ac2e1abc03091fa8fbf100c4db866515da227c0d4889b25de1f7c2f494b5143d0e8e1df83a28fbf3e4c53a8a972b22287a201c1a908064d1454b86910cca2bb444f92ef0fbe15cc53a47dfa66a287a201d3450cca2bb444f81a9327e100c2f58b29327e4bbcb448ad126ea2ab2201d93f268a199457688651192227c20188ef121e2ca43ef830313220f1c4aa47dfa5de4f8c1e587df07f20fd426988be91df4d1434486af0d6212f417787df12ce0f141df88079426566453847df91364bbc9f188d528660f2c112856b07f20fd4171858503ca0e5402a87848edf2a3c0d4942d165a1994576886511d622a4403889f11361dbc4ca87df140a23bc4e88a41296a17a42f784d7327523bec9f895b13ca18b23efd42d165a1994576886511d652a4a168b2d0cca2bb444f92ef1152201c43288eb0ede26543ef8a65077e256a3efcc8f07c6290459a959115651dbea168b2d007600fc94f8a050bf60a741e3895a8bf709bc1368a652b3227421a3c03f008217ac2d541a983522c441a3931316150d1e0d48b110ede0d1c58b88ef160a1a2c38a81a91622010499c8ae70fbe264c2fd8acd0a5e12f42ba858491df06a4b518b108fbf1bd4020803f0cce16bc44f92ef068e2c5c9ba8aa68edf4f24543434783521dcc58841a9868e262c3368951078e00ec3b7876b11da23bc3ef886d154e00f44868b0d03526624543490d868e262c4a883c708062434573476f868e262c4a883c708062b9c336803b007e252c3fd826f053a2014476876e92971bec4fd86f316160d1c4c58951078e100c573866d154e0104004832712962b34a618729162e4dd447b88e70edf1dbc486c5651219176e33e827b2b0a086463b984888071994a54947f15d90d1e20183470ff616b61f0940500fe5e54acb4347880600fc01e85ad13f61bec1dc8323068e208c47596652efe19ac582993f150d16b6201990b15ce199437c8aed10ca23ac56c876a88072724553803f008203542018b0b0de6176c18a8ae915f62c5c2b995d311f6135c45286c90bd21e942d6852f2fb62b9a57dc69f1632) (ReplayFast.packedGroup 6 0x64a4ad5869d2c764e3c6248bff20d6316231cd42d18be18dc6078b510eee0f2c0fa8c6132ba23949778a61189118de0fa8c610ce630c44128871187e5a24628857108e226240be817b05fe50b462f87770dfe23ec43b886f0cb618dc31c95b9107256ac34e8c4910d62ffa437c82503ea31844388c3f2d1231442b886ff11fa1f8c5a8942d18be05cc43f8c490d2e226c62e9749033e21ba44dc673186220945a88c49131205f40bd82ff2d6621c461f968918a21c443bb83a702e607d4630854d0e5630844cd952518b210f4655813b0856067c89f487f8ce630c44128871187e5a246288777074e30844cd8ba690e31c443398c31104a2d44a168c5f0eee0e9c1e581f518c22624335856510e2314454695a70e5a31649f28c5c90e319cc618882502e61ddc1e581f518c21c7c2b883e117fe3084ae7813b11fa1f8c0ec80d5189121bebc78c2090d70354add8c58904b19cc618898908e51bfe3bb83cb03ea31844518c208cff1bec1dc96368ce707d46308673181e19fc62f8871077258dc610467f83ea318433f86ff10dd19fe9d9867e8ce719fc3bb83cb03ea31843398c5f10d63174ad48c510e3e15c43c188f726062092435c1f510d6318233fc1f518c219fc62885710eee0f2ca168c5f1aa22d4233fc1f518c219fc437cc5d10d70064610467f98b621ac47d889103ea3184396886f18be19fcaef8c3f0bd219842cc84c1189121be62d886b11ee1ddc1e5863b2b52303a435c1f518c221ac2b98c4890d71ddc1e581f52eb23182413c47508ee00da3bcc32904391dde43587030ef21ddc62f477998421de4618832503ea31843908b51077e209a435cc2103ea318462e801918621de60fa8c6118420f743bc8c5f18924aa42b98b51255615942ba8c3f18a24c2409d93d12299219e0f281e310ce597c2aa85830d95219e0f281e314c6597c26e96b890bb137c26e85bf0eb21afc1fd482783ea31849c48c48904b308449e8b5083eb15dc0fa4821abce45320facc2128d23164a788bff0d2a08ac0fa8c5d0e52568c3c783cb07c631243278c3101aa09c419282c91bb2202c6289303115605ccc5d41f5a9e22ffca348c5904561c940fa96bb2aee4fcc6188c51079609c441041f58e6e53c45ff946918b208ac62d862b0be663ac91794312aba08f49b488df03ea65f40388c0e904304eca0a944918be0efc5a8481f849e3be2403c719274a2204ae385c709f61cf22d4c6f510ca22042d4873f03f60dd4038480586f21c6c3a0480387c260c2400d3db04691fbe130826706b11f7ecbc84f28f8f098c12f82a88f4301c419482348f27043c6da4787813e58a23b7c0ef2ecd18ee1dc863a8edb2e941de8bde8e3b5d74242885c8be309442f846fd87ea0974038466f85020f8417446678e561864a60460d8d22663a2fdc15b2e3d16ae12a9882818b027c06245878baa4d2a2abc417025a00da237c115013a4c1c03a8083006e5834237840a8a1b04c4018821a8a0b0f8c8ec44a987c6562cb4a446b8e0615341b3c7290ea90d1e1c89376868b040c27043419efa3fa42818fde856f02740bf429d88be13820d4cb270b0d018e381854d06824cc2030c03b008211b433084c10915010e36c93c726e900160d4942d000a01840218af90e02018c59e93450e52275c2a6958f0ea21d5450685e906ea291c1ec806680c701842a68062853715c409d850d080508ee080831c80c706a4a16804300c2001457c806315ba1a4438e829b04761d6214dc06315ba17a45238691080623eca18834684770dd41c78a0d148e0c841ee813b28ca100a031c7010a861cb4ad494870eaa28342f48375148e0f7403188f92b222aea031c3210e3a20b41b7813326a1010e030800500c6010c0d4823b1f262bfc380829b290e2b8214dc65f149a0a6c2a682b70eb22a5c1a2882510ee2b04215856f01a50a6e14e832113ba284c1ec822b0e9a267c5718803117108ee021823b146a2bfa11dc29b158218942f481a90d121534526872504760a741b386d90b8e2b84211850486cf22b4459882110860d14a648ae1085615bc06989a9152d08ee5268ac10bd206a434486ab00822774354823b01aa0f6411594b5058e22d417782f10f4e267c164867d04d609c453888132c5a0abc2db960720910d1601f803d06ea0e3c50986fb06890a761908325100d0a6e2bb87010a9a568c394875507da1622033c3212869010e0d485950082002402193450e523e4c03387010c46187455689cd01aa0a6c2a185791c750a6e55681a9007610f4568842b0ade15dc7ed96072115019ea588aea80871d7401d803f00822bfc4898b290c3a19c402188af053a267c56089dd152e19b4136846d31b62004433829b301a122a031c061000a018c550806712121c040d4854d0ae22a7439695a929a61d4455685e90bf5019e0d4800500c2018c55086910e3a019c4d48a74853b1c0430e992f29f614642ab8af280cf242401d803f0cd6019c556861d0ce2010c51188af12f626f41ed826d0f0e23ec402829d078e24ea033c701007e507447b88e70a9a13bc03386fb13d60e3c3ac893b0b6e15948fe40678b566452032c083008d018e03080050352018c0328a2d0d221c74ac888fb11f250c42e385e90a9a019c3ac86fb071e27d2033c6910e3a00fc01e8823274a171c2f4875906ea0e3c48789f480cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c9a597ca7d06ad2cae88a91d3038645c2026c04f00992ca60db909c964b05bc1cc4b23833a061c7bf4ad195a2348a590c19b1f012c667bd819521512c5e5f88bab07722e12067c0cf01592c4e0ca81991fb12c460ab938a961b00b410f45c18e1a166c27485c102d24e04b0f84ea9617008c0bf4b07960e2c2c7e4819f1fd92c2e0cd819d25252c1e7ca91b9034e473a582d62101852c0e324956495ff1914c694afb96062bec57f8f5d034e42fa581cb030336065c0cf8f6a960743840cc819d1ec52bfe0d2934f1f212bee7c4934f21712be62fe85f31b512bce3558bd917c910f622d843c95e309dca8044a38d06128a110c1ef04412bb6a04980512312bae3869969006d2ba6386964e95cf2b9c3568ae885430a9c1504ae9a0ce44e40df918095cf48e48bd81c720a12b86205803695b32b8456c90dd067a47b2571c1532e0d2b8656c833b0672431256ecd8530a6378a56cd1e921ae0cfc93348bd88d222f2026c05300992b5e01e803f00763d7a568c5eb0bfa3532566cacd035606c48b24acda20e06dc8cc48d786c60da490a47b791ae1eda563c6e709ed2b060e0916a9173013c56047b78f6e22e480f81cb21f92b0e0788e249583014c02891209577016412b808e95672acc8be81cb22012ade82e917f037e44ba559c1c5037e449a556d5dd22fd2a9e8d5905d036644ba550d1ab035644ba300ca3b20fa46fc0d9914c800f1214bae80070f76180442b8412953b03bc071909494eb00f4b7b49e784a6279a538ca75239103ce0798a708e3b112c38e4a998f9e1ef4bb348a980aa22a246bc8b911ae06e40da9006952f0f3c64a4a9384260e2c1a94a91951e4b7422492c4951f114c22292d0951b09741318352802f112400b4a87a2e640e40df911694eb42540d9915c94e3039484a4a6b82a23322531c65f0de6335252ed17f225e295e0e1925e94a7118c20386550c2210e2526d4a90df257e2523c3652e3d29068c991c9035645724fcc15113f128e60a99653071128a6ad882f694471264b994a1f80b6115c0474a1387360f22026c04d20252836087813c816f013c05b4a05a2d206cc8504a01837606cc8b249fb837606cc85549f982aa052488749f58296056485349f180a638624f5c2e12c39279e22a970093bb0aec15f8ffa93af147c0a247018cfa1c0498c49d1808250624e6c3f100e24cfc151802d2ebd1bf61c586fc8803112c200871c939327244e682510486485a4e6c9c92406091c91d49c9848a094c127920a93834864121923c937b07b49c24411ac7210422d0c5a1175926de1299894935b095c11a497daeae0e0a14dc71f0535235e882916d0366409a45cc8b9038a06bc0e0900891731edc0d681ab2021228e44f88b9035606c480c489f913e22e44fc489fa03e43f40e6916e8f071e0c44f8fef09063f4a44fc485090e4af23c1d2b91fce122496c470ba0ba12b492a4707b33a12bc255908e8ddb092c12791e2897f112c00343518e0e3cac52e434d80322fba18fcbc3296a2d9206bc32701ae1c2c5d640d7863e0c9c37380d7174a4c2c20f834c81af0c9c18f897d17561bcc195893306520d445c580d7175e1c844c586e70cca1bb444f88d71f9a2ea426b8675093e103420a84bf14f91bb69778a99114512fe37685a72c2217b45d487fb09ae19d434e809f09450c7e1938b9f064e2e2c06b8baf0e4224b4498893313160ca419586eb063e1e445d586f315525e2c2b5857517422b0c3c18ba30d2e11b409d856111f623e40b98877105a2204bc784c30f3e0dbc3d982451df212fc21284b48f230e3c6be40d7864e2e843c880d707ca2d8206bc3270dd615dc06b857728d21bac3c786450d560c9c5c587fb04560ad4194823d13160cac18f86e712162e8c9bd95a9175626b4a6f490b845615bc215890a932704ec88f479193262d841938b8b13160ca43c886a30ff608f4ab547918dd61e424d6c62b08ba4e1cb6349ab871e0fda4cac71f1721262e4c5899507ae267e1e78b9c932b262c4c883cb13271bac9fa499187a60f3c5af498b864e1bac5c583d907ba2d8499e8bae931324cc1de8964930347440d38f9690bb47440c690c2873f0ef4137866d33260e7a291c85d09ba137c29185bf06320fea4bdc5890b0a0be60b5810705f1255613b89518b3619f432c494b84de382a4a1c66d18cd244e13783bd2d19243eac093ea907b195c41e490b81aa1a6c3cf8dd9105e1904adb4125829a043c19d8124801f003c05940018906112c07784cb10fa21ec42b945b00025cfa482c6e709dd240e200974e91df069c59c485f81f260b421b40178f6a217c00b42d583da0b5402c84630b6e4da4c9e83511355232ebc3811502ca4c1c64782b684b7587412d87a0917f085c1bc862c917306b455b48b581126442459d82902151f7e04581310fbd1f6e1b287da915b114429d48a981f6023a453c5b72619226e2068cc10012526243fc05904b6023a438cd370b3121be1ed8b6090d7021c046831c904b1cb4a1e4777a2fe464c356919c8dff0f741ef8c728ce70f4c1ef8d2c8cb732941ee8c888c735b2c111830905c90a1e0178035050d18de68e832119c50b7e16f88f30cb10bfe1ef8c7483eb50b462f87770ce630c441281f518c226240bd817d16a20bfc31b8c0f078a18e461f84712d1231442b886ff11ee239c4f28c5b1522) (ReplayFast.packedGroup 6 0x382e35f83fc98130f1c6044e09877a2ca2703c3bd07862dda4eecbad13ba2fc26f6d4531bd9380637995ae9bdb0f7c6514de98c960b9a6f2c7152cce1cfa5b8cb71328a328a6f1d27f033a46c26d6c70309dd0e7e98188e7073d0e4e1c98dac9bb3597c3a84347868e544a6ebc1ef04ba569213cc279006d031608180c49b9b192432786c6869b18b45d4834d172d2cee8cd8ff1031243e24eed8c517e90afe39999388577277459d82bb057e3d2259dcb3b1ea127764ee81891b97372c15d82bf2041372e81382bd22ed27764ee90cb057a3ffa6dcc69d062e5f5a6dac64d0c8e3bbc3604daf9b5e06d40d990789b5f452c0dc901688cb407415e9124862f11a423286c886230c4418b808e9b5b0e440474da98c221c02296d85f2c6a14b26cac66503e9361601698fe859f525416742db85b64b5a6aac65f0999354616c82d10bcd303e8a38c0f22c206cc84c4d4da9960aec15f904e9a5b073c0e8901c9993439c7e7818923192ace5598cc90382071480e4cc9a056072c8844ab3a0fa45340df918c94832acc664485d97962f1c5d08019171d0b7616e885c8927290424996909a1f4aa48b181cb213512fe07784be94871a2c5214d0ba0e240ba681c0ef1aa908f6aae823c949b199452644a78292129a506c149141927d60a889f483bb19840ee4205807e081236dc73323691a4e1eb86da86ab1a4c1aa45f181ea17c2093c6f7024d3406344966a886b1ccc21a4cc9a0aa402c0e0902298cb469489281b3209d31261ef83d70cb5303e0db81bb202d2cfe62492a096532d5c5a48019168d0d8e87c8b2924f50d861b1836122452cee15e8fa296530cf48ff4b13af2a157254cc0ef15312be659b8beb03462ffa52ad0f903463fc24b3d1b7239a0694860492792ce249c00c892c860b0c1496a8feb090a4aea1e6ca5515f2364c1e68d5895f329546694ae99626319229bc53712d52b8e57c8ae2931b4ef49e0898c860b0c147e884831fc50c16243848925690b96322864b05c9085610a8ae8855b042c1564301860a0c040474b0786622ca43568b06847b587411e832900e10cc659d8b3f181d07deba0833103ee0aaa633c25d0ef1126ebd78afa813f126c04f80c0904f209c2b04c659ece06748754b2bacc61aca591cb2303e91de63bc8222963300b40f988e296174c8423f83ae95db2bb48b9911703864752576ccc9035606c48b34ae39a0636b2026c577009a05a42ae8115260e568455acb0b15692b1e59b8bff03221dda259c4b3258529761c783fc892706ec0db901c809b01342bb8ac70b1501362328577009a2b1c52e86ab09c2124c2ad4ac7996e15dc02680ff0abf583406180a10abd1c1e38399a333392a465488c6721852a460cc8c6494ef03a407a905c94bb040c2c548bd97d62cdc0c68776809b32dcab188bd0d56013457189c98aee162a45ec577009a0fbcc0e404d8aee51a42a686ab009a22f4234836d09c2162a45ec04d0aee53c435585bb07c622f423284e1298a01cc07089c89403280481b49c99632290466a89c9113e043455a4a41a22e47540e69038939307843f487cb024627ec80248bd9482543c64a45bb8aee6072026c57728d210f4a78854d0d56160caf2804d117a18ac8969339303a0f8c56382a9315a0d4453b999d0e0e15bc56c8c0c809b53c4af2804d28d22ffc5f58b37034660741f183ed14ba0b4c6e38aed0ab616ec23b934b02fe27240868a9094bb2fac5ff8b3703462972571c4652d310b7e16f92ea959b2b345954a9197fe2fac5488ae315cf03b4077925895c71f14571913a94bb2ffc52e80ed15222fac3bb811100ba3404573824f15c501ee03d91ba9a1300cc2104d01a2ba4b6c0e69094863f0c7c5c74b199bae34048a381b71631340668081bb036e06647fa4d019e8e068c7b94cd582a2052c85648a382a2055c86c44b38966424244fc89f1146332688481b723350ab6156808e997765b48dd4a7d94fa0d6a65cc67b3139281650291d6995b44bc0da924a994f3e5c8e88487239132565ec8a05154e31ce3568a7098cf067c8724c65834a46ea630c0e501d63d6a586c67d1619317e196803692170f644854b51a35e445c1b291a490bb07cc11a418590ba2d440c2485d90ba45ca62ec18903163f2a62dc683055d31660a58157227531468b4912f0d5a4572624c6ad255930fe1b4836524d530c68a6912506c244ea617c38f00e124be497919698430b5c96b4c0f9f1e069c8d94183830626048dd4185a52a06148cb4a4197b21ddc0d58a4115421ab48b44bfb97f645cc88b81c1237d2ffe7da8ff30d5a3f9a5fdcbfb231a06d48844bfb835e54b25f5d0d321f61ab48784be5835a41f259bd2d924ba1ab49734a87950e2cdc81581b322112cde0d681ab20392a86550917e8c372f948d540cf8c36023a056c0cf015a2cdc9244be5a1a606048bf4bd9a6a646aa5d3d06f030a40a25a8c199033e061c8584ad3821e2b4a59cd111039640ca594cb2916a2067c59c4b519f0e069c8d44b29a486469c0ce8fa8964717ac5a94a0194022ca480d4285864e0a12590c6890d1a2f0a0c1cb2116463f1c0c19186968721fc170810a964306140cf8b20967f067c0ce8fc4958f0d4c1ab961b158d2cf63238653093d1de61ab877906a52cee8e3928b03363f8259cc19b1f612cde1609208966b262448b446188c2)) (q (ReplayFast.packedGroup 6 0x11a46da443f9df6113c9ce406980d201ac2be8e8480d310fc7818f3f0012103459e864d0c8e01a47528e9d09061b04227cefb0b3a166c5718dab0bde36ca034c0691e063cfc0048f010c9a191c3608009081a113c59e8efb0b3616747a18f3315c63bec004859b0b3a120c3298dab1b6621f42f78857289a3c9a781cefb00d619342cd86470b3a678c7814653890613422cfc10f28f110fe329859d0b3e51c421f4f058ff62d4c1de8be69e071b1c3154f0189063cca04dc07501353bfe28f81429dfb09840384efb8a9a01aa77bc119056d3bd622a97be86b3561c1ac46bbabce2aca149cfcf23e60a4c92546b58d6a1aea779c14d02ae445a73ad5870c013976ab08216938339d44e041b9857a48620d7ce5d037206bc8154ef1966e3bbe0d28bea9dcb42b40d99004989b041418e481395fe0aa45818813043d10e60458438981731341e283c718152a464c08a9099df1cec9734ac199de3b94560910a9ddb489461f914c9dbb4f2476e4ee9811602341cc4ee5836a06bc8814cefa36244f40d5918485ff33bc17f8b709dc72ffc0d38b369dc31b24b2086c69bdb4c24aaa42ff87aa37b41e282fe9c6b1b2434e863095d338d457490bb03463e3276fd55508c613c276ec709267254aa76dd54907f93b660168031292e030a76bc34b150d3b5608a82b6961b3c6c1548e6901b22c349754ed3963208d224ad71914a61252766cecd25a527c612389f0840b02b4924922323e24a9c8a590792546039c1024ecf9d9e49a274fce9f1daa069c0d28f709d973b4c7658193034a42d223fc27b08fd3b567e581a321c93b4e8c590e5031a4a52768c42d0d913b3e8d7819721b131866308e731f2d3b3635692e29d9743dc8cb818b2529066686991ab03324972162c69905890b066a6924b241a0b0482e4ec9987e48924fcc64b276d235e2eb984286c3235c1b091348f0f040c3c349f593ea27e273cc6531cf139de37185288967114422292c6895712cc25584af211127e64fc8e77029e428a60ac6ad09a10d261a485d706d93026adf939105c50ede60a83b71811054e0a9815721793b16b0e9391274d033e30c80ce9bff58346ff982883e307c4a884ec380ee01d41cc4b1983da2c620f8c1f12ff93b062e786a892cf259c9484ebfb2be61fa75ed21f24fe0b048374ebb88a2177275cc5e90db2343275bc1652a193ad60aa90a49d671a84c17463f8c7e010a67dc9a91a09305e13d98d926425d84673443d887a3aca402c6f7100930261df8c0896e32dc41e283bf18e930561db8c1519d90ede1e083b7078a30e24abccfb12ae0f1460b47018c461074380443b806a10ea13fc71f04fd3ace9ef843e9d631a342f9967e9d5f5e8c3ac4ead8e061534a814ea9881a59ba68dc6a5311d33ee68d83c118e1313667d83c118990ba635282e89bff0c4c6ff4ea38bd2669213fc7150e4234fa119c27f04653a7e7f79295034243da56ecadd30a930561db83bb182913d6b6984f49d371bcc39e4e999032297274bc7850ea1298e38a98b68cf30bbcc8d45c7811e146433c44278cbe1bcc2f987170bc2298c47688eb2862224444098810b8e1abcc3b873d0486109c262815b0bb93a5610c99aa8f231cac3c84e93877e197c9de84cd1d2323dc47381d283ab0c840ea435fb0ee0d7c4034e8db0721aba745c6eb0ea93a26072948086ab10ac1aa4e878d420c34baa4e83a9521dac33681f49d0317cc5314e4b8bd2243a022c6a7008938d657491c29b7336e436348d18e4e0c944684a298d420c1cc114977849e28a220fc41f12ed2a467e58e4b25290cb65488e3525290a0e141832d03f1157ea04855e9cff192432786c09cf71ab49684b3f967e492a15dc2bb1f5539e6324864f08e2612a73bc9f513f242f273ac245049e4832739cc6101c640e2738c31532350d2622e972510fd088e3bc8349044539be12f821a9cdb4c8cabd4e6b8b361c34b114e6992aa09dc79a4e67849e59a23dcc2610ef117fe076824f0bfd187e310861f011d07be0f799be8eaf466c92f8ff121f24a5c3ab927a8bff0a543dc85fe8eaf1d5caf085fe9ccb03d412793289cc713c422f95549cc3118c43f42b385ae0fa2017c2b3005e5da272fc74b0e8a1bba72ed173207207148df40c58d6e031272dd2ab036a459a4fdc9fb20013966aa880369caf09ec6734e5387c20c0c69e83f305522c0c57f895503e12a5654a83569ca3093c5614e4f89e6045455a4e4d91f2220447d88a51f9936be2fe89ae967336bc59c98a89aab0efc6aa4e4b833a46ea724c13b2f1a0762633c2a318cd391e1299744813f040c04f97c09c874b7c8b185032599031635e83150189390698498709c7f2eb45c383b516b138ee5d48bed077a2d5271cc12d104d38de1ee83d7171526064c0819b033e3fba4b3c967032e43d271aca9123a2065c87b4e1d93223872718c5cb17a538765b083df1c39388638f872117212a5e54b8e209c5f197c3318b589c5b250c5a74e2b97ea255c5ad4cef998e33bc1df8d1a9c4f557c5c18bed07722ea2712c1032c19388e0438f1495a30f741eb8ad09c4355f410b4a9787ba085a339c3d90ce5196e54b865a93cf056c4f34e1f844a55b270ec3d91739386e14083e1283d38661eb83df16c1385eac686eb2acd384e6638b889c2308340384d958cda3652119c23305cd38361eb83dd1a55) (q (ReplayFast.packedGroup 6 0x3682254c0451abe08846d38cf10952368435c8da3268a1e5c65446b9895236846cb868d0cbe01146af8cf1077208846d38a7f14f6109cc648d9f29b232a2254c0451abe33c41dc86fb095230f4336826f297e34ba254ccf10952368c35c82211b4e01146af83b90e5e34bc6cf837913be234e65483e50dad1ae611094b11b4d12a611094b31b4d01161108da7008a07f46d04045895208846d3865f07c64e846cb8d9f0d1a1ae46d18d2f008a0de46c48cf0808b17cc38b98592a525654654822505de011235cc2211b4e0f8c02693451b2e32a406a82211b4e4e846cf8d2f149e0f6411590470c275314af2858e895308846d386f30df6368c2548cf085271c546d7888e84432ecc69782211abe0c9439083bf2712365a110cb651b4234bc4d98c3d04420bbc1868ca904da365c148c3dd2fa65642110c9b3187a2d946d08d2f05220884654869904da0a4c25e86b91b2e15ccac888e101aa63dc47d82251b3e21dcaf598a285270884654869916ca368414886711b3a1be44d98c3d0cda34bc1ee87210d9217a41498da314c654fc1e18cf1064e26ba149c5e916ca368469783dd1502219c309858b1b3e15ac469422196ca368414886710c8a26cc61e8d2f07ba56641f08e1b0442578c1494291936630f45b28da1052232a470d941b11e63c5a148cd2f16ca36846cb959111f64e5c45286970ae619b41ee8b6d04da63dc2f488e12ae2367c112949d31ba368c6ce97490522602a4d9cb651b4234bc18a8677182e26cc1f081fb1b2e32a4ac888fb114a50c45b685e9296a602c6cf98dd1b392db66cb959111f621dc06a86970ae61b2436184bd0d3a12dc6cf86412bdd2d966978e0711ee239c5b28cf113ca2eca5b2cd2f16ca357c1ee87211766381c47b8d9711ce23ec9cb8a812b3211cc65481732ec6576461e85db1b3a541c5b5c19f29512d966978e0711ee4c0c5b24b67aa023cbc06f4b65927a2eca5b0c72d1e052d7e34e9439273e1b0a40eca890a321b1a391c2710e4608accc8476598f231b43b2881d16da2d7602689ab8aee15741698e4e903b31b45b387650aee2d7c09d946916d652c4371855d087a4f445b2856f10391d9663c8b61123a2dcc5af83e900322dbc3b28b6d10ce148ca72476596c22dcc5af801916de31b45b3813b18f20fa42b883d72d061d9452183b9229a2d74af389aa98db5a0c5b08c6d16ba0ee42ba8c790eca24744c88b5f1e922dcc1f480192f6a2dbc5b6852314913d2663697cf13ed31b663c8b610e2256a45b78b5f00325e445b945f9865217e2461c31511865e9c78c4b3d967a31b27a3c15b029a450a3d0d61d0f413d161c78f269e87353492543438df64a7c1e183429e8319b43b54a2f945e2f5c38c8bf29e7f069c0cf8f469e7b1cacc3a4e3f82b660fa13ece911c0d09e613e82789bff37fc71f4497892e43047fc81c7215d125e24b9001035a42ca24bc1bb03623fda248c4970922196279dc9f905cd3ce612c98369e6f0fdc4ea83fc9e6b56641f087f707f53cae7958aec8ce74aac8df81b72299196e339865a9e671d8c1db8dfe8d8317a433b86c08daf28a478888f327b917e610780708a53149436b85f90a513cc638d95da9d5f3abc1fe4f2f814e1962739ce73173d3cb6c5a88c49e57539c24943558e460d52793c31507f93c9601594f4933715c44cd4f23a5de381c6b68b908d6b165413892f68013002435a478780121e1a75bc0091d6d088e00482229cbf002472f40c58012031204fc009013d0b7e00482de9e430024c4d42a180120a8278fc00926c50b5600482d48dcb0024372449d8012127278ec0092b553c6e004993c89d700242754f198012548a78bc00928053c5600498b29e2700249ae4f1180125fd2787c009277d23fe00488fe9e1b0024b594f0b80125cea28ec0090a3931ee0048c7a9e130024aeb4f07801259723a4c0090e913c0e00494c291d30024474451580121452054c0090151196600486588ddf00243774f018cbe166224ad58709293bee1c5838d15113ac638b8eb09da31ecc77c4ea581aa09c4512406786f2019a74ec22b18c93a2e34586911be93a1632f866b176d39ce5c68019177121be1e8886e9ca71c543908b989ca32d1c09d8b4e986f192c32886c0967b0efc1e38c368da72cf4a02421d882e0872366d825062a26cc34e8ed08d270efc34986cd0da66382703c3dd2d69123636f848c9bff381c5a483b9168936d65d183b916f931b66c883bb18d936ce9e8860082e304bc0b84d339a6600646b2435f8de6645447588810eba1a242f9835f13c5151e00481670a8e397a4fdc9fb1ee536ae9d18c7898934b5c167c00901f60b3a60ac0a32cb12d0e3be8c48967b0f84acc8dff1ca52b8e1289340945f1c54c45499f8d4a25424cdc5731b85265634c93bb27d626524a5c5730ae22efa442c99f175d194e3458697178919363738e8a835f0f2c0d7464788a63052291c8670a4518e608d899a8b3b02bc73943a5864a0e920a9c15b02a508ce352823283df0a7c0f740078896001a00dc3270035166e27c981489370b445a14221844218e2246c7231109113e0748a2e816f111c05b443f89360612035c1571ca101a6336894a8003068c000400980d601a4004840d091a2cf2035cf3f00d20024326864700d6160c22786c11e0210fa227cefb0b3a166c31580690b06) (ReplayFast.packedGroup 6 0x5d8423c80ff225e29dc92e857f24b6114422792550f42052408787c5024608fc3e787d30172287c42c885524c24934209860528e51476ac39607225e417455b95492f0e5d8476a871108f211c4a0483270b0215fc92c98c124b6147422792548f430694923478da136421484a844b12051dee3bd90188eb71a3c2f98e8d31d51d0e0f281e3011d1afe35f858e8c53137cb6c45c98a861cb42e48dfd0eb2154436484dd09be16fa2a8c5430b921d64131872d1bfa0e5c54485508b9315d42a186270c5229242c48a830eb503062e484d70f1a1d0c2c78867314203fc2e4878d0e861bac37184d70046009406098250c9e15840bf84f32a220204aa4478d8a9a17243818d7d0a8e13ca3c4c057150d0bf65cd8bf517aa2f2417e8be68b9364bc26b854d0aa351543ac452da09e0d9480e44398af214f42c442c782763cc2143c287058e154419285c907ca0fbc2bb877328d2162421c852d0a321e221dbc3b71bfd14662a7854b0a311e266ed8df5199a242c6e7452d8aee51a41f1852c88730fbc2bb858928d20f8c296804c850f0fbc38483e3050e561ca6781432ac64f44bc5808b1bd90a1e1f283ef050e4b5c2494287850e154416383e507c60fbc2bd92d7087232ec1dc8cfd1902653467b44398ad60c54543817319761d8c1dc83bd0f4233947528c0c850f0b1c1f583e507c60fbc96b8287077e32ecac3863906ae62bcc5f857b06564dec351822930be10e2143c3e507de4b5c38882870f1a1a8c3c484932b0e18e43928ebe850f0f941f783eb25ae095c2a882c707c60f2cc578639064a1d941388287115605cc543428785de210441f9397105a55c45df8bc5140e0c541438bc28f430ee41de8bf68e4b3c1c9d445518aee51a42e483e307de1544296c731317e0fbc2c485410a5915462c4804d0b16085c26e854f0a310b1e2e483eb07ca0f8c1f783cb058e154469387098aee16242f3d4cf009915462a896a31a55154618d83150632179c6948c89183209b4be78d210d3e0bbc68f869b01aa15bcab8880d102215449d288430786335c12b82870ff610ac36c994f097217a469185ef897a63ea2a8cc891a3e035496b9074858f0fac1f283e3058e15442f787090e4a1e8241dceaf0b1d1c9696b883b29921c9241dcc9f186a33a4c558d6e8e4b1ca439247a1858e4c4c1f183ef0aa236342bb85890f1f150c0264709858e17241f587290e111c960268d748e1320ec6ba8469299a20622f7c2c70e5217241f583ef0e22563c3a984690bde533474c45ef858e0fac39487110ea60f941f797a31391179e3c28eaf102d15462e482c707d61ca42a84409ab0e2a1a143c72f0d3e61942f384090c2a10dc1438008858f0b1c18d83e507de5f3c2bb8f2b2ac61622163c2c707d60f941f183ef05de315c9a487fb0aee1c942f7822b1942327c2f9865f0d121ac446485891102264a2f7d1a5245a06c40dd91791e6e413a12bc2570f410b1e1f187090e5e1fec398878b0e261b8c1f583e507de0f2c163831506364ecc61c8d91194635ec136822b0d2a04ec470880d105a576c67686391e550b1e1f187090e5e1fec9a4878b07d60f941f783cb0f1e0b1c99c862b131e17bc4d98d7e931f2b3479b8a00858f0bbc6c88ca31b1a3a742f980cb058d1e3e38487310dc60f941f183ef2b0e4f440a188b5261e263a384c3e507c60fbc17783cb0e1226644d094690ff61e3c99c8d91194636346b980d530ad1e3e1f189a128d21e3c32283cb07de0f94384899905de4bb43fd8ca31ae62b74acf49a18ee626824d9c5f30bd636024d0c7090f1a0fbc1f19587131e62bc9e84999ab0e5a8cbe793d1131f06145d64975a85a3642384c3e30e12236662b87fa8e130f941f183ef0b861c246518ca1267232742f696a30c564b5c50247098b864d241f283ef25ae3a722e4c3e507c60fbc02b805500b263d42e487fb136a3a7450e45c987d60f941f183ef079626cc2e487092626292c1df892a8e1363d42e48a3700aa015c03b8079148a1c2452593390c6228cc2f68a048e13291451b805500ae01e41de89751e4e28fc9f885f314091726c7a807905de172438483b9077a0efc3b2827111b22c3c50589991e4e18b49f889a10e9a2bda46cc98f062a23624c7c05900aa015c74e898e91b301cc02c805500ae01dc03c831d27e2236474e89fe91b309c402c874d13be2c24577822b0bda23648d181ad28b9277e012802300aa2bcc0bf94e08e1301cc03b8a4f13be1c244ed4a4f80e601dc58a87098e124ecc987831c93bf09c4192872504561a54470880d101620b498183732856016402a89de8b930c94c7a805900aa4c4c2e48b1513b61c94115869504e22384406880b105a4c0c1b9942b13bf313c0df902c8b930efc3b283bf0e5209c44ef872504561a54470880d274a17242f4883a93bf63d44a949b380ae0fbc02a8cba8aa353342a88518932714bc74d48e187ee0ff41e5949a8a0f015ca6844959e0e1254a7a988c89f7141c27d915e89fb4b2427e915691a73c1c0a246b987b2264a254c4b710ee5f52137c04d2b1d0886110942d1b4908860228d5f04420efc5d94221808a357c697822109521ae46d186f3297d08864708da10442369c0228d5f04de09c44698c3c91c301141108b5d1b4d12a625486650cbe19b46ce8da116c630f235cc2211b4e12a4ac7804d2966)))) (q (q (ReplayFast.packedGroup 6 0x2472001c09b0006401402b901d022601642968a0d029a413c122897c800704cc089805900ae14b48278245203a053402d908f00e6008c02e80c3024a11e40a387dd10b604f400180150f5a103c05d908520725dbc07941478136016402b852d209e091480e814d0ffd04ce02c80570a5a3d6c83a892b034e426a092c443088e421427490968137026c099411382260494099d005067641d2092c11301370ccc04d411380ae407402d908f0a12427c281909700b214b48278245029a01744838113212a111409287cf0afe129c81c900501e613a43d588450f19049602d908f212a016402b852d120e4074284909f0a06425c8278245029a25a42bf90388227015c80e805b211e142484f85030afa425a071c24506ca360a05dc0bb017b5e1c72040bb81fe02ec84a85810abd02ee34184bd2e4e059407f84792b0e407402e84e909da106484b814f08a202f4aa48131024a23a408697430176044c29a823f15660004443888d0bba0fb43ea8863007e41a409e8647207e14b42c390a0817b03fc2749097082a1a0c05e9587203a04b409988cb01c63b544b9804707da53acbfe961d2e2e41a401b908f0a5a140c5154133a0ea04b419984e9212e114420a8683017a426cac3805d2056064c05d8ab3000229dca7583ed006e41a402c8901049e14b42fd4125ab0e407427c80ff02ca04c4019802b0186049484f85010a12425cba9908e824b13e42bf909709de140c20c8437211d044e25e8a9d14ee3d6cac380ba81c70fbc46540bb87de232c55940b5ac0e060a04bc11329e902462e7963e8083117446b85d7087500461548aff160639a2000c0b52d1600440a38001028644ba008c0bb0082496c000912f002258d48bf4011802205ccb454041800244bc42180bb008249742978001225e015c048897b24c2115404b84f92e3a54848bf409780025a748974091800244bc020816124ba160492c8451012e45fc048971c812f160492c80e3012d010692e80412f6e45fc05ac0b50175038ebca8a76816b0004bcb912e812f00048978ec709f2057c08c925d0b02050492c97950e16395423c8487049901b63f5837f1a21010605d923d00823ed43e988552f6249843e787f5000244bc0af80ff00da025c2338a8310fe08fc130920d23c6014419e82072e2a57c42d1924d05121264be34097800244bc0af87d310aa49642288535012313e40a1406da47a01047da8001225e49743e98855109a01b429a84f91d8e45fc0c6809124b2581c53b4091a4ba160492f856708f25d340e3905c80831f4c42a97b1109a1f3c3fa87bd0082024403680eb01c614d48d5905d09f21604017925f09fe4952048d26108ce49740d18001225e025c8d5815f020e2a0cbcb887f04c245fc90691e30ace5bfc2b4833d040e122414b8a4c80831f4c42a87cf0f7a14bc92e8001225e49642c78451090e057c29a876f09f22ab2008c0012bce44ba003c1550a69000605d819924b2000453b8ae705b900060cc800124ba004492d800724b2053c8bf8133156e010424382dc8083114429a888928b6581cc638fb50122064405a4007a4b211440a7917f09f2140c92a80411f6a2b9c0c88095090e02d43e088532e2e1344926871d000e0ffcbf99260808304ccb038ab6802300048bf857f14ad00060cc925902665e5482e925d0002434c0a4810f0a263ed4bb081250f425022000d25d2f2a4174000924d03324964274925b0b0a14747da8487089e49542ba971680030544869810f0292066492c8133095e0044b038fb500024972008c133033249640a890d30292043c25782a108960104027905d14ee132cc1f887d10f608fc3e68857094e104c207833303fe00448f19645039a3ed42d9925e895f5e5482e84af24be49742898fb50b6704943d0451383465854bbc4151881a5524388815124be15fc27742a188f21214126d7611f6906662c0925f02a307340e1905d2f2a45fa05dc097235502665948b5a812f076c0cc8aa7012e581c7da819d24b9025e0ed819915422a9c289912f036e497cbdd92590542028c455804f195a05447758ee724ba3be42d981e1049a3ed43f487ed090e516c43180bb016a132c26886630132025cc39868d304d0936126824723c627ac90645b38332076cb038aa68a2700ec16ed6071f690a8622884450896496c92a924d0447144cb8b41998332497c0d8917f023253d40ed83fc8333076c11195870331088e42c925b115a13e428f92552b0e434c01e82a1088e014c0a882230bb90a8607580e510223ed2111c859115a1484470917f2b0e186c11f8903247a270412986ed03da49844b8813f0eaa022c2e8948f05ba3c7c32485b3044661a415098ce9207186ca7a48e190b222b428f925509f2210c92d8447022251e2456c1450c3704648bf81ad20ba076c089861b21a60434015885924b6036c04180fd24b211440a184f928f1216637488589157038406d485982c6497c0d8822922fd05460a58151225e210eac390d29023581c82e412582be44bc82e812524b216040e6925e824b057c897816d24b605940b5814701fe41740929255156e5d8423c844e824b496c8698a77007a48f4897805d024a204423c960d156d049609292469023114491e87cf0fa6218ca13885509a2270412988ad0d56498439b8348901b043cb13833d2a111e8682e851d21a6) (q (ReplayFast.packedGroup 6 0x1f543da80130279142693a84ad24e1141e02d80590bd217b4c518aaa89ff016402a98d6899f15d456d4227b1ea27145674147828e50b44b241479256051c2838057044e504c4a3422786fa051e4a084cf028e0f843b2805509fd051e012802302fe015402b8a87099e0f2c0a3896b044e2564345893300d2245c28393fb11ee18ec492807700f215fc1f783ed0a6e0fa4acd875931e618ba267c4cf0a0f051c4b585731281133e267814712d624ac1ee92aa899f051c4b5805500ae133c0ed8ab302e615d44a3978f1255133e02a80570c010df629e8506844f24ac02d82271282051c4b5857300ae0df470a85c912a621d44a3437d828e25ac2b9822700aa14dc70d8509213d089e35581471202016c02c804b00aa015c1be851b12a6385434e853712c2246c49589470b0215fc001813b132e386c8ab912522ba14c42998765044e12b407484ce8a37146c2ba89468a370df40a3896b00b6015402b8581128210ac021800322ae17a40e586c907de4a72284c0d50ec90df62b5814712d6009401180550a0205cc0bf85590aea25044a3871f06fa254c28495cf1c362472284c42b028e25ac34b88fb10ee14244b080c1127211b425a84bd29c9142647c888111f650c443b842b028e25ac38f86970de6653c4a78671045e3c5c49c876508da56b21bec14712d61a5c480805b00b2012cc518e150bd2258437995d3125637943d288fd07ba04ec3f2837d06f614c43f1998b03b1140602a8788828f14044ac8763004a008c49585090eca146c1e5828707c605fc49998f512a608ac4ac869f00e6016402b97cf19ea251c78c872302762cd47ba911d21fe17fc0a3451b8a0225642bb93f28a131a7cc7a805500ee0c341f295168a0314044b098f512a61a243b1805900aa142448e83e513a61a9c17182ed122e0bbc14089891d011426280896131ea254c2f980770d5601e43198059125608ac91745018a0224cc3c7872900ea01cc03b8079268a563449587650de22482280c9410e5201546d584ff81aa000a276c66d099a1d92265ce5f330112562bd94090e6214fc3818f03092a2092257d63d09e613c429284ab8e1a1952254c5850b1255247314497823a317c0bf448989564b2a221c7152d1e223a0a3c3251432051ca1a419b8336551221dd51b06ea0d5a219c0d71e11104e2bb855c88231a7c789440faa9208da1bfc68d08da130425b436b8ae61a5c06a84a8867b1adc57f4337980e0ef466f42b981a6345c2ec92ec81a70ae467580d30aee53c4a348c8319ba343413883d30d2a0c941158cf901aa242c1648cff10166464c5f40d39a3233e42b980d30aea5a2467983370c5a130496d8b270a7a157411482dc866f33e4069968919e611b43358d190d2e15cc15c8ceb07ae1d842ec8337115e320c138833d1a1a165497a860c867b09c434b83d70e661b6c5af87a70c850cde069968919e619ac2ba8cf91a32176450585e9066e3434219869d0c2e20743a185450b110cde23686970ae60ae467583d70b2a183447d943130ba65fc46a8c131906089418a8f110d4228a4479994881a733e415c8ceb1a320f5c67f91bd11f64e5ca1880d319e60cdcc9f84d7190609c4ab882ef19ea1b2434e8eb8866f346467c8cff01a633cc15c8ceb07ae0cdc68c8cf90c5a33fc8de88fb28623434b508cfa866f346467c8697057233ac1eb8069182618b467f80d319e61c7c2718e931709034e15c8ceb07ae46f447c882d11f6224443b871f0ae619ac23683370c5a13042cc80d332c621e42f484231a1a035464197c91c3e337219bc66b057233ac1eb91bd11ee4c0c19b85930b2a1b746828d0d077a1a743078e7118250cde23682b919d60f5c8de88f9105a23ec34b985d32fe304c64183151e221a8451488f319ba387cca442dd8a4e39dccb084ee81e3055c078881e854346bc8c181b124f5093612782530d61086e2f98ad11a9d081e5a1865a83ff46fc5f2918c8337105c13c4199913e561c24b4197a2de46240cb819b21663e0cac381988343372c5204199ac0e227a0cac7311e0d0636392851b2ac50546449876a828f17a433c41338d3a3c3a092c327185d044e0af80bbab0e04fc195835681371b8c277401f8822048a001c01f20ea000c81c819f2135000e001906900b2413c02b901d07e20fb4000907d05c635346fd401fa0ea01d403c807700e6026ccf2802301861a0c001906900b6423c02c904f00ae40740128027003e04c44929005067e0cdc81f88b10eea25941dc89331d8624ac66d836912a641f42e2943507c21d9200fc07500f201dc039809b33ca0a24001906900b2413c02b901d004a0ccc495836920fa0fac1f68001207203c40a580bb200a007c3e88a871096284c15b40bb866601d403c807700e6026ccf28289000641a402d908f00b2413c1a7812513de40fa04dc09b20723d6c001906900b2413c02b901d00ea00940138077017604c48028195124a41d419f903f043622c499c8965077224cc89b892b07d60da483e40bb800641a41c7833300ae407404d903902963d6c2ce8059209e41d40cd892b12c20da41b5907d07d600041218295122e0aa40fd8219069e253c80289872c3251da04dcf5b000641a402c802501364014a89834f207e41d414b83f107da000417182a91a9a25ba04dc00320d201641f883ed20ea000417181a11a9a) (ReplayFast.packedGroup 6 0x1594022877f11f623e44d488a511022b2c7e684cf0a9a0df4b1e40478096009c03a802500aa015c0988059150e051c0398029026615ac056804715ca2b544f98adf078a1bec32f97f11455016657d81468097012c0138133015a051c03980230aea2a7c56a93c901862a042608330809702b4039807927921382014c5770265009e09985810afe051c2b5805b0052015403c80270aee15d45728a9f1dba2b7c001853701aa06fc0e589c30a4a4bec1f08a5a804f04cc2c0857f00ea02b402d8059004a008c03b80790aee06840bf82eb009626a4013963d046e4ffc31a85e5015a051c0398d3d1d3e11fc354849c804f0094011817f02e604cc2c0857f00ea016c02a813112e6000c2ce822707da009c284853701aa51b2113d37f1196592a025c07505d60094011817f02e600a403c8073015a015403b80c32aaa108409889730bb61c3c18e804b07ea22841a8800312fe03544b7404b80b6012c02a805707da009c63f85b700060d042bd80010a12035401d9299251a3d1c2f841a1826615fc0d093090046051c03980c300b6015c1a0857b0322462a0d0c1330afe15a2099c1a102660b9a013c1db0052009c0118025015a2ac41f083e3144e273c3f28ac4834304cc03c80ad00e65024270805b00ae0afc2938025004601545408a9f15aa1dec260909301aa06fc0e589c3232241ec1f0817e826701e405680732812138402d8057057e149c0a38077026663d43b981a104422a7c56a822715be13042b28d0115b6568c394858d07da1eba0d0c05b00ae0afc29381330ee615bc55f81a1028e502453c856531ea2aac0148027004600940568ab1144e0d7ca8c8ab88343008c01281a086fb02b403a802500ee01e4098958d0f220e3c04d960f0eb10b9e2c382bfa8120094011855d02fe59d4283814700e6160c17380230186505415f878309d20df43628a5525c90b9e02b80550926016c02a85830e0e29e215fc05500b6051c5a08ac50aca1222099c6c5158a15bc57240ad815a030403a8025005201e42a682370a7e36b2056c2e700b6016402a8057015a0fb41f782bf0afe160400180011382039c09992d925be48ac966916324f212b43ed4133815a0b9c039814700ea0fbc02c83ed1382000415f85811b9a22642bf8133004a008c03b80790aca13fc4dd85610a8a64a227fc0550006039c02d805900ae035423282bd1212489c05b9228857f02b417383ef09fe160c36485e9113214bc02d805507960afc0998707158a2ae44df87151d3657cc53144ff80e6051c099805b0046015402b852709fe135c06198ad077e0f1c2bd8a5b1cae26122bdc14700b6015c2b4851b834e0d0227fc2bf00b6015c29380550e0e2b1454f86c50b0d02b627f82e70af616042bf80ad07be04cc0a3805b00aa015c0018d0f254a4a848a6929d0aca113a27fc2e7015a146c27f81db00aa015c4e18ab302e65e3c4d8457b815a146c17384ff00b601543628de7137e270c2c385830e0d02b628d84ff057e015402b89e115ca02b456280d50ade406409d8a50815b0afc0a384ff13c204cc02c80550af602b418a8ebd078e268a2bdc2e70b0201cc0a38075057e04cc012802300ee01e42b28a9b32524c242a2d89f02fe1b34cf2451b8aea0df2173c2e70a0f015402b849285cf14140128501004605fc2ba85590ad60b9c099857b0a8a3c74c94840d0a362ae44df86f30e2a573c4d488fb154a229433285070b4d173e39a8f0c8a3715ac2ba857b0a8a135c28d4545828e04cc2b280250a02008c0bf82e700ea01cc02d80c3008a29e438f86970efe23dc47385451516173c2158f0d02622ba22a2c14702661594173850102e615145108a8516d61f922e7c2bf0e6915ee0a381330aca0094280802302fe15d403a807300b600a403c8e150182030c545804514f210ac2a6870315d213bc29fc1310e0a1082282c05500ae24d2173c501057e01d4039805b00b20094011805500ee01e4173867509ae2b140bf968908e22b94c4e8f1d33ca278478780d50d3a2c6c2158df120950b9e15f8055028e04cc54d856500ae2ce403982bf028e008c0998a9b0aca030c02a805705ce268c1e3914485cf0afc2bd8e5707d10afe2bb802500465aec0d0c17f0ab904ceb5181a1057e292c02a8e1b13b609ec45d8b411cae2afcb7a83152b2223eca188133162a52d42f4992e857f01540d08e1b13b6016402b82bf31ea57141f1853f14961cc435c8ade857f2d0402a81a11c36276c1ef850516661c5434c899d00b6016401382e73146151415f99390bd22bf456f86eb0cd2665c47d88a5231e26bc50842e7949626744ed82e7162914164ce80550342386c4ed805b1c2a141458a8b4114960b9ec7b8abe83430b9c0a3802500465a8c53789db0b9e267418a817f02ea06841f498f50d3e2c547388a4b0bd251720d0c05900aa015c0d045cfad460b9c4ed8147004629bc1dd802500aa05fc0ba8abf01aa4092173c055061a016435082e70cae009401197888b671a2c595459d80b6016402b9125244e140c914458780b6015c97095d5259d13f627d84fc8af709dc18386a129ad151602d80590a8915a602d80571c85151630798a281c70534071453f93b62c541158a4a8a6f0154001805b00ae58048ab4525a54212b494e451d8d423cea28dc05500b6352c001805714e206cc25691568027))) (q (ReplayFast.packedGroup 6 0x17a438f87510eb21cac1ba8b8f17860f7409d91570b8a0dc223ec575177d0dee260837b179615dc260837b179611f4b3a8ba088fb13041bd8bcb29e21d945c7946916422f0c30d86f116f611f42fd8bc688fb08ac3ae86610be6278c23e86b486f71ac4388861b09820dec5df853d0aea1632358c61b09820dec5df86ab13ed19a623c86688cf34c4c5e3461b89821326a168bc8898f1dcc5e5437b9ada23f43f188f91102130438f893f12761324263877d0c362f1c3798b8f10ba01140b98cab0f663be41bd86090e7d18a647292ef1ad9186e38f84c10d16186c2b8877e8c3713e425e88fd0fc61c0c2a68dad09e6163cb8b96d3171e076c0f2813b1956458c0b984870ac239e41a045cb9efa3d6c0d98f9689db35f42a683971e1608da183c38f0a9a35f43c88e170eb231fc04d812f33860984039401d860e2f443588bd501022f5c5d184ed296600745e944ed81022f5c1838bd10d3e1ac45ea8ba31b6a0ef45a786290c3632cc0d088c3042615a200ec6f317220f3c1928c630eca054400e866d044232cc5a7430781022d745eb40818cf213345e88ba317aa0c1c2768e3101021b6c5be4081862a0e3c7a283f501024c22276cb4f17462f542668bd11c620ef42768e87179a1be42e5430797aa2e8c11086b9179a1be41838b4f0b9729645c84307899a2f4411085cb0eca0c1c13b86770d4220522e5c66b099a2f445d189430f622d3c5be85cb17a610847a246b98cd613345e88ba30d72187471846b98ce21ae445787648d73250c3d88b4f0e9a2df2266c4cd285a2f52266c6dd0d721d945d1865f1b6a133236ec6b90eca2e8c33c86cb1c5a2f5235cc68b17461ae433c86cb17aa2d3c4898b908d732df435c8bd317464c4c5ea86db8cfe2e4235cc5cb285a2f54acc8b7d0d722d3c94f8f2311c91ae639b959916fa0f84a168bd506061b7403f80110db6049c35c974c8dbb0f84acc856b0606004403f8a1b0abd1b6eacc8b7d0de6361c1bc8b908d631dcc358401ba7f2006a365c77d0d962f4c5178b910b96566419385db0eca21bc5e689950cba36ba365cb910d962f3474a874d32162f3c2f4890f0ec91b2e5c8931317aa1be43659599024a1d940fd970d0f222f3a365c38f0cf22f5437c8ba31722661447d88a51afa15343c8809b1d522f3a362c3d700d11ae6b568bcc8d632f5c33cc5cb26262f4a334c57509535a2cc0284a88c8f14f4399864709dd199e26b80c11c6a33d232dc8d30caf558cac3963c8c8f19542ef443388662dda320d6d32ac605140a184f309e200cc0459552887704ec1bc913283a7195c3238c9f03a650b465186f30eca32943218c9b19324dd447b88e70ffa325c26b989f0cea23e444086410e224c244d482b71daa327419584f30876153c01087fa8caf15dc3218c9b191204ec4d584132e5a195c8b346478c86326ca168ca30eca191c5ae8ca48c8f3a446b646418c8250b4651464198ea19042b58577194a32640e995d311ee239c32d8647192d196e0e986410aee329464c856b2ba623dc4738763135232743b28b712951190632086578c86326c2b78c988c831904a048c968c835054651864125c9191ecae87648c8714f4b4484af8aea157416e84af02ba08a20e9cca119324c4c6518a35194a15341f48431193e32240e9959088631084218858e83a723dc47381d28c8315943b241d383a61d9203cc17d00f118be0c591b6834b259c4fd81a51a15187e40d88488c3739c423398248c1b02bc15842df964e163a07ec0fd05bd148e06a86950ae210ac36c84b9097617a425e86412aea1b22010c0210d3a148c042854480431a7426e80208bff0f8418684310d9117ee3c7958e8be30f1c7a045ed9b9a156a2ecc08f1dc1174637b87151639171e39589148b7f09ec388934d13b22c04b62810104c600a42a595248b731534395866706be35f22cec54d0b1207942a694091b5a0a742c2458d89e6561c16e40abb00a15742ad86ef0156000a2c3c881045d15ee38884ee892f4c240be930500050bb63888e4c859f0b3c17640038006125a0cdc0030335146600185188ad3000c3a14279800609e22abc0031df51516001881c8a7f000c54a42f980060be229bc0031c71033e00180ce8a4f000c74b452580063a62291c0030b8d107e001841e8a0f000c30f45058006644a280c0031cb10d1e001834689ff000c6ec439380060e4a188c00306210c060018300899f000c41342ad80060ab224ec003165d12260018a7c88ff000c570447380062baa218c0030a4510860018866870b000c2ab437d80063a3a1afc00312190cc600187a88243000c09042e7800610c200dc00300350afe0018a14844f000c36541a180062aba0bbc00302ed051e00187a28267000c55440ad80062a8a047c003151101e60018a6c80ef000cb9440758006299a039c0032851016e00188f480b3000c41c40578006206202ac003102d012e0018784808f000c2dc4045800611ca01bc003070900a60019376804f000c01b40258006023a011c5bf0007051c01196f500f201d4039807733ca1a0c09980030afa009c19684e92e4d008e0138a91028d000e0118027028e016c02a805711ba000c0d98935033e4522011c0270a0a00940118045005205fa022c0270a0100a60238711009600a4099856b015a051c2ba8f0d15ca2b5456f87130d16) (q (ReplayFast.packedGroup 6 0x1bec4fb8a2f17a61dfc2d996a711f623e458b8877112220b402284b51e0205cc5cc844907ba1f94190813b01e20dba034c19b02f211b41bd806906d6629a034c19b00c200140348439053a05e41bd8bab042a2d5c4af895b0eba11b43468661145e2f4c3bf85b311f623e443b8891096a12dc7808b990852039c2f482510e9a2f742c986f9319a077c468827504e60bdc2729358842b11e40eec53d095d01a60028061033605e4346837b03ba1c4403486ef0e2615cc34686610efe16cc47d88f705e2239c3b2959917560ef4c2e86cf0bc10776030819b0d5600140bc80d3253e2394977937513ee2f4a030c179033601840ee868d0cc208cc799821484670dec0bc819b070a08cc236868d0cc20d0c47d887711221acc1778439096e0dac06587650d4a19ba119c179033601840ee868d0cc22e045a983c3042901860ee819b053a00140bc868d06f6198403084f904660d141c28b530e2a1254c5343858e2a19842f98599118a4bbcc6843458de619844938b29068a2e2c3fd85f30b32232446293e131690d163468019077a2e54494842680d3262c03480d684671c4419987332b4e1204219898b00d22ca2030c1dd03361c54379942d053a00140bc846d0d1a0dec3308479068623ec47c88f710da21dc448888111ce018478086b325e217cc304860705de61c420b838513da01141198173179a25345c9857309860d121c2cb29052a0a2c714882884670c9c02293f902f60dac2b98765096a12dc21180cb046600dc0138473070a102a20bc7351e1a3c121a1c1790872574a0eec19b000a05e41bd81dd0de61c54236868d0cc20d0c365856d26ea16cc47d88f910da21dc448888100c212d425b89ed1e02014c22480e70bd218243a68b9300322e94ac28173068b3b44bc743438e2211e42b995d311f6224478085e90e9a2bcc6e2864683bb066c0bc868d0cc2077410ac4392e910776144819b0e2a1aac0bc846d0d1a0dec33089f70872574c2d988fb11f20bbc43688771122220403084b5096e27b478080530846112407385e90be608541dc81dd179a2e4c402853306d62b8a0eec4790e1a19f46c581dd015e570489b8aff1002640a10ac47916ea2dfc00c870d0cfa08546c58b7703ba02bc409419ba85a0a74002817908f22fcc379819b0bd217f45f0870d068a122c475882306861d34b278b8903f6105c6db8b9c86872fcc2f485fd17c20d1424588e5265623ac440870d16b666343b28b9d091a2e241bc8321100a0d0c297811f09e51236acc93f7175d122e23c92f1082e2d6c715998d314e090220bc79b0e9a362c20b8e13008a05ec23ec17d004d0d1623c86ab1192231c462882d11ce202497883450cfa1d345c489f71c262f5c4018b9d1c3a0b1a1a2cb5b1c560904acc8e1d2bb21d920cdc29d000a2fcca16817908da1a341bd866130d62324463886911ce4bc40cd8b5b1c560904acc83270eca029406a82f113fa391471997a31c79066e440886517e619845ce871b32fa3a6c5c4852f0e2213cc2778fcd025a10345f0819b091619f410c860c812f15cc2b78bd6800b11e435580050a9a16242c281e50689001614e80050a9a05e411b8dad0aea561cb8b8bd7012e2fa4215915702762e7204bc54d08f900162a6870308f2001446084ef0e5a153438194872992294c04b852a800b1534381942d02f20dec3308439000a2f549ba996311f62f9c448872b10e111f6395959b09d910e62b98178800b05e42a6873708da1a341bd86610d5610e4389872b283a16cc00288fb10ee224425a84b71e02014c073844904a208dc23e96d3288e02dc0ac859d22ba160488b447d86f605e421c871308da1a34a0e88fb10ee12dc2a686ab046e5b4c2ce92d322be16040d991ca887310e42668f0d09d910e62a6870326ea23ec4488d371e010a762bb817906f611e43558439009a0a7221dc90b027615bc215848c853b53c43b280d50b1257940f29095213e0a742b7809b27da007221cd4f10eca51a4398853d0872078caf280d50a5242521a2c29d1b5905e60bc8bc90cf21cdc21d885d08762f2c38a834502f22f241bd866108fa2d3424a87652b322dec99c8b8f2cee2f0224ac2f10d66231497798e288fb10ec5e5817917920dec23c86812672200c5e08e1d191510ee0bc877317910d160bc8bc90d16131a0bcc4c10ad612545e38577179615d423e98e711f622441bd866108f21aac5c7871b0a861d94347885d0b6621bc17782f119162d340228bc1226e09ec6c581790cfa61249e8817d02f61c3423987df068a2dec450843a8a8713042a185771795150e15a8495178e2e3c38d84c10ad60dec330877d31ce00642d9885d11f623e447b992307c2224444088e708fa4c8c5bd8f01100a4a7c29981730c122b0cbc744c1892a13045e58b8f10ba150c30d876507c217ea30dc8c525de381a2fdcbcb0d1612545e3837b0cc23c0435985f305de2f0cb2d858d8ab600dc2ae45438d1612545e386f306f6198423c93eb128a23ecc01889117821acc2ad855d05e200dc6c58b4c898312545e3837b0cc253c4a34876517861d6c5c74495892a150cad48668892b12545e584c10a9a2efc2c48b8f2bce32d224ac495098211e4355804d0b0a162408384e108ce3e4a260c57708fa13e42b5837b1796585c47d88f9112220b478087030a9a13bc11b97172b0e) (ReplayFast.packedGroup 6 0x30d41e38d8c80f71ddc0c98b3680df04fc0ca814280db15e40f9405387da1d52019d6070066060a020c46910fd00ce07c94950ac100be0c498788013002400f832b2375007e004801f20ea03a40a5401fac0e00247e580ed248e03bc946801f2292160494b83ef02b100260198009005e01b4020807b00664394b03979500a501b6086928f003e4524281928909f2113405c4041801200bc27c810d003e01b483a928f2292140c944803321ca052401e804f008249a440691ef037e462c74f976112da11e4000824f2e2e511c94198c313a20ffcbf94041803e01048a4402f8012007c8a4802f00de41d465d804183960102037c0332c0e3a7a017c009005e0434947801f229200cc8728149007a013c2ee9269021a4a3c00f9149006643940a48535110e22243ea87cb141a0ddcbdc402f821a4a3c00f914900664394087814908a2113422a844704664a34941929925120cb417c9269005e04f43eb87cb00de528c253406f94463a7a017c01f22920d940ef922080130024017404187da4a02017c10d251e007c8a4803321ca043c0a49479024611442268455088e08cc3e4928d25064a6494485b10faa5dac50681df24420da41b2928124d203f417c8cba80130434947801f229200cc872810f0292013c27c85032512048c3e780092e2a02e2004c01f229200cc872810f0292048c3e98855021a4a3c281928909f201bc29d8737005e46ec0af92693186093c122845d248e48849b8804106920b2c004415f847e057c94c825107e2491a0afc16b003e452401990e5021e052417c845d251a217c03b90751f96144c94a402f83b6007c8a48cbb035606d48c59281005e543a086c19123760cac00f9149006643940a4803d009e32ec0d581b502be462c94089d5000206c477c81912376007c8a481ab2316043494681b7252e1114225928904464a0a0d8c243049248844f591ee8323007c8a4857f252e62b40e197952315057e019807bac0e01ea0acc1cf2501043600f97bb197500ce019810d02974a342c0801f162662b2086c10d231600cc0a580f920ea007c0df91488297052c019857f021a15720a5d28f08a2007c8a4814f021a462c0198165009e4a540a58fcb0076064424380ef2eb61eec3e094632902214c11f84d1004a14d429d85030c124a2422e9298805f3084170802f0001052e086918b003e4524b0381bf20e9050601684ce821b00ccaa481150e2205042bf810d1f960274bb097871daa140410785be821b052c08a80330282552460a90750afe4a3c00f9149252a1c440868487089e4a249ef843708ae13ba0a5c03302824a54aa48711021a021c07c80ff20ea3f2c243857f003e4524947844f25124f7c21b414180664a5c08a9549003e45240e6907501f23052088c0ff0abd0436019810d0a7a04442bd95488223007c8a4918b0aea0b52086c4e9003e017e2ba82dc806700cc00f91492376052c195929500be3f2c548810d09d215f4941928d08964be4ba8410da376007c8a4858f00da5eec0d5918a81735c5c941406d803e32ea02fc01f2c0e32ea019c01f229246ec0db9296803f00cc8dd801f252e62c40d8918b2a423cda029cc5d231500ce139801f32ad00be1219220803f1ba4017801f00663f2c0778581251900ce00f802f2c0e160483a80e92519007e94780331f96561c1a2918b21ca044402f926902b60d0c036928900a6111cb83824f0496056492391ef2506319c2d1801e80db0d148c58111005e03fc02f926902b60d0c0af960705ee0174b83823f04a602e494c403380be49a4947815b068a0d0c8c5802f02be01b4944851f05ee0504b698033021a439422c928d043a1214941827502b25c1a036c05f24d24a3c0ad84470076014c03694270f9e0d148c596132b0e4392036c345231602541a1805f24d200bc0af824f04a60564923929900da01d49464345af2e00ba1a1d5871d950c0637287110dce1b8c12c94f51dfe132c018939280bf017c83a802f07da4a040e28273af2e462a036c4012505017e0178f25318d00be1a1969d04e64a241a191bb06560c049348157068a4a3c17b837b2e2e00bcb0396d325064a347e5806d00be12fa1bdc27325120d1494782f723760d0c195830100ba5b4c036434584e64a2422d83432a9e5c82139c6e906865b4c94784472376014c1a1832b06025a74036d0e500da4a3a0acd269049609ca036d1bb007a056477c9269237605640f0806d14d509ce13991ee8687145c28f928923760cac180928f088e46ec0ac84f911150cae07580e51f96581c83a4301ab0e0cb217bc4510466116494642d583864a5a139d269048a093c1299221248e09cc94c427580a65c5c94442738ece0b54195812d06ad08ce223844d2512101c941421d9532584a10ac38b18fa01c20f9c7312841011e12e8046806b00d410e41df880e5dac2d8967b0bae07cc99686588337099403940af815e3e2c6f14179a9ea0ff2078c703092e1bba053d09f2a1e037c053856281a70c0413b868318b60aac05f8213004901a629e84ee80c3220443287111f990016a16829d00c22fd4002817908da0dec3308bf10b422e6c38a868d06d663442b983dd0eca23ec2d98c8b10f20f8444882ef17be032c357870d05c6139c762955a80c3066ca1686ab053a00140bc846d0d1a0dec330806112b6257c21c806901a6))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c0869169097a4c9a09ccb7908da17a409c8b810d3a07ac100d63d09e613c425585de83d717a41398b8926ea23e441688fb10ee15b438f86970696043425e84b5084613ecc51822516ea0f7409d97cb053504362c78e7f021904e61398b8926ea23eca18994f32c62dfc25e870d0b1e39fc279810daa921582068c27317122dec9ba88fb286221dc236856d09f21a5c3af891f0e0615344b184ef09e62e0421e840d0696010ccb1842b30de164427e8405098617a454784bb22ae091c0f580d10271002e5bd8b83000a0b3c15c827317122de4b448b7d26ea23dc47386f3322a23ec448856d0cbe1a5c4d4856716fe22540868201119a322c4bc85330a621314126800a859f09cc5c48b8316f600145bc968916fa4dd447d9431114a197c9848703135209d42a684ef16fe08dc20696a10b4e0454a898f3d17010b2e39580f084e71dcc5c3875d16f60b2c1678b83009a2df43be82dd0dc61c4c394872f057209cc5ba8b8132b21bcc5bb859528620c943708657087a13f216ec2cf170600145bc82cb16fa2dec2b7933d0eca0354b5e85772a1e427a167c69f059e2de441e8f1285ab53f4c9342cf8ee62e1c335875d16ea52c42bb872f27e653c4b5d8b8107961d945bb8595045609c4ad98b7a85975f3c5c180052d122de213ac4710df21bcc5bf82b9083e154cbed4273971209ccb438b8084e72dd45c482b9285a0f8c5c386f304e661641ba81ee84e70f9c3b24265977600145f6424183c6079400f85070d9108ceb268da909a9088e11180e72eed088e82980ed1e9d087690e9241057a41b210dc38f041f012c21083fc837306e400041918e9e10c20c4ca5d00970c6400f831b0322012a087c10f159103f607e818883e7255c71540b9817238ea03cc033174d00de01b807883df0fd400f83f683bf2c0c586419b8a5a41a2025c04b0d7e1d620c8c31b0046189c0cd8c371cfe0e5c1f581912d920eac1d786e70dd6047427f948908f906461c783150321066e18d80230c4e0e5c1c783eb0aa20c64186801f06621af435b845f11fe1c0ca6084f5198a4d843db4191a626057a0c5c1910ec6062c1e183b9183106466148d2b076a337a0c5c33719ad06265c58b9b077a2d1a090cb8b16ea0ee45cd410592922fca07ec0fd077e639207ecc19078e34aa077d797031502ae1e783d903a50286b0e83032d9501d609080750b09011e1ef83d91ab1007e1f78047003e55240f18131020a028401580d906962aca00fc0fd0ad2152c0c489ab01fa15a40cd8419083a0fc40c894ed031250b402380a107de0bbc0af8315003e389c0558e9f2ec203ba055c0ab2e622c5c4e38e12833703f42b4854b09e1064607e85690a96078c0828190831303f42b4854b03c604140c48191833613c20c4c0fd07de15a42a5818927fe54420c4c3ef014203f42b4854b03c631340478c3727fe0eaa07ed42d008e078c1f7830f01fa55240988117075a057a07ec3f104ca53b412e830f285a011c08283ef02be062400480fd2f0e2c2a0c5c3ad065e551a0c4d2f32ab23a82077c2ff01dd057e1db800881df46340c590e6817b071c83e40ab8eca26441ec8b8a808f011c05e857a808f0fc4388854b0afe011c63f80aa817b078c1f880bd00ae152c07793ff06ad03be08281e303360fc405e80570a961d6422f845708320fbc647874d062a1034a1680a105de095cac380ef0eca052c10b8b930d1e611c5cc414b98620f6476440efab0e02841f882570b0a1d641f7801f0296057c2bb80ee82bf007c05083f107de15dc3ac815f034e064c2de97610321057e95492e71cba0d8410d414b803e02841f8825711721d6419983ef1a0e17942f186eb05b6273407785bd0076069c54e927925be279c97340ef81de0f3477640ef9aae0efc69440bd820a078c0cd942d07e20fbc07784e9029615a437e83272b0e062405e815e83130fbc2b486fd020a078c55d83f10eb2262c93592a5229a48949568c3f0e762e620a5c10503c6066c1f880ef09d21d64a1680a107de21ac20e8419029631fc0388f0d1ede062406b8009032b27747048298831357a40afc759003e2cf42de81a724f233bc96f414b814204141f781ef337e4dfc0168d852b0e036455940ef87e20d4c5468779083a15a2050c1e300b6152c0a5830302be134c05080ee82bf50b41f7814b2ae60c340ca815f0606062400f8e3b053206c60028e72832b078c02d854b285a052c3888303061a0c2408283f107de1a9c9fa93a118fe05dc277934b083a1a140f782ce832346548c1873b2339057e0f1805b0a9650b41f7814b2ae60c0c1f8818900122cf40af8191034e064c0ca81b12f0e16f20d8d309186506562a58711020a066c277419187de052cab9942d061a0c0c05c868b03122cf40f1805b0a960fc417792a924f24b7c39c873b278a38320c4c1e300b6152c08283f11afa1d640cd809a81df106407741598aaa0562050c4d30cf6106c24f84a101425d7a0afc24118760efc63841598c461d620a5d42d0012052c090830307e20fbc1db96c91a7a50141f397c50c9a5e1caa480fc82970c0c184810507e20fbc00483b72d9234f4a0283e72f8a1b9c37597872a92149c07ece9f1c5603f40a58b47168a2d5c1ee98e882970f0cc0d810d87ba2dd207ecb5917360f74c0d40ef894224144e640b981720efc1dd8c688173) (ReplayFast.packedGroup 6 0x7c00896c9005e002c08b90e7067e47cc737825f00fe03ba017d6c92ae60c9c3b2957b32ee0b02008c009003e00041f681e500220e3c0178099052a3f3cbaf97872e5600aca7a8ab2805f05ac00f81e507da00441c5856908820e3c199800106ea0a2403f82cf1f9e0aa41a680ed069e086487381552c3222242a592a503be09648a68229231a5bfcaf0802e84b304ec29a41df973a2e644bc8b9282ab05540a492a5229a1504ab1407fac0e01fc3b28ed3058100460af80112c0e01fc3b282c104b23b4a008c01105522bfc3e387652c3a077c160415fa85a057a15dd0e7067e47ca158ce3711090aaec1b932283ff0b8c1608764816b02d454341af835e07fa0b0c16106010a9e488872b299908d6ac3818484670c44c11402d82d600b210fc0290eb10816cba866683e3007c00041ed97b6366a03bc077248501ee3228de880ef3ea40d190ce805b007c01681ed2f0e03fcbb08233055601dc1be992e80ef0fb401681ed2f0e5d8407f823305561a0c9e4828900f6552400f82b100ee0a9c2bf8073083607c46c28ef70aee087c7b68235040e08140048eef1c4d0aae3419726854f1a0c2308584846700b40f69761056202b20f6c2ab005903beb64881280f700b4b0382aa805b03bcb0380ef01fe01ec1be82b105f201dc1f6801f005a07b416e97a7308257a20f6c01f07da07b417180ef01fe50b458582a7001107b607780ff00f60ac403b801f16320e6430c96d4805b03bc07f807b06fa0fb401696cb06ba07b41198ab2805b03bc07f942d07da2c2c00f802d00120b8c153c2ff1e862dc2016c3ed01de03fc03d837d05f20ac403b82a72ff2188c327821f005a2c12153c2b1073101eea1680ef054e0ac400f82bb01fe0fb4585800900f6389a16ed7f91dd10aee07f80ad018600ac0988eca854f03bc00f82a70d9264bc04795e904be659a153c421330103be077942d07da007c08b8009076e0aa4008961d16e20b7407c82c081df0b7407c82b107320a9ca1683ed003e002415d80ef15650aee1db8b7105522bfcb0e97f905fe0aea16ec2b107320a9ca1683ed003e009417082e500120b7457f93212ff20bfc66442e5aa26143438096b085c3007c154800905bb50b41f682dc85630b84a1682b085c30024aa4825904be02141f68e9f003e5e1cbb097472c0e4f2413d827705c90ac61ca8259010a0fb400f82e116160ac4b78800905cb0b045b842e1873265041f687c700120b761db80ef1cda2aca167caff32360be4c1242b187da007c12f825905ca3db400492ed076d0a9e15582a6855f021479c42abaa923a7a153c399003e0fb40089313280a057a11cc01f07da5b2411a823905025014bca82e8851b044413c403784f203fc13d803727fa238a01bc14704f25d840b680ff300a160c153803708c2009201bc20b006d09e6581855a84eb43e48b3927b15a648b2139c3c5001106d6b0d86550bc506666078f3f1a15045e9b09513022e0eb20cbd16323a224d40da89d5255104ae28c83150256007c21f412b803e065c2c784dd0636141418c808f0d6e135c18a97c10d7a04ac0cc80a903dd066600f8182832f007c2c44181832e06640c0862e84d7012c1fd424d9396089e19d800a841f007caa497872ec204442bf80d0840313c4765857f03d75024bb08e9e8053108401441958842083c2a680298182163c26f84dd032a1c0c33894d32e3600a4b1e419587261c0c27981671e160d1c684809a827303d40768fe6821b1c54c7386f30b0e23e2078d7850832043205cd40908e24c242b589a9017207d42bb968916b62d345a780f116aa030426b98a12d462d5cbd78b590dea574c6ca88fb114a50c41d0994f0d3a2d4a078c0b9281215dc5ad8b4d0d2e5a245a789a903ea15ac984847102722d240be819516ae03c43958b531646010a0cac65d31ce23342fe989311f61034297889105d61abc04184bd2c4104e635580b9281215dc5ad89a903ea15ac1cd83d727922d6437c8a430402065205cc0b909b610644d4930931425ebcbc2810d810a199a05cd3c92d1232dc4d4930902e650242b584790012089c517810d0172125c69e87651c3a04e4c428bef178a085c329877f01aa392209cc7650cc6273c178813917c22fcc08285a930d904e63bf88fb272e57645e38139178102e653980b90eda04e40f5410d801604341e18bec844f26a498487030a9a08dca928201092e34f4183835f2a9220ea109c5cb052a0002100c307076d07ae5d583bd17e104e638a82ed31cd043665b94090ad6002c0f983c30d162fc44d498e717be283c47d40d18e22554438880d104f204b427940d18d060aac1578213017e05da005c00b285a2e1a005c00b16fa5a240058b7d0aea14f4254400b96f609cc5c4856d0e3e002c48f892301a211e40609929261226a413a82b9081a05cc5bf95d30cca23ec47c88f711fa229444088e70fc6169c3b48b750c0a180c2b383dd027632ac44a81d90f663a22068cb7b001609cc5c4871f16f219ac9ba88f91102034415c86f3021a14bc2a7854b0a323a6c3a085e906ea089c2c183fc821b09cc5c4869716f219ac2b6974908da4dd447b88e70de653a447c888111f621dc452871f0272010c39e8b810d3a04343078b7f0b26169ccb88829081a120c0fd828d04d613c425a8b450696140c33b82b10f0e4572086c69d0402)) (q (ReplayFast.packedGroup 6 0xc26a168ccc860350b470142ffa85a363217cd42d1be90bdea168dba85d350b46b442e7a85a3112172d42d18050b6ea168c68859f50b45ef42aba84a65bc2b083b308ea11dc197802682930aac8a1814921bd0aae0a78eb484d3581c16d8afe812f025c4a58bca83fb5eec2c541f58a9e152c02b4083810602242a78176826f20f4208410daf765e542c74033af7600ca078c033125d0186a168137185201846128b470256159460d98a1325226a4078930880c3018412c8643183e30ac0fe961711ee239ca168c290d5604dc5a389e50aca301c60d8ead060d0186030825918550186a16806103ea190c60f8c2903fa585c47b88e7184e1bcc5a3810d0ffa306a030d42d1852309c3218c1f0e3207f4b0b88f9024e018460341fd8c8615c460f41378c8604dc0fe82ab185504dea168269097a30a40fe8c2b026e3094345865f11f623dc44888e70d5e64543cc85e90de6301ca938c2684d350b46148137184a0b3c61382e511ee239ca83879903ea301c1c794ed29ca05660ac826885cb07f4615864305570aac60f42cfa85a07f46158643183e04dc6128c290de618a4c8a42ab826e35b46124137826e0aacc9f8c1a855750b43218c1f055607f46158c2931fa3072155d42d18521be437981f50556309a09bd42d17f207f46158643183e1c7c2b895cf11f650c443b939707be30a460e8523184604dc00f842131ba309c6ca8e00826f2fe460e80d5059e2d1c03c8136859f2fe460e80d5323907f65a382cf03fa0b92167c2cf05cb096461242cfa85a03f460c8c290d3e0b3c09586f319ea306c335877111ca4cac2bb83a329e22fe2171cbb1000a2f12170c04f029a291a16fc00516950b169ca82c485bb02e45a542cfa966309a153c6012a1e2fea0b3c167054e26e2160cd750eb20e7404d416d8d163cb435740758b1616146e68e7f02da01d215fc16905bd0abe32182208557187414ec54d043d0a160028bb884d72ef42b8822084d318942b442598aee179c4d582d30aba13cc2c495a12a9108ee15e837284730efc99d4219aa1e00ca10ac01f0519073e14e8bb8837b19243278dcd328e15142c182671c1506a60d48e5b23a906a60e781bd222d033601281550199017e0d4853d00bd06a635585752d125a2cbcb9635035208a2106d7972c6a16220efcc6303a506462bb81899c9e15720bcc415004d05c6193835880cb4f44ac3822900ca2bea09bc03320650316151825d0f7e08ec0628c7b0d7a12646eb400d801a59b2096c0170f3904a61ee83d71a3901feaa38178805f01fc017834c819b0ca470840b1819a350c0588d4901de1dcc6a340ef819a350c0588d4901de52cc6a240ef8de603346a180b11a921a7c65b8d310cd615dc3ca83cb07ca0f8c6468d2304d22e4a066c0cd1a921aac2bb94691a8203bcad1969f1a8a34ec69a85f30ade5dea077c0cd1a921dcc6a383e31a4600241df8b92819b04a43458b93285a351c2d286931a460c9c07786f31a8a2d84066412999b204a447b88e7172650b44f28d4682531aac6b689f71a7503be07788e525de566464680cd2b52383c6a240ef93ca17843fe8cd9077e34c46919689019b34ec38f868b145a28c4a168d47172615c46b688fb11f223dc43b888311ce34d478680ef0da21bcc6a2872b1a8210ac02185f70bea142c2888137288e131406684b881df64542f0819f03265d8cacc8c8c816304a46a285c91a7615c40608d312d4a351c07780b107960f5c1ef8d23191a108413581910bfd04a609496a31a8d03be69a80ef1a622e4c2b2812d1a7605c46a286f331f905c60778d31172604b469d8171237a23dc473995d043633620b8c3cb07be1b5c64640b1972615943358e011a8a34ec0fa80b11a6a46f423688fb10da123c206854d1b5904b62e48d4502531bcc09480ef1a622e4c3fe88e525de574c69a41298ae634d2077c0ef0ae25a2469d40ef818235143798b932d1234ec69a95d311f623dc9cb887728624c0c47380ef1e2a32341ef83a31a463c3c34e85231a8103be0fa83c71d0500d6076803501de04a44fc812d071a05c2077c32701da04a4364816b006a0624077832701da27e41d886c91b9a176c33b98232f022bfca75869d085a027431895fb08ba11fa077c0ed064e04a4364816b13f20ec40ef820d0d3a185436380250cea60a4077810a841b03b401a818902521b24388863108c613ba0efc32701da04a44fc83b10d92373433885071e2e543c085832701da04a44fc83b1013a203c063416b811a02140d887ee806b0c9c076812913f20ec401a80efab32543a01ac32701da04a43648317006a05a40d88dcd0216156c19380ed13f20ec404e84eb09d21b246e687110a2a64a40b5828501de19dca7541b1804a0b9c77e416b8ba610f201ac0ed025227e445d853d064e1b241ab816f03120c9c3f7835b0e22173c27b8021057e00d4b12412981da14642c740ed864e03b42ab835681db0c9c076838b042a01c42c0820d0b1903b60768165011d03b607685570b12023c0f783fd008a04a435b86bd015105561c6838b0049012608a804904be0d5a096c327076254840ae89ca81db0c9c076835702de0d6c12f808e81db05a4076808e81df04b4274847e81db0c9c2c1821480ff06c41a6402f800a2ef2008c1e50022387415883ed003e4c8c15582af0471004600483ed03ca) (q (ReplayFast.packedGroup 6 0x1be0e9806f04af09cc15c406f8b7602ac0e9806f1a5229a453282f505e61aac06583330c8600cc02686390276457c38483ed2276056c4f3838922d220cc41b825b0fe25c5489295f1229e586c88d41d381561a3c4ba834702ea074c06a838483a709c41d28841272e0f4c164822b069251a4a7b856b144a00ca055c23901560abc13e40ab99220d140e983bf0cbe2bd405583250f02648447886fb0df22da415c8cc30aca31dc658423984b2032c63780cb18020f7c6258a6101aa15cc47d88fd10ee1f8c1bf8c4326125a240b9803327620182065c23901960bc43b241f5afda2fca065c289019607c400081f503dd091e12282e083eb1aac58f80fb3282257430087110dc9032e0f881f507d2002411c800107d60a440fa80470472198c5f9876517320e2c4ad895f0d16394c9f5898d04da0f0c47d82b9272e224412b86d505861acc5a880cb01ca091c2298b1132a90a46ac389cb05720f0c1c540479be6011c669427d99a60d1413e8c90815f48fc05797af1f8108e60fa8009078e0d1c1a2834305e209b4148838483eb07d42dd42198e2206320fac28707c60004178834503a60ef4004403380662f4a037c3bf001100ce004837b078a0f1c15c8c550066076c5e9837b1b8601bc6f0899b03ea32fcacc8d631af107d65e9837b047235e4ac2817302f309fcbb1406f9b8600cc31c8bd306f616ec1f183e507960fb4af28d791a7e32fc03783bf04e224f434d900f20be21041b28cca806707d45e982ed06f600cc1fc81791bc20f8c1f28d7900de08641df906e806707d401980d3009a32cc316403383ea18e45e982ed0b1e00cc49a41799b861a5c5e9899b0c7207d4176837b1a7e4cd447b9303127a35e419386d3014a24d2069c68329d6152c2a794092612034c2be99372e4e60cc0bd817885db0dec2b28221281211c4068857f0afa152c25183fd017e05520facbd306f60c4c18782ed0aca08840bbc1f502ed0bde14385ba85db0c0c00f863925ae24d2088cbc517c62f44088876485d35484a9994f4853b0a7419f42e7806a4c1a157c3e30b750a7610b83090656044417c426b86d20444264421f9b6606ba0a0c6bb035d04a6bc38e9e820b63b49a3994680df32fc06a8dc280db2f8403685eb17d101b62f485c7020901a668e8b9f02521fec6ae806f1ad60ba403683c7078a30b467187110282359414e88fb114a50c410f8d610df259bcb50840d00d2088210fd90b0e9a392c0e941418ff601bc6b58b6332ce35849a589e903a6086cbfb8d6680db01bc6b58d5d0c8608842b6937511f2220c416806f1ad61c846ae81290ff601b46b28643044210ac02185e907ba04ec288850f0dbe14bc1b7821f0e76359a036c06d11ca4bbc14e406d85d2197c3b586d10de601b46b34129825205046b2806f1ad60ba432f8b9f0e420a7447b88e713ca338c388826b0ed652a43798d611ace1844aa1426b85d223dc47389e519c60f1c1358c2d3216358214ec06f1c0e35aa135c2e9078a338c3c882ed1acd05065cf812900de35ac6ae86970e420ba40a083c7078a30b46718eb332160f2c6b093bb11f605364529810828301bc6b58d5d0d2e1c84174814d0c1e358437c866502825a9a0a6c06f1ad635741748697053a359c32182210ada4dd4ba488f907ba04ec332866d105a3cc46b08c2d0e9a338a0a0c56d055d04a60378d6b03a60f6c0948643044204ec320914c82530fa4037cd1d00de08842bb946929e21fec0e98d5d022308ac34a843a80df5f3c0888d6480db1d743818d1d025235ac9a28f9314be11ac0e980ab0bd2338c31b8375072e50d403787fb00da18441108d610e4e04ec467985082530abc6ae84f90efa34742a6870309de13ccb8b96d3025204ec8ab914d08560fa43fd8d1b0e561e4466d889a8223179c4d5407583ca15342c1857f028213a400f96d3022212843c1800106c208845dc89370de61c6403a8e85176e01340088bbd04d649ec34592bf25b63fc48b396a708960a540a68e6480eb160c2bf80750ab504462bf8110837f466c8b381bf213d025614a80951ccd050600f81410afe50220a0c2e72ec2030c015814085cf160c2bf85ed02ca0ffc2a580250a9a13a42c183cb05ee17a413082e705521e0c1a88c4085cf0aa4297804d0f060d4462182e7188e1bcc22142f78b060bdc59b8bff034e002217bc4e90afe160c1fd8115156a0e6c13c847b060a4a5c17b83c718810ffe0f7802d0a9605521fdc57f0ab902368cd9109039a40aa043c02d00210156046808700aa119c48a41a5867629aa0ccc181300a06640d2809d022a009c2ad86490c9e11c4790997b1db10fd6a4a94fd0ac10cc60b4833082df11a40b7802487e30bfc192833687df541cc8a8dd480370c9c00d4299a85a0a6207ed42d01f9062ea16818a824350b40904265a85a099217ed42d05f90f9ea1689dc876f50b41db43bba85a641a1dad42d1d1507cea1681f2876750b42d043aba85a302a1d1d42d1c5d0e86a168cc6873b50b46084399a85a2cb21c9d42d16610e36a168c84871750b45f84385a85a374a1bdd42d1bbd0ddea168b9a86e750b45d64369a85a2f9a1b0d42d17750d76a168bec86b750b46894359a85a2fd21abd42d19250d36a168d5a869350b46fc4347a85a355a1a2d42d19a10d0ea168e04867f50b46ed4337a85a354a195d42d1b9d) (ReplayFast.packedGroup 6 0x28e409d84f900020ff485681db00ea075c4cb80e702b625da017c05f005e01241f4805480bf010c017876507aa1c7c34c93bb009223ec9cb827105de55c442e405583de00441fc402f80920f9c71b804d008615c402f800b005e1a844d381e3034100be02680431c6e15c402f800b06060124068802e809b010c026806900f2015447b83d7073d015602a804d032a01249ba885c80f301540ca8049013101a602a819500920f9a02ac05500d202e41b0406980aa00141ae4055809a010c32986c516aa014e00282dc809b012414c800880531cac014404989f2010c024804d00a64d14137876500160f4ccc1837680a701340248b9901560022026c04900860c941e7804d0cbe318c3b280530de602ac0a84053809201340218c630eca0f3c0298cb7039d014e32f84f904de5f84005404d98c61d942bb946904d501260248c630ec90126024857705ee26ac2ad854f0a9606f2024c2b509f2085c2bb9469022100a62a680291af9010e0248043175e52cc0248043175e190c02981e917520014026806906ce163c269835e8087014c024805500861d1c2c78029072a0e5c5d480ad00f1010e321801d0092015439587fb174253bc0214055809201545cf80051752029c2a6802880ab0124029854d1afa01541af4053809207a42108ba901822ebc2dd87290c86013402940c1809210845d4800500d207940f18ba103d21df42b9801101961fec060857f014e1d6439685e900860072060c04901821554269858481971cac067875281832e8402487fb014e1cb4a07801c814f35f4024408389f204ec410404997420dcc0248ba917561bcc03385e111ca4bbc041801d26ea2ebc476943132b22362041c04917520014b448068809301245d58083175e1c545d098d111ee239c1b98b9f03ba0074978846d11f650c405386a101961fec15880c081972eac36c994f262217a42f78ba4818300744528ba1175e1a5c0f483731716196c09d8e7d229a20a4c95800131ba0a2c5d298111691029e0248bab01062ebc38a8ba131a223dc4738373173e077400e86f329d211b433588fb286221dc9cb88a50eba1d9470c836b0a4612f424187fb2b121a745d28f29147a1b045a4408397425f3c00e856f03be318c06a8577014d01260248137175d01265d09689003a0dcc9ba88f711ce0124a5480ca80932e84b44801d06e603045d5937511f62294c94840d314211c437984d70092002c1db89a90ac2106478a8315174a3b54a878765040a19942d780d52d99012606b98a13252020c9848419056e02e402480bf0049032e4d48ba480cf02ac06580b900ce002c0688313061e05da068c0d1281215fc06940cb8e6e1aac01780ab80ce002c38885e7032101be355826480cf01bc1dc806700f300145cf406780de0ee45d08333076e01bc1dc80670ff601e41d087150dee5a2400e93750ada23e40938881045e2e9203cc1e906661a8c397800500d21a0c03c960b0dde570c143811d03ed01e65d0872f0d46007499e8b8b16ce1d941bc859a80df019c355836906e601bc1e5807907420f941bb876503aa09c441f83a502e64c2413240798e6e0eca037c7370b760f9a033c33301560ccc2e1806700de0e841db86f72a5208944e9876504560482033c0670b760ee432f83330dee0e8403c80ab86f20482033c3b9126224b432f875d0e2e17cc34486f70796019c1d0888f333226340b68983088623e412180f507020cd44038eba80cf0f2c1f28b8b00ce1d9203cc5f330ee361c46f943111223ac45d0406f86d217cc03c806f06e602ac3b29599001613242b98d8706f20dda055c90f06ed01e61b485f30e6e1bdc005877d06ee0f9c48798a680df00641bb405f8c7623dc1dc95f727ae4c02023d2d72c0e0aa2019c06f0572011c5cc83210eca0f64157805f17e607d40198a2f008a23e447e8571027605cc41687e304760762037c04717320bbc11c804701de032c3b2953717e60bd464783cb2b0a05cc2ed833307365ad447c88f711fa20b447387e30e4215ac1c58bdd29520f243fc87e900de5d8c5e3406f83c204d40ab81d9057a0dc2023c07904ae08e403780ab008e0bbc0778575006618e409d81430303002488b819f22c5050e647958507da51bc4ec961d08c9040e0818e2509a60552077c279051a5bc41fe95852a42124a03cc06f04720604ac281730666011c05583d901de0d0cb5a88fd0fc623e4441882d0e420e4c1cc82f505e61a3c177814303a606642ba807900661b7c09d87e50a220a6c0ec8447057a2c441b84199ab0a09e4b788187841a124a0c0c04701560f6407783432d6a23f43f188f9105a08e434782ef05720c840a1807904f25bc40e981810c86061a032c18100ca06620e9c57100be00ca0c3c3d900664f4409d879f057a406203cc3d90ad615d4019813b0f3e0af40ec81d702e6061c03c414383b60a340f1857502860024019813b0fca064c8b140ef855e01ba023c06f015608e415783470cbe1a3c0238d5904e60ae4ac285db02e605ec077801b0df21c4cc5b953f11ee239ca83819f2ec634e2037c0ab047201bc1e683e903a609641a38d551ab109660ba82710d1e0e9446d8781068623c41df879716d252a415c85651bde31dc6df41d392ea364c69496b511ee23f447387e313ca0ae432180330c72266c6b8813b01aa44f48a5819303b1)))) (q (q (ReplayFast.packedGroup 6 0x7c08497a3063a475c12985192396537422a938c8027036400f80071de6011c050800907d60ad4185830d07c20b6416682d105ae318407e811d01f63a9c755805b1f2e469481c82170316018401d8245066607341478383048e20c441987c30026516cb049775084a21ca07dcc6101f50476630805d1de6445c7be912500760914249857d03c2457c3f587ed14065c548ab811d229d03f600f80d905ae318402e82d10616001c779804704ba02841f580fd222e3df4892915d0076091477c813788821144229844b004a457c502914f02d216dc3dc40fd803e036416b8c6105a20f840038047014200241f580fb00b603f207dc1b30336413c0c582450666508a062d7a30189036600f81370289016e4de8b50808f03641f5801f00b60d4c03883293262011cac38b50808f0fac06c8071064e002402380fc81b3001c00f805b2342002419c80a10015016e05080070012036419c800b07d601c41938287029a0fa41f58071064e0d4c0a180d90142001c004801f05ae052c02d95871daa110407d414d87d604bc1a940fb80ba092c01f81570f5603ec2e5414b85ae0fac00f840906a5050e0a182d7026e53142524143803e318402380f3000e0364004833901420a1c09a8143028b5ebc543414387d605c4005413587d20b6404f40fb8fe2516c19c829726ce02ca06cc00700120fac00f814323ba014406c830d05ae04d481f81b30296446c045815d02c6432407d91fb007a0cec08c93d10376279c8ff92010a42275c6a8854927e10366023828707d2036496b903f02a2007c01a800701420024ac3815a81f7051481f40d9916a052c81f80fb13aa03648ba802b035604fc88d414b8366446c1148145835a45d20a1c2d1135a050cb2b89d5207e007c09a80a1000e00240d9911b2b0e0694864414385a204a209ac0e5028a04dc81f40478142001c00483eb003e0a241878315026a0e6c4ec804700ba052c0a6815701ca050c0aa815b844e43220aad58702a306cc88d4143801200fc19c824b0792211c41a87f329020e240a182092be2110439b860303ce168c31a9931245d0536004903f06720f2442387f3028657c40f39931209d052e00491a106720f2442387f3028657c40f399312349011e1818046828b46840758fa082870ce41258202826b0c0c094c28707d1028600f80a1030604dc2048184814304ac0038009050e0fac00f80a10aea2a4419696d302020274bd7896d01863b5418189d91e1e1aa4b6182cb0b1e26a4be18197033e4684a6e8339057102864ea801f030d001e1f5801f000e3b3cac38134800f0fac0508fbf003e46bc09a8129026e41a40d691832e6a001a09bc2d72de1001e1f59277003e46bc09b8129026a275483480e503c21faca31811927a2561c4eb84f921b249c42238006825346bc93d82a1037604a2050c3eb003e028409ad13b235e65540d589d5230502861f58009003e46bc075813703c21fa4a2d8135052e47ac12e82890fce1f0c3f6803b050e561c3bc814313960284be2953b243200c4b2b820d028a275c29092710dde27c42da927c82870fa4159992b056a41a4b049775035a06ec23c918324f6046411489d7164e142209bc8a32b0e316209ad6ff0166460c049812993aa41a202bc16900ad048677290c2823b12449be411187ba0f6460240f5af5a0fe2077c0f92a8e00ac06c40e7aeb2555c31640d78c025cd40d740d3a35e472c4f391d681a307048b340cb86762fac45f40ab86a2394423240a781aa0caa03ad2ab213e072c8b340378afe079401b853d00ea00742af8e9e806f190c00f803700ea02642c1857f03ca0e6c15789cb03de0f84af380a70ad202ac060c1291d9502ae0058097001200041b1825504e9029e2208469062e029c0058765001207cc055835d08f65fbc5aa40ab80022fac62882f305ea1f12053c0a715f25e1445e40a788f60e7494b40998afe07941f685bb010e00440aa854100ea07ac7654083b132504203cc38f005901b647f81ae80d31c442c784ef0482007cbc58cc10d91019ec6e86210bb1017e6e694010409013633b803501da395cac286c70d9a6104bb0404983de021c1fc40438576002201bc57f006d00be0d486728053272c005401d80420072011c65f0cba0b3a010c029009200845f7802317e6019c0044021805e00a4024804d062a2f2c33b802317e60d6427c86a1327e654c5148bbd0bd212f4236809706aa2fa4c6e802117c2078c5ce82b1034204ec0058f31029a20ba017c0290092010c3b283d3009a0c545ce83e901060fe2011c0290092008c2108bef000a2ef45e583590cbe00442a68ead0b7201b45f08be90db21be40174023832a0124014835917de197c5e58005177a1534a728ead0b7213642698be117d2008c37c96a1005f2274160402980be010c014835d005e013413284c906ee661447d943100d21d9427183692d423ab416740698b2e0dda014c05f005e0134024802906d213e417e84c90c7e1d9202fc71f0092010c02f80690016048419186fb05625f32034c02f009a01a410d8c77060d01a6017805f171a086c0028b9680bf00bc021867f00161e4401780430cfe002c02f823d0eca0e3c02484f90c720fa40a5405f809a010c33f800b06060ad4017838f07a20c9439b871f051213e431c85712ba204ec47c88fd105a1f8cab6836f048a) (q (ReplayFast.packedGroup 6 0x23e4a18882d1106010c1b783751afa53b43958ea280871c9c36f95690a22566cc8740318c86020c10b805102761c9c54b8017064a013c0188375071e0dbc67b83b9008500c602882170c86005c6be872b0062012c201404f842e190c027801680a3190c10b80171aee37746e0804fab22012e47b8047a60624f400e4043905620b498188f9276a18f4bec403d802e36f46c7866b324100e6a9081ee80631a5c3488dc880532dacbb1401380260ff200bc643066e00a400b8300805300a419f803900620c22014c33f0ae21c9c01c83092b9e23dc98183dd05fe0fc4014942a807300f401c833f0ae21c9cacc838f05fe0fc41ae81750086076c3c8854d29ca0ed43ac823708ce4c5c097852505b5010e1ee8cab0fca1f8431e9800807b00e419f835b06420f7409d87270a9a0cacac888fb11f250c4416836f06ea35f43958759332a0be201cc3dd067e15c4316803906b60b1c41688f901cd00e601c862d2b320eea01cc33f0c5a0c241dd8031806205cc02240318ae21c9cae788fd0fc60f7409d80a703b100a60ba835c802f16ec00b872f07ca0a7200bc57729e651a4353829c801f026c2788f0d02610036006800e802b13742c7400f800e0c6418d800f007207ba007c00f000e007c5fd4013800e07ba006c00d0096001c77481ee801f001c007979b003e0fdc006831502560c34005876526c200240af81f32d925f141ef8042801f001c00f800f0a32163cbdd821e801f001c095801d075e1944325830d003e01b2006c00703de007c28c85570b1d001e6108047001a0a1c1f58015000e0fa400b818d2c6a0a7caf64007803e002400380a1001a005414383eb001e561c1f4824d2185003e0048007002a003c08f833b01420a1c1f5802907d1003e0068013001e561c8794013800e003402389bd048a561c866400f802606ec0d680e5000e055c050800d008e017400a83eb001e42d487c81190252272c9e889d709f243bc22381e11df214e43f6803110c20de406a89a480631fac3f688352e2a0e1c42890e90e6e43ec45383152c350056023800d07d60c0c00a801782c64ea405d8050802b011c12e83eb06060034ac387790b460c3415a8013137a001c00f80152186433487981ad0376091485a90f904524f4428f8521011613e48778d51088e152431990fb0b8a1cec00b88b70c15005600f800d2b0e001c0a98013061a0c0c16c8031008e09741f58779056a01744de80a1007a00548e59229035a06ec122919525c208a49e8851f0a42022c27c92c91aa2152431992e3089204b200ac0090676561c02e81a5007a054c8d280d3048a16dc00a91c0806303940748c61013e4722009c047001a26f412e80a1000e002414383eb003e40e4009904f02ae091401883e12b0e1de4802833b00ae425c0278c61026a03ca02bc70d031900c60038047001a26f48278245003e40e40ab801304ba0284004828707d6015cac383e90ef240144e5833b2f8a013c01893a9212d015e63080c501e5014601897c4809f00f402e89e7214216dc8428015889a29d2009c007003e40e40068047014200241518c612b0e0694802400fab0e0036023825d0142001c00483eb003e004c144830306260a8c1528051002a06cc624800d18c2172c502961d04a600ec0278ef318ca066c0878121001e423c02b909708aa675202bc1691579003e01d8e4704621eec007400d80a200540d9801f00260c4c1818f2b008e0a9415183150512001c77980a100120a1c1f58c4918c22a1c2e5961d18ca066c122810f0242015c0549097211e091401d804f088e140c07194810019005600f801306260c0c7958051008e0a9415183150512001c779825d0142002414383eb00b63e5c624803b18c22a1c81c809301661eec42787cd0fb21e4c86180d923ae015c8e580dd027a005405491c5088e280c21782450b8616ac8d240a99d82045415280a881bb13e446e845d01224dc478d405788d2015a06cc04f04a626dc77a91c90662472a028c01f222e011c00982a31efa03ac1528289000e3bcc0508c49203a024c9c180b28027004c96b800701ba0384892824500a2007c88b80d91efa03ac01d8ef301423be400f80dd222e03647be80eb000e3bcc0509383003e037406c8f7d0026011c12e800907d603f409b80fb22ba457cbd1845522d103f600f901d021229c4477916281f7124c12e81370afa4572070c0132c3a011a06ec013008e587400380dd048a007c632801325ad037607d801f000e011c06e936901c20d940d58c6513aa45e2070c007008e0374a41833301f6004c12e80a101c203f418e40e181c2508a06ec0fb009e004c06c801f000e3bcc023825d0142037445a886b063a22a407081090366172c538803b03c23bcc3f587ed136e5dcc50285b721090376009801f000e011c18d80fd06ca587406e8c6481fb03ec00980d9003e001c05080fd18c2508c07d801300120a1c1e582ef00c20f0c1ab834d036606dcae5826d058903f618d80dc81f7004c06c801f000e3bcc02383eb00b64b5c00f8047000e03ec122961d234903ee00f8f970076318407d91c92072024c02780470142001c004810f218603f48eb811d08a2112c8e584e92381047601d87ab2e3e516c199975d114e470207ec01f23923e5c81c8c610076028400389b70f76329cbba40fb809e011c12e800707d6) (ReplayFast.packedGroup 6 0x21c9b08b250962163a04fc17d0089020e2d6801b01050246157804903de007c0264055801a0152041c6432ade0abc024807f803e0a9a036d2772f2e552489d859f21b101361748600806701f42c74023810209ec78f8e250239006e13d937f2b0a5664003817b00fe01b401985752b0a09ec9bf8007009a01b40098327055e0f2c2ed801b0206316c548802280673cac24980f704f1006e036801306ea0134acc827b26fe001c0008033001256140bd807f00361c4c15781730bb60ccc1cd828901062c0419681fb0eca0f244c3868f05ea1fe40588be1179a1fa43f28cd503c1020e03680132b0a09ec9bf800711420aa4b1680030ab501b6026958502f6006c0be827b26fe001c157959907960c9c2ed83ed051a272c4ec85f902ca083c2c0961d15fe316c03680370e6a04ac175406d801210d4011806d1dc5013613d937f000e0132011c00500460a145da8293177901ae0dc9068804f1bfc67083d9190d000e035858f013a1564bb098c1082a000c20c80ff041e13cc388807b02f609eca888027000e238c105856880d715d42a5854d0a9e01ac088809f0242038402880bb0106194404882610c6210b4b42870d042211bc27b409f80d6044404e85592c0e15fc2a7854b0aea016406b80bf31821a0c20a802509d20cb400e817b0752009c9b9820b050501ae2bf854f0a9a152c2ba8577051203142ac97350946029454880c707ea543ca7f8af104d20ad404f895500020aa45ec81fb145e0a14002806b130e2ed2063ca710b9624d424397a91a0503162bf80fb0ac211dca178b02813f021404f899f01cd02960908081014a038402886512a1e0ab202cd6070afe035c088973514e202742ac854d0aee031c061810100021ab450280e7018a19f46c581550baa17349ab8059326d055673585c108e50446b03857f01f71ba454340b38102003405980130152044407d858e82a758cca7a4151851a004a09ac00b0eca1a640a2857301aa04d20a2c4c9169a17445e34135a0ca0cec80040f181e20f141e082e481e32fdc1e3838c814f490410e8ad923f22fda03dc145026203c4aa48e9f00f6051409a80f12ec232dc1f4407b8262051407895491b0a5e5400f81e303ca00241db8277014e01ecbb08e792e8e1a0c2ad85812e4e5e84778407bab820aa4c6a807a829b3ff40d18f4e826b04d40a2414b801a0fe20a2c0f10262051457d9361002505160788ed5065a04c20a1cd25022a2bea09ecaff05522544b6d4137a556071484f4135826200b40f740f1801204d40988ecb069603c40c981a71f0a03fc73c8560826b04c40c181312c0e3b5c0c241318c860072023c0070001005e3558046802b005400b406980d2005a065c6ab0195019e0338016809b013400b405f80be005a082c105002d04be1738016825b1aac171412b8d5606d2094c195002d03b60768016806b00d400b41218466005a08fc241002d00f601e8016823b0cf400b41198a3a005a088c557002d00360068016821f1b3400b41099452005a083d89f002d03f6c95801681f736e400b40f39cfe005a075ce1b002d03a66e6801681cf1aac71140e59cae005a071cce7002d0386188801681bb0c5c00b40d98d5622d2069c421002d0316355836c81775e0400b40b396c6005a054d3ad002d029e4d38016814b3c4400b408f811e005a050c6ab2c35027e35586328137185c00b40938c2a005a045c69f002d020e34e8016810319dc00b407d89ae005a036c6ab0c55018e26f801680b71b1c00b40578d86005a028c6c9002d013e73d92c48097044403040198e96006200ac54b002900f6006992e80430084040403184ce05ba014c54d046e018cc028dad28121614b678589020e117c38284e080331d142a34017809600641578643042e005c0148ddd027600c43208dbd0aca458a018c2170c86006415780291bba04ec6e8804b002e00c431686f3261226a424b93d11bd600f463585f1078e23ac411807d1a2a5664052999f199d00f66e885ad014a649c6674029809600641cd847b042e00c4316871b002e1bcc32195d111ee239c2f887fd007a37041108c53261226a42d681731baa0fbc0148cbc807b012c00b80310c5a1bcc00c839b08f6085cae888f711ce1ff42f888fd0fc60f7409d804f1b3231042d68045007a32ba027c21702764c240b9978f03b6190c98493d10302012e00c82af073611ec018862d0c86085c5e88bc502762fbc1ee95d111f223f441687e31e62002cacc8765008a00f606a987a8033012c3218083152e00f4018821700a204ec54b862d0c86005c00c95d11ade23ec47c88f70d2e21dc41688e71e6233a4388865b229a458c73e83e9000e0ad4000804f1a661594978882909860a2c1e4861f05f5013e10b80310c5a0064ae888f711ce190c00b9309135205cc6bf978f2952067c00e403d842e005c018862d0de6190c6c78325003a00f4c9089a9142d012e3218577082608b432b94f12a1e124c021c2d3006e0642018c54d046e010c01893072a92059c4d482be80630114018404788c605acace404380620c9c98a838f025e1534a7680131b5a05ac0f28072806328d42a6821700a204ec3938a970c86005c3818dad0cb65c5c0188d8f1ba20c94021836f008e20aa021c13b06ea35f439596931bed00c63218083042e014409d8727152e00c46b7959111f6))) (q (ReplayFast.packedGroup 6 0x5cc008800d00aa01441f0950f0bd21d9471095cf11f650c400981db03c60794bb18025063d004e006803100250046321801d000a04a400d400b8c860074005801b000a02e4014400b825200160088643003a0abc04b8005003628bc00481f3001601240f782ef003e098c01184bd164a163a005c68b0c8600741578005145e025c3bf88fb272e0044005801b07960f840a287652bb2011a008c643003a0014acc87650c72004400082f1008d0046003807e800b190c00e854d000a0f84acc802b046e0aacaa4803529c90016002854d0c86007415787650c26014c0f1801f0022079400094ed0c9a0bc416e827b07620bac11b846303625522029c70329ca4cc401a865b150d00ae01585892f2a0136bcb8066808f007400d80528063163c06e80510062017c4594035808e04a401a82ef0b020ff400c804d008e00d4bdd857d0b0204c41cb838f072a565ca909307015a1d944fa80051c4a04b417a80d5200a426c0358f5a809b011c00c803505de160402683fd072e0e5405682de809b006401a97bb0b020bc43b2813105de0ff414083e10099011e00c8131006a0bbcbdd85810036011c1fe805305e21d941f081ff02c21802023c07d000500d6bdd8581008e190c10f4023874616cc04040198afa160401a8023003226e43ac9307072202b403740198b0200d40118019002500d62c0832d0b0200244c080351c4900f673a8afa804715f411b4021804600f4ac38a911daa0e9c0108c94807b581c5484023865a00d401180a32c0e32e458380e701b500d626c80328047000419680232b0e31cc5024023865a008c019ca911daa006cbc240239352039a010c7490b1d000e00780030afe1604011806900f5000e0118029001e15d401080431522389400198708047008c041803500da00341fa8561010a018c08683fd29ca2c92011c00d001e15d42b5801501d6008c2c0857f03c6034c08f81e5007a03a40288025006615842e780c92a920bac9868e6100023a7c05587648047003c075800d0aea016c2c780630c822a1c011960d00122a441098765169e01845a6813b05a9016e006857d00b6014201ed7932da611d476f80f28053003c03a8581007a00a42b0403d810e00f403a800f0b0204a40328575002a5d8474f81652a92007c0288069004a173a043c1e500e900f603a800f0b0204a403285750ad6005400e8bd7177a00f45ad98710f065c5c0228ec70682002414a81f0810703e41fa40758252019400785750ad600542c78075003a00f4076808183e6002203ac04300df389454840658a9a003c2be857f0aea019403780d72c0e01d4a7f805115223cd400e40758556010c00e406f801e01942bf857500de01b42b0960707c2050c00e406f801a003c2be8065021215fc2ba805102320374ab18a873052153c24d4065801e15f400680e900ca543c2b04065801e15f400a857f001a01442ba805b2f16007403d97f3008602cc10c9829126a172c0ce8d4b03d9016e01a87f707f9004603c80108053007c074400f8052190c02d802b2bce5e5403380650c86002401583cb00b65e540b9801b055e076c1f0803707da003caa481f304fe04d407897630755003e02d81e503c605ec2c6800f0b0a117c066406580b600dc032406780ea34b483e81cd2299019603d87110311016e321805b03fa00aa02dc49327a200aa02bc3df07ba0d5a021c2350169009604d80930049005603285bb0f16502439782af0e521bac371808b001a0f942ae8dc7008600542ad8589107a601402b805b020a153c033808f1232098408a81f9026501b63248c4900d9019604594f2805701bc0a3807b00ca02040a380830056070c0e3901d0012581c7be818f026101960a38083005607240e180652c0e4534ac38cc902610196041802b039202f2015c06f010e561c00f806507da0544aa3802b2ebe1d5a032c0872b0e019404496071675022609b808280cb01bc04380830262019409b4087810603449558009037e01bc1f6927b00de007c000806f0106021c0c78095056a5792043d6071fe10196077828100c9020e041806f231a466c0e88b132055020e03783ed028e01ec321853f2da62c4c046406f80de1622040c3ed022501be5768147043201ea036c8f301d101ae2b38895112e1f343de973d0245006e04180330ad6001c13c960700d609ec009801b02a6227a00dc01b00d6004cca08083006615ac1f095211e5501ae019856b04290196bcb95332a8d00ce00d803304f616b400383132af60242019c03d00660a3413c960700c900ce01e827b00d601b404080e30ab200cc2c09761021e127a019c27b01c6006c1fe994101522c94019960c80db00f4035801b04f601b49b08eda80db00241968e9f0b0203fcbb097470d065c9c0508ef080d701ac2ba801b04f60ec437386eb02362a1c75b8eca80d7006c2d6827b2c0e53140728b0300d6595c09e8ac680d716b4a87403d8b5a027c06f8083000e0abc00d800b04f600f40728c5b226e00140378285177a049c5da403d808a027c04180070b5a006c13d806d010a022406188e3260e587412f8261007a0ff400385ad0eca006c005828d0b020024065806a80db011404f8083000e006c005864327a2021c1fe828d006e552407f97610b0215a42ac8683160a1104231936f021e002406592772a9a01b2043c2af0036) (q (ReplayFast.packedGroup 5 0x3b54692803c8017002c006c009065a0454009800d1a49004e19680090002004476a800f07d203f400c811900a2042c2c7816900810046196800d8012000409781690b1200642c74009a612000c000c001065a0044000858f001e002400680132c0e040402c802101ad004e0008a90801b0044000800929ca00ca000c00f001215d49e880110afe003402e801302ca552400f83330e22000400381e51daa13bc09c9717002e006c00e915d22be455c6288f7d203a1144243837d007612b471f913a803b000409c801d25a63b347f492c91cc20df401d84452452091c93b401d800204e400e80731cc20df41308023007e00ec7d04023816e4b14938922708a2091a00ec00102722ffc027803b016d006e11f82510492093c0399201069e49f200bc0010272458c59b92d925be3fbc721814f00e612cc01d823f0bb9004e0048e9f2f0e5d8434180ff013a00340078011000e078c00f807b30be12742448a930aee5c9c1f68c0900e6081c59f400daf2a0026765800f008615d4041800907da0502004c00d0022003c021800700f6007c0f281e30aea579c2b08537001239e4194801700e100360078043000e01ec388857f00f200743ac800d08c636b2008c0110b02003a008c0110b12006402140118afa003a006c56117fa13ba003c00f001a006c02297872f2e002c1f680070022002400989cb13b216040b28017800a00dc0f285751dc65d2c05084a10f06088428d8e4280270014aa480c080230014006801b008a5e1c00583e128de5e5c0b983ed03b6001c157801113b255242c0857515ae078c01b81e500a20094b1f98ed11720804039823f002601dc11180a70292005c9cc84b30d0e11140d190da802f01dcc2d814d14120af490d4013800a07cc078817907550046005800d0036001c0f1803703ca160408f8051261a0984039857a801b011400583ed074e078c01b81e501a61d64067840f024a005c175400b8022003415585750016007cbd68db280170abc0058c8f0091002e15580050016004cbc280091f9e069c954401383ca0fe2008c2ab00160044177801f06060c2c00297851f1602ba006c013001a0aaa009cb13009a0aaa005c0290796052c1e582af002600a401593212afe0eb419783cb0016012c01383c3158204fca7a802280570f2c014801301ea0f2c01c8a3b005300a400982af0012001400583cb005a0f1c647804a80530f2c0f7402381b20fca00ec037000a01e40ac87588027004c181801f2b320f2c0f7940507960014bd7811715f5004e1e58011ab320abc024400d841a00ba005c0571b620f641a640058c860074005877d000a003c022856b006a) (ReplayFast.packedGroup 1 0x140008011000e0006000800b001e0024006809d000216040838002801b0024c2f807b0e2205fc08a849d013213ca005c01500120cb408a800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39009 : (runProg 6 (evenMask 217) (s39009,get4 s39009 0) p39009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h91 h94 h96 h103 h106 h109 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u112 (R u109 (R u106 Z2375 106) 109) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s39009 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,Z6898,(R u1 Z4 1)⟩,⟨Z882,Z4297,(R (R Z7566 u64 64) u128 128),Z882⟩,⟨(R u1 Z1663 1),Z5070,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2679,Z5870,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z167 68),Z3696,Z7010,(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),Z4480,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u117 Z1064 117)⟩,⟨Z1931,Z5204,Z1931,Z1931⟩,⟨(R u117 Z2788 117),Z6238,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3894 u78 78),Z7176,(R u68 Z372 68)⟩,⟨Z1209,Z4690,Z1209,Z1209⟩,⟨Z2196,Z5403,Z2196,Z2196⟩,⟨(R u121 Z2974 121),(R Z6538 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z653,Z4153,Z7351,Z653⟩,⟨Z1410,(R Z4794 u78 78),Z1410,Z1410⟩,⟨(R u112 Z2489 112),Z5574,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R Z3233 u64 64),(R Z6775 u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3564,Z6919,(R u65 Z23 65)⟩,⟨Z915,(R Z4324 u91 91),(R (R (R Z7596 u64 64) u94 94) u128 128),Z915⟩,⟨Z1761,(R Z5096 u91 91),Z1761,Z1761⟩,⟨Z2705,Z6010,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z208 65),Z3776,(R (R Z7036 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1108,(R Z4529 u103 103),(R (R Z7786 u64 64) u128 128),Z1108⟩,⟨(R Z1972 u110 110),Z5232,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2836 117),(R Z6334 u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z461,(R Z3986 u78 78),Z7220,Z461⟩,⟨(R u57 Z1239 57),Z4713,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2234,(R Z5422 u91 91),Z2234,Z2234⟩,⟨(R u57 Z3012 57),Z6634,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z669,Z4186,(R (R Z7410 u64 64) u128 128),Z669⟩,⟨Z1470,(R (R Z4815 u78 78) u103 103),Z1470,Z1470⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5676,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3333,(R (R Z6805 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3594,Z6959,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R Z4357 u91 91),(R Z7646 u94 94),(R u4 Z973 4)⟩,⟨Z1818,Z5134,Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z6082,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3809,Z7079,(R Z275 u78 78)⟩,⟨Z1146,(R Z4549 u103 103),(R (R Z7817 u64 64) u128 128),Z1146⟩,⟨Z2033,Z5298,Z2033,Z2033⟩,⟨(R Z2906 u128 128),(R (R Z6398 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4008 u78 78) u103 103),(R Z7251 u94 94),(R Z543 u91 91)⟩,⟨Z1310,Z4732,Z1310,Z1310⟩,⟨(R u112 Z2273 112),(R Z5494 u91 91),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3075 u64 64),Z6702,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4217,(R (R Z7467 u64 64) u128 128),(R u15 Z717 15)⟩,⟨Z1517,(R (R Z4853 u78 78) u103 103),Z1517,Z1517⟩,⟨Z2611,(R Z5721 u103 103),Z2611,Z2611⟩,⟨Z3380,(R Z6839 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3645,Z6985,(R u4 Z147 4)⟩,⟨(R u68 Z1012 68),Z4404,(R (R Z7687 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨(R u68 Z1859 68),Z5182,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),(R Z6154 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z334,Z3866,(R (R Z7133 u94 94) u110 110),Z334⟩,⟨Z1172,Z4617,(R (R Z7847 u64 64) u128 128),Z1172⟩,⟨(R Z2079 u103 103),(R Z5326 u91 91),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2929 57),Z6474,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4040 u78 78),(R Z7287 u110 110),(R u68 Z580 68)⟩,⟨Z1346,(R Z4770 u78 78),Z1346,Z1346⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z5526,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6736,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4252,Z7510,(R (R Z784 u32 32) u48 48)⟩,⟨(R u96 Z1581 96),(R Z4893 u78 78),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2661,Z5815,Z2661,Z2661⟩,⟨Z3462,(R Z6870 u110 110),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,Z6902,(R u1 Z9 1)⟩,⟨Z890,Z4303,(R Z7574 u110 110),Z890⟩,⟨(R u65 Z1698 65),Z5074,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2684,Z5958,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z171 68),Z3726,(R Z7018 u110 110),(R u68 Z171 68)⟩,⟨Z1076,Z4494,(R (R (R Z7753 u64 64) u94 94) u128 128),Z1076⟩,⟨Z1942,(R Z5208 u91 91),Z1942,Z1942⟩,⟨(R u53 Z2807 53),Z6270,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3930 u103 103),(R (R Z7187 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u96 Z1213 96),Z4696,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2207,Z5407,Z2207,Z2207⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z6554 u94 94) u110 110),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z657,Z4168,(R Z7359 u94 94),Z657⟩,⟨(R Z1420 u32 32),(R Z4798 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),Z5580,(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩,⟨Z3255,(R Z6783 u94 94),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,(R Z6928 u110 110),(R u65 Z27 65)⟩,⟨Z924,(R Z4333 u91 91),(R (R Z7626 u64 64) u128 128),Z924⟩,⟨Z1776,(R Z5100 u91 91),Z1776,Z1776⟩,⟨Z2710,(R (R Z6025 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z218 65),Z3783,(R Z7049 u110 110),(R u65 Z218 65)⟩,⟨(R Z1123 u94 94),(R Z4534 u103 103),(R (R (R Z7793 u64 64) u110 110) u128 128),(R Z1123 u94 94)⟩,⟨Z1978,Z5249,Z1978,Z1978⟩,⟨(R Z2857 u103 103),(R (R Z6346 u64 64) u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z469,(R (R Z3991 u78 78) u91 91),Z7231,Z469⟩,⟨(R u121 Z1270 121),Z4717,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2238 u105 105),(R Z5428 u91 91),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R u121 Z3026 121),Z6647,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z677,Z4191,(R Z7430 u110 110),Z677⟩,⟨Z1487,(R Z4822 u78 78),Z1487,Z1487⟩,⟨Z2582,Z5693,Z2582,Z2582⟩,⟨Z3341,(R Z6819 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3602,Z6963,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R Z4362 u91 91),(R Z7656 u110 110),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),(R Z5142 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3828,(R (R Z7094 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1155,Z4598,(R (R Z7826 u64 64) u128 128),Z1155⟩,⟨Z2046,Z5306,Z2046,Z2046⟩,⟨(R Z2910 u128 128),Z6414,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4025 u78 78),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u4 Z548 4)⟩,⟨Z1316,(R Z4754 u78 78),Z1316,Z1316⟩,⟨Z2278,(R Z5498 u91 91),Z2278,Z2278⟩,⟨Z3092,Z6718,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z721 15),Z4233,(R (R Z7478 u64 64) u128 128),(R u15 Z721 15)⟩,⟨(R Z1521 u32 32),(R (R Z4857 u78 78) u103 103),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2635,(R Z5743 u103 103),Z2635,Z2635⟩,⟨Z3412,(R Z6846 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3672,(R (R Z6991 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1018,Z4411,(R (R (R Z7696 u64 64) u94 94) u128 128),Z1018⟩,⟨(R u68 Z1864 68),Z5188,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z6174,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3875,(R (R Z7151 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1179,Z4674,(R (R Z7852 u64 64) u128 128),Z1179⟩,⟨(R u106 Z2177 106),Z5336,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2936 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4046 u78 78),(R (R Z7292 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1358,(R Z4778 u78 78),Z1358,Z1358⟩,⟨(R (R (R Z2371 u42 42) u45 45) u48 48),Z5530,(R (R (R Z2371 u42 42) u45 45) u48 48),(R (R (R Z2371 u42 42) u45 45) u48 48)⟩,⟨(R Z3179 u64 64),Z6742,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4266,Z7516,(R u1 Z814 1)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z4897 u78 78),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2666,Z5858,Z2666,Z2666⟩,⟨Z3470,(R (R Z6877 u64 64) u128 128),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3542,Z6908,(R u1 Z14 1)⟩,⟨Z897,Z4308,Z7581,Z897⟩,⟨(R Z1736 u42 42),Z5084,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2694,Z5974,Z2694,Z2694⟩⟩,⟨⟨Z175,Z3732,(R Z7023 u110 110),Z175⟩,⟨Z1087,Z4502,(R (R Z7763 u94 94) u110 110),Z1087⟩,⟨Z1951,(R Z5219 u91 91),Z1951,Z1951⟩,⟨(R u53 Z2817 53),Z6294,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3963,(R Z7198 u110 110),(R u1 Z392 1)⟩,⟨Z1221,Z4701,Z1221,Z1221⟩,⟨Z2215,Z5412,Z2215,Z2215⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6578,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z661,Z4173,Z7385,Z661⟩,⟨Z1435,(R (R Z4804 u78 78) u91 91),Z1435,Z1435⟩,⟨Z2507,Z5584,Z2507,Z2507⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6789 u110 110),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,Z6937,(R u65 Z31 65)⟩,⟨Z941,(R Z4347 u91 91),(R Z7633 u94 94),Z941⟩,⟨Z1790,Z5109,Z1790,Z1790⟩,⟨Z2716,Z6046,Z2716,Z2716⟩⟩,⟨⟨Z248,Z3789,(R Z7058 u94 94),Z248⟩,⟨(R Z1127 u94 94),(R Z4540 u103 103),Z7800,(R Z1127 u94 94)⟩,⟨Z1990,Z5255,Z1990,Z1990⟩,⟨(R Z2881 u64 64),Z6358,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3995 u78 78),(R Z7238 u94 94),(R Z487 u78 78)⟩,⟨(R Z1282 u91 91),Z4723,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2250,(R Z5448 u91 91),Z2250,Z2250⟩,⟨(R u121 Z3037 121),Z6666,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4196 u91 91),(R Z7444 u94 94),(R u15 Z709 15)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z4838 u78 78) u103 103),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2598,Z5697,Z2598,Z2598⟩,⟨Z3355,(R Z6825 u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3627,Z6971,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R Z4368 u91 91),Z7668,(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),Z5159,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),Z6114,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z296 15),Z3837,Z7109,(R u15 Z296 15)⟩,⟨Z1160,Z4605,(R (R Z7832 u64 64) u128 128),Z1160⟩,⟨(R Z2056 u48 48),Z5310,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2917 57),(R Z6434 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4029 u78 78),Z7272,(R u4 Z557 4)⟩,⟨Z1329,(R Z4762 u78 78),Z1329,Z1329⟩,⟨(R u106 Z2282 106),(R Z5503 u91 91),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3099 u128 128),Z6722,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z725 15),Z4241,(R (R (R Z7485 u64 64) u110 110) u128 128),(R u15 Z725 15)⟩,⟨Z1566,(R Z4872 u78 78),Z1566,Z1566⟩,⟨Z2646,(R Z5749 u103 103),Z2646,Z2646⟩,⟨Z3418,Z6860,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3680,(R Z6998 u94 94),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),Z4417,(R (R Z7717 u64 64) u128 128),(R u53 Z1038 53)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5192,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2780 117),Z6206,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3879,(R (R Z7162 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1186,Z4681,Z1186,Z1186⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),Z5354,(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨Z2946,Z6498,Z2946,Z2946⟩⟩,⟨⟨Z595,Z4126,Z7305,Z595⟩,⟨Z1366,(R Z4782 u78 78),Z1366,Z1366⟩,⟨(R u15 Z2420 15),(R Z5539 u103 103),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3183,(R (R Z6747 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z845 65),Z4277,(R Z7535 u110 110),(R u65 Z845 65)⟩,⟨(R u96 Z1649 96),(R Z4901 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2670,Z5862,Z2670,Z2670⟩,⟨Z3489,(R (R Z6882 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z6914,(R u1 Z18 1)⟩,⟨Z908,Z4312,(R (R Z7587 u64 64) u128 128),Z908⟩,⟨(R u106 Z1749 106),(R Z5088 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2700,(R Z5990 u94 94),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z182 1),Z3749,(R Z7031 u110 110),(R u1 Z182 1)⟩,⟨Z1098,Z4510,(R (R (R Z7768 u64 64) u94 94) u128 128),Z1098⟩,⟨Z1963,(R Z5224 u103 103),Z1963,Z1963⟩,⟨(R u53 Z2821 53),(R Z6310 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3981 u78 78),(R Z7205 u94 94),(R u65 Z424 65)⟩,⟨(R u96 Z1226 96),Z4706,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2224,Z5416,Z2224,Z2224⟩,⟨(R u57 Z3002 57),Z6606,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z665,Z4180,Z7395,Z665⟩,⟨(R Z1444 u91 91),(R (R Z4810 u78 78) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5659 u103 103),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3317,Z6795,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3586,(R (R Z6945 u64 64) u128 128),Z35⟩,⟨(R Z967 u91 91),(R Z4353 u91 91),Z7640,(R Z967 u91 91)⟩,⟨(R Z1814 u103 103),Z5113,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2724 53),Z6074,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z253,Z3797,(R Z7072 u94 94),Z253⟩,⟨Z1132,(R Z4544 u103 103),(R (R Z7807 u64 64) u128 128),Z1132⟩,⟨Z2002,(R Z5267 u103 103),Z2002,Z2002⟩,⟨Z2897,Z6374,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z506 15),(R Z4004 u78 78),Z7246,(R u15 Z506 15)⟩,⟨Z1299,Z4727,Z1299,Z1299⟩,⟨(R Z2267 u48 48),(R (R Z5461 u91 91) u103 103),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3068,(R (R Z6686 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z713 15),Z4206,(R Z7451 u94 94),(R u15 Z713 15)⟩,⟨Z1507,(R Z4846 u78 78),Z1507,Z1507⟩,⟨Z2607,Z5702,Z2607,Z2607⟩,⟨Z3373,Z6831,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3637,Z6976,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),Z4386,(R (R Z7677 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),Z5178,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6130 u94 94),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z328 u79 79),Z3859,(R (R Z7127 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1164,Z4610,(R (R (R Z7839 u64 64) u110 110) u128 128),Z1164⟩,⟨(R u112 Z2071 112),(R Z5321 u91 91),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2921 57),(R Z6454 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4036 u78 78),Z7278,(R u4 Z564 4)⟩,⟨Z1338,(R Z4766 u78 78),Z1338,Z1338⟩,⟨(R u109 Z2336 109),(R Z5507 u91 91),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R Z3103 u128 128),Z6728,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z731 15),Z4246,(R Z7491 u94 94),(R u15 Z731 15)⟩,⟨(R u15 Z1570 15),(R Z4889 u78 78),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2657,Z5811,Z2657,Z2657⟩,⟨Z3425,(R Z6865 u110 110),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3686,(R Z7005 u110 110),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),(R Z4472 u103 103),(R (R (R Z7729 u64 64) u110 110) u128 128),(R u117 Z1056 117)⟩,⟨Z1924,(R Z5197 u103 103),Z1924,Z1924⟩,⟨(R u117 Z2784 117),Z6222,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3883,(R (R Z7171 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1205,Z4685,Z1205,Z1205⟩,⟨Z2189,(R Z5370 u103 103),Z2189,Z2189⟩,⟨(R u57 Z2951 57),Z6521,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z613 15),Z4142,(R (R Z7331 u64 64) u128 128),(R u15 Z613 15)⟩,⟨Z1398,(R Z4787 u78 78),Z1398,Z1398⟩,⟨(R u112 Z2433 112),Z5556,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R (R (R (R Z3208 u94 94) u110 110) u125 125) u128 128),Z6758,(R (R (R (R Z3208 u94 94) u110 110) u125 125) u128 128),(R (R (R (R Z3208 u94 94) u110 110) u125 125) u128 128)⟩⟩,⟨⟨Z859,Z4291,(R (R Z7556 u64 64) u128 128),Z859⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5058 u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2674,Z5866,Z2674,Z2674⟩,⟨Z3498,Z6886,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,Z6899,(R u1 Z5 1)⟩,⟨Z885,Z4298,Z7567,Z885⟩,⟨(R u1 Z1668 1),Z5071,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2680,Z5871,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z168 68),Z3719,Z7013,(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),Z4490,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u117 Z1067 117)⟩,⟨Z1935,Z5205,Z1935,Z1935⟩,⟨(R u117 Z2789 117),Z6246,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3906,(R Z7178 u94 94),(R u68 Z373 68)⟩,⟨(R u96 Z1210 96),Z4692,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2198,Z5404,Z2198,Z2198⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6542 u94 94),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z654,Z4154,(R (R Z7352 u64 64) u128 128),Z654⟩,⟨(R Z1415 u32 32),(R Z4795 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 Z2498 112),Z5576,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R Z3234 u64 64),Z6776,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3566,Z6920,(R u65 Z24 65)⟩,⟨Z916,(R (R Z4325 u91 91) u103 103),(R Z7601 u110 110),Z916⟩,⟨Z1765,(R Z5097 u91 91),Z1765,Z1765⟩,⟨Z2706,(R Z6014 u110 110),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z212 65),Z3778,Z7038,(R u65 Z212 65)⟩,⟨Z1114,(R Z4530 u103 103),(R Z7787 u110 110),Z1114⟩,⟨(R Z1974 u110 110),Z5233,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2843 117),Z6338,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z3987 u78 78),(R Z7223 u110 110),(R Z462 u42 42)⟩,⟨(R u57 Z1242 57),Z4714,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,(R Z5425 u91 91),Z2235,Z2235⟩,⟨(R u57 Z3013 57),(R Z6638 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z670,Z4188,Z7421,Z670⟩,⟨Z1471,(R Z4817 u78 78),Z1471,Z1471⟩,⟨Z2560,Z5677,Z2560,Z2560⟩,⟨Z3335,Z6809,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,Z6960,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R Z4358 u91 91),(R (R Z7648 u94 94) u110 110),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z5135,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z6090,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3823,(R (R Z7081 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1151,(R Z4550 u103 103),(R Z7819 u110 110),Z1151⟩,⟨Z2034,Z5300,Z2034,Z2034⟩,⟨(R Z2907 u128 128),Z6402,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4013 u78 78),(R Z7252 u94 94),(R (R Z544 u79 79) u91 91)⟩,⟨Z1311,(R Z4751 u78 78),Z1311,Z1311⟩,⟨(R u112 Z2274 112),(R Z5495 u91 91),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3086,(R (R Z6710 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z718 15),Z4220,(R Z7470 u110 110),(R u15 Z718 15)⟩,⟨Z1518,(R (R Z4854 u78 78) u103 103),Z1518,Z1518⟩,⟨Z2613,(R Z5722 u103 103),Z2613,Z2613⟩,⟨Z3382,(R Z6841 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3647,Z6987,(R u4 Z149 4)⟩,⟨(R u68 Z1013 68),Z4406,(R Z7689 u94 94),(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),Z5185,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z6162,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3868,(R Z7135 u94 94),(R u4 Z335 4)⟩,⟨Z1176,Z4618,(R (R Z7848 u64 64) u128 128),Z1176⟩,⟨(R u57 Z2097 57),Z5328,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2930 121),(R Z6478 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4042 u78 78),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u68 Z581 68)⟩,⟨Z1347,(R Z4772 u78 78),Z1347,Z1347⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z5527,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3158,(R Z6738 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z803 96) 112),(R Z4254 u91 91),(R (R Z7511 u64 64) u128 128),(R u112 (R u96 Z803 96) 112)⟩,⟨(R u96 Z1583 96),(R Z4894 u78 78),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2662,Z5855,Z2662,Z2662⟩,⟨Z3465,Z6871,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3538,Z6905,(R u1 Z11 1)⟩,⟨Z891,Z4304,Z7576,Z891⟩,⟨(R Z1706 u105 105),(R Z5077 u103 103),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2690,Z5962,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z172 68),Z3727,Z7019,(R u68 Z172 68)⟩,⟨Z1078,Z4496,(R (R Z7755 u94 94) u110 110),Z1078⟩,⟨Z1947,(R Z5210 u91 91),Z1947,Z1947⟩,⟨(R u53 Z2808 53),Z6274,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z384,Z3938,(R Z7192 u94 94),Z384⟩,⟨(R u96 Z1216 96),Z4697,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2210,Z5408,Z2210,Z2210⟩,⟨(R u121 Z2979 121),(R Z6558 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z658,Z4169,(R (R (R Z7361 u64 64) u94 94) u128 128),Z658⟩,⟨(R u96 Z1431 96),(R (R Z4799 u78 78) u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),Z5581,(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩,⟨Z3256,Z6784,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,(R (R Z6931 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z935,(R Z4336 u91 91),(R (R (R Z7629 u64 64) u110 110) u128 128),Z935⟩,⟨Z1782,(R Z5101 u91 91),Z1782,Z1782⟩,⟨Z2713,(R (R Z6026 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u65 Z219 65),Z3784,Z7050,(R u65 Z219 65)⟩,⟨(R Z1124 u94 94),(R Z4536 u103 103),(R (R Z7795 u64 64) u128 128),(R Z1124 u94 94)⟩,⟨Z1982,Z5252,Z1982,Z1982⟩,⟨Z2859,(R (R Z6347 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z3992 u78 78) u91 91),Z7232,(R u106 Z470 106)⟩,⟨(R u121 Z1271 121),Z4718,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2239 u105 105),(R Z5429 u91 91),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u121 Z3027 121),(R (R Z6650 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4192,(R (R Z7433 u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4823 u78 78),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2583,Z5694,Z2583,Z2583⟩,⟨Z3351,Z6820,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3603,Z6964,Z88⟩,⟨(R u4 Z984 4),(R Z4364 u91 91),(R (R Z7659 u64 64) u128 128),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),(R Z5145 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),Z6102,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z281,Z3829,Z7098,Z281⟩,⟨Z1156,Z4600,(R Z7827 u110 110),Z1156⟩,⟨(R Z2052 u48 48),Z5307,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2911 u128 128),Z6422,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4026 u78 78),(R Z7261 u110 110),(R u4 Z551 4)⟩,⟨Z1317,(R Z4756 u78 78),Z1317,Z1317⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z5499 u91 91),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3093,Z6719,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z722 15),Z4234,(R (R Z7482 u64 64) u128 128),(R u15 Z722 15)⟩,⟨Z1553,(R (R Z4858 u78 78) u103 103),Z1553,Z1553⟩,⟨Z2639,(R Z5745 u103 103),Z2639,Z2639⟩,⟨Z3413,(R (R (R Z6847 u64 64) u94 94) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3674,(R Z6994 u94 94),(R u4 Z153 4)⟩,⟨Z1023,Z4413,(R (R Z7704 u64 64) u128 128),Z1023⟩,⟨Z1871,Z5189,Z1871,Z1871⟩,⟨(R u53 Z2761 53),Z6178,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3876,(R Z7154 u110 110),(R u4 Z345 4)⟩,⟨Z1180,Z4677,Z1180,Z1180⟩,⟨(R u106 Z2178 106),Z5337,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2938 121),(R (R Z6491 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4048 u78 78),(R Z7297 u94 94),(R u68 Z589 68)⟩,⟨Z1361,(R Z4779 u78 78),Z1361,Z1361⟩,⟨Z2401,Z5531,Z2401,Z2401⟩,⟨(R Z3180 u64 64),(R Z6744 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4269 u103 103),(R (R Z7521 u64 64) u128 128),(R u1 Z823 1)⟩,⟨(R u96 Z1637 96),(R Z4898 u78 78),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2667,Z5859,Z2667,Z2667⟩,⟨Z3471,(R Z6878 u110 110),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3543,Z6910,(R u1 Z15 1)⟩,⟨Z901,Z4309,Z7582,Z901⟩,⟨(R Z1738 u42 42),Z5085,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2697,Z5978,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z176 1),Z3742,Z7024,(R u1 Z176 1)⟩,⟨Z1088,Z4505,(R (R Z7764 u94 94) u110 110),Z1088⟩,⟨Z1954,(R Z5220 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2818 53),Z6298,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3970,Z7199,(R u65 Z415 65)⟩,⟨(R u96 Z1222 96),Z4702,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2220,Z5413,Z2220,Z2220⟩,⟨Z2999,Z6582,Z2999,Z2999⟩⟩,⟨⟨Z662,Z4174,(R (R Z7387 u64 64) u128 128),Z662⟩,⟨Z1436,(R (R Z4807 u78 78) u91 91),Z1436,Z1436⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5585,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6790,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R Z6942 u110 110),(R u65 Z32 65)⟩,⟨Z956,(R Z4348 u91 91),Z7635,Z956⟩,⟨Z1799,Z5110,Z1799,Z1799⟩,⟨Z2717,Z6053,Z2717,Z2717⟩⟩,⟨⟨Z249,Z3791,Z7065,Z249⟩,⟨(R Z1128 u94 94),(R Z4541 u103 103),(R (R Z7802 u64 64) u128 128),(R Z1128 u94 94)⟩,⟨Z1995,Z5256,Z1995,Z1995⟩,⟨(R Z2883 u64 64),(R Z6362 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z493,(R Z3996 u78 78),Z7242,Z493⟩,⟨Z1288,Z4724,Z1288,Z1288⟩,⟨Z2252,(R Z5450 u91 91),Z2252,Z2252⟩,⟨(R u121 Z3039 121),(R (R Z6670 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4198,(R Z7447 u94 94),(R u15 Z710 15)⟩,⟨(R Z1499 u125 125),(R Z4840 u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2599,Z5698,Z2599,Z2599⟩,⟨Z3357,Z6827,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3629,(R Z6972 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),Z4374,Z7670,(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),Z5161,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),Z6118,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z297,Z3839,(R (R Z7117 u64 64) u128 128),Z297⟩,⟨Z1161,Z4606,(R (R Z7836 u64 64) u128 128),Z1161⟩,⟨(R u112 Z2067 112),Z5311,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2918 57),Z6442,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4032 u78 78),(R Z7274 u110 110),(R u4 Z560 4)⟩,⟨(R Z1335 u94 94),(R Z4763 u78 78),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u106 Z2284 106),(R Z5504 u91 91),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3100 u128 128),Z6724,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z728 15),Z4242,Z7486,(R u15 Z728 15)⟩,⟨(R u15 Z1567 15),(R Z4873 u78 78),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2647,(R Z5750 u103 103),Z2647,Z2647⟩,⟨Z3420,(R (R Z6862 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3682,(R Z6999 u94 94),(R u68 Z160 68)⟩,⟨(R u53 Z1041 53),Z4420,Z7718,(R u53 Z1041 53)⟩,⟨(R u117 Z1907 117),(R Z5193 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2781 117),Z6210,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3880,(R (R Z7166 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1189,Z4682,Z1189,Z1189⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),Z5360,(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨(R u57 Z2947 57),Z6506,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,(R Z4130 u91 91),(R (R Z7306 u64 64) u128 128),Z599⟩,⟨Z1367,(R Z4783 u78 78),Z1367,Z1367⟩,⟨(R u15 Z2421 15),(R Z5540 u103 103),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R (R (R Z3205 u110 110) u125 125) u128 128),Z6749,(R (R (R Z3205 u110 110) u125 125) u128 128),(R (R (R Z3205 u110 110) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4280,(R (R Z7538 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z4902 u78 78),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2671,Z5863,Z2671,Z2671⟩,⟨Z3491,(R (R Z6883 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3548,Z6915,(R u65 Z20 65)⟩,⟨Z911,(R Z4314 u91 91),(R Z7590 u94 94),Z911⟩,⟨Z1750,(R Z5090 u91 91),Z1750,Z1750⟩,⟨Z2701,Z5994,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z202 65),Z3756,(R (R (R Z7033 u64 64) u110 110) u128 128),(R u65 Z202 65)⟩,⟨Z1099,Z4512,Z7779,Z1099⟩,⟨Z1966,Z5226,Z1966,Z1966⟩,⟨(R u53 Z2822 53),Z6322,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3982 u78 78),(R (R Z7214 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u96 Z1228 96),Z4708,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2225,Z5417,Z2225,Z2225⟩,⟨(R u57 Z3003 57),Z6622,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z666,Z4182,(R (R Z7396 u64 64) u128 128),Z666⟩,⟨Z1447,(R (R Z4811 u78 78) u91 91),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5662 u103 103),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3319,(R Z6796 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3589,Z6953,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u91 91),(R Z4354 u91 91),Z7641,(R Z968 u91 91)⟩,⟨Z1815,Z5114,Z1815,Z1815⟩,⟨(R u53 Z2725 53),Z6075,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z254,Z3801,Z7075,Z254⟩,⟨Z1134,(R Z4545 u103 103),(R Z7812 u110 110),Z1134⟩,⟨Z2003,Z5279,Z2003,Z2003⟩,⟨Z2898,Z6378,Z2898,Z2898⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4005 u78 78) u103 103),(R (R Z7247 u64 64) u128 128),(R u15 Z512 15)⟩,⟨Z1300,Z4728,Z1300,Z1300⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z5475 u91 91),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3072,(R Z6690 u110 110),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z714 15),Z4208,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u15 Z714 15)⟩,⟨Z1508,(R Z4847 u78 78),Z1508,Z1508⟩,⟨Z2608,Z5703,Z2608,Z2608⟩,⟨Z3375,Z6832,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3639,(R Z6978 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),Z4388,(R (R Z7681 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),Z5179,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z6134,Z2753,Z2753⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3860,(R Z7130 u94 94),(R (R Z329 u79 79) u103 103)⟩,⟨Z1165,Z4612,(R (R Z7841 u64 64) u128 128),Z1165⟩,⟨Z2072,(R Z5323 u91 91),Z2072,Z2072⟩,⟨(R u57 Z2922 57),Z6458,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4037 u78 78),Z7280,(R u4 Z566 4)⟩,⟨(R Z1339 u94 94),(R Z4767 u78 78),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z5508 u91 91),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨(R Z3104 u128 128),(R (R Z6730 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z758,Z4248,Z7495,Z758⟩,⟨Z1571,(R Z4890 u78 78),Z1571,Z1571⟩,⟨Z2658,Z5812,Z2658,Z2658⟩,⟨Z3427,Z6866,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3690,Z7006,(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),Z4477,(R (R Z7731 u64 64) u128 128),(R u117 Z1058 117)⟩,⟨Z1925,Z5199,Z1925,Z1925⟩,⟨(R u117 Z2785 117),Z6226,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3884,(R (R Z7172 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R Z1206 u32 32),Z4686,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2191,(R Z5371 u103 103),Z2191,Z2191⟩,⟨(R u57 Z2953 57),Z6526,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4145 u103 103),Z7332,(R u109 Z644 109)⟩,⟨Z1403,(R (R Z4788 u78 78) u103 103),Z1403,Z1403⟩,⟨(R u109 Z2439 109),Z5557,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨(R (R (R Z3209 u94 94) u110 110) u125 125),(R Z6760 u110 110),(R (R (R Z3209 u94 94) u110 110) u125 125),(R (R (R Z3209 u94 94) u110 110) u125 125)⟩⟩,⟨⟨Z864,Z4293,(R (R Z7560 u64 64) u128 128),Z864⟩,⟨(R (R u96 Z1657 96) u128 128),Z5059,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2675,Z5867,Z2675,Z2675⟩,⟨Z3500,Z6888,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,(R (R Z6900 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z887,Z4301,Z7571,Z887⟩,⟨Z1680,Z5072,Z1680,Z1680⟩,⟨Z2681,Z5872,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z169 68),Z3721,(R (R Z7015 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),Z4492,(R Z7748 u94 94),(R u117 Z1069 117)⟩,⟨Z1937,Z5206,Z1937,Z1937⟩,⟨Z2805,(R Z6254 u94 94),Z2805,Z2805⟩⟩,⟨⟨(R u68 Z377 68),Z3910,Z7179,(R u68 Z377 68)⟩,⟨Z1211,Z4693,Z1211,Z1211⟩,⟨Z2200,Z5405,Z2200,Z2200⟩,⟨(R u121 Z2976 121),(R Z6546 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z655,Z4156,(R Z7353 u94 94),Z655⟩,⟨(R Z1416 u32 32),(R Z4796 u78 78),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z5578,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,⟨(R Z3235 u64 64),(R (R Z6778 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3568,(R Z6922 u94 94),(R u65 Z25 65)⟩,⟨Z917,(R (R Z4326 u91 91) u103 103),(R (R Z7604 u64 64) u128 128),Z917⟩,⟨Z1770,(R Z5098 u91 91),Z1770,Z1770⟩,⟨Z2707,Z6018,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z213 65),Z3780,(R Z7043 u94 94),(R u65 Z213 65)⟩,⟨Z1115,(R Z4532 u103 103),(R (R Z7790 u64 64) u128 128),Z1115⟩,⟨(R Z1975 u110 110),Z5234,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2845 117),Z6342,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z3988 u78 78),(R (R Z7226 u64 64) u128 128),(R Z464 u42 42)⟩,⟨(R u57 Z1248 57),Z4715,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2236 u105 105),(R Z5426 u91 91),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u57 Z3014 57),Z6642,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z671,Z4189,(R (R Z7422 u64 64) u128 128),Z671⟩,⟨Z1473,(R Z4820 u78 78),Z1473,Z1473⟩,⟨Z2576,Z5678,Z2576,Z2576⟩,⟨Z3337,Z6811,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3599,(R Z6961 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R Z4360 u91 91),(R Z7650 u94 94),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z5136,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),Z6093,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z277,Z3826,Z7089,Z277⟩,⟨Z1153,(R Z4552 u103 103),(R (R Z7822 u64 64) u128 128),Z1153⟩,⟨Z2040,Z5301,Z2040,Z2040⟩,⟨Z2908,Z6406,Z2908,Z2908⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4014 u78 78),(R (R Z7253 u94 94) u110 110),(R (R Z545 u79 79) u91 91)⟩,⟨Z1312,(R Z4752 u78 78),Z1312,Z1312⟩,⟨(R u112 Z2275 112),(R Z5496 u91 91),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3087,Z6714,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z719 15),Z4230,(R (R Z7473 u64 64) u128 128),(R u15 Z719 15)⟩,⟨Z1519,(R (R Z4855 u78 78) u103 103),Z1519,Z1519⟩,⟨Z2623,(R Z5723 u103 103),Z2623,Z2623⟩,⟨Z3384,(R Z6842 u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3651,Z6989,(R u4 Z150 4)⟩,⟨(R u68 Z1015 68),Z4409,(R Z7690 u94 94),(R u68 Z1015 68)⟩,⟨(R u68 Z1862 68),Z5186,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3873,(R (R (R Z7136 u64 64) u94 94) u128 128),(R u4 Z339 4)⟩,⟨Z1177,Z4620,(R (R (R Z7850 u64 64) u110 110) u128 128),Z1177⟩,⟨(R u57 Z2099 57),(R Z5329 u103 103),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2932 121),Z6486,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4044 u78 78),Z7290,(R u68 Z583 68)⟩,⟨Z1349,(R (R Z4773 u78 78) u103 103),Z1349,Z1349⟩,⟨Z2368,Z5528,Z2368,Z2368⟩,⟨Z3177,Z6740,Z3177,Z3177⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z4258,(R Z7512 u94 94),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u96 Z1588 96),(R Z4895 u78 78),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2663,Z5856,Z2663,Z2663⟩,⟨Z3467,Z6872,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3539,Z6906,(R u1 Z12 1)⟩,⟨Z892,Z4305,(R (R Z7577 u64 64) u128 128),Z892⟩,⟨Z1712,Z5079,Z1712,Z1712⟩,⟨Z2692,Z5966,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z173 68),Z3729,Z7020,(R u68 Z173 68)⟩,⟨Z1081,Z4498,(R (R (R Z7758 u64 64) u94 94) u128 128),Z1081⟩,⟨Z1948,(R Z5216 u91 91),Z1948,Z1948⟩,⟨(R u53 Z2809 53),Z6286,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z387,Z3954,Z7193,Z387⟩,⟨(R u96 Z1217 96),Z4698,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2212,Z5409,Z2212,Z2212⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6562 u94 94),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z659,Z4170,(R (R Z7369 u64 64) u128 128),Z659⟩,⟨(R u96 Z1432 96),(R (R Z4801 u78 78) u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R u112 Z2505 112) u128 128),Z5582,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨Z3257,Z6786,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z6933,(R u65 Z29 65)⟩,⟨Z938,(R Z4345 u91 91),(R (R Z7631 u64 64) u128 128),Z938⟩,⟨Z1787,Z5103,Z1787,Z1787⟩,⟨Z2714,Z6030,Z2714,Z2714⟩⟩,⟨⟨Z225,Z3786,(R (R Z7052 u64 64) u128 128),Z225⟩,⟨Z1125,(R Z4537 u103 103),(R (R Z7796 u64 64) u128 128),Z1125⟩,⟨Z1984,Z5253,Z1984,Z1984⟩,⟨Z2878,Z6350,Z2878,Z2878⟩⟩,⟨⟨(R u106 Z476 106),(R Z3993 u78 78),(R Z7234 u110 110),(R u106 Z476 106)⟩,⟨(R u121 Z1279 121),Z4721,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2241 u105 105),(R Z5430 u91 91),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u121 Z3028 121),(R Z6658 u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4193 u91 91),(R Z7434 u94 94),(R u15 Z707 15)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z4824 u78 78),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2584,Z5695,Z2584,Z2584⟩,⟨Z3352,Z6822,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3613,(R Z6967 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R Z4365 u91 91),(R (R Z7666 u64 64) u128 128),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),(R Z5146 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z6106,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3830,(R (R Z7106 u64 64) u128 128),(R u15 Z290 15)⟩,⟨Z1157,Z4601,(R (R (R Z7829 u64 64) u110 110) u128 128),Z1157⟩,⟨Z2053,Z5308,Z2053,Z2053⟩,⟨(R u57 Z2914 57),Z6426,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4027 u78 78),(R (R Z7264 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1322,(R (R Z4757 u78 78) u103 103),Z1322,Z1322⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z5500 u91 91),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3094,Z6720,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z723 15),Z4237,(R Z7483 u110 110),(R u15 Z723 15)⟩,⟨Z1564,(R Z4870 u78 78),Z1564,Z1564⟩,⟨Z2644,(R Z5747 u103 103),Z2644,Z2644⟩,⟨Z3415,(R Z6852 u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3675,(R Z6995 u94 94),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),Z4414,Z7712,(R u53 Z1027 53)⟩,⟨(R u53 Z1874 53),Z5190,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),Z6182,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3877,Z7156,(R u4 Z346 4)⟩,⟨Z1181,Z4678,Z1181,Z1181⟩,⟨(R u106 Z2182 106),Z5338,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2943 121),(R Z6493 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4122,Z7298,(R u68 Z590 68)⟩,⟨Z1363,(R Z4780 u78 78),Z1363,Z1363⟩,⟨Z2418,(R Z5537 u103 103),Z2418,Z2418⟩,⟨(R Z3181 u64 64),Z6745,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4270 u103 103),(R Z7525 u94 94),(R u65 Z840 65)⟩,⟨(R u96 Z1638 96),(R Z4899 u78 78),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2668,Z5860,Z2668,Z2668⟩,⟨Z3472,(R Z6879 u110 110),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,Z6912,(R u1 Z16 1)⟩,⟨Z903,Z4310,(R Z7584 u110 110),Z903⟩,⟨(R u106 Z1743 106),Z5086,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2698,Z5982,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z180 1),Z3745,(R (R Z7026 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1090,Z4506,(R (R (R (R Z7765 u64 64) u94 94) u110 110) u128 128),Z1090⟩,⟨Z1957,(R Z5221 u91 91),Z1957,Z1957⟩,⟨(R u53 Z2819 53),Z6302,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3978 u78 78),Z7200,(R u65 Z418 65)⟩,⟨(R u96 Z1223 96),Z4704,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2221,Z5414,Z2221,Z2221⟩,⟨(R u57 Z3000 57),(R (R Z6597 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z663,Z4177,(R (R Z7391 u64 64) u128 128),Z663⟩,⟨(R u96 Z1438 96),(R (R Z4808 u78 78) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5586,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6791,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3583,Z6943,(R u65 Z33 65)⟩,⟨(R Z964 u91 91),(R Z4349 u91 91),Z7636,(R Z964 u91 91)⟩,⟨Z1805,Z5111,Z1805,Z1805⟩,⟨Z2718,Z6058,Z2718,Z2718⟩⟩,⟨⟨Z250,Z3792,(R (R Z7067 u64 64) u128 128),Z250⟩,⟨Z1129,(R Z4542 u103 103),Z7805,Z1129⟩,⟨Z1998,(R Z5262 u103 103),Z1998,Z1998⟩,⟨Z2892,Z6366,Z2892,Z2892⟩⟩,⟨⟨(R u15 Z499 15),(R Z4002 u78 78),(R Z7244 u110 110),(R u15 Z499 15)⟩,⟨Z1289,Z4725,Z1289,Z1289⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z5458 u91 91) u103 103),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3050 u91 91),Z6678,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u15 Z711 15),Z4200,(R (R Z7449 u94 94) u110 110),(R u15 Z711 15)⟩,⟨Z1505,(R Z4843 u78 78),Z1505,Z1505⟩,⟨Z2601,Z5699,Z2601,Z2601⟩,⟨Z3359,(R (R Z6828 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3633,Z6973,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z4378 u103 103),(R (R Z7672 u64 64) u128 128),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),Z5162,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),Z6122,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3854,(R Z7118 u94 94),(R u15 Z301 15)⟩,⟨Z1162,Z4608,(R Z7837 u110 110),Z1162⟩,⟨Z2068,Z5312,Z2068,Z2068⟩,⟨(R u57 Z2919 57),(R (R Z6446 u64 64) u128 128),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4033 u78 78),Z7275,(R u4 Z561 4)⟩,⟨(R Z1336 u94 94),(R Z4764 u78 78),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u112 Z2285 112),(R Z5505 u91 91),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3101 u128 128),Z6725,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z729 15),Z4244,(R (R Z7487 u64 64) u128 128),(R u15 Z729 15)⟩,⟨Z1568,(R Z4874 u78 78),Z1568,Z1568⟩,⟨Z2648,Z5803,Z2648,Z2648⟩,⟨Z3422,Z6863,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3683,(R (R (R Z7000 u64 64) u94 94) u128 128),(R u68 Z161 68)⟩,⟨(R u53 Z1043 53),(R Z4469 u103 103),(R (R Z7722 u64 64) u128 128),(R u53 Z1043 53)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5194,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2782 117),Z6214,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3881,(R Z7167 u110 110),(R u4 Z353 4)⟩,⟨Z1192,Z4683,Z1192,Z1192⟩,⟨(R u106 (R Z2186 u105 105) 106),Z5361,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 Z2948 57),Z6510,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4132 u91 91),(R (R Z7319 u64 64) u128 128),(R u15 Z602 15)⟩,⟨Z1394,(R (R Z4784 u78 78) u91 91),Z1394,Z1394⟩,⟨(R u112 (R u109 Z2428 109) 112),Z5554,(R u112 (R u109 Z2428 109) 112),(R u112 (R u109 Z2428 109) 112)⟩,⟨(R (R (R Z3206 u94 94) u125 125) u128 128),Z6751,(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R (R Z3206 u94 94) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4289,Z7550,(R u65 Z851 65)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z4903 u78 78),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2672,Z5864,Z2672,Z2672⟩,⟨Z3493,Z6884,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R (R Z6916 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z913,(R Z4316 u91 91),(R Z7591 u94 94),Z913⟩,⟨(R u106 Z1752 106),(R (R Z5091 u91 91) u103 103),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2703,Z6002,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z206 65),Z3763,Z7034,(R u65 Z206 65)⟩,⟨Z1101,(R Z4517 u103 103),(R (R Z7781 u64 64) u128 128),Z1101⟩,⟨Z1969,Z5229,Z1969,Z1969⟩,⟨(R u117 Z2833 117),Z6326,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3984 u78 78),Z7215,(R u65 Z430 65)⟩,⟨Z1231,Z4710,Z1231,Z1231⟩,⟨Z2232,(R Z5419 u91 91),Z2232,Z2232⟩,⟨(R u57 Z3010 57),(R (R Z6626 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z667,Z4184,(R (R Z7397 u64 64) u128 128),Z667⟩,⟨Z1455,(R (R Z4812 u78 78) u91 91),Z1455,Z1455⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5674,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3321,Z6800,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3591,Z6957,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z969 u91 91),(R Z4355 u91 91),(R (R Z7642 u64 64) u128 128),(R Z969 u91 91)⟩,⟨(R Z1816 u103 103),Z5129,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2729 53),Z6077,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z264,Z3803,Z7077,Z264⟩,⟨Z1135,(R Z4546 u103 103),(R (R (R Z7814 u64 64) u110 110) u128 128),Z1135⟩,⟨Z2030,Z5281,Z2030,Z2030⟩,⟨Z2901,(R Z6386 u110 110),Z2901,Z2901⟩⟩,⟨⟨Z517,(R (R Z4006 u78 78) u103 103),(R Z7248 u94 94),Z517⟩,⟨Z1302,Z4729,Z1302,Z1302⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z5477 u91 91),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R Z3073 u64 64),(R Z6694 u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4209 u103 103),(R Z7457 u110 110),(R u15 Z715 15)⟩,⟨Z1509,(R Z4848 u78 78),Z1509,Z1509⟩,⟨Z2609,Z5704,Z2609,Z2609⟩,⟨Z3376,Z6833,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3641,(R (R Z6981 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),Z4398,(R (R (R Z7684 u64 64) u110 110) u128 128),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),Z5180,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z6142,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3861,(R Z7131 u94 94),(R (R Z332 u79 79) u103 103)⟩,⟨Z1166,Z4613,(R (R Z7842 u64 64) u128 128),Z1166⟩,⟨(R u112 Z2073 112),(R Z5324 u91 91),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2927 57),Z6466,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4038 u78 78),(R (R Z7282 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R Z1340 u94 94),(R Z4768 u78 78),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z5521 u103 103),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6733,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z759 15),Z4249,(R (R Z7500 u64 64) u128 128),(R u15 Z759 15)⟩,⟨(R u15 Z1572 15),(R Z4891 u78 78),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2659,Z5813,Z2659,Z2659⟩,⟨Z3428,Z6867,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3691,(R (R Z7008 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),Z4478,(R (R Z7732 u64 64) u128 128),(R u117 Z1059 117)⟩,⟨Z1926,Z5202,Z1926,Z1926⟩,⟨(R u117 Z2786 117),(R (R Z6229 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3885,Z7173,(R u68 Z367 68)⟩,⟨(R Z1207 u32 32),Z4688,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2193,Z5386,Z2193,Z2193⟩,⟨(R u57 Z2955 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4146 u103 103),Z7334,(R u109 Z645 109)⟩,⟨Z1404,(R Z4790 u78 78),Z1404,Z1404⟩,⟨(R u112 Z2485 112),Z5572,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3211,(R (R Z6763 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z869,Z4294,(R (R (R Z7563 u64 64) u110 110) u128 128),Z869⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5061,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2677,Z5868,Z2677,Z2677⟩,⟨Z3501,(R Z6891 u94 94),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3534,Z6901,(R u1 Z8 1)⟩,⟨Z888,Z4302,Z7572,Z888⟩,⟨(R u65 Z1689 65),(R Z5073 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2683,Z5954,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z170 68),Z3725,Z7016,(R u68 Z170 68)⟩,⟨Z1070,Z4493,(R Z7749 u94 94),Z1070⟩,⟨Z1939,Z5207,Z1939,Z1939⟩,⟨Z2806,Z6266,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z378 68),(R Z3914 u91 91),Z7186,(R u68 Z378 68)⟩,⟨Z1212,Z4694,Z1212,Z1212⟩,⟨Z2204,Z5406,Z2204,Z2204⟩,⟨(R u121 Z2977 121),(R Z6550 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z656,Z4166,(R (R Z7358 u94 94) u110 110),Z656⟩,⟨(R Z1419 u32 32),(R Z4797 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z5579,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3237,Z6781,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3570,Z6923,(R u65 Z26 65)⟩,⟨Z922,(R (R Z4328 u91 91) u103 103),(R (R Z7617 u64 64) u128 128),Z922⟩,⟨Z1771,(R Z5099 u91 91),Z1771,Z1771⟩,⟨Z2709,Z6022,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z214 65),Z3782,Z7048,(R u65 Z214 65)⟩,⟨Z1121,(R Z4533 u103 103),(R Z7792 u110 110),Z1121⟩,⟨(R Z1976 u110 110),(R Z5247 u103 103),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2847 117),(R (R Z6345 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z3989 u78 78) u91 91),Z7229,(R Z466 u42 42)⟩,⟨(R u121 Z1268 121),Z4716,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2237 u105 105),(R Z5427 u91 91),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u57 Z3015 57),Z6646,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z672,Z4190,(R Z7424 u94 94),Z672⟩,⟨Z1485,(R Z4821 u78 78),Z1485,Z1485⟩,⟨Z2581,Z5679,Z2581,Z2581⟩,⟨Z3339,Z6818,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3601,Z6962,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R Z4361 u91 91),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z5137,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z6094,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3827,Z7093,(R Z279 u78 78)⟩,⟨Z1154,Z4597,(R Z7823 u110 110),Z1154⟩,⟨Z2042,Z5302,Z2042,Z2042⟩,⟨(R Z2909 u128 128),(R Z6410 u94 94),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z546,(R Z4016 u78 78),(R Z7254 u94 94),Z546⟩,⟨Z1313,(R (R Z4753 u78 78) u91 91),Z1313,Z1313⟩,⟨Z2276,(R Z5497 u91 91),Z2276,Z2276⟩,⟨Z3088,Z6716,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z720 15),Z4232,(R Z7475 u110 110),(R u15 Z720 15)⟩,⟨Z1520,(R (R Z4856 u78 78) u103 103),Z1520,Z1520⟩,⟨Z2634,(R Z5741 u103 103),Z2634,Z2634⟩,⟨Z3388,(R (R Z6844 u94 94) u110 110),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3671,Z6990,(R u4 Z151 4)⟩,⟨(R u68 Z1016 68),Z4410,(R Z7691 u94 94),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),Z5187,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),Z6170,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3874,(R (R Z7144 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1178,Z4673,(R (R (R Z7851 u64 64) u110 110) u128 128),Z1178⟩,⟨(R u106 Z2176 106),Z5335,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2934 121),(R (R Z6489 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4045 u78 78),(R (R Z7291 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1352,(R Z4775 u78 78),Z1352,Z1352⟩,⟨(R (R (R Z2370 u42 42) u45 45) u48 48),Z5529,(R (R (R Z2370 u42 42) u45 45) u48 48),(R (R (R Z2370 u42 42) u45 45) u48 48)⟩,⟨Z3178,Z6741,Z3178,Z3178⟩⟩,⟨⟨Z811,Z4265,Z7514,Z811⟩,⟨Z1594,(R Z4896 u78 78),Z1594,Z1594⟩,⟨Z2665,Z5857,Z2665,Z2665⟩,⟨Z3469,(R (R Z6873 u64 64) u128 128),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3540,(R Z6907 u94 94),(R u1 Z13 1)⟩,⟨Z895,Z4306,(R Z7578 u94 94),Z895⟩,⟨(R Z1734 u42 42),Z5082,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2693,Z5970,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z174 68),Z3730,(R (R Z7021 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1084,Z4501,(R (R (R Z7762 u64 64) u94 94) u128 128),Z1084⟩,⟨Z1949,(R Z5218 u91 91),Z1949,Z1949⟩,⟨(R u53 Z2810 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3958,Z7197,(R u1 Z389 1)⟩,⟨(R u96 Z1219 96),Z4700,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2214,Z5411,Z2214,Z2214⟩,⟨(R u121 Z2981 121),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z660,Z4172,(R (R Z7382 u64 64) u128 128),Z660⟩,⟨(R u96 Z1433 96),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z5583,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6787,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3577,(R Z6936 u94 94),(R u65 Z30 65)⟩,⟨Z940,(R Z4346 u91 91),(R (R Z7632 u64 64) u128 128),Z940⟩,⟨Z1789,(R Z5104 u103 103),Z1789,Z1789⟩,⟨Z2715,Z6034,Z2715,Z2715⟩⟩,⟨⟨Z228,Z3787,Z7053,Z228⟩,⟨(R Z1126 u94 94),(R Z4538 u103 103),Z7797,(R Z1126 u94 94)⟩,⟨Z1986,Z5254,Z1986,Z1986⟩,⟨(R Z2880 u64 64),Z6354,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u106 Z482 106),(R Z3994 u78 78),(R (R Z7237 u64 64) u128 128),(R u106 Z482 106)⟩,⟨(R u121 Z1280 121),Z4722,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z5445 u91 91),Z2242,Z2242⟩,⟨(R u121 Z3036 121),Z6662,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4194 u91 91),(R (R Z7443 u64 64) u128 128),(R u15 Z708 15)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4825 u78 78),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2585,Z5696,Z2585,Z2585⟩,⟨Z3353,Z6823,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3620,(R (R Z6970 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R Z4366 u91 91),Z7667,(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),(R Z5147 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),Z6110,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z291,Z3835,(R Z7108 u94 94),Z291⟩,⟨Z1158,Z4604,(R (R Z7831 u64 64) u128 128),Z1158⟩,⟨(R Z2055 u48 48),Z5309,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2916 57),Z6430,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4028 u78 78),(R (R Z7271 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1328,(R Z4759 u78 78),Z1328,Z1328⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z5502 u91 91),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3098,(R Z6721 u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z724 15),Z4238,(R Z7484 u110 110),(R u15 Z724 15)⟩,⟨(R u15 Z1565 15),(R Z4871 u78 78),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2645,(R Z5748 u103 103),Z2645,Z2645⟩,⟨Z3417,(R (R Z6855 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3677,(R (R Z6997 u94 94) u110 110),(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),Z4416,Z7713,(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),Z5191,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),(R Z6194 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3878,(R (R Z7157 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1182,Z4680,Z1182,Z1182⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),Z5339,(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z6494 u94 94),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u68 Z592 68),Z4124,Z7304,(R u68 Z592 68)⟩,⟨Z1364,(R Z4781 u78 78),Z1364,Z1364⟩,⟨(R u15 Z2419 15),(R Z5538 u103 103),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3182 u64 64),Z6746,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4272 u103 103),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u65 Z843 65)⟩,⟨(R u96 Z1640 96),(R Z4900 u78 78),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2669,Z5861,Z2669,Z2669⟩,⟨Z3488,(R (R (R Z6880 u64 64) u110 110) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,(R Z6913 u110 110),(R u1 Z17 1)⟩,⟨Z905,Z4311,Z7586,Z905⟩,⟨(R u106 Z1746 106),Z5087,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2699,Z5986,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z181 1),Z3746,(R (R Z7030 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1093,Z4509,(R (R (R Z7767 u64 64) u94 94) u128 128),Z1093⟩,⟨Z1962,Z5223,Z1962,Z1962⟩,⟨(R u53 Z2820 53),Z6306,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3980 u78 78),(R (R Z7201 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1224,Z4705,Z1224,Z1224⟩,⟨Z2222,Z5415,Z2222,Z2222⟩,⟨(R u57 Z3001 57),(R (R Z6598 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z664,Z4178,(R (R (R Z7394 u64 64) u110 110) u128 128),Z664⟩,⟨(R u96 Z1439 96),(R (R Z4809 u78 78) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5654 u103 103),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3263 u125 125),(R (R Z6792 u64 64) u128 128),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,Z6944,(R u65 Z34 65)⟩,⟨Z966,(R Z4352 u91 91),Z7637,Z966⟩,⟨(R Z1813 u103 103),Z5112,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2721 53),(R Z6062 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z251,Z3793,Z7071,Z251⟩,⟨Z1130,(R Z4543 u103 103),Z7806,Z1130⟩,⟨Z2001,(R Z5266 u103 103),Z2001,Z2001⟩,⟨Z2895,Z6370,Z2895,Z2895⟩⟩,⟨⟨(R u15 Z500 15),(R Z4003 u78 78),Z7245,(R u15 Z500 15)⟩,⟨Z1294,Z4726,Z1294,Z1294⟩,⟨(R Z2266 u42 42),(R (R Z5460 u91 91) u103 103),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3052,Z6682,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z712 15),Z4205,(R Z7450 u94 94),(R u15 Z712 15)⟩,⟨Z1506,(R Z4845 u78 78),Z1506,Z1506⟩,⟨Z2602,Z5701,Z2602,Z2602⟩,⟨Z3372,(R Z6829 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3635,Z6975,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),Z4385,Z7673,(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),Z5163,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z6126,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z304,Z3858,Z7122,Z304⟩,⟨Z1163,Z4609,(R Z7838 u110 110),Z1163⟩,⟨(R u112 Z2070 112),(R Z5313 u91 91),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2920 57),Z6450,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4034 u78 78),(R (R Z7277 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R Z1337 u94 94),(R Z4765 u78 78),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u112 Z2287 112),(R Z5506 u91 91),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3102,Z6726,Z3102,Z3102⟩⟩,⟨⟨(R u15 Z730 15),Z4245,(R (R Z7488 u64 64) u128 128),(R u15 Z730 15)⟩,⟨(R u15 Z1569 15),(R Z4875 u78 78),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2649,Z5805,Z2649,Z2649⟩,⟨Z3424,Z6864,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3684,Z7001,(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),(R Z4470 u103 103),(R (R Z7726 u64 64) u128 128),(R u117 Z1053 117)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5196,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2783 117),(R Z6218 u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3882,(R (R (R Z7169 u64 64) u110 110) u128 128),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),Z4684,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),(R Z5369 u103 103),(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨(R u57 Z2950 57),(R Z6518 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z611 15),Z4134,Z7323,(R u15 Z611 15)⟩,⟨Z1396,(R Z4785 u78 78),Z1396,Z1396⟩,⟨(R u112 (R u109 Z2430 109) 112),Z5555,(R u112 (R u109 Z2430 109) 112),(R u112 (R u109 Z2430 109) 112)⟩,⟨(R (R (R (R Z3207 u94 94) u110 110) u125 125) u128 128),Z6757,(R (R (R (R Z3207 u94 94) u110 110) u125 125) u128 128),(R (R (R (R Z3207 u94 94) u110 110) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4290,(R (R Z7551 u64 64) u128 128),(R u65 Z854 65)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5057,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2673,Z5865,Z2673,Z2673⟩,⟨Z3495,Z6885,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,Z6917,(R u65 Z22 65)⟩,⟨Z914,(R Z4321 u91 91),(R (R Z7593 u94 94) u110 110),Z914⟩,⟨(R u106 Z1755 106),(R Z5093 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2704,Z6006,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z207 65),Z3775,(R (R Z7035 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1103,(R Z4520 u103 103),Z7784,Z1103⟩,⟨(R Z1971 u110 110),Z5231,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2834 117),Z6330,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z440,(R Z3985 u78 78),Z7218,Z440⟩,⟨Z1235,Z4712,Z1235,Z1235⟩,⟨Z2233,(R (R Z5420 u91 91) u103 103),Z2233,Z2233⟩,⟨(R u57 Z3011 57),Z6630,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z668,Z4185,Z7400,Z668⟩,⟨Z1469,(R Z4814 u78 78),Z1469,Z1469⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5675,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3331,(R Z6802 u110 110),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3593,(R (R Z6958 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R Z4356 u91 91),(R Z7643 u94 94),Z970⟩,⟨(R Z1817 u103 103),Z5132,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2732 53),Z6078,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z270,Z3806,(R Z7078 u110 110),Z270⟩,⟨Z1137,(R Z4548 u103 103),(R (R Z7816 u64 64) u128 128),Z1137⟩,⟨Z2031,Z5282,Z2031,Z2031⟩,⟨Z2904,Z6394,Z2904,Z2904⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4007 u78 78) u103 103),(R Z7250 u94 94),(R (R Z540 u79 79) u91 91)⟩,⟨Z1305,Z4730,Z1305,Z1305⟩,⟨(R u106 Z2271 106),(R Z5478 u91 91),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3074 u64 64),(R (R (R Z6698 u64 64) u110 110) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4212 u103 103),(R (R Z7460 u64 64) u128 128),(R u15 Z716 15)⟩,⟨Z1510,(R (R Z4850 u78 78) u103 103),Z1510,Z1510⟩,⟨Z2610,Z5706,Z2610,Z2610⟩,⟨Z3378,(R (R Z6838 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3642,(R Z6982 u94 94),(R u4 Z146 4)⟩,⟨(R u68 Z1010 68),Z4402,(R (R Z7686 u64 64) u128 128),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),Z5181,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),Z6146,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3862,(R Z7132 u94 94),(R (R Z333 u79 79) u103 103)⟩,⟨Z1169,Z4616,(R (R (R Z7845 u64 64) u110 110) u128 128),Z1169⟩,⟨(R u112 Z2076 112),(R Z5325 u91 91),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2928 57),Z6470,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4039 u78 78),(R (R Z7286 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1343,(R (R Z4769 u78 78) u91 91),Z1343,Z1343⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z5523,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6734,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z760 15),Z4250,Z7501,(R u15 Z760 15)⟩,⟨(R u15 Z1573 15),(R Z4892 u78 78),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2660,Z5814,Z2660,Z2660⟩,⟨Z3456,(R (R Z6868 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3692,Z7009,(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),Z4479,(R (R Z7737 u94 94) u110 110),(R u117 Z1062 117)⟩,⟨Z1929,Z5203,Z1929,Z1929⟩,⟨(R u117 Z2787 117),Z6234,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3886,Z7175,(R u68 Z371 68)⟩,⟨(R Z1208 u32 32),Z4689,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2194,Z5387,Z2194,Z2194⟩,⟨(R u121 Z2973 121),(R Z6534 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4148 u103 103),(R (R Z7342 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨Z1409,(R Z4793 u78 78),Z1409,Z1409⟩,⟨(R u112 Z2487 112),Z5573,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R Z3232 u64 64),(R Z6769 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z879,Z4296,(R (R Z7565 u64 64) u128 128),Z879⟩,⟨Z1659,Z5067,Z1659,Z1659⟩,⟨Z2678,Z5869,Z2678,Z2678⟩,⟨Z3505,Z6892,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39009 ok39009)
