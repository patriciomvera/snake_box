import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s26201 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3506557) (lf 90119) (lf 90119)) (node (lf 8707709976289488437388) (lf 139652339056726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 5903651735997144842254) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 8560289137286418513952) (lf 958547) (lf 958547))) (node (node (lf 13758472331) (lf 125351842578439) (lf 13758472331) (lf 13758472331)) (node (lf 3825655849) (lf 1022407285433204758) (lf 3825655849) (lf 3825655849)) (node (lf 1549287205854838808) (lf 7674539171474529533974) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 136905775456441) (lf 8117504237917893689392) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319053) (lf 136347495350324) (lf 1319053) (lf 1319053)) (node (lf 175926021652528) (lf 1022438073504071728) (lf 175926021652528) (lf 175926021652528)) (node (lf 811075) (lf 8560145016600784257046) (lf 811075) (lf 811075)) (node (lf 3227907) (lf 8560181070686570725444) (lf 3227907) (lf 3227907))) (node (node (lf 8486285992611741450374) (lf 16912449590) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893214411) (lf 5903633720499123699724) (lf 13893214411) (lf 13893214411)) (node (lf 909387) (lf 6789140497428692369440) (lf 909387) (lf 909387)) (lf 3457357))) (node (node (node (lf 1105927) (lf 11543085061) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 15301738596) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761491) (lf 7674566188674247294990) (lf 1761491) (lf 1761491)) (node (lf 2023635) (lf 140750106165284) (lf 2023635) (lf 2023635))) (node (node (lf 1140973581) (lf 11543167020) (lf 1140973581) (lf 1140973581)) (node (lf 11585104751532957843482) (lf 103364428587034) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350227) (lf 8191075027137100775446) (lf 122610379350227) (lf 122610379350227)) (node (lf 1040507) (lf 8191210153817619808312) (lf 1040507) (lf 1040507))) (node (node (lf 4228128783) (lf 1035945568885194804) (lf 4228128783) (lf 4228128783)) (node (lf 11953940559313576148996) (lf 107764756799556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041039229124) (lf 1153043560464629782) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162383) (lf 1153049062452035672) (lf 3162383) (lf 3162383))) (node (node (lf 11879653543) (lf 125356808634426) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947140) (lf 6125039685380314759180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859755) (lf 7010555469509138186272) (lf 1859755) (lf 1859755)) (lf 3440987))) (node (node (node (lf 598057) (lf 1105974) (lf 598057) (lf 598057)) (node (lf 7583703081) (lf 1022399588180606988) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269854691524) (lf 7010591488410552565774) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16712114405) (lf 8117423167627042734118) (lf 16712114405) (lf 16712114405))) (node (node (lf 14026940557) (lf 126455380754476) (lf 14026940557) (lf 14026940557)) (node (lf 139100906021037) (lf 1022425977802244128) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353243) (lf 846773497035620374) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 8560280143281303289912) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319056) (lf 1135032458745249844) (lf 1319056) (lf 1319056)) (node (lf 127007486173379) (lf 1022425979815510078) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076843046387410583718) (lf 846773497304055834) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359023)) (node (node (lf 3959775267) (lf 126457528238156) (lf 3959775267) (lf 3959775267)) (node (lf 44535523139599) (lf 846773496364531724) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906676941) (lf 882808891795603488) (lf 15906676941) (lf 15906676941)) (lf 3424615))) (node (node (node (lf 10403029131) (lf 14362402902) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 1022399588314824718) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 8117423154432903200782) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114800375) (lf 936852088397889584) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 102266258800686) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 1044959919126413348) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418639) (lf 8560117995003019984918) (lf 69825364418639) (lf 69825364418639)) (node (lf 140204310388959) (lf 990906279848018000) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88255274378863047984037892) (lf 1135019264605519926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094345) (lf 1044959922079203408) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 140750106083354) (lf 136904835915977) (lf 136904835915977)) (lf 3506491)) (node (node (lf 11068532859376786243596) (lf 119860592590926) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 131406606508239) (lf 8117423153333391573004) (lf 131406606508239) (lf 131406606508239)) (node (lf 17114718439) (lf 7305793446681575456800) (lf 17114718439) (lf 17114718439)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 34637904994319) (lf 9150621006130030886998) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843418129) (lf 7231817309306648477710) (lf 62127843418129) (lf 62127843418129)) (node (lf 974899) (lf 6789194542823244169252) (lf 974899) (lf 974899))) (node (node (lf 1171471) (lf 1135033558995271782) (lf 1171471) (lf 1171471)) (node (lf 3825639465) (lf 103364160151574) (lf 3825639465) (lf 3825639465)) (node (lf 14564384969) (lf 8559982887014198624278) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238713) (lf 1153049059767681072) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1548429) (lf 1135009369000722484) (lf 1548429) (lf 1548429)) (node (lf 1597507) (lf 124807187726392) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 8191237156723686408214) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 1153035867104346182) (lf 3547567) (lf 3547567))) (node (node (lf 1384489) (lf 1135043453861691446) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 846759202713157644) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 7674584212968361459744) (lf 614443) (lf 614443)) (lf 3211601))) (node (node (node (lf 581639) (lf 94565516541959) (lf 581639) (lf 581639)) (node (lf 7010555477762724118670) (lf 15435956326) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 1153009475066789902) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 8560226089090658467876) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 7600977387255553949740) (lf 2214731789) (lf 2214731789)) (node (lf 105016045559963) (lf 1022435873004388378) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245001371) (lf 846766899965755414) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089211) (lf 7674728341350577111096) (lf 2089211) (lf 2089211))) (node (node (lf 4228079639) (lf 14630469684) (lf 4228079639) (lf 4228079639)) (node (lf 13758931139) (lf 114361826566224) (lf 13758931139) (lf 13758931139)) (node (lf 1892455) (lf 6789122479731647971354) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 12416524453) (lf 138550948364346) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323589) (lf 7010483400919983849484) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 8191147090228696973344) (lf 1941613) (lf 1941613)) (lf 3195229))) (node (node (node (lf 1646727) (lf 12482723845) (lf 1646727) (lf 1646727)) (node (lf 797232803100295312) (lf 1022413881831981068) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775720983) (lf 8117396132835138928654) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007269) (lf 1153049059096592422) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 139649520484396) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 1022439171941974048) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 8117360108436166410262) (lf 16980353243) (lf 16980353243)) (node (lf 9335178535360133824700) (lf 1153049060304551992) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11208532131) (lf 1135033558256894004) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 1022425980218163268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 8560081968405024210970) (lf 66527500755045) (lf 66527500755045)) (lf 3375413)) (node (node (lf 11611234443) (lf 139651667968076) (lf 11611234443) (lf 11611234443)) (node (lf 52232104534031) (lf 8117360102938608271372) (lf 52232104534031) (lf 52232104534031)) (node (lf 15906480301) (lf 990895282852692000) (lf 15906480301) (lf 15906480301)) (lf 3359083))) (node (node (node (lf 11476787339) (lf 14630469639) (lf 11476787339) (lf 11476787339)) (node (lf 1387172460461703204) (lf 1022408384407977998) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 135804653068487) (lf 8191291195521168441358) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783959) (lf 140750106263600) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698373275) (lf 117659421818926) (lf 14698373275) (lf 14698373275)) (node (lf 8523341879) (lf 103365233893414) (lf 8523341879) (lf 8523341879)) (node (lf 122610245099727) (lf 891816090379272214) (lf 122610245099727) (lf 122610245099727)) (node (lf 9445881521099734106302) (lf 140751985410136) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1026915284316102818) (lf 14362001462) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14564270279) (lf 140752723837016) (lf 14564270279) (lf 14564270279)) (node (lf 1117020816129425608) (lf 8560145018799807512602) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408193)) (node (node (lf 95119232770189) (lf 136353267253326) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813078204559) (lf 1153042460281896972) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718383) (lf 8560172043696106668064) (lf 17114718383) (lf 17114718383)) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 91277957943849737030778894) (lf 125358956118106) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912791199944) (lf 1153006176531857422) (lf 114912791199944) (lf 114912791199944)) (node (lf 111830139851395718072385586) (lf 7305739405685070168100) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113811198713999) (lf 95669054717996) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515688) (lf 1022425977131155478) (lf 1515688) (lf 1515688)) (node (lf 1794139) (lf 6789122477532624715798) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 990895284463304760) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 990895282853200012) (lf 1026932871938015284) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 13624729795) (lf 1022431476971077688) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 8191246163922941165590) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227913) (lf 1153043563685855302) (lf 3227913) (lf 3227913))) (node (node (lf 7046766631) (lf 113262180548666) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 8117243009348296425484) (lf 14698504331) (lf 14698504331)) (node (lf 2056429) (lf 846768000148488224) (lf 2056429) (lf 2056429)) (lf 3473751))) (node (node (node (lf 1630343) (lf 95666572230702) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715618958) (lf 17046683760) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728709) (lf 1153012773601722382) (lf 1728709) (lf 1728709)) (node (lf 2007157) (lf 8560081975002093977638) (lf 2007157) (lf 2007157))) (node (node (lf 5436088337) (lf 8486421102795223040044) (lf 5436088337) (lf 5436088337)) (node (lf 105015911276699) (lf 1022408385615937568) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 846767999477399574) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020088513050675347548) (lf 7674737348549831868472) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6375858203) (lf 15435874356) (lf 6375858203) (lf 6375858203)) (node (lf 15369609413) (lf 120958896332892) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563297027211302) (lf 7674566195271317061658) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211559)) (node (node (lf 15637881001) (lf 1144016568390123578) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 8117288045344570212364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194605) (lf 7010591498306157215776) (lf 7584194605) (lf 7584194605)) (lf 3318163))) (node (node (node (lf 109962438246534) (lf 1026932874287022156) (lf 109962438246534) (lf 109962438246534)) (node (lf 97318457376912) (lf 1022424876948422668) (lf 97318457376912) (lf 97318457376912)) (node (lf 103367511432038389123694614) (lf 855787292823371790) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147479) (lf 7674674293757002055728) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237126) (lf 9298194935630231552044) (lf 1237126) (lf 1237126)) (node (lf 8523341883) (lf 1022408385884373028) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 846777895082197014) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 999903583498125374) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013854883) (lf 1144052852273938484) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 1044959921273897028) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642341) (lf 7231952423892539605018) (lf 66528037642341) (lf 66528037642341)) (lf 3408183)) (node (node (lf 12550758563) (lf 9298185946023162839116) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644900102929465358) (lf 7674674273965792755724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 7231979448788838760480) (lf 7584211023) (lf 7584211023)) (lf 3375473))) (node (node (node (lf 7453250302387237781643) (lf 1135026961187028999) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638307581975) (lf 1022424877082640398) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 1153043559927758862) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164312) (lf 8560145030894435418160) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805797005) (lf 138550143057966) (lf 10805797005) (lf 10805797005)) (node (lf 139650796044462) (lf 1022431475763118118) (lf 139650796044462) (lf 139650796044462)) (node (lf 1144036915530088654) (lf 999902481436360726) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304359002361) (lf 140753059151976) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1368103) (lf 1135024762163740726) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 140753059471464) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129196200) (lf 8191291202118238208026) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3178821)) (node (node (lf 130304812916909) (lf 9372081009808703979598) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532684431) (lf 6789077437138304417806) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129454063665) (lf 1153030366995988512) (lf 62129454063665) (lf 62129454063665)) (lf 3473785)))) (node (node (node (node (lf 106663500660870) (lf 837764092583575557) (lf 106663500660870) (lf 106663500660870)) (node (lf 97318524477583) (lf 139652607492186) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912791167120) (lf 6789122473134578204686) (lf 114912791167120) (lf 114912791167120)) (node (lf 2007251) (lf 1153022670682914852) (lf 2007251) (lf 2007251))) (node (node (lf 7600842263877932630150) (lf 918828887084269612) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16644513960) (lf 1044959918186889238) (lf 16644513960) (lf 16644513960)) (node (lf 104576584825608357357961242) (lf 7305631311597431685142) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9187586568371679461560) (lf 7231979461982978293816) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6375612443) (lf 113257214492724) (lf 6375612443) (lf 6375612443)) (node (lf 1613893) (lf 1044959920468590648) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 8560226081394077073430) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178765) (lf 1153043564356943952) (lf 3178765) (lf 3178765))) (node (node (lf 3825606697) (lf 9298122885732774887482) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140421) (lf 6493947545257412608012) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056431) (lf 8560036935707285307424) (lf 2056431) (lf 2056431)) (lf 3277145))) (node (node (node (lf 598021) (lf 425991) (lf 598021) (lf 598021)) (node (lf 62125695688749) (lf 9150621013826612281444) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777861) (lf 8191147080333092323342) (lf 1777861) (lf 1777861)) (node (lf 8389566565) (lf 855787294433984550) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456911) (lf 117659287601196) (lf 11879456911) (lf 11879456911)) (node (lf 9224227824150619963546) (lf 124807187529760) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 191321265094732) (lf 8117315072439892623382) (lf 191321265094732) (lf 191321265094732)) (node (lf 14020088513050675347548) (lf 8191291218610912624696) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6375858191) (lf 17046683700) (lf 6375858191) (lf 6375858191)) (node (lf 98530627489893313900199942) (lf 127558584074344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 8560009910810986151962) (lf 131407143297191) (lf 131407143297191)) (lf 3391789)) (node (node (lf 3020251171) (lf 119860458373196) (lf 3020251171) (lf 3020251171)) (node (lf 8707854107422429315212) (lf 6789140486433576091660) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 8191183119025716002848) (lf 8389501005) (lf 8389501005)) (lf 3424613))) (node (node (node (lf 2885787659) (lf 981897977524863054) (lf 2885787659) (lf 2885787659)) (node (lf 3959857203) (lf 1022438071088152588) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 999902480899489806) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 1153022671488221232) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893719) (lf 1135002771930906670) (lf 5972893719) (lf 5972893719)) (node (lf 516143) (lf 124807187562532) (lf 516143) (lf 516143)) (node (lf 6376087639) (lf 7674674279463350894614) (lf 6376087639) (lf 6376087639)) (node (lf 141304358953151) (lf 140750643232836) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 29140078338083) (lf 1135009369000722486) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436416069) (lf 1044959921408114758) (lf 5436416069) (lf 5436416069)) (node (lf 108807751456828358694338600) (lf 882808891392950298) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359035)) (node (node (lf 11068262641749675245580) (lf 9372081008709192351820) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912858300559) (lf 936852085981970444) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927727) (lf 8117423164328507850784) (lf 7449927727) (lf 7449927727)) (lf 3482023))) (node (node (node (lf 81000834017446539126980612) (lf 1106032) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104730988573316399126) (lf 1044959917650018318) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061472918) (lf 6789095455934860443670) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956300009) (lf 8117450194722365145136) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1548443) (lf 113254932594740) (lf 1548443) (lf 1548443)) (node (lf 4228325425) (lf 103365904982064) (lf 4228325425) (lf 4228325425)) (node (lf 139652943757518) (lf 7674701301061115166742) (lf 139652943757518) (lf 139652943757518)) (node (lf 17249059068) (lf 8560226103384309628990) (lf 17249059068) (lf 17249059068))) (node (node (lf 88859811120682653817520134) (lf 15301640246) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 7010402336126691033100) (lf 1663051) (lf 1663051)) (node (lf 1007725) (lf 8560289133987883630618) (lf 1007725) (lf 1007725)) (lf 3342661)) (node (node (lf 8707709976289488486564) (lf 126458199326806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781587041621250719886) (lf 7674521152677973508110) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488242360368) (lf 1153035864554209312) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3391869))))) (node (node (node (node (node (lf 548871) (lf 3539325) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 8486529212276024311894) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 6493947546356924235790) (lf 62127843434573) (lf 62127843434573)) (node (lf 958515) (lf 1153043561135718432) (lf 958515) (lf 958515))) (node (node (lf 13758505101) (lf 125353386180708) (lf 13758505101) (lf 13758505101)) (node (lf 3825655833) (lf 1022408384944848918) (lf 3825655833) (lf 3825655833)) (node (lf 12691900403601495359512) (lf 7969687076654419230742) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905775325369) (lf 8560226095687728234544) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1548449) (lf 138546787041332) (lf 1548449) (lf 1548449)) (node (lf 175926021652512) (lf 1044959919931719728) (lf 175926021652512) (lf 175926021652512)) (node (lf 811043) (lf 1153025968278323222) (lf 811043) (lf 811043)) (node (lf 3326211) (lf 1153035866970128452) (lf 3326211) (lf 3326211))) (node (node (lf 1035920284480454790) (lf 17046683702) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980291) (lf 6051207673089068548108) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 846766900636844064) (lf 909355) (lf 909355)) (lf 3440975))) (node (node (node (lf 122887) (lf 11543830572) (lf 122887) (lf 122887)) (node (lf 105015105904783) (lf 136354743648356) (lf 105015105904783) (lf 105015105904783)) (node (lf 1794259) (lf 8117288046444081840142) (lf 1794259) (lf 1794259)) (node (lf 2023603) (lf 1153025969217847332) (lf 2023603) (lf 2023603))) (node (node (lf 2214731791) (lf 102266124582956) (lf 2214731791) (lf 2214731791)) (node (lf 11585104749883086422042) (lf 124807187480602) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350219) (lf 8560009908611962896406) (lf 122610379350219) (lf 122610379350219)) (node (lf 1007707) (lf 8560145035292481929272) (lf 1007707) (lf 1007707))) (node (node (lf 6375612431) (lf 117655261069364) (lf 6375612431) (lf 6375612431)) (node (lf 11953940561512599404548) (lf 124807724630084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041039229092) (lf 1153049058022850582) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211535) (lf 1153049062720471132) (lf 3211535) (lf 3211535))) (node (node (lf 12416524455) (lf 126456320278586) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082885) (lf 6493974566855176880140) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056395) (lf 7231916398394055458848) (lf 2056395) (lf 2056395)) (lf 3473755))) (node (node (node (lf 79791760605869320014184452) (lf 126452897726518) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7583703057) (lf 1022401787203895308) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 7231952417295469838350) (lf 1761367) (lf 1761367)) (node (lf 2040053) (lf 1153025969352065062) (lf 2040053) (lf 2040053))) (node (node (lf 11879587985) (lf 11543642156) (lf 11879587985) (lf 11879587985)) (node (lf 16980091067) (lf 1022431475360464928) (lf 16980091067) (lf 16980091067)) (node (lf 1810651) (lf 7010555464011580047382) (lf 1810651) (lf 1810651)) (node (lf 9445872513900345131196) (lf 1153042463234687032) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1335331) (lf 1144039658134208564) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 936853182742134846) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 7010555466210603302938) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408175)) (node (node (lf 11745468587) (lf 13691125836) (lf 11745468587) (lf 11745468587)) (node (lf 52232238784583) (lf 7231916387398939181068) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906676909) (lf 891816091050360864) (lf 15906676909) (lf 15906676909)) (lf 3457383))) (node (node (node (lf 11476770955) (lf 1135024762163740677) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 1022401787338113038) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415255) (lf 8560145012202737745934) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 972880885416919088) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107389979) (lf 112161863598126) (lf 6107389979) (lf 6107389979)) (node (lf 4228341807) (lf 140752723410980) (lf 4228341807) (lf 4228341807)) (node (lf 6376054863) (lf 1153022669743390742) (lf 6376054863) (lf 6376054863)) (node (lf 140204310257855) (lf 1044949475376562256) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88255274414891845003001860) (lf 13825065014) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047159881) (lf 140752723771472) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915945) (lf 7674701303260138422298) (lf 136904835915945) (lf 136904835915945)) (lf 3522875)) (node (node (lf 103915728511147) (lf 9298140911126400680014) (lf 103915728511147) (lf 103915728511147)) (node (lf 122609573945487) (lf 1153025967607234572) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040911055) (lf 7674728328156437577760) (lf 16040911055) (lf 16040911055)) (lf 3473779)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637770711055) (lf 9298194958719975735382) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396576851988690042896) (lf 8117261024846317568014) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811091) (lf 846773497975144484) (lf 811091) (lf 811091))) (node (node (lf 5301739535) (lf 138547525812336) (lf 5301739535) (lf 5301739535)) (node (lf 3825639449) (lf 124807187447830) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 1153006177068728342) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185305) (lf 855787295641944120) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1810573) (lf 1144016568389681204) (lf 1810573) (lf 1810573)) (node (lf 4765294659) (lf 1022421581366280248) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 8560172038198548529174) (lf 1859747) (lf 1859747)) (node (lf 3383707) (lf 1153040265150922822) (lf 3383707) (lf 3383707))) (node (node (lf 2751782949) (lf 1144052852273938486) (lf 2751782949) (lf 2751782949)) (node (lf 14698537163) (lf 7010438364923710062604) (lf 14698537163) (lf 14698537163)) (node (lf 109412288176133264657432618) (lf 8117306070738196004896) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3244369))) (node (node (node (lf 1171591) (lf 94567060602924) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715651750) (lf 138553901154406) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 8560027918612425900046) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 8560280132286187012132) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 7896125292435443646508) (lf 3288473613) (lf 3288473613)) (node (lf 103916399648939) (lf 1022438072027676698) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 7674584207470803320854) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056411) (lf 8117450199120411656248) (lf 2056411) (lf 2056411))) (node (node (lf 6375563287) (lf 119854284357684) (lf 6375563287) (lf 6375563287)) (node (lf 125907840311491) (lf 124808529936464) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 846764701210902554) (lf 57731273252903) (lf 57731273252903)) (lf 3227941)) (node (node (lf 15637749925) (lf 139650460008506) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 7231844329804901122060) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194661) (lf 8560081971703559094304) (lf 7584194661) (lf 7584194661)) (lf 3244381))) (node (node (node (lf 1384593) (lf 12482723847) (lf 1384593) (lf 1384593)) (node (lf 97318457409704) (lf 1022418279878557708) (lf 97318457409704) (lf 97318457409704)) (node (lf 48934106488855) (lf 8191183109130111352846) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 846777896827027504) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1026915280557473836) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 1044959918857977888) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 8191147084731138834454) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 882809993186279486) (lf 2089087) (lf 2089087))) (node (node (lf 11476967587) (lf 136347495825460) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1022431477776384068) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 1153018271965249562) (lf 66528037642343) (lf 66528037642343)) (lf 3424565)) (node (node (lf 11745452195) (lf 8486529206778466173004) (lf 11745452195) (lf 11745452195)) (node (lf 52232104501263) (lf 846777894411108364) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135037413527748780) (lf 999902482107449376) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3391851))) (node (node (node (lf 13624270987) (lf 14630838362) (lf 13624270987) (lf 13624270987)) (node (lf 34638441930791) (lf 1022418280012775438) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976533143) (lf 1153035863346249742) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 7305766433879904206896) (lf 16577781975) (lf 16577781975))) (node (node (lf 120409073868939) (lf 119858445107246) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341871) (lf 124807187578918) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612375) (lf 936852086653059094) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099733975230) (lf 999920076172542044) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125355601207458) (lf 1026938369496236086) (lf 125355601207458) (lf 125355601207458)) (node (lf 15638012103) (lf 1044959922884509788) (lf 15638012103) (lf 15638012103)) (node (lf 1117020816129425576) (lf 1153025968546758682) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3440961)) (node (node (lf 103915728511141) (lf 138552290541646) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609439694991) (lf 5682272792713718054926) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040714415) (lf 7674737335355692335136) (lf 16040714415) (lf 16040714415)) (lf 3408249)))) (node (node (node (node (lf 1335435) (lf 783720902222528556) (lf 1335435) (lf 1335435)) (node (lf 105015240155307) (lf 14630649946) (lf 105015240155307) (lf 105015240155307)) (node (lf 941365585509941392) (lf 6051252710184853962766) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023669) (lf 7674674287159932289060) (lf 2023669) (lf 2023669))) (node (node (lf 113811198697611) (lf 8486285994806401679404) (lf 113811198697611) (lf 113811198697611)) (node (lf 2031801) (lf 1022435872735952918) (lf 2031801) (lf 2031801)) (node (lf 52233044189211) (lf 846764700942467094) (lf 52233044189211) (lf 52233044189211)) (node (lf 9445854497302812360920) (lf 999902483718062136) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214813719) (lf 112157702848564) (lf 2214813719) (lf 2214813719)) (node (lf 14161600707) (lf 1022435875017654328) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 1153030366324899862) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260681) (lf 1153049061244076102) (lf 3260681) (lf 3260681))) (node (node (lf 3288670245) (lf 117660227125306) (lf 3288670245) (lf 3288670245)) (node (lf 8043708269824413548682) (lf 8191029985643268849676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941707) (lf 7010510433512864399392) (lf 1941707) (lf 1941707)) (lf 3490135))) (node (node (node (lf 204807) (lf 112155286732807) (lf 204807) (lf 204807)) (node (lf 8781505959233624260750) (lf 138555109113976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836805) (lf 846773496498749454) (lf 14832836805) (lf 14832836805)) (node (lf 8389599349) (lf 7010591501604692099110) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436219409) (lf 9298077842039919706156) (lf 5436219409) (lf 5436219409)) (node (lf 102816351084699) (lf 1022413883174158368) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 7231871356900223533078) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1711436586065756268) (lf 7969885253729721565240) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 4228046863) (lf 917556) (lf 4228046863) (lf 4228046863)) (node (lf 1026932878649893058) (lf 124809335242844) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407277777095) (lf 7969714100451206758426) (lf 131407277777095) (lf 131407277777095)) (lf 3227943)) (node (node (lf 8560118009301034123428) (lf 9372062984415078187066) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8117504253868195217548) (lf 8191075021639542636556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 7231952427191074488352) (lf 8389501029) (lf 8389501029)) (lf 3514795))) (node (node (node (lf 1138699) (lf 1035940073541779532) (lf 1138699) (lf 1138699)) (node (lf 97318323159184) (lf 1022425976460066828) (lf 97318323159184) (lf 97318323159184)) (node (lf 122610110882003) (lf 891816089842401294) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147447) (lf 8117396151526836600880) (lf 8121147447) (lf 8121147447))) (node (node (lf 14362534022) (lf 1144008871808729132) (lf 14362534022) (lf 14362534022)) (node (lf 4228309039) (lf 1022413883442593828) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 7010591492808599076886) (lf 1826911) (lf 1826911)) (node (lf 14093884496544365527102) (lf 1044939579771912254) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013887651) (lf 927843783054671926) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 140752723673156) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227529) (lf 7674674281662374150170) (lf 62129454227529) (lf 62129454227529)) (lf 3424567)) (node (node (lf 12550758539) (lf 9371972922318135263308) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644899552838074382) (lf 8117396131735627300876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584210991) (lf 7305766425083811184672) (lf 7584210991) (lf 7584210991)) (lf 3408241))) (node (node (node (lf 1155085) (lf 15301927012) (lf 1155085) (lf 1155085)) (node (lf 93694038668630720082395158) (lf 1022425976594284558) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 1153049057485979662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466164280) (lf 1153025970023153712) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12684894363) (lf 139649654702126) (lf 12684894363) (lf 12684894363)) (node (lf 17047216314) (lf 1022435873809694758) (lf 17047216314) (lf 17047216314)) (node (lf 122610177982670) (lf 1044938477710147606) (lf 122610177982670) (lf 122610177982670)) (node (lf 141304291885304) (lf 7674728344649111994430) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 56628540203047) (lf 14630469686) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564335817) (lf 5682236762817187397644) (lf 14564335817) (lf 14564335817)) (node (lf 1117020815994978472) (lf 8560226083593100328986) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3195205)) (node (node (lf 130304007577741) (lf 119861129461846) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606491791) (lf 846759202847375374) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577312605488510992464) (lf 8117504229121800667168) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3187075)))) (node (node (node (node (lf 106501) (lf 918828887084204039) (lf 106501) (lf 106501)) (node (lf 105015240155279) (lf 9298194960918998990938) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912656949392) (lf 846764700405596174) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007219) (lf 855787294299766820) (lf 2007219) (lf 2007219))) (node (node (lf 927837190414786694) (lf 11543150636) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1531963) (lf 1022405086678351898) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 7674566193072293806102) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302006923448) (lf 7305766438277950718008) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 2214780943) (lf 1135020364117164084) (lf 2214780943) (lf 2214780943)) (node (lf 55530236715075) (lf 140752723574840) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307766132901) (lf 1153035863883120662) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195149) (lf 1153049061915164752) (lf 3195149) (lf 3195149))) (node (node (lf 7046832169) (lf 119859250413626) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 7231817308207136849932) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 1153012774809681952) (lf 1958091) (lf 1958091)) (lf 3342681))) (node (node (node (lf 204817) (lf 1105972) (lf 204817) (lf 204817)) (node (lf 7583703087) (lf 1144039658134306916) (lf 7583703087) (lf 7583703087)) (node (lf 2007257) (lf 8560081961807954444302) (lf 2007257) (lf 2007257)) (node (lf 8389566517) (lf 936852087726800934) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940559) (lf 119858310889516) (lf 14026940559) (lf 14026940559)) (node (lf 9224218816401005428890) (lf 1022421579755667488) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 191323345494106) (lf 8191102048734865047574) (lf 191323345494106) (lf 191323345494106)) (node (lf 141304224653501) (lf 8560226100085774745656) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1318945) (lf 1035953265466703924) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 17181728956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 1153009475872096282) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440941)) (node (node (lf 3959791659) (lf 8412697194487219961932) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898083468) (lf 7231862344203410636812) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389500973) (lf 8560118000500578123808) (lf 8389500973) (lf 8389500973)) (lf 3457381))) (node (node (node (lf 5033271307) (lf 13825531982) (lf 5033271307) (lf 5033271307)) (node (lf 3959873587) (lf 1022439170599796748) (lf 3959873587) (lf 3959873587)) (node (lf 135804653084887) (lf 1044938477173276686) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 855787295105073200) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475609) (lf 837765192095285294) (lf 3825475609) (lf 3825475609)) (node (lf 8523341871) (lf 1022424878559035428) (lf 8523341871) (lf 8523341871)) (node (lf 69825364451407) (lf 7969822184643240591382) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358887647) (lf 936857586761334854) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 55528894308389) (lf 981896874993221686) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286981) (lf 1022435876628267088) (lf 5973286981) (lf 5973286981)) (node (lf 108807751488355205353373736) (lf 990895282450038810) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391803)) (node (node (lf 11068532859376786292772) (lf 117661569302606) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 122609573945543) (lf 990895281510514700) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523735119) (lf 8191210140623480274976) (lf 8523735119) (lf 8523735119)) (lf 3506545))) (node (node (node (lf 9887797121270128132100) (lf 16912539772) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1515577) (lf 140752723230734) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 846761402407534614) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956299993) (lf 8191237171017337569328) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1810587) (lf 117653515976756) (lf 1810587) (lf 1810587)) (node (lf 4228325409) (lf 124807187660848) (lf 4228325409) (lf 4228325409)) (node (lf 1144036915530088654) (lf 7969849206241004863510) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 17249059064) (lf 1153035866567475262) (lf 17249059064) (lf 17249059064))) (node (node (lf 127005338443943) (lf 15435874358) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302231115) (lf 7674485122781442850828) (lf 5302231115) (lf 5302231115)) (node (lf 893003) (lf 1153043560733065242) (lf 893003) (lf 893003)) (lf 3162439)) (node (node (lf 8707655931444491223180) (lf 14362214486) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297806) (lf 8117243010447808053262) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312604388730732592) (lf 8191345248612301635616) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3416479))))) (node (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 34637904994343) (lf 9150611998930776129622) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523155985) (lf 6789095451536813932558) (lf 44535523155985) (lf 44535523155985)) (node (lf 974947) (lf 1153049058693939232) (lf 974947) (lf 974947))) (node (node (lf 13758734477) (lf 1135032459483644004) (lf 13758734477) (lf 13758734477)) (node (lf 8120639543) (lf 1022413882503069718) (lf 8120639543) (lf 8120639543)) (node (lf 12691900403601495359512) (lf 8117261029244364079126) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956283625) (lf 8191345257408394657840) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1810593) (lf 963872580610506804) (lf 1810593) (lf 1810593)) (node (lf 175926021586976) (lf 140752723509296) (lf 175926021586976) (lf 175926021586976)) (node (lf 1876195) (lf 7674728322658879438870) (lf 1876195) (lf 1876195)) (node (lf 3416479) (lf 1153042464039993412) (lf 3416479) (lf 3416479))) (node (node (lf 1035923583082487942) (lf 1117018059967332406) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698520779) (lf 6493929530858903093260) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 7010501426313609642016) (lf 811083) (lf 811083)) (lf 3457359))) (node (node (node (lf 188423) (lf 1026915279751708677) (lf 188423) (lf 188423)) (node (lf 105015105872015) (lf 138553766936676) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728707) (lf 8191075022739054264334) (lf 1728707) (lf 1728707)) (node (lf 2056419) (lf 7674728330355460833316) (lf 2056419) (lf 2056419))) (node (node (lf 3288473615) (lf 9150422824656682041388) (lf 3288473615) (lf 3288473615)) (node (lf 94905178124557991190806554) (lf 1022424877887946778) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350171) (lf 1153009475603660822) (lf 122610379350171) (lf 122610379350171)) (node (lf 1007675) (lf 1153025970560024632) (lf 1007675) (lf 1007675))) (node (node (lf 6375858209) (lf 1117010363385823284) (lf 6375858209) (lf 6375858209)) (node (lf 11953940561512800755716) (lf 108864268427334) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003056068993060733092) (lf 6051252716781923729434) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244303)) (node (node (lf 15637749927) (lf 12483166266) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 6789122472035066576908) (lf 114912724082829) (lf 114912724082829)) (node (lf 1663147) (lf 7674638256163890004000) (lf 1663147) (lf 1663147)) (lf 3490139))) (node (node (node (lf 1187975) (lf 9060614198) (lf 1187975) (lf 1187975)) (node (lf 97318524526761) (lf 1022405085738827788) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106587159) (lf 7305739393590442262542) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549861) (lf 1153040263003439142) (lf 16980549861) (lf 16980549861))) (node (node (lf 14027071633) (lf 136350985551916) (lf 14027071633) (lf 14027071633)) (node (lf 16980091053) (lf 1022435873407041568) (lf 16980091053) (lf 16980091053)) (node (lf 139103053766861) (lf 7231916392896497319958) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445872513900345000124) (lf 8560289150480558047288) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2617548835) (lf 126451354222644) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 1044959920871243838) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 7231916395095520575514) (lf 1908841) (lf 1908841)) (lf 3457327)) (node (node (lf 11611234467) (lf 136353133035596) (lf 11611234467) (lf 11611234467)) (node (lf 44535523106831) (lf 7305703363693911605260) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484301) (lf 936852087324147744) (lf 16980484301) (lf 16980484301)) (lf 3506535))) (node (node (node (lf 13624254603) (lf 1135024762902249558) (lf 13624254603) (lf 13624254603)) (node (lf 11363716797751741530148) (lf 1022405085873045518) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609976631495) (lf 1153025967741452302) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130775) (lf 999902483181191216) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627467) (lf 113261375242286) (lf 12550627467) (lf 12550627467)) (node (lf 8523341883) (lf 1022413883576811558) (lf 8523341883) (lf 8523341883)) (node (lf 8523604055) (lf 855787293360242710) (lf 8523604055) (lf 8523604055)) (node (lf 140203773386943) (lf 140751448539216) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125905692565667) (lf 1035941170838618166) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 1022439175700070488) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899593) (lf 7969849208440028119066) (lf 136904835899593) (lf 136904835899593)) (lf 3350935)) (node (node (lf 97318390292621) (lf 125358150811726) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 1153029266142167052) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911023) (lf 8117450185926272122912) (lf 16040911023) (lf 16040911023)) (lf 3539315)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169894) (lf 1117010363386036310) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716465226405969936) (lf 8191048001141289992206) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811059) (lf 8560081973902582349860) (lf 811059) (lf 811059))) (node (node (lf 5301985295) (lf 139646433361927) (lf 5301985295) (lf 5301985295)) (node (lf 8120639541) (lf 138001326981142) (lf 8120639541) (lf 8120639541)) (node (lf 16711885001) (lf 6051252714582900473878) (lf 16711885001) (lf 16711885001)) (node (lf 141303956185273) (lf 882808893406216248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1810621) (lf 981896874993221684) (lf 1810621) (lf 1810621)) (node (lf 13356277955) (lf 1022424879901212728) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 7674737329858134196246) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 8191345269503022563398) (lf 3178761) (lf 3178761))) (node (node (lf 3288670247) (lf 112162668904506) (lf 3288670247) (lf 3288670247)) (node (lf 13893197963) (lf 7231799293808627335180) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 8560027928508030550048) (lf 1958125) (lf 1958125)) (lf 3342673))) (node (node (node (lf 1237127) (lf 11677319173) (lf 1237127) (lf 1237127)) (node (lf 8781442908838841073806) (lf 16643981424) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352197) (lf 846767998940528654) (lf 14564352197) (lf 14564352197)) (node (lf 1728691) (lf 6789194543922755797030) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 8043699245025388494892) (lf 5435957261) (lf 5435957261)) (node (lf 103916399648923) (lf 1044959918455324698) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 8191093041535610290198) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056379) (lf 8560172056890246201400) (lf 2056379) (lf 2056379))) (node (node (lf 4228079631) (lf 1135026961187029044) (lf 4228079631) (lf 4228079631)) (node (lf 15369543875) (lf 118759873077336) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798918) (lf 7010483408616565243930) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309861)) (node (node (lf 12416589993) (lf 9371972912422530613306) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323533) (lf 7305631306099873546252) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533805) (lf 1153018272367902752) (lf 8389533805) (lf 8389533805)) (lf 3277149))) (node (node (node (lf 1646737) (lf 12483354682) (lf 1646737) (lf 1646737)) (node (lf 797232803100295312) (lf 103363489062924) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641372183) (lf 8560117990604973473806) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 7010591507102250238000) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691192343) (lf 9371972904725949218860) (lf 3691192343) (lf 3691192343)) (node (lf 4228341807) (lf 140752723378208) (lf 4228341807) (lf 4228341807)) (node (lf 1810637) (lf 8560081966206000955414) (lf 1810637) (lf 1810637)) (node (lf 14093884496544902529118) (lf 936853188714823742) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013838499) (lf 139646433361972) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 1022438074846249028) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243913) (lf 846777895350632474) (lf 62129454243913) (lf 62129454243913)) (lf 3473717)) (node (node (lf 12550791339) (lf 1026932872743518284) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929465414) (lf 7231952416195958210572) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211047) (lf 1044938478381236256) (lf 7584211047) (lf 7584211047)) (lf 3457387))) (node (node (node (lf 11476885643) (lf 1035947770123173978) (lf 11476885643) (lf 11476885643)) (node (lf 34638441930775) (lf 103363623280654) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068439) (lf 8191345238716696985614) (lf 135804653068439) (lf 135804653068439)) (node (lf 2039929) (lf 8117423173124600873008) (lf 2039929) (lf 2039929))) (node (node (lf 119859250946186) (lf 11677859886) (lf 119859250946186) (lf 119859250946186)) (node (lf 140200551866543) (lf 1022424878693253158) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612367) (lf 972880883672088598) (lf 140202699612367) (lf 140202699612367)) (node (lf 9445881521099197104318) (lf 140752253845596) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125355869642914) (lf 1035945568885194806) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027399365) (lf 140752723869788) (lf 14027399365) (lf 14027399365)) (node (lf 1049465172316979368) (lf 8117450182627737239578) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3522881)) (node (node (lf 97318390243469) (lf 139651802185806) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606491847) (lf 5903633721598635327502) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144045712428351662) (lf 8191246169420499304480) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3424633)))) (node (node (node (node (lf 1597579) (lf 94561490010117) (lf 1597579) (lf 1597579)) (node (lf 97318524510351) (lf 136354072559706) (lf 97318524510351) (lf 97318524510351)) (node (lf 941365585509941392) (lf 6125039686479826386958) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056437) (lf 8117396144929766834212) (lf 2056437) (lf 2056437))) (node (node (lf 783705509597364358) (lf 783720900679024684) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16644513960) (lf 1022439171270885398) (lf 16644513960) (lf 16644513960)) (node (lf 51133398278171) (lf 7010483406417541988374) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302812360888) (lf 1044938479991849016) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214813711) (lf 1144026463994478644) (lf 2214813711) (lf 2214813711)) (node (lf 14161633475) (lf 1022438074040942648) (lf 14161633475) (lf 14161633475)) (node (lf 107598382910851810972958756) (lf 8117504223624242528278) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3293449) (lf 8191345275000580702288) (lf 3293449) (lf 3293449))) (node (node (lf 3825541157) (lf 963872582355566650) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 8559964867118130970636) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 7231871362397781671968) (lf 1941675) (lf 1941675)) (lf 3178841))) (node (node (node (lf 598023) (lf 112159246352436) (lf 598023) (lf 598023)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (node (lf 1810649) (lf 7010555459613533536270) (lf 1810649) (lf 1810649)) (node (lf 8121131109) (lf 8117396146029278461990) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956877) (lf 9371864818334892130348) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150620029098) (lf 1022418281220735008) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 7305658333195195957270) (lf 1810525) (lf 1810525)) (node (lf 1711436586065756252) (lf 8191246182614638837816) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 6375530511) (lf 16643981364) (lf 6375530511) (lf 6375530511)) (node (lf 1630279) (lf 122058407960670) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 8117288053041151606810) (lf 135805324288199) (lf 135805324288199)) (lf 3309863)) (node (node (lf 1400875) (lf 113263388508236) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 8560009903114404757516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 7674674284960909033504) (lf 7315693645) (lf 7315693645)) (lf 3375461))) (node (node (node (lf 1006739467) (lf 112157702848519) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 1022431474018287628) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 936852086116188174) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 8191183127821809025072) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797335) (lf 927837185984856110) (lf 2214797335) (lf 2214797335)) (node (lf 516151) (lf 1022418281489170468) (lf 516151) (lf 516151)) (node (lf 52232909938767) (lf 7231952421693516349462) (lf 52232909938767) (lf 52232909938767)) (node (lf 115457101795695841518534718) (lf 140750240579646) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8338730055520019054755) (lf 12482723894) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 1022435875957178438) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227497) (lf 8191183115727181119514) (lf 62129454227497) (lf 62129454227497)) (lf 3473719)) (node (node (lf 1417261) (lf 9150621000632472748108) (lf 1417261) (lf 1417261)) (node (lf 114912858300615) (lf 8560117989505461846028) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735143) (lf 7674701306558673305632) (lf 8523735143) (lf 8523735143)) (lf 3441009))) (node (node (node (lf 9887652990688889487364) (lf 15436144742) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104730989123407855654) (lf 1022431474152505358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 5903651740395191353366) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466033208) (lf 7305793455477668479024) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14832378011) (lf 102258474139700) (lf 14832378011) (lf 14832378011)) (node (lf 139650796044462) (lf 1044959919260631078) (lf 139650796044462) (lf 139650796044462)) (node (lf 139652943790294) (lf 140750106050582) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304291885304) (lf 8117450202418946539582) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 88858040197222780681601030) (lf 1117012562409111606) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638077641) (lf 5903597691702104670220) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 1153035864151556122) (lf 909421) (lf 909421)) (lf 3227973)) (node (node (lf 130304812884133) (lf 9298140915524447191126) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297862) (lf 7010438366023221690382) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510992432) (lf 8191291205416773091360) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3219847)))) (node (node (node (node (lf 303109) (lf 918828891043889196) (lf 303109) (lf 303109)) (node (lf 131404458762415) (lf 9372081016405773746266) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 7010483402019495477262) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 936852087592583204) (lf 2056439) (lf 2056439))) (node (node (lf 927837190347636870) (lf 1035922479140732972) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11585104751532957909034) (lf 1022407285701640218) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584816600607743361050) (lf 7969714098252183502870) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445854496202495295672) (lf 7674701319752812838968) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 4228128791) (lf 14362001460) (lf 4228128791) (lf 4228128791)) (node (lf 55530505183301) (lf 140754334187576) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 1153042460952985622) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244301) (lf 1153042465382170712) (lf 3244301) (lf 3244301))) (node (node (lf 7046897705) (lf 981886980865081402) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140365) (lf 8117261023746805940236) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 6789194540624220913696) (lf 1958059) (lf 1958059)) (lf 3359067))) (node (node (node (lf 598033) (lf 9060614196) (lf 598033) (lf 598033)) (node (lf 62125695672361) (lf 9372081032898448162936) (lf 62125695672361) (lf 62125695672361)) (node (lf 1810629) (lf 1153018271159943182) (lf 1810629) (lf 1810629)) (node (lf 7852564533) (lf 140750106181670) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715085) (lf 8486484153190006341676) (lf 10805715085) (lf 10805715085)) (node (lf 9224227823600260169882) (lf 1130507970812559392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 191323345494092) (lf 1153012774138593302) (lf 191323345494092) (lf 191323345494092)) (node (lf 141304224522429) (lf 1153035866164822072) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 270361) (lf 125351842578484) (lf 270361) (lf 270361)) (node (lf 127007083520195) (lf 17181925564) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394278) (lf 7231862351899992031258) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457325)) (node (node (lf 3020251147) (lf 9298140910026889052236) (lf 3020251147) (lf 3020251147)) (node (lf 1695823) (lf 7674584201973245181964) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 1153022670414479392) (lf 7315497005) (lf 7315497005)) (lf 3359079))) (node (node (node (lf 1812062219) (lf 1035941173053407310) (lf 1812062219) (lf 1812062219)) (node (lf 12550824099) (lf 1044959917515800588) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 140750105985038) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 882808892869345328) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 11677384750) (lf 5972959257) (lf 5972959257)) (node (lf 1040447) (lf 1022425978070679588) (lf 1040447) (lf 1040447)) (node (lf 6376087631) (lf 8117396137233185439766) (lf 6376087631) (lf 6376087631)) (node (lf 141304358887615) (lf 990900782289879110) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528894341157) (lf 13690830902) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 1022438075651555408) (lf 7047028805) (lf 7047028805)) (node (lf 136904835916005) (lf 999902481704796186) (lf 136904835916005) (lf 136904835916005)) (lf 3440955)) (node (node (lf 11068532859376786292748) (lf 963883577471844430) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 131405666967751) (lf 140750105968652) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735087) (lf 8560145022098342395936) (lf 8523735087) (lf 8523735087)) (lf 3359091))) (node (node (node (lf 9887797121270329483268) (lf 17046683653) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825655861) (lf 1022401787874983958) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 7010456384819777716246) (lf 1777753) (lf 1777753)) (node (lf 141303956299961) (lf 8560172052492199690288) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12684845197) (lf 442420) (lf 12684845197) (lf 12684845197)) (node (lf 4228259873) (lf 1022425978875985968) (lf 4228259873) (lf 4228259873)) (node (lf 827491) (lf 8117423158830949711894) (lf 827491) (lf 827491)) (node (lf 17249042680) (lf 1153043563148984382) (lf 17249042680) (lf 17249042680))) (node (node (lf 127005338427555) (lf 917558) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107537483) (lf 8117206980551277395980) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 1153049058291286042) (lf 892971) (lf 892971)) (lf 3211591)) (node (node (lf 8707709976289488486540) (lf 136353804124246) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125265038) (lf 8191029986742780477454) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974965) (lf 8560280130087163756576) (lf 974965) (lf 974965)) (lf 3441021))))) (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 26941189316623) (lf 1035945569556414550) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434513) (lf 7010456380421731205134) (lf 62127843434513) (lf 62127843434513)) (node (lf 974931) (lf 6789149506826970382372) (lf 974931) (lf 974931))) (node (node (lf 918828891648401546) (lf 126452897808486) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 66524279136281) (lf 1022418280549646358) (lf 66524279136281) (lf 66524279136281)) (node (lf 1549304248486395928) (lf 8191048005539336503318) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 141303956283577) (lf 1153043562209460272) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14832607393) (lf 12482723892) (lf 14832607393) (lf 14832607393)) (node (lf 175925618933792) (lf 103366441852984) (lf 175925618933792) (lf 175925618933792)) (node (lf 1892579) (lf 8117450180428713984022) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 1153043563551637572) (lf 3514795) (lf 3514795))) (node (node (lf 1035923583015338118) (lf 1117019159478976566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980235) (lf 6789077436038792790028) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 7231862355198526914592) (lf 811051) (lf 811051)) (lf 3490127))) (node (node (node (lf 319495) (lf 1026915279751708679) (lf 319495) (lf 319495)) (node (lf 131403384938639) (lf 139653278580836) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 8560009904213916385294) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 8117504231320823922724) (lf 2056403) (lf 2056403))) (node (node (lf 5435957263) (lf 9371783753541599313964) (lf 5435957263) (lf 5435957263)) (node (lf 105016045559987) (lf 1022425977399590938) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245066907) (lf 6789140491931134230550) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072827) (lf 7305793459875714990136) (lf 2072827) (lf 2072827))) (node (node (lf 1812127759) (lf 1135024762163740724) (lf 1812127759) (lf 1812127759)) (node (lf 13490495683) (lf 124807858847814) (lf 13490495683) (lf 13490495683)) (node (lf 9003074083391570215076) (lf 6493974574551758274586) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178789)) (node (node (lf 11879653541) (lf 136351925076026) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301381) (lf 846764700271378444) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023323630321834) (lf 8117360113933724549152) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539291))) (node (node (node (lf 1384583) (lf 136348502523958) (lf 1384583) (lf 1384583)) (node (lf 97318524526737) (lf 1022407284762116108) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232775721031) (lf 7674674275065304383502) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072821) (lf 1153042462026727462) (lf 2072821) (lf 2072821))) (node (node (lf 14027202705) (lf 138550008840236) (lf 14027202705) (lf 14027202705)) (node (lf 138551150198956) (lf 1022438072430329888) (lf 138551150198956) (lf 138551150198956)) (node (lf 14832853197) (lf 7674638250666331865110) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513899808129212) (lf 1153043562746331192) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3422855203) (lf 1117019159478976564) (lf 3422855203) (lf 3422855203)) (node (lf 7896134315035445444742) (lf 140754334236734) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243941) (lf 8191147086930162090010) (lf 62129454243941) (lf 62129454243941)) (lf 3522863)) (node (node (lf 12550774955) (lf 138552156323916) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784527) (lf 7674638245168773726220) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484269) (lf 972880884343177248) (lf 16980484269) (lf 16980484269)) (lf 3309929))) (node (node (node (lf 10403045515) (lf 14630469637) (lf 10403045515) (lf 10403045515)) (node (lf 1387172460663054386) (lf 1022407284896333838) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 118211661586583) (lf 1153030365788028942) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 1044938479454978096) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698111115) (lf 9371873826633658515502) (lf 14698111115) (lf 14698111115)) (node (lf 4228309039) (lf 1022418281623388198) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 882808891124514838) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099734106334) (lf 999917877149286488) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 94569275629730) (lf 1135020364117164086) (lf 94569275629730) (lf 94569275629730)) (node (lf 14027399367) (lf 1044959922616074328) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899561) (lf 8117423161029972967450) (lf 136904835899561) (lf 136904835899561)) (lf 3375425)) (node (node (lf 103915460059301) (lf 13825343566) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609439695047) (lf 1153035863212032012) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718415) (lf 8191237162221244547104) (lf 17114718415) (lf 17114718415)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169870) (lf 1135024762163953750) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858316945) (lf 8559982882616152113166) (lf 114912858316945) (lf 114912858316945)) (node (lf 679987) (lf 846777896021721124) (lf 679987) (lf 679987))) (node (node (lf 81605370723237347941498886) (lf 7527055302971760164908) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 94300641405253634983526424) (lf 1022424877619511318) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136354006221000) (lf 6493974572352735019030) (lf 136354006221000) (lf 136354006221000)) (node (lf 141303956054201) (lf 936852088934760504) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14832607373) (lf 13690830900) (lf 14832607373) (lf 14832607373)) (node (lf 13624713411) (lf 1022425979412856888) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 8117459187627968741398) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211529) (lf 1153042464174211142) (lf 3211529) (lf 3211529))) (node (node (lf 3825541159) (lf 9298077849736501100602) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 7674521151578461880332) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 6789149504627947126816) (lf 1941731) (lf 1941731)) (lf 3424599))) (node (node (node (lf 1368199) (lf 11678048302) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651726) (lf 16912449648) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777875) (lf 8191102044336818536462) (lf 1777875) (lf 1777875)) (node (lf 9224480056518695862450) (lf 846773498109362214) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 112161729380396) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276715) (lf 1022407286104293408) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029609626) (lf 8560027923010472411158) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 1153029269094957112) (lf 2072701) (lf 2072701))) (node (node (lf 6375563279) (lf 15301640244) (lf 6375563279) (lf 6375563279)) (node (lf 13758963909) (lf 124809066807384) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798886) (lf 7231844337501482516506) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162407)) (node (node (lf 15637815465) (lf 1135009369001164858) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629957) (lf 7674566187574735667212) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194637) (lf 846777895753285664) (lf 7584194637) (lf 7584194637)) (lf 3342685))) (node (node (node (lf 1646761) (lf 13691314252) (lf 1646761) (lf 1646761)) (node (lf 97318457409680) (lf 124807187365900) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511432038939215151126) (lf 1153022669206519822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 7231952435987167510576) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 1035922479812231212) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 140754333990944) (lf 516155) (lf 516155)) (node (lf 2072797) (lf 1153018271696814102) (lf 2072797) (lf 2072797)) (node (lf 14093884496544902529086) (lf 972881985733853246) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476983971) (lf 1135043453861691444) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1022439174357893188) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 7010591495007622332442) (lf 62129454243881) (lf 62129454243881)) (lf 3522869)) (node (node (lf 11745452171) (lf 9150611993433217990732) (lf 11745452171) (lf 11745452171)) (node (lf 100948774286038799349235726) (lf 7305739392490930634764) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523751535) (lf 140750106132512) (lf 8523751535) (lf 8523751535)) (lf 3285391))) (node (node (node (lf 13624369291) (lf 1135026961187028997) (lf 13624369291) (lf 13624369291)) (node (lf 31339772698647) (lf 124807187382286) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 8560289127390813863950) (lf 135804116066455) (lf 135804116066455)) (node (lf 66527500640313) (lf 8191210149419573297200) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319067) (lf 136351119769646) (lf 1319067) (lf 1319067)) (node (lf 12819316910) (lf 1022425978204897318) (lf 12819316910) (lf 12819316910)) (node (lf 140202699579599) (lf 990895282181603350) (lf 140202699579599) (lf 140202699579599)) (node (lf 9408965512754617893054) (lf 140752388063326) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125355869667493) (lf 1117010363385823286) (lf 125355869667493) (lf 125355869667493)) (node (lf 14564270277) (lf 1044959923018727518) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 8560172040397571784730) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3547567)) (node (node (lf 103915728511117) (lf 1026933972255146062) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439662223) (lf 6493929531958414721038) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129722499121) (lf 8560181050895361425440) (lf 62129722499121) (lf 62129722499121)) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 94561490010119) (lf 1597603) (lf 1597603)) (node (lf 105015240155303) (lf 138553095848026) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912791199888) (lf 6493974567954688507918) (lf 114912791199888) (lf 114912791199888)) (node (lf 2007267) (lf 8560118002699601379364) (lf 2007267) (lf 2007267))) (node (node (lf 927820697673220230) (lf 837764092583641132) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16644513960) (lf 1130525562327777302) (lf 16644513960) (lf 16644513960)) (node (lf 104576584825608357357961290) (lf 7231844335302459260950) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445854497302812229816) (lf 140750106329144) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 4228128795) (lf 13825065012) (lf 4228128795) (lf 4228128795)) (node (lf 8338874188302428700867) (lf 1022439173552586808) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 8191291199919214952470) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326217) (lf 1153042464845299792) (lf 3326217) (lf 3326217))) (node (node (lf 7046766629) (lf 9150548933142830039098) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921869) (lf 5903651734897633214476) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958115) (lf 7674593220167616217120) (lf 1958115) (lf 1958115)) (lf 3227993))) (node (node (node (lf 204805) (lf 425989) (lf 204805) (lf 204805)) (node (lf 3288719405) (lf 139654889193596) (lf 3288719405) (lf 3288719405)) (node (lf 16443449541) (lf 8117360104038119899150) (lf 16443449541) (lf 16443449541)) (node (lf 8121131061) (lf 8560118003799113007142) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805715087) (lf 113261241024556) (lf 10805715087) (lf 10805715087)) (node (lf 9224227824150620029082) (lf 103364831240224) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605901) (lf 7674593214670058078230) (lf 68725718605901) (lf 68725718605901)) (node (lf 1711436586065690716) (lf 8117504242315940200504) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 6375858199) (lf 16912449588) (lf 6375858199) (lf 6375858199)) (node (lf 56630687948871) (lf 127555966140515) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 8191075029336124031002) (lf 128108608413863) (lf 128108608413863)) (lf 3375405)) (node (node (lf 3154485291) (lf 117661435084876) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 6493992581253686394892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693613) (lf 8117396142730743578656) (lf 7315693613) (lf 7315693613)) (lf 3391845))) (node (node (node (lf 1812045835) (lf 1135019265344110668) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 1022435872064864268) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 990895281644732430) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 8560118009296671146032) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410071) (lf 11677368366) (lf 3825410071) (lf 3825410071)) (node (lf 8523341879) (lf 103365099675684) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451415) (lf 7305739397988488773654) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358953183) (lf 936856487249707076) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1351717) (lf 1116994970222805046) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 1022439174492110918) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642281) (lf 1153022670011826202) (lf 66528037642281) (lf 66528037642281)) (lf 3309881)) (node (node (lf 26941055082509) (lf 1144026463994773580) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945547) (lf 1153022669072302092) (lf 122609573945547) (lf 122609573945547)) (node (lf 7449927759) (lf 7969849211738563002400) (lf 7449927759) (lf 7449927759)) (lf 3457393))) (node (node (node (lf 9887797105876965343236) (lf 917511) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93696104730989123407855638) (lf 1022435872199081998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 6493947550754970746902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496542763149099064) (lf 7674728336952530599984) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269901) (lf 112155286749236) (lf 1269901) (lf 1269901)) (node (lf 17047216302) (lf 1022418282294476848) (lf 17047216302) (lf 17047216302)) (node (lf 139652943790286) (lf 7231979443291280621590) (lf 139652943790286) (lf 139652943790286)) (node (lf 141304291885304) (lf 7674737351848366751806) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 88859811084653856798556166) (lf 1135026961187029046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143177) (lf 6493893502061884063756) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 1153042461221421082) (lf 893027) (lf 893027)) (lf 3293509)) (node (node (lf 6936768500368374268044) (lf 125358687682646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8191291231262545068174) (lf 7231799294908138962958) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510795824) (lf 8560226086891635212320) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3375485)))) (node (node (node (node (lf 565253) (lf 927836090298646572) (lf 565253) (lf 565253)) (node (lf 131403519221903) (lf 126459138850916) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 7231844330904412749838) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 999902482375884836) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 918828887084285996) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909018) (lf 1022418280818081818) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825607806998102042) (lf 8117288050842128351254) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1024123) (lf 8117423177522647384120) (lf 1024123) (lf 1024123))) (node (node (lf 6375612439) (lf 1026938369496236084) (lf 6375612439) (lf 6375612439)) (node (lf 11953832472922519257092) (lf 104466221916222) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307497435301) (lf 8560289131788860375062) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326221) (lf 1153043564893814872) (lf 3326221) (lf 3326221))) (node (node (lf 11342766245) (lf 9298140900131284402234) (lf 11342766245) (lf 11342766245)) (node (lf 51132458639373) (lf 6051252709085342334988) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 846773497706709024) (lf 1859787) (lf 1859787)) (lf 3391835))) (node (node (node (lf 598041) (lf 113258757996598) (lf 598041) (lf 598041)) (node (lf 7583703085) (lf 1022395190134030348) (lf 7583703085) (lf 7583703085)) (node (lf 2007237) (lf 846777894545326094) (lf 2007237) (lf 2007237)) (node (lf 16980582645) (lf 7674701309857208188966) (lf 16980582645) (lf 16980582645))) (node (node (lf 11879456909) (lf 125355869110316) (lf 11879456909) (lf 11879456909)) (node (lf 12685107373) (lf 1022424878290599968) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 6789194535126662774806) (lf 14832853197) (lf 14832853197)) (node (lf 139104664395965) (lf 8191327247407931654200) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270353) (lf 1117018059967332404) (lf 270353) (lf 270353)) (node (lf 118211393151171) (lf 1022424880303865918) (lf 118211393151171) (lf 118211393151171)) (node (lf 8781695141208057757862) (lf 6789194537325686030362) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522861)) (node (node (lf 3959808043) (lf 125358016593996) (lf 3959808043) (lf 3959808043)) (node (lf 52232238784587) (lf 6789194529629104635916) (lf 52232238784587) (lf 52232238784587)) (node (lf 16980484325) (lf 855787294031331360) (lf 16980484325) (lf 16980484325)) (lf 3408231))) (node (node (node (lf 9597722763) (lf 1135020364855738446) (lf 9597722763) (lf 9597722763)) (node (lf 12483715234) (lf 140752723214348) (lf 12483715234) (lf 12483715234)) (node (lf 135804250415303) (lf 7674701296663068655630) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 891816092124102704) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155865) (lf 1135002771930923054) (lf 5973155865) (lf 5973155865)) (node (lf 4228341815) (lf 1022438072698765348) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 8191183113528157863958) (lf 8523604059) (lf 8523604059)) (node (lf 141304358756543) (lf 140750777450566) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88253503491431971867082756) (lf 1117004865827602486) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352521) (lf 1022439175163199568) (lf 5973352521) (lf 5973352521)) (node (lf 128108608659657) (lf 1044938477978583066) (lf 128108608659657) (lf 128108608659657)) (lf 3473723)) (node (node (lf 11068532857727317475340) (lf 9298122896727891165262) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912858267791) (lf 7674701295563557027852) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 1153025968949411872) (lf 7449731119) (lf 7449731119)) (lf 3391859))) (node (node (node (lf 11610988683) (lf 17046757502) (lf 11610988683) (lf 11610988683)) (node (lf 66524279136309) (lf 1022405086409916438) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 7231817313704694988822) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775456473) (lf 8560181059691454447664) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14832607387) (lf 126450682740788) (lf 14832607387) (lf 14832607387)) (node (lf 3825606689) (lf 1022435874480783408) (lf 3825606689) (lf 3825606689)) (node (lf 843875) (lf 8191210135125922136086) (lf 843875) (lf 843875)) (node (lf 3162371) (lf 1153049060707205182) (lf 3162371) (lf 3162371))) (node (node (lf 783718705347707014) (lf 16643981366) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107553867) (lf 8190993956846249820172) (lf 6107553867) (lf 6107553867)) (node (lf 909411) (lf 6493992592248802672672) (lf 909411) (lf 909411)) (lf 3342663)) (node (node (lf 8707709974640019669132) (lf 138552827412566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092016033906830) (lf 1153003977508569102) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958563) (lf 1153042461624074272) (lf 958563) (lf 958563)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p26201 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x416e3ec87baa0b31aa4356821b05e91c463f3871100851f3e3e78042a07f010c81f815ea0af1ee43f787fc968f0bec5a35055817201423efc7fb0fbe1842829c4b71391414638d870ea09f12dc427504da09a27b426a8a00a09b135c26d89da89c328644f084e113e5412e12c825b1205412613b880b0ea71fbc3a947e18c7a1f063f787e10c211e5e3f387968e431fcc390452d8caa175423b847509a60cd436a87c10a59411e3c4871b8fea1c6a822c0c300a1410e4398050a083010c0b0903f8e521c3a7cac0431f2a1e623e7c7cf0e2140f61af80dd090e10343cb87cf8fce1e2a389c0430e261f3c3cc8486a07706b414847258e4a1cae3f3872aa07302ec0284f2f9e5e0c0281bc1bb054140d635384cf1e551d8e1508763093d40ce80984b10b4e10ac818c1c9205f071400c502d818a050279cc2bf1e713f4635485e91fa11d8e3b1876f0f4d404632f90109f3f1aac2608f9e838306ec0e0815e9e871a9c3238f42a057030c0a04ff39fe61ba23c7c7ef0f1d15ae211856a8f0f1ecc3c35029818e0142813c76f0ec540963aa87c38fb21f0a7d0c6a505c23e82811c237041d201640287590d9f1a843678609053940867ae87f6a0371a941658fa09ec71a9416780e320360a7c2c48f62a03f031c20d901d809e094a80dc2cf1e61406635682ed0bd2169c2548391071e405415e4fa789fe3e9a80bc0b9012d405612e8018a027167c31484b0a023033c13c500f866e14b2806c44120170ca400c50098a8e17d2803c1ad053140161c083b0a0070dc40285001870a108c25f84b09fff1ab479382bb1e5209747e54ffd85861ab426786470df61b127fdcf9500853c9e35685a503a2074c7934ff9835615c23abc7b10ead3fde35682ed0dd93fd60a785a68e171c2c39b4ff38c460ad23e6c5cf0d99162e3e6858a9fe319a43734fc98d5a18b412e8fc909651fe635684ad0c5a0af2382c7050ff13fbe20185f69f6b1a8c1be85b91f693fb60e685a69fd71ab40e682ed0bd21bbc31182bc9fd30cc41d84fe78d5a073417685e9056a188c3774f5b8b923d6a7f2c1c7057e3d6e04281fc8f3b201c3ce40eb8d5a03ac1c88f5b1fc91b4e35086d29fcb1ab40e980eb05753f8e16186ad1fc3191c26786c49fbf176c36942b78d5a0ada7eec7f90ff61da223cc6590da1093e21280188497093c025824a88e711e431084729fb70e341c480188d631a843588fd98e8e3f5e35086550baa1b3a298c4ff0a613f5628385e3068a19ac2a14fd387023eea7e8c2ed0dd13f3e0d2819f0a451f26283850b03011e9638587c90b151c1e38387a49f6f1ab47db4f558b7212dc26d86a11f9e1ac43fb870b0f3a20147aa4fcf89b60dfc2ed86a10bfa18043668417092d3f363fd879e9f970e447e4c38f00313f1e1c383830031105e20b879e862b01bc18a80189f8b08fc2fa47c18f82202a7e1c5090a1600623c0c7d90f013f063fc87fb0fa53efe79687d09f7b108423b4fbb8b923dfa7dcc37d0d423ed27dbc2c30d913ed640487050f3e201438587f7096e1ac430084969f67173c7d8c6a10d9d3ebe11f85f69f5b141432285bf0a453eae0e6822e9f5314142e18f7e8e8f3e6440247098e121d1a3e0c7ef0f8108360db823904191f2e3e5858a9f4f0cdc2984fa5817e09427d1c08503fd3e8612d829c8d9b1a843664f9f8c8e1b027cecda11986044c6a14f9b8f3a3e6640387f68e8b1f643a24f97805e05fc2f28f649f2b1f3c3894f93861a0d227c8c19f029205aa7c7c02f0342085c0bf4f8d884e12b2229c45308b618ba7c5cf8b1b3a06746d54f8b8332066c6dd4f778a6e0dac7bb45398a0e14e42d34f89829205a27c3c03106220e041a34f859efe169c35580ec9f033e046f483591bed37866f0835306a2378a6f0cdeb06b237826f7cf851bde0d446f44f8586ae0d746f04f8387ce0c441a34f8186c20d746f14f7f8d5a071c2d34f7383863dca7bbc02f1eed3df601781a300a13dee17785e905e53de60e185c9070a169a7bbc183002e0d2a7bac46908ca18ba7b9c5e504593dc6018836b00a13dbe70285f11bf13db670086df1c093dae28386a90cce18ba7b4c3750d1a15c2394c7f50e513d9e01780509ecb067c017814903051dee01781a1030915ee3f9877a89331a7c3ac87610e161c1c3fb87a50932126c300857b0d713d8e307849c9ec30dd402847dd8fee1c2c3ac87dd053a161c30845778aee15f4308829d0fc21fbc3ae4f5f8bd60ffa7aec8070eb1105e38288088823104402684169eb718b42594f259e4a12ca7acc33f00313cfe27e863d0b6e3cfa7abc27d06053d0635382c51e8114862828520856f0adc15c861b0b2a1b227aac6a10bb60dfc3668607092d1db6384876c9ea7038c1524f518d56109c274838b09553d3e355842709d20e2c2594f4d8a0a0cc42934f478c7616ec359475b8d423d1c38587f71e7a1d6c38288090da21b4c2fe85750d653cf614f86031e793d2e4048f498ff61d6a7a3c6a10eb2201414f86090da13d1612c829c9e87133c3604f41899e1b2279fc15d0a2d3cf6150857d0d653cee1b885709e73071c15c47cb8ff61f2a79bc6330b721aca79ac25d03053cce31b828d0ce93cc635180e305413cbe3b38f2d900e2012795c6470d913ca6258862d05753c9e2588f25885600622b5c4c1095515a62b4804f0ad5) (q (ReplayFast.packedGroup 6 0x43fe810829ea1fb1784333836906ee14ea87dc5e10cce150c29d81a50ae543e62108440a1ef044c6814df19bf237c41e28c28a1eb06940bf50f390021ae2878c76f064943be18f90ed8ef2010a875c5bf0c8a1b02874c6350a211fa633887758eea1fa286ac5bf21a9439e0338094a1cb034423b50e38e0a1faa3e2c6350a9219ca3dfc1c705751e4e1bf841f0f7e1f147e687870f26127c1e9812708a143860e682b4a1bf42f424d50dd82ba1ed2849c067013940ce2e090329d0f424c74350db8716108c26184aaa1b3108c25f83310881435e16182eea1ab19142904fe98b823fa2869c067202d43460338096a19f17a4866c6610dcd432e1c284bf095543262df8f42a18f12fc21184aaa18b17a47f850c38bd21bb2860c5b90d7140de2e09036a167171432390b2a17f16e425b90ad217b3e6c35c50bb8176026a85cc5e71fe142de22c848ea16b1714859c4d10d8142b620f84b721530df424b5095985204745ff508b834e05ba830c63f0d29417e0d7856ca07b0dfc24b50378c9240ce1988520a033171c125500f835e15c27f9c6611f73179c3734fa38172026a785c1b70b150fde2cd83f69c8b39142958f0a9ea70c341a547b58c7a1ed2296c6a10a593d1600d905e9e7b1aac8194f29839a40623b1c6a50ec53c9601590a88af31aac79245778af215da403c69f1e791fee058903c8feb196c80747f38d523fca3f7c5ad1f711fb63568f288fcf1a947a947e58d4242b23f1c6a121291f66355908a8faf1ab483047c78d4a3d120e0c01d03811ef63529036841b174c10647b78b923e8a23cc6a108f10a8635282a08a2313f42884161803a05820b1c01d02c5057e00e815e8647007c191431f803e0c7a190c01f064101e600d807880f7006c03d4075803601d203bc01b00ed01f600d807c811f008c0474177804e05da0bcc02702f105d60138174864b007c192433b80520cea19cc02906711b4635086d08a5f13fc29747398ff61ce23d9c7fb0f6d1dd640387bc8e031f9c380476f8fce1dd2399c7e70e651d3e3b7874e8e7f1dbc39f47938f661e4a2c5c7d90b151ee63ec87d68f631fbc3f6474b8fde1d2a3d7c7ef0f711d963b287ae8ef31d943bc479b8eca1e6a3c6c7650f191dfe3b2877e8f531ec43e347358f621cd2396c7b10e591dce3fa87a88e5f1fd43b946ff8fe61bfa38bc7f30e5d18463f286108e2b1f8c30840438e2e010a387c71500851c3638780428e071c34021400b8e06002a380c701001542c640886d4a15f137c17280e3053e183c35082a10b1218242c186d50f3f20243fd879f093d3f7e3508fde853b1a9414e42a58d4a0a9214fc6a5053d0a8e35282a28d731a7c35c46b78d3e1ada79bc69f1e6d1b5635086d489371a8c24d449f8d46127a24bc6a3092d1276351849c8a2713f4289451589fa145228bc4fd0a2d427e018909ea14300c4850509b8056426a847c509211d405e01590169fcb17247f24f398d5a3ce27fbc5e91fed3fc63548ff09f2f067c7cb4f2b8d4e3caa7f0c6a71fc13f3e2828fce9f2700c47c94f8d8d563e327c1c0311f053e260cf8f889eef06947bb4f6983623da20bfc02f02fd06060178180830700bc0c14187805e061a1a5c03106950d260188348868f00c41a3434d80620d32375c6a90dd51ba635486e88ddb1aa437646e78d521b9a377c6a90ddd061601781849e6b00bc79a44af8d5612ba256c6ab09590af635682bc89671aac25944ab8d5612aa258c6ab096115ae355856a8d8b1a9c36241558a16055218bc509062d02660158098813b00ac04e45438a0e150a069c02d01a5026e015809a812b00ac04a40978056025a068c02d01a1148e28285228a4b141429245418a0e150229fc5070a7d14f6283853c8a77141c29d42b58d5a0ad215cc6ad05710aee35682ba9e8f1a7c7a345278a0a149a364c6a70d911b1e35386c68d871a9c36146c18d4e1b02851c02b214540063559000a0271aac80947c9805e1f22856c2eb09ca425237fc6ff001542ae17f8e04a153025403490a780d6169a852cc73022a35f2189c34b0a120c4c317506f8b42167c0388fc29c23373c74b82ff1cd1381e13e906f02ba38442958e06a14702ec1ec909aa1430f5484fc3110691427630b861f0d25426e0358096a1331a540d4908ca12f16dc0ae81daa12b176432a86d4a1273b1c17f8e02a1231994321848b0d2d1a7624584728d371a6c309869ca11f0da41b78316a11b0a4434a508b8c86108c3175089808e003c0b550879ba630741e28dd4a10b307c64b81271a5d420e69a8c9f024e308a402c4ff0bb219740b9852e8eb31a7c402470b8e161d623dac4fd0f6a1d2428982650a8a09ec34a50818c7216cc359c69f0d6541fe3308fd09fb30b747ec474d8e9a1cf63ec873c8d6b1a7c35a4f45837e3d127ccc1e30b4d20163598f99100941f683e8ed28f0b1f643c2507d8a1e3b2a83dc4d70d9941e6401876d06013f6634f8fd90d65115622a862ea0ef05c4115506f82ba41ba834c15d20d141d62d283b8a0e70964132507184be18ba837c5b709fa18f412b827d0a2641b613287bb8f761f643a6506b8376406a834c63d09fa16dc11b81b70a26076c39dc7b90fde1cea833c25704fa09d23a0c8070e8141962878b70a0c7062c57a5051a0a2010a830c21504360af282fc04320a201f282ecf5d0ecd) (ReplayFast.packedGroup 6 0x16b4191c63b0d650c761d283ad0b4d01e624786430cc618ba01cc42d086e18ba003c0791bae001c6d08039018e0c7201cc0071b42376c6e8835d06a2374c6ee81af1ee1001e01c8dd306a637540038ba906a237441d580c1069e106a01cc0791bae00e418ecdd506b2471218dc0b5235900e618e80791bae0d3c01c83db07ba377c345848f08be1bbc34586fa8073001c5d480c1069e106201ac14d02d5001e0038d8500f2375c01e834f15762af401c8d2d00ae10e421a842f087637446ec835d06a20e7c6ee8dd300ee06ac018871d00a21dbc01a85350c5e05340b38f3904bd00e607c8dbe806b473428683230612471c1a540079bb637441a88dd3063a075c00391cb034a364c0a280791bae00f401c8035008210d46ec839f00fa1c743958161063636fc07c8d2d00ae1c040648c1ca39701e46eb8f711ba60d448e2c4391ba1307664a847f88c2034a003c007063b37741ae8ddb1ba1001e6ed8dd106b2375405d8c1d00aa075c01e847f0096376c6e883591baa02ec60e91c5000e0d446e981d700820d3c0b0850d063a473429485372396364a8e6c04b0ad9471602a83511ba6075c03c8dd7007a01041a780750e3a1c643958721238a05840a181451b2614dc0c0820323820ef41a691c7891615c28e2c3511ba600e401a834f0a1a0c6c37f81451b2646fe29b856c9bb701e48df42958d220a5223fc72b0e3a01d203cc35f06aa37546e98079192a471405d8c1d238e11fc1ed81351bb5471e1af8dd5238a03045d480bb183a031c6d0804b06b637441aa8dd3061a0d8c6ee834f15762af41ca83a30752103c1a485290a6614dc2d38d93238e472c0a181451b0a472628e816aa38f07540eb8d850a3a052c0b451c580f232541ad8dd106aa374c186803106be37541b18ddd069e2aec55e9003034a06ac0d881af1b2636146d88da1028a09bc8e2839507560e8c1d48ba903ae471c60e83df069214cc2d38069012d471e01e8041040e01548e48174a38b325420a83db07be376c09a8c1c88ff0d8c6ee835b1ba20d546e9830d069e0ccc28e8d850a1a0d7c6ea80410692105429485370182031c6c98ba91b42051410391c480f30d546e9803106b637441af8dd506c6377401e834f08fe3e4c1de83df183a471c1ca83ab081e2ea48018055034a06ac0d78d931b0a368410381d723821c8c03c51c786be37541aa8dd306b637441a7847f1f260f7c60e83dd1ea611bc23390a1061a471c6ed803106c6377455d8abd0666192428c862f0b4e054c00c806d025e34b28e2c1d702ee47140b051cb807a0104103805502ee472603c871b0e6111fe1aa8dd306c6377429a8533069e0d7c6ea835b1ba20c348e386ef0062472423f90030ac61bec6ef447f86be37541aa8dd307be30741a283631bba14dc6c9853306b63744186834f018e103c6d082310666081c2ae88e908fe23ba8e4c3551ba60d8c6ee85350a660d3c1af8dd506b6374418691c70dde14dc6c98ddb083202ec0638c1d0462368410388e509ce23ca8e3c3db08d60d1a8e2c7170e4d470e137814502f11c8e38d872283d3021c2e185a703d2148a8e0c055011d46fe21c8dd6a37b017c05a80968d9f3cb47ae86cea3771da43b38f491e5a1b3a8dcc6a5236e162c3af880d0d9d46de302860d236b3ec48d9cf4b053946c60d3816aa35f095c13e8264a35b017c04351ab8f6219ca82bd0570a212d861af8b6095e72d54579852b16cd0a5e0d88296a35302e410d90591e49156e38787a90ab53d4e1b28f52a34f1ec440551a583da05a28d1c0b9049146860e382b8a33f02dc04d519d8bc6169a8cdc127183946663a58266a32f165415d518f85aa463a8aac25722a9465612c829ea327073415e518d9ff646328c8c93314420574461518f819e197c8c1514585da45128c6c7990905462e12a82baa31318fc34951878cae1b4224cc0e3093146162dc86b6a30709f48c0c25704ed459e0e6916721c145fe0e382bf056945f6067827689330b3c24c517b8bc619ac1a2853aa2f30ddc2b9517782ba18f4289517585d211e28b9c589054945c630486d4a2df18fc34b47e785c606fc3f3516d838608ba8b5c1c30b4d45a62f482ed0ddd459e07f82bca2cb0a1433a5163855a18ba8b0c1732021457e283866b0c5d3f3e3208fcea2bb16e44e1515b8cc21baa8acc05f0031455e2dd86b8a17b198c2a150258b7242f2402c65d02e620148128274a2ab13fc32e87c09e17177c785515383a60ae267dc113022e33ea8a8c1731c85453e1378674a29b16940fe514b84b60a7a24cc499053d1d3e3a78610a2930e0427951478a8a148a8a2c5e9039a1fca8a1c04d028145062c4849ea27f08dc180513d9f36126a89dc32908811efe15f87bea27307d42d351378b86149a89ac0e91ffd44ce1c2911ca26303a4894512f8bd6169a896c2a905e544ae0e382b4a2530e1426384b0a24f16cc31c86b8a24b1344364512385860ada890c06901393f3e3318fcea18f0e1486350338aba40ca88fc6670bc21b9a88ec5c9010a0eda88dc5bb0d6544667a586d0a22f08942a1510b8cc60d14210848b21c93f3e2ae853b0a8216342f28fcf221605fa88ac4230881444e3a386b2a223179429d510f829a059a886c5cb0b4d442e0a48522a21309648805107861a0d1a86cd0d9206644161bb848ea207044c22751018d66))) (q (q (ReplayFast.packedGroup 6 0x4c0e1a791071f2619ac210843919da11d41b192b119e60cc48fd451d951a2a2c1ee83db07be0f542d38cf117e601b40978c7a83d30c341a78a8d15164c0467580c107560ccc28e86490a3e104c1ee83d500ca07a2980c35f25f54bfe186834f0a3a4bf6679836325f710e467652b1869e0c34958851d19da0d8c67952f987c64bde05d8412a5eb0a3484090e30f894bce0f092f181723c921d0c37b07413f0611f911b1f8217da977c6190c421a5a118c04d091d08a6118859d0451083e2e9820ea47f16fc91f52ed8b2a1b228a5c8091e92452a80acfc30c860c3480a862ea5d702dc86852e9884e13ac25552e78b1a1bba966c71b25994b960258140a5c70d1c953834aa5c30e7496ec05525b94b7e2b48f4d8b823d3296ec0a100ed4b6e00f83591ff54b66337848684030f7c1a341f783ee165410052d7889612023bec33b0efa0c8296ac16708de05aa969c3ab08254b46056839b00ed4b3e1ce92cd80ae01da965c66909de4a62964c1b100a14b1e9608c32a58b130c961c42309614b0605b8140a57f068c1484f7183563dc295dc71b0e5e4aea95ec42309591bb62f386eca5770e7c18f800500ed4ae60a6825ea56f003402852b5873e01da8efc04d23bd4ace0258290861f0c3c19952b186e60f6c22c8346a55f1994331834aa55b00a418590eea55706c42b752a9937e284425b8a24a54f178c29e406580c601942d3451d8a3a0cca917c19f245d4a960f8824aa547191c36252a1884211ea94fc3d907ca169a94ec37308350ce61a8830b06724a6e18f877d8e5e1df294cc5e70ddd4a5e16687c6a52b18cc359529389de45a2948c2d103761b3a85cc4ef21714a3e32c82d704fa3cbc7d843e987d20fc42d341e1842a087c2d341d983b215f40f0528d86d614dc84f528b88ba034a944c02706ae14ac387873502f14a1e1f5909aa287450c247528587de4342941c36507de441a7b0c0c71ec14a06322816aa4ff1324088527d88962a6293dcafb05fe2c2293bc0671f853d062d08f4094eb028c53a4f4183fe2ea40fe49d58be22b0a49fc5c70c2e3d0249ec54713a924ee2828507127624fc2a5893ca0c749dc8318ae0a4f302d402f80949753141428591b0941b14142838a0d175228124a5c94b128d49de0cb819115a149d600f801d15b540fe0a2903ea4e7086c128527180be0262581d2711606063457a527183360644572525786d2495a937c58b0ebe0a8a504c04b0531281e2828507140628242a88a06a33b16ac8ce526d880a3e524a5c547129549ae14288fca4d314142858b64a4cf499c50f85511451499e2a4854b144149967ae8748a4c7143c55f526180520094548525f8c3e18a4283850908ee11d41ed834896372dc45b4866f16354976283850b0305496e36f86faa4b3141428581ab02d5495e283850908b20d2a1d3c3a706da0cca92ac26f14fd494e1b9848ea4a3010c3bc8324a49f0db406083ab0835493628285070092011c2b6524b96320bfc5814b01958e2c5417f8b0093b7139c4ed4b65835205aa5abcb5716ca112c54a524983620a42923c7a7204e0a7a922c3752487031c20c5241858a48fe32286c8a47b039c00c523b8b9e19347d8523989ae264a7cacf95090148de2c68595045d48d60a8825ea4673e44917846f8b861482233c46708de18ba918c1a3030548be0a481669c5f082c717522d834206bc2a0522b82d63e440d5853ca45309740e882b4a44f150c87a853aa44b149c0d58520a44717240ff51dd8c6a4772910c0e9098e3ffa7e4c62d1f9115e62d281d103a615e290fc41f093d487632c8fb08e9f05743a7400b8ef2002a3fac4ff0fe9486e0998c1a894318b425084a71e4e0af27cdc6b91f3640f290cd11b1f823f12879c7070b5a43ca90bc345242b034423d454d832e1532909c4eb0ddd48460678d1aa41f1ffc3dc85f29f9312cc1c88fc8a0f7195c83d520d8b8607f2338c5510ce1482e2658f2aa413409c4088fb09e9b19247a6520785ae3ec2902c5470b9a3f12901cfb10b060a72900c6730f621f520edc23f03b547fe1469072a3fb19ac29d4fc58b623f1238ac58b0e291d3e8d782570e9d47ee0d5816ea3f30dc419951f78b9e0b448dc51f58aba1a628f9c0cb04ed47c60719194889f180c2fe86010c621d4c3c78277089e09ec23e8696a3df0a14165906b20bb417418051ed847e0c028f5c1bb053947a60a4817ea33b173c3268551233a3ec28f3c385071e0cca8f2c319077147668ec880c8f671ecc3e951aba356202a8f1c5510a2647868ed8672a3bf108424751dd8aa214428edc7b30fd515962e083b10772148406085670aca01428ecc7b90be9475e7df86cc9e4714ac791519d9f7e17ca85ec34b068e3e1c8ce4c1d870217ac60e43bb8ada42f42b943b38776164c1d951d584ba074415d51d38a5605da8e8c5c30a45473e058878b08160ef48de51cb800201da8e3c2710a5605e28e2c71702ea080c04a51ad8a320ea419943fd816e400a1fbc3f707f945ae01480251a211c9e2f086ee8a9b009c00e81450a9a05dc38b87270e06154c0b04f21818e106a722ce451e4144ce0608418863b0c7420d50418e3a01da6edc4c72265374e1b5834c9b2716342cd83b6983b17248b54ba98a8e28222a6c01d0a9a151c8204abd809e012c20c4abb818e1064395c04f04a11c067ab8fdd086f) (ReplayFast.packedGroup 6 0x417682e91eaa6b30b3472d53578bc2199c29e47a78d4a1e843d387c1204e161c152476381c61d8a9aac3370f261fd28f7c23f23dd4d4e3938568872f0e5c2fb5351824630d29a7c5af0b5627429a6c381076d4d2e75b839b17a54d2605f8086a68f36a4693812b191d4d1660f8135192d4b4e60d8c93026a372a29ad2d30a6a33c2969c11f023631626dcd2d31b72324409a8c18a5a74b4c66f812317e14d0e6948db90256324299dc11319a53fbe2e88feea633048c5f74e859d0a047c6644775850a05cc3ba4989a67636724a7d319129e09f44c45319850a4c629a0ce55023e32fa99fc2ed039a0ae299ece650232350299dcd3f0232395299cc6210965464e1769192a3c716ac8f1533786e215ca976d2ed05754cd62e985f4a667198c29e533198ae372408d8ceea65f010c3c6840aa65b15140ab8522a65700c41a18018a6533e241158233034e4c5a993c5ab0a8e48143d991769d7f08ac11485eb21a13ace0d7825299b73afc66d844d1d651fe60638252895f1fe42d284aea64b18b415684b0a64708ac80b8232a64315c4291531fa44a15c4290531da62a013c1b881670a451dd632785cd0a9614bc3ba8672a63716c40ee5319851a240a98bc0b904a515e62bc8fc905794c56293922502cd14c63e18530a6270b5c90e531185ba137c368530f8f4a1f42986c7450ea94c2e32c8f2d1eba3ec42c1901aa61342043fb8f5d1e5a18e42d99101054218242c18fb0a60f154489e5305a60a48f4257839100314c16215838f09554c0e1c2808523ff17241dc513d8ca647fa893c37d096e44f48935021a0421aca8d5c551235648ea937c6a524dd47662e785ab247615448ec502f82ba47ac932902ea5ff16ac97f870b23d54a3e2e7823f251d4c0611b81b7212d4086810901aa5ff05740dd81daa5fb1acc3fb8f5d05a2196480d858325f5488e26f80e30da61b442c185810c0e1d8a1a3c36b068d402611d9008a363172491191b103f9437e1be84b721bd480690085f4a34f469c91d52fba2263ec23e3c32320421f1a8f5c25923d54aee13f86530ce50c76060831c8acb19042b240798a0e01e2296c4ff0a594ac62d692b0a55b0d44956528983224a223c9c4dd0f250c4e01883129f4319647d0451d86c614727e0c5ad1f814a4e05492baa47348e44cd51c78322471a8dbc57f236d436632490d8a4e3096c97d521d8b9e48721eec36307b90ff60d883fca3a706448e947c58c9e1f120f6c0bf03d942ee1f190baa39306ac8e4429583620a52920c669252547762d591dca3d316fc9204f418b1e3d023fac5d70fe9470605091c0a34b069c8d250338c8240ca0cfc19f23d1482e05a92708e4f199c39352098b8a482a883c365220d42861b390a09f2f05247cb4f9386ca3e4a7d0c2e124123e8297dc1bb05c20a7296cc23b255d4b4e08d811f189541e611d9079086d4ac6889921ca3ff0a14339502f8c6e47fa79ec0850a0a0e1479e83b90b4e039c195902ea55f0b3482e9296a36b0b1436351ad870a131c2574ff58aea15f48da4f61835a014229fc5e50a7d07b60d381ed04a533a60d7857299631924292443f886210fc3174ca9804a03643884b898322143c0a28160951b19042914a8b839e089c853472381760f8c868451f8bd60fe228ec19d01be1c421eec0df25b1000e00f876f0e22000c18f43d58172439a037c3d518f601bc673835119d200c41ad8ced06ba33cc1ac8ceb007a0d3c28e83dd171203ec677848f073e147c6608a8b00a210640d283bd07be32c45f9820700aa4b74391808e951701bc673835119d20d6c676851d069e123c22c8cf106b233ac06280bb192614d60918bf28a3f49141a2900e87bb0f5407b8c7a87ab0f541a7806f19ce0d6467583dd083114760378ce706ba33cc1ad851f19d90f760378ce706b233ac06280c101c20d6c67683dd086a33ba1eec4b502210f560378ce706a233a41ac853519d507a687d856880df01bc674835525f501be97e851d069e01bc0f48b8901824b4a037c51d00de14d463d41e9869e0c3428e91ad07ba01bc63d81e9195200f40208a8d1516015c1ea839500ee1c7438c87330e4214d47c985290a6e32c40a281770406491466092b117e602ec79243d580de31ec28e83d50a6b0f6c1ef8cf1025e2fca299c1af1ec10f56208851c80df14741868031069e2a3454580f7171210e4676836319e60f748d692af08620f5400c806d80de01b42d343d5861a0d3c199850d0c921474676836319e646b41ee81e919522a3454580130a6618bc0a985a707aa441c1c984a908e914ce0a1834f07ba2a3454585350a6642847fa8cb0a55f0d3c186851d15162a3421c8ced06c633cc8d683dd00620e8c2d3806d0032054c198843f086218bc29a92af0ad11c96062841a8a6700f4020834f0a6a4abc1a4900f077a0f7c6608bf303ae081c0b0872523810f7629983dd06914ac601e8041069e081c02e8177011e14a41de83488a3f1a2c67a41e983d214769808cea83d34bfc1a7830d0a3e2a3454581e925620f5419892fd035614742b652b1869e441c7c984210cd64c0c9589304a6070d3c8838f930cd607a4186851f00622a3454583a30a3a33cc1b18ced0072053400c451d861a00c429985a7029600620f4c34f061a147c0f4851d260607240fe80c7034e4ada28fc3a90a3e0cca982c43908e9)) (q (ReplayFast.packedGroup 6 0x50be194930287c30f842d3542d820a1102a15c48b09e550a603680eca84f030c129542580ce03b2a11c4e71fbd50861ba92c8a83f08fc7f7541d82a6097a903c659240d506e210848b08e9506627a83f4a82f0e6c0ec54158cc21bbaa09c78507a540fe0c5903ea82302e4128532d8c7e1b023e0c6370e961ec48d7932d0f810b0616091daa81f0bf47524f27817e094a3f6c7ed09923c9aa06c5c9038e0afc3db8085066205947e383b8a8170bdc8bf540189b242fa897c1cd225d4f6e3dc875ea7730a4c752535f9f5a48bc29e48b5899e48fa37ac8b50cda1abc37a8293050a0a6c16582f31d494d3e319913f0fd643267a48705203615f435948b58b0e22d431b89d312a218d431b85872192250a857c2e5215d405628293da9d870b0c9dc432b8b820caa5ebc6ab26bd2d962d6934e87fb00ac1fe49d9829a2d923f6c4c9058603a415d861b28021fb2466c031202922d645a88cd0b0e28da466c5870cda274c2678fe1281243ac142829317ae276451d91ef11992f5e761839f02122f5a9c8d40911912766142865313b215448f091dc93b3161c4a6939111a51f1602585728b6b15242da87c4916b274c2c3940b13b2133ca0490eb1169502e2c390b3146d502626782c523b7171c79551778b6e15248bb91db0f89274e33686fa922b16347f848b58b0e24544e99391116946d62e391b4a71f199c9c7540788020edaa02c0cf1a053cf635584c71e79500e385829ca803164c36450ff8cd248527f7c5af1fdd1ad687f86b4a7d719ac9f553ff8cda4ff632393fe8c23164c79545b5a3b616d22c3c6110b0e4ff4365866d27ff133c9d453fd8c8e18429fdc30d066545ce7a48fcd22e54fe6324846ea7ef173c2f95075a0ea3d6a9fac4c3257909e6013802504f145ce8b9849ea7db166c1dc52bb8d4a17740df858a8f8318dc95d46718c6a19c226dd3e909b61f024fac0cf13e9488e18d9349071a0fea2dac6350b6a144a2c3c5870c2318449f68936a15f42bc7a59222a7e70a1413b53f1a04e20443b08707083e135c36a85818b02127a9f7c5a504594fb632986332359184631b93ee8b0f18440dd8fa10b9e161c31b8932a74f130495e46118b0e18dc9d3458785c2096c32986110e964fb432982e104b6161c30887b10ea620e441b8285261644fc89e827704ea1d9c1b18191088a03641808303015e3e529f7c65305c2096c308874b27db09fc13353eb868a11ea9f4c5db09b61b528d6c25b05c246b29f3c1c304594e6e33585e50a794ce60408387076d48360e3920ca30309fc8c051fd8bca47f2990c4ed07164ce49cd4f3da6423cf2958c5cf256147260e291c8a24b171489253e5867e0c5a9f1d1990ff94f8633592268f2312d487545318a621e4290bc66b242d4f7e20b907aa7bb173c83d53db8a0e15a45b8473b8b5608e48bb873b212d1eee3dd8268898b171426253d984b206ec0ae82a324cb4994134510389ca440a9ebc51304c219ca9eac5b10b5e22ba9e9d2130b364ba29b9c37f26e51bae37486eb0bce13ca9e8cf5101ea3d3a9e7c59d03f94f36073839109651b362ed84e70d994d8627f9360a64316747ad4a1f8aa2287a981c4c726054c760b3931d26414f2e17187c6a793271c4f58403145d4f069e0890ea78f03a43df53c5829a18ba3adc2d10eb54f0e974859b27314f064998403122d4e76334862e9ef74e747bd9398a77f4a4439b53b78b7a4eda9c2cf49270a1f2a9dec4ab01fe12ca8dbc23f236d4eee21384eb09654ee607484c90576169425853b78bb60dec8dc53b58596260a9d9c5e924251f767ee87dca76313b494c53af9eba47aa909c66924254eb66d08cc3023630d29d5c6230ddd4ea637d86c4a74f0b1444d53a589ca27ca97ed38911c5480e9c988c3236f08dc47644c5898a1b222c3c6a10b0d46b67fa92fc9f5f16c47d7503d81d246b24edc4e513b51f0620b903c8c231d748db45878b0e18443e09027236f202c90145878b0e46da479c8f313560b6c47049e1a74a139c26f89e0a74b286426e89eca747186423d53a182120eda479c2d1059a23ca124c1a104913fb635485e91fd94e7e1c284c725d14e7633484eb0dd51cae026872a9ef31aa42f48f78a73713b47dc4f2781d23c9a9ccc4eb1fe147c616791f0a72f0b3c14e42a1859e0a829cacc6119fa046c6ec5393847e08ec4485227a656489a465c8cb0a92233a9c8c2cb205d479603991e48c130a3430450e185da43829c7c5e10a754cd611d9334a71b0a34499538b8b7e149a935c23b24d54e2614692d8a4d7174c2fb5165851a49aa89fc65322c91f76169913e8aef1a7c165825b0cbe15dc3ee86b2a70f0d8c8c653858b0e183414e53838b9202149c0d1af0602055c11a81faa64b073415e82b904ba4c942cd8391071e4c8c0178018a08f411c03b537f8c821a629bec3610e2145f632f917ca6f70d84205537984fa47b29bbc6630a754dd630d86230d314dce2ef858aa6e309f413349658ba225929b7c02f0062150a9b6c5a503f506060278180a08f411c20551eda2363f748f6536b802e41c21d0c40307414da61e38c32a6cf0c6403983b2a6cb16dc2885363884e18ba9b0c5d70f490cae00b832b26294d6e2e8935aa6bf17ac1c585a6a6bb0bfc6e651e38bd60fd2836cbd107322f32304c5b102ba15448f185130c1241b29adc4030be5) (ReplayFast.packedGroup 6 0x2a642958a90a4ab49545585467809e0a425b0d46715812d6e5b0836306c22d6a5b0cb6116cd51a61ab835516cd0e9e2828509074d519e558852b15955196283850b2461518e5a4850f15b951860d687f8a8bf1a3c149545d96e22d4c2878ae2a8b70ddc0d78fa082d3141428581688adf141428381b10add51665278b2307362caa2b7c3710add414e8298a36a8af2a640898aaca89f291455981d7155d4bd632792f494fb29f4531811b15352bde57b8ad503ae292a24dc37f0935512e573852b161d0eae1d5833295a32b442878aeca2cf459c1635263a4c62abaa23c10101de41ba829d0531431132e2cf858f09954fc61bb83ba960b142c28493f094bf2b8c58281d714bd50fe0d287c8a807141428391cd809a47329f8d23d2025492e9258acaa77703e4084906ea61b17c4582527ba4f62ae294bc5050a1607ac0b4c1a702d1275656589d515651d360dd825905fe0beca01909684cb096431e81bb02ba425c3a682648fd31a5c1bb905e8a5f193c31a85490fd214ba932c3770ad948761b984188e7706dc39d503986e640e278ac5bb25291ae69f186b89e1b122c3494c6d9e2a31b41e28f0c9e1331ac1e58f08a42f3c6478883c518e128561c58a1487ff179c1c083fea4271784333936ea04706dc81150678cb20b5c833447b805a00c423d51ed8c4648528dbc1e11e4946d6223844b1a4105e61378178a3670e0419493e48af303a42bc51af8b8e1b228b9c0e91e710846808930d0421454e9dd859b24253e9e2139216946b0b448f54a33812a439c8a94a238846130ca194a158bce0ffa152c4d7083e4fc48b982a51012160c36a49a786ce0d2a4bfc65709ca1b52462c65b1f4d127647786fd046f127450a8237134e513c4bf8a33099246d487588c5144624d412c863d23d628b60ae926492ff127450a84c312fd27f632a86d4894f188425386e692ff24d451680e1289e127450a8237134e096451a829f1ef61d744bf89fd0ea646ba516ca2d126946be067865f04fa09da516c49d142a46bc2cd8a35273227f44bf8237134e0964a2780cf0cbe09f413b87510e0a10dc51651af893a4b0c50a50218b76408224dc4dd0935444e25a91b4938b191c360449d893a28cc477c237134e28b4a0488c5126a08fca27911320b9132e04083b8893b08dc4d382cf01c628d424e89c5126a096431d919522021d742d9874b14463d340ab91ae893b12dc2dc837d11de1c1c11b89a701c6126c24e84cb0c02183c1649100a0ef145c80dc7af0ffa42027eed29727b64cd27d0c5070a0a15ba51ac237134e3f742be8575146a3e844bf4fdd946a08dc4d382d11fba1fdc51a8237134e4c2c4bf4fdd864624d23acc7591fba180c8d94fdd9f6217f43ac4d4d85c24872672c5ad0d6523be6728a33281223ba672c761046e269c672901b12fd339649a857d10020c8a477c761118a08dc4d3906b12fd0c462a1853d06220d1a15ec5bf0df909ce0d5816883a309740e882bc846f08dc1398ce512fe24d4149827d1a9a36bc08980d119a109ce7ee8ce512fe08dca279447118a24d4149825704fa0b0c51991b711de073417685e91b623d1c3fe88030ea61db418082351a9e044c83b8272a36f24d41618a330c76511c462897f04fa1f727eeca3512fe511c7ee88c499cb25fca2388c519ca28d47eec935251e28b2672c97f289e511c4628ce514660b0c49a829304fa3a2c176824b236e392a672c13b12fe511c4628935289a3f747a34237846e03a450a4237a89e511c4628237058624d4519863b145a444c8f644cba89619a4a1f4237846e132a4f4cc511b7e046c67244cba89e511c4628a2d047e24d472d900722263a2a11bd447099628d417682a901de2314477823713d2515c87383d51412384406886df1982047c732545781a2515629a86df28a733d408d8c5ca8a330fc08d8cd093d32314477823712fe367c1ea80d118364b4c649808d019e27a427789fca22709f44bf480f9fa2092a265c4df0996511c4628a330b76513c49a863b22265142265d44f28a61d24a2388c505860384265880f247e288c49a863d235f46bc4bf480fa47e288c0ae89348997513c2658707101e5142a29cf2d28a311e44bf45819e5a1e7420f84d70b0241ea7d3c5d71f4d513e16a897ea28f1aec8a385f4a88f0afca23544d85aa3d5aa23d447126a25fc149827d28121bdc74b544b89a6137494c89e8a88f511ca24d4090df9511ea238fe11465511e8a288ef12fe0b5449a827d20f228b2a22c2d320f1132e25a849b06fa132c4e253638d564d8aa1ecf890a8650f429e5443989e338c08d8dbca07f009c81f47a38d4a1e8a9b9c6fd217137fe08983028fcf107c071849e8f471374071837f26e61d7c3d187e70c1e127a6fdcdff0dbe37ea785c4fd1e15469e05c8219049119c632691a70ce13c2e2db8f0a8e8f1d1c36954419fae268a9b9c1bf26e550fe26c89fc8f4f1e9c24f507da0fa386a8b8c6a10bb60dec2c5875f101a45c414e45318a621142984c2d126114d562e786d2841f08e41075021837640823fac5470fe946b632d9354a15b136485644b389da12ca88dc65923591f763ee911a89670e2c259543d86d606ac2b9543b86e6490a473c5d10ba6239aa1cc6430d2d50de1b4834aa86b08ec7f75433871613b425554318cca1a622b5c4c3257a15ac07c85932069)))) (q (q (ReplayFast.packedGroup 6 0x743868a4b0e364b82241c0dd01b62c4a1fec01d0036291a13fc11500b905de0588a74811f49dc117802b00f6013c1fe8b0500ba141c2858509065e0064068818328ae187c31484770c2e1a64282808f02ee2834503854912d5023e30f86170d3218a423b808f151e09fc36f8abf01260bda238cb6724fa2d6213fc61f0c2e1a64238828504fd11c65739475161509fe283827f04fa251a13fcaf31506112c1368b4082ef26f430f86170d321414283817712be261c480898512ea512c31e90bf11de253a0bbc17704fe19bc587844b150d09fe0898a92811f023c5068a0704fe512a03dc5050b1e142403d43fd80560e9e282858f0a120d9403dc33326723f0a02ec07b258201720bbcaa9155a19bc54f408f8a0e24ec4a5947b0aa2251202ec08f00f601740778101288e2c34241408f80f6023c9269446811f08bc03d808f00f602dc1fe822f06e214742828509066605dc2a2861f0c5216842c78507075629a420c856d0ad20f8c0d281ab0d1611c40fd80d3151e09cc45c8af7074e283c4b8823f28dd0e9e28289f70c72406c9b242738206482203dc3fd00ba08bc03d8a6482ef1a342b7407b8a0a142403d8371066600ac2cf858f0a1610f40bb9159076d05de284850500f610e4562837106660e5428383ab14d23da428e8a450ada2b0455a8ab304e60624014835501be29ea03dc02b119e0db405d81771ec210e4562850714d205dc3e48b61159a2abc565861f0a0a185c55a86990cde01ec51c815d128d05de1d58a45156602ac2d0858f159a07eca278acb0a0e29a4282850906da0ccc1ca83a7158e02ec55781970b3e18a421c927700f62a6c2588ab500ae01dc7be871d15622d84399814502ee22f4101849321762b22467cacd005616842c785070a1610e45628b3f13aa2bb47e1805f289e07ec46792310a0a163c2848b6106ca10f499c8332967f00ac284850b15862cfc0568b48967f2b343e480b90056142c2848b3f169345645224b3f9562009c21c8ac515962b0c1b08aaf032e007459f8ffb0f3240ec1ee8ab4967f10e456280df156a06b4028836516c20cbc283843d158e0e744e04aed956a2b2c30f861708fa5202566d269156a2b2c30f8617087252045624a7b81563d1203dc5050a120db419983950756291456292771536015c03d871d0f2e0f721fec05d07fa2b32139c5050a160754139944e87fb08bc21c83fc94d30f7c7c943fd845e29a457683fd14f52bb628286170c3e141c34b8568811f0dc4047494b8a0e252c49d408f8b3e14142c78509011e0cca534d09d14a22dc2047c4cd011d120e283802b005e29cc53c8a690a5621d2047c101076d0176117805d011e08bc0448aed045e0ef41b680c50831023e28383bd1f262b041e28ac30a0a14241b68333072a0eac52292dd0e3a1e5c1d58a450142006c1b685050a1610e4562835501a229fc2258ca901b20624241816b0cda2abc7d0819715950176044805d011e2b0401893bb1571023e816808e961b00c4837408f845e0224576405d811208bc02e808f205a2bb228ec5050a0e417a047c5050a0e1424561836d07560ccc52283950036015405080770e3a1c64390808f04061474a1f8ab1040e417c559451d9596147421c8ac48a3b0d5c011851d156a49a455781971952034453f405d845e0174586843d158d2c36117808908022bb6080810515d92b6e0c1906280bb02242008353045e12d402e8adb02022bb62cf85050b1e14241db83330092511a56dca9b01ee029c5228055073a411a55fc6df09ed0176044805d0a1214141ca833300924eeca238ab880bb0d4c053805d08161e2438d8077157e2ae452780bd02812afe084810314892a965b8930d16c50eae282850906da0eaa547cb57137b26f42238449152126f65aa844d1525263e4de80e3131d08be117948694e3187c314802d006211da117c22f154a2afa117c22f169a11745388a8e94a32d3c24e422fa90e520c1179485202508be5a69257169208bc576850714a221d4295924d16a129465a684f524ae2d241178aed01a62a3c2838a51052a2d44295897b16a609c436f8b3e94a32d3427a8b0d28fa034c547822f15da09bc06b8fc3169a13cc27a92571692187c2cb859f0a0a142c374948902d62b6c93a81452916494c2478b4b07f20ddc02f8b5114a202b4944548b891a1a2c0288b51013e4a22a44c61f0b2e1ba45a69257169208bc5768507009e123c3458b51164714ac4bd422f969a187c2cb85a10a0e142c30b802f164613d4279948703065194a36818728e6013c24786951f861b7c049822ea90f520c933c6290c2e1102591d48316092a960818b2294e3044c08d8aa524ee29c25a7c5050a0e499a5a6c59f29062d3c5a69485154a124c31484ab0a0a142ca43816d15b62844494815d1175521ea428aa5290e2d3c7a0810302322afaa43c1091645521607c8b22a90704345915277805649da4d3c5070a12269a3e4c1a104321f22a40c6990cde1272a3fc057015601d28e9c21b21cd00268e9852b00120ceaa3ec6df16a505d60c7826f02e951ee2a4849ca8e351c4a3cc113022a2982a3bc02b005e08caa3ac271150d1fa630f85050a0e185c3f48694a8e7141c28581a10305495692a8ab4a8df51bc572547194fe049c532546f84de2a12a01d4031d6551b6283850b28d706940c14a839506) (q (ReplayFast.packedGroup 6 0x2dca105c20b18e521de2c686e884173bfc1058e4890b304840998c8e8f6b47ac0ae8f5d0f69215632386c28bbb16ac16d85dd20123efc7eb4829873a39da413c2d7047e3cbc98946d39e5e1b4a40dc40127ed1f862e785f48f33173c7e247958b9e3f147df9312844f089c1dc467789fa1f82337c5ad0d6d14e62dc90de8a6f04bc0938ca08a3730940958bec892716b431d910888e334b48cd8c9487fb36246fb850f1bc509262e481fa844f0e0420c4185a1c619da0c0c1c304a5053e017802b0b4a166c119409989be139c42c4069804e008c8b58cbb17fa01a40a781851726089c0c085c11f1208846568d1f0492332c0eb8829104e02642878d1707523422124c0b9049106060118bfd22d6060468b83f1817611c20c0c1811a3e026443b41818302089c0c28b93029e01a40118bfd004e32ec0d285190a363424656839b1036075c8d18cca8303089c0c28b93004e32ec8b58f89044232b468f809911022154287818127f63422113c185172601a40138cbb22d617242e182211a3e089c1b381811a2e026442a422780d2170c2e4802317fa45ac9fd8d09044e345c05d83fc844f45ac0138cbb00d2170c1108d1f0b9206145c9809907362152110c1a506d646fa0c2c02317fa053c93c418186ce0d9468b839b1a11053e0118bfd004e32ec1128cff0432332c17c92bf19bd02461b293fa80d3008c5fe8027197645ac54b8a9500d2013405d8d17029e08841128227012233fc2d3928d213e347c393809912fa0ba4446414f80462ff403480bb1a2e02d45c980b91996012c0138cbb22d605fc0c2819f029e14dc65681fb1a3e075c4148099892617c46654069a2d6009c65d8a9700462ff43378069152a0fc4792406981320054009806900d614e40c083488cdf008c5fe8027197645ac54b8a9504422a2c1f480968a3b08641284493804e32ec0118bfd090708640d0941088e30d9c1fec3df08290f76217843b0c5d05a609f81690202042455c4169827e008418c86290c2e120c055849302d250b4559416987fa124c28e89a7027e027c01083190a0a141c13f816928e6050453f8ac515962d84560844b140649a4931416987fa09fc249851d134e120c050813f013e187c28386170d3251cc3ca847102d22a4c54c8a8715060f72238c61f0c2e1a643378ab482d351cc30f827f0c2e1a6428e89a70b1e05a42388b1b0dfa040c08286c888e314142838985130e25bc1d584708cdf141c5628acb16c20f76337898682d305a449f94730c3e09fc30b86990a3a269c28386fd1636261c4b78af308962a3c53983e307b91e56a39902b24a9147630f86290a3a11da249c49307fb120c056813f07fa2b0a249c09f00420c642cf858f09251cce3ca84808adf008418c92668a3b0d9c92f449386e610d41dc841a890704fc52283fd813e05021eec02b0c3e18a40828419160a0dcc23b84f28757008418c94630a562b421d3c65904b60a9213fc3750a3908de015805f1f8508be2838568804308bc21c8020836314142858b03234a418a0bbc0b923a50176966870c804308bc21e822f0a0a141c010837100ba0eac13f856c80bb0084284822f0a0a49641b8833300ba167c2c783b707fa1474249817715fe2b4c06e946d0362062c57241b186e2147457f850728da0344572925f150a009c7a981b115f905de068822f00420dc42828509066649642c7859f076e0e9c0bb805d0a3a124c1fe83950a0e497c1ee8f53046e120c17f8b128907141c7b48b68874f141428381890ad908de930823703ae2a040d88adc846f49847a283551522044c553811b24ee03e4537417780ba008411783710b1e141428483330b3e0edc28e849324b20ff42838a571492291c06e819302ee497c5208f53004a294c0d8c35500f505de01681772776293a0bbc05d045e0dc428e8a490176400c0d882ff14950086068822f00420db4282850906660eac2d0850b02ee022411b816d21124eec8d8423780ba028c283822f06da497c7a9848307ba49841d583fd046e297452b8a4114a6291c22581971f2908de11783ab07fa017405185050a120db419983950a0e142c96e871d0e22062456d41778a0e08bc010836d24be3d4c1d5805d0a0a142c11b927701f205dc7a0816c846f017411783ab06da141c92f8f53090608dc28283a702ee422483743a780ba02a400d8507045e0db492f8f5324c214142848333072a0eac285802b01760064028805303120e9a11bca3f148249dc11b4493815e02a452443a787ba0e9a241d46916aa0d8c5ac43dd81ba035454943a78e1a1c6c03b8a41046f044c521417787fa498453c8a7714ce28fc5308a7306c603740cb80a900f7112c7ca4021845e167c282858f0a1201ec010804927420cca03dc0210a0e00b4017803110ea29c45798a8310c2112c5934021804201ec117408f8052009c577407ba8ce01ea010c22f04fe05dc30f86170d3200840478b1b046d09fe027804700f505de282850b02d5008602e817709062d6c117827f14f229dc5358a67033a19bc00e802107ba29bc07c8a62804300a401083a714e50f768c6844301a651e213fc05d02ee120c5ad802304fe124c2b78aa9155a2a740ce801d1ff61e641ee456f96b60174241817704fe124c01180f901ee2ce41fe819d1ff61e641ee8b2e8927008c5888b1516322a7c56a819701ee) (ReplayFast.packedGroup 6 0x2f9c6128be907322f92612c39b073a3c12606d2b302812f9e7818be7073e3c5a605d217078e0f0c6334bc98de218fc5ddc4cf02061b125c9c35906452a0e5418e6896e71a940df85d3261e49aa385c1bb20d61c2c0ed47a5837e1e92108c17309c60cdc1084b7186da106a5b4c31700312d9e071879d1eba45047984b639f8e3eea1d3c0e3074d2d6e06294208eab070c2efc5050b86169a108c08d0bbe404410887550b12504a5abc02b20712d560a5816696a7186c31684408e2f167c2cb83f88af70d8c06e8f9480131c5c2bd800896a30dd420c4537822a14da5a7cc031a4e046c63b4b4d8bd650625a5c01304bd060e0a881828697032c84181130236302a189c31315a60d2a5a4c4c11f3e164c961496d8cb2195432b896c962709645894b4186be121a59fcc13191a049c6924b039606280426c8a18964f00a43894b1b8a8e2702589c25712a92b6e2f18ada96233d2c9aa4b0f805e06940284b0d829a05b23dac2590f692c2e49484d712392c0e26f93a491db23b420188e4916f100c45b4af385ca2bca57fc66528352bf64d2894b9296263257bcd4b1aea17c46be4af393060b7c4d54aef8b2a1634a3b4aed803e007400d8bba95cb16dc86e4adb8cc615749af44e1a09a138256acddd0a1e3742569c01704bd2b46643811b1819156e287835d0ab52b3631d911a958b054c2d34ac381a63482560c25905392ac635786fc955f18bc220831900412ab68a58d4c8fbf0b5412b86a3083e033c3ef875123051e962e987a4872f173c0dd823f05a24a4454991b90fa20e5a554c7f70d6d2a9e32b8968953f122c24e4a9d835a06a40fb4a9b81b20d5496b4a978b5e1ee41cb858a952b1414320862e951b170c546452d8cb2199424590910842261413d854504ee032c29648bd86e622f24fec60f053d17562ea89fc952706ec2e7823f277e4c6a548c065010d1d3631e815d0e9a099483982fd275e1d2205ac02b016a4b221c1c383062d2a3e3308696904b006c00e823f03b120660d48290902b3f6c7bf47bba7de147a28bc01d102a209440c863d04b21eec28b4a358376096400d801d146a0b443af875d0e7a1d2c0ef82690bfa3fd228bc01d003e18f428b4a8b89da431a542c0ab031a4144a3f407b81b201ea414ca8510523a041cd8e7890530e7c4144a8597922f1c1cc8bc295072f740eb8e2095031aa49ce4a7b84624a7253bc74719c91b0e94086c294eb0dcc8144a71a12a04cc0908ca4854b195c1524a6f8c5a47b2535c01d207d29a632993f2879b100c1e64a678d5a44ba188c59b062129962748fa6929f175c8d6464d8c6a19321c6c38d129d10a621491b2942b13b450a48e78b9e239a034c02500d1298e2e08f3c94c3195c8814a578c7a4f62304c6370c11076e2d881da8c9b19348d54a4b8c6a4c1a446c2d726151f9600f92ac874316bc1d0457d86ee06bc82243238736000c38e80770002001444642eb85d6377c701813918510bae1758efd024231c2175c12502463192160c7051e920964191857d0539026643c809910fe0b04018802b07ee13d41c583f90bc6147c2c382eb10c220bc43a87e510121c145258ce510f5292e9618a4181f23caa175c099058200c401583f709ea0e2c1fc85e310ea180c04c887f058200c401583f709ea0e2c28f8861105e1f94175880b0ea6458442049c58c7e3eda3f7c63f0d911f8e08a8bfa8dab044c68e42c19496026443f884f10f23d44435802b0062161c1fb84d30b9e0b042f5851f029e0b243f188750caa1b543f7842110f6290437d89c48fc719ac9b742c19ea221ac006800f105e0b0443a85e327c10b0617585af0b9e0df435084ff0fc620343f792bb0b1621ec42681b70582208a529c2c3247d292e04c803100560e041fc85e30b0e0ec418c851f10fe0fdc2698879105e21d417587e3101a416c0228047009210847f48a412086477424e4a47806200b4332848b1f791b36022800d058a021a2c3c58d0b260fe204cc09910fd03f609081331935026604c885b01fa13e42138a41093a1934366880b10121ec4382858708fa3ccc41d4587884e290424e8031005a11dc31188410b0e213476193c7107621ec7a38822948300c4016848b0cca11da045c37b080a022c1e8469d971a0e7468240fd89ce290407e8a49148d03f6273802b005a294c6348bfd02263034863884f073a2dfc07e8c58813313dc43f809910d6216c1bf8a49148e292c7ef880b10121ec47e6869d14a700c4016811b1a220f1468b469d90d600c4017802b005a30bc5fe8113093e1804303841f10c211cc34e847d093a453c4204a4b805600b4090811d17f929260228140948f00c40158df5184a0f146f64a41806200ac63641f583ce07d451fc3f307d6169a3edca0902811e1e3c387da941f0ee41db836d141b02ec20c40978172439c04b838103c1017600d805c940f0c2c1a8832094070d6400f80b101b61c324eac01b01421c0a4dec3731e41269e1ac83611e01261ea0a82251ebd0f361bd85d10799261633286431e1925d60dd939692d725ac6ef82f91b7925ae17f940e92bf188c316847b27ca00624a7c1cf012601c24a5c4031321251e31f85450a8e1a4c33189a292770734115490183ee07f40a5816a91df1e747ae8f62919f01447b081af0d2922f606385331ec21a52446c01f07360d6487748818236))) (q (q (ReplayFast.packedGroup 6 0x2e1a25cc3590162009406a832325b6010c5e987ad0f1a12e23b9c40107663ab45e68eab073a1a7658d89be836310041d980b11962036c0d88b7f01b602c42008d0719662e34685869d19ce009c1b0805d01f231fa0d8c0db15da10041d99357016232c401281b106b20c8c50180430ee61e3425c811316fa2e720d8c401076606c43c9817705f63bd20d8c1b101f205dc17d8eca8363009406d80b1022635bc69e8b9b06c20e747a289bf02ba243a053cf01031203dc08480a719a2035474681b11d21029e780818901b6029c6738cef03630d640588399000606c2053c0db1e0206240588025014e007c1ac87110362044c6ad41b186b20e648e7415b80be1aa456a8cb1080206c41d9875717062e440ad87f519a92e4670a81971d81056e1cc890f137e15540ad8e16970706540ce8caf023630aa3abc401076632c43ab8b8319c22e1c66a81ed994e07b466e4b8395da02c4200802501aa1fd41ac832300862ee45e98bd50ef2143c83683248feb046c621475795da10041d980b11962036c3fa875716ff0d641918b9517062e442878399137d1d5e5fb8b8d1a16341c01187568feb036c05887f506b20c8c5bcc11f023a046c5bc86df16fd220608988808feb1fd407c82fb28aa3b2a3facbe10f27044c6b644b986b202c41cc84b908161f944df89b71382174432d87930fe92f8601280db0162044c6b78c0917361d5e617871d25c106c602f86a915aa03dc05f81ef1e621d5c0c481b11f4a0144317933f1743003c12f475783de51440f7875717c2045463d4757804a029c501872f26620d641cc832505f6515483e40a78226356202fc6a915aa32c420080a701723164798805f07661d5c6db8ba51b7636046d981ed873a07b23abccb10eae2cfe06b828b167d1d5e576840107663e046588ba1182a1d5c5c08323192d2e865cf8d87015a0c8a3abc02508020ecc7c08c150eae1c3c02187110e6a1de438e8ba11b8203e460d4ba186460e645d08325176a151c8e14c1b97564b3c6974c15815a10245da8bab03db143c4df405f817204246d78c931b06017c2008f811b9a36446e48dc104de05142878399238a1dc419240a78d522b54053855903da2ec60ca819d1b192b565d481a7278a4b520f6c7a919621564147828b03d91ea60128d648ab310047c08db7174a36ec7928d811b660e7438e850f21e10a3e576840116f63e0402187110ef21c746fe8757051e15641918b9e8eaf2ec41918de48ab33ccc147cbab25c2307a0f6caed08022dec7c086a9167e07b401280d7182a1c3c38881a10eae1ea438e925d051e37f4317826d030605442948f8f0ab22b546c241ed88020ecc6db8ba51b7636040f68db2982b035c38787571e5e3b0c1918d94967f10041d98c9f1702328c6468c9703db0e742878910814f03dc05f81ed03de31647988c931b5e30542008f8101ae306c0538b3f003a010c6e68dc91b821de4799c50f07320c92798c02f03420142797cb81174a3b0c5d04f259b6e2e949708c189bfb37f461392e117693106620811d17e131660c48f6718b107be0f7824b1e4e0b1c2f481a1039a0bb41194f179746044c5c24f0d9e1a350c0998c769e1b04b40938cc29e0b43c438e4f039b5a30f408d8cce98cb36b40898cce94e329c46328ddf0236340a71bc39b25a20c8c38e855521e135960118bec9907320c08e8d6498cf02c46d58a1f943e12725c5c11b02422e2c6694c5998ce316251cce370dbe2d3a2abc0d70645153e2ab85550a9e28e2780c02b20a93a0e04f8b7b0056014273bce8306ba39da77ec19d140505d60a2817497fb2fa45fe8121023a2faa761c26f051d101e204840713693a0674080a901622f1a740cba3015a36925bbcfdb1ebd02865bb8c1701422e8a5bdcb7b1d863a02739ce7318413b0e05680a716e93a065d780a118412dee05480b101462dea004c357001139e669d8c29024e3292739c0fd1ba939c608d811f1871396672b82fb1ce11136635811b1a350ce62268338969f14dc5a74a1f8a96287a724cc17191e04d46d44b778152028c5bb4e3797d22d3a2fdc2d1276917e62fd85750bf138c672c8dad05f639ca716c371061a02442ae8348844f089c20d4e218b22168c1db4deda10218e482b4dd185e225aa6cccd751bf2044c68d4d8f839e429c11648ed91da238a6bec571242601426a6c68b0df92a462e58a909a6f02bc0598df69a5b075c03e4763883e1d8a692c0a501562dd203dc02500f5344611f88be98e7348c08d8c729a13048c08d8d1e99ef505437e4813847e08ec4094cbb8a1e075c45f4cad90e6151c43a4ca9847e3d12650c0c10835325637e86fb25ce40d25b8c0c516e1321e26786fc8b87170c320852096172c2c49c4c7186d2118424746f78dbe1bda636c58f0b3e0ed260ac02700463052634cc6918da066c0c68e3698db31a471681911cad31a60c7819d033238c2633c191033a363a62ccd99031e36ea5c5c023171633dc6808cf900aa0674968871b1405119e23380d2985f06749be4be182122fca5bec11d02362f840bb8b7c984b395475c85f11d890a1e143827701b219d20c2c633051a061494a476386fa1d8a5fecc7d1a5a046c6034be997d204b408b812917d92fa6238811502262fd229bc51b0a6e044c08c8bfc8a372fa429b851a97d3300463a81351a6d2f9e961942a97cb) (ReplayFast.packedGroup 6 0x4a7405d8b75024e2e5c07c8ba6814b2eac64b8de91b66009406b85f11bc64a7420880bb077a307c03a8def07b64d146f3407580aa006c38882630e3a08e403a40a3813e02bc05980a501562dd45d58b81175e4a7420c8395077a0f8c1ef8bb306722eb2000c43900be00f433d868f091a122c3458643085e10d43909037030e1e4c1d99037072a190c35481e503660004100835d199a1dcc07c80a28ee7044c6a44201998a397407c81131a89000635481b301b60f6400f80030fca1c7400090ef000a080403b80f917810006012800100ee2e12100c309000a01dc5e2820114710f66662802513aa03e472e41b39746368c6478dab1566009406b835d003a18bc7a28d7f03aa2c320c3c3b30d52027c0b480a10832089c3178b5707b20f941f183df0b924e3c58681b302a2261c0c34721886a10e402f803d0d1e123434586430e421dcc3c9cbbf1b3a393c65f8e571ca6006c01280d506ba4a4c3c9870c8ee7123401e805f0e4210d421c868f0d16190c0f283e908224a7405d8a03147203e456a877307b639741ae8d0918752b5606d8ad5170a33246628bef00364a4c011870c95ab036c0128e5d003e1c345e09293023630da501cba31b46323c6d58da70f52305c00d80d706ba280a1f4c82913a2036c1f48ad3152203e472e801f000643bc38e800500ee2f02569c3e9004a00045c28cc7199a38dc66243e987d239da548c0db1052275400f800321de1c740028a9100ee2f1a548c0db06463c5c5cc49d5978601746a249d19746368c6478f810aae36923c9c1970f251eb638e91ca8f27062470447738ee639f41a88e7e8ee70d741ab8e748e43027c20d8e8083cb06240f9405f807a19ec347848d0d16190c354842f0872042402f8e4b03ca3a3c6509037010a3a341d2d27b047e18bc45f8e95161a143c707405f8c861a2c246868f0cf600f421784390212017c17f83a48a9b2c340b684b98a1618ba1d2c6430d161234347867b007a10bc21c80f702120e9402f4189831248cc63443e986b20d8473e43a59a82044c66041f3832a0674706405f9f1636bc3548d9f00be3714060841b072a40dc042808103e642245868fc30c5d07ce6e68dc10486360c1ae801f0a1e324c192802501ae43b20f2c5f11d2905d66ce85f11b75050e17f8e6081474d74733405f8be24d7201ec6f10cf61a3c246868b0c861aa402f8175014600f40f9842f087210d40a181111d1e26f40638419044e3cc42f38a230b1e16542e4862f03ca092a0a1c0f90626031c79881428627336475d8ea91c262f4475b8d53004a03541ae819701520e7c02e41f38c86123433d868f085e04241d28e8e81471aa421c842f15a900f621a817500be1bc433d848d09161a2c32186a9085e10e401e80a3137a031c20c82271e62179c511858f0b2a1724317824b028604440f2c14505da1dcc8b44145969603b20a1c0c70971028e5768cb101b6028c6558e27177a3894714802501520d740ce92930e19028e1d986a90146068492e862f0286054401780f9028a0afc12f414584960b1c2e58feb1fda3ca47ed84f28147028c0a1cee3032a036c67580251dc22f6476b80a903c9028e0ca83b301b603e40a181d5057e028c68a8d051a322e3c65b835d073e02a40138f4481474d5c05181131ae5028e06d80a3048e05120f2c39f0039028e17d86a905de0c4c051414583aa1aa4101824500a23a0c007854d15e241c20a1c0db04960b1c2e58feb23260bb43158fed1f06050c68c8b8f196e33e468680a9028a09ac944414385f63be4051c0db1c7e2f7c77b826f028a02a4944403d8d1610e4658842f02ea017c378867b091a122c32180f702120e9470e80bf1e6200f467580bf1e624d5c7718b2b03e6079405f8f310d5218bc05186a90286046c62a4143a4160fa471d8edb04de2c8a051c0bf048a4cfc5d08050807b4d5c05f86a9049617a499f8ceb16563b8c3178a91072a00940ca80db007a3b5c00ec01d0a1e0d74928403d807a028c62a821b0626097c0a187210a1e0c943bb87351c763b6c8e38ecc8e430bec77943ad95a60cca0bac43500be1bc433d868f091a1a2c32186a9075a10bc21c8ad50e422ec40ba47219b6a031c7988daf097303e43c9417580be0eb424681751936031c79887ad192505d621c86a90c861a2c33d842f15aa2bb465886f1091a009406b8b1b26ae1eb408881751b122e7c6c68d87137a031c20c822706ba0ef42f385c90496080c13184b91825098e4ea8721238105d613189bd018e089c1ca85c90496080c6e08dcd0a1e0d7419287770e6a05d46c847ad8d52190c345867b085e10e456a8cb10de2123407c89d10f5a362258dc02f03423c0453a8e83184237cc6f18f81175e280e38880550e3a4ad24e8d35704c61eb6063879284c7098c6fb4793937a106411385e70b2a172412582c71fd60bb43b9c3e30465098e6f98de31f022ebc1d98d970a1e0e7c1928911139627443bb82630b9a1cb47e08b88897305dc3919414861b024418690bc875b19ec2468643085e04246e283a5817e26f420c8085074a02041d685e704963c9c02381ed9f8606c6354862f1fda056ea0e85a680bf10d402f40a78052009c65a405f88021bc433d868f091a122c34586430cda1aa4217843915aa32c402f815b01723c04798818926ae029c1d98aed03621dcc25c8ce103da)) (q (ReplayFast.packedGroup 6 0xe961918201074a14ba0f2c31900420c3c88640a5814a153c0f28e56864711ec397406180c20d641918bd50be220a456983d9003a0c8c5db452f9c9e0c8c5df41e5814a079223dc0d501b632fc2f88ce0874b08045698a90857b1aa4176824b057e04447a089d08007035c1cf8002851f1ea42ac8b3f051d08060578e8081673a0405980ab175d056e0008c87057a056c1a18001040203e41d2925284030af40ad834300021c9c2b4805f08fa261ca04872108720ecc0d980f9206a32542c685950c460ad423d822b02e2287c24e82010b9a14bc45f897923de2682100c8c1047e39620d9cf8113aa06cc2f88de3175e326c055820086870004643872700be000421c834306e6494c33492cb25421bbc84f84110b1a0ee21a1c05f0872000439385690766261ca0487210686280a390c24b0bd21bbc33483938462407424743438ad2287c4c4415b857a017c00086a90db2261c3238a3902b60ddc2b9856903d2012c0d781a50a0e441421093eb06863dac20c87210d52017c36c8a39099e1b7408893a708721aec1d9839321ae04421c9c6a91b1e097c1c98ac49473133c32382c3206a04442c7842f13a30ac4317415b8d521b6421789870c8e056c07c90350b1e18bc390c56b028911ee9c983b31052243c4c692fd093906ce7c58e8113a236720adc00100be1b644c38647099e10bc21c81110d7607cc36e86a90366494c4d3847b254202ec83790a102b618ba0f9d357246a3daa0d9c05f0872261c26783b300020af4a0487211406018c0d981f30be226264c481130232347a4c4cc89023e35e20f9c98903e60fa2501c9d5268e17c46988df50256326a4eacf811b5637a45da8ca31a6e0802390c24b0436085c9ab851b0a6e287c39049a786e6089a4c3c0010df90af6324800108720af429348b39b721fd68b2849c8f5b0da485b435386a6269a3c9c11d19b114865c88195033a38aa131c5210a4a098c2c3427184da09c471a42398bde252c4768239116e22cc9e588988ee70ce41a4476f8ad22ec42a78dba8e5f035406d8cd8867314249b5405f81ee017a184cbfd0611017e00086fd28120ce4397805f0dbe2ff2397c0010dfa5024397833986720c6a397c05f0dbe0c2202fc0010526017a390cd09181d1c7690486fc80bf017c00086fd0673191c0849124830f013c247405f8002017ca24831a80c70ce408981191a2d01860c38e4e80bf0004031804d009e1bf4a048f27010e018402f47119812046c63f447182462faa0a1c1431d1d0f2e0a8801880c703dc031405f80be146a1dec5710ad206ac9c543a58cd23252031c51b00c6017a18fc1431d520e94728406380020c7ca24806281fb2fe407e8cf880c73c9c1259349034217a40318232863f0004a24831e867335c408f8c80814f0094053432587963ac218fc6d90dba02fc94e8f272692488c0d781a1002a4d5c1a492a1091d017e02f8b4e861311c45f48c01026631d20d9c0b318cd06260f0824a81470abca0e407d98ee0464665407599be046463c405f85fe36e202ad23f1a9900f691f86fc800b1aa436c82a70c5d0006321868b09161234347867b0de200f402f84390002028c0528055099a001417f807d00ea0d7467082fd1d461b7c08f8ec480eb0ecc81b83950d5206240d98ce1150e001c653842f00ea18ba0d9c02501aa32a20c4c01f170e2f5401280d5003a43bc3f28bb9061206cc5e7407da06e13341ca8ead179a335403e83570aa60624753407d81aa009402e8d5101f23a32002c3b3206e0e5405186a9000a36cc55a8ba51b7610bc31780071b0201d658680350b92012c113400786ba143c7828d2c800b40dc1ca80a30d5201d40028def06ba3e1c65183b90b920be49ae8007058e3db4154812b1a7100160028a7f170210bc317831f0ede1c7403e8d2d03aa2c34646431f99460c9418f850f06120c2c6468c9903673e44971400380061eb40d94005803e009406b87e521de000c3868309000a1c743978077064a2ed45d6850f25c63e445cf4075872a325c6f480751bde154c0c4cf8707721724688407581ae00946548baa80ab190c345868f007a10e400080a5091a017c051807500a902960cd81930332062470b40758d1e1a2c03a80a506b20d7419c929d01760bfc670811b18990ce617f8eba84c74b5400b814925c5029605282ff19a90296131929d01760bfc3fa4075814a0ce4388929d082202ec1de872105fe2fc4011813d00e91c8617f8b868e230bfc67085f119b10ce601280d506724a7420880bb077a2de40d9807505fe10d4624433981aa009419c81b306460bfc21a8eb686730bfc5e885f117a90296052833919aa342c06d85f11a0a4a7420880bb077a2fdc01180748673009406a8263253a104405d83bd00ea0bfc621426385fe3aa40c3c5f11d59029617f8bcc80ab123402f84390002028c01e868f0d163e2c05280551f0237bc1ae841107e20f6c6518c27026a380202ac68b0d1e017c21c8001091a028c01e8f8b014a19ec32186a9030e080453f8ca30be2326c94e804b01762fb402a842f086a18bc64f839f256a1c743b783250a1a143c01a8c8c84033e2c10080d702ea36d494e80bb183236e409986df1b61080601283230366080494e841101760ef403a84351845080621a8df28367007c388871d073e4ad400290ee830f2ed45c085f1175e) (ReplayFast.packedGroup 6 0x1c468428711022a044c5fb46cd8c7e02fc36688ce940739e44e58c110236322a4f2c5070a0a499455249d59cf20bfca2149d18356443a4e5c11502262ffa4d3cc3d199e049c6a543bb877637ea3f1c2a7058d085e10b83e90fd200ac05c8f608dab163c2d08aa524b207ea297cc651a950eee36a8d76842f078c0f585a7226e0f9c177903b048a085c1dd8694869714bc1a587e321052626028856d001e097c54a49878ac60142460cf6f1b591fe608e812117e51ea61f782190a851dbe03383e900d91d5e64f813318450ff61fe8d6902263402397cdd5193604a469847279b4204a4693472187023fa21c3c38700e11c760128d0e8e2f39946cf811f19810ec62c7859f07610be617c8d9e8ab3163c2cf83b88aaf3f1c80583128a9f085c128452f8696321203ec07d023e044c6a344b9934e0eca24cc1f11f3111ee0d78f00885b0bfc5e54407993e37640948d3487fb045c08e8c8887d3495c38b4369870247fa0a1c1431b89060e0d0818286a7163c2d081fe869b279420189be8647163c2d081fc863f164c8a643178b1a4f3a147c5510a96272a131c369069905fe0f39138815717241db407980d6027202fc1bb24dd01560d79316800f052c0b6400180f2122c64380790cd212242458421063e0c5c000843b0872040407780550dbe1b7402f92a1028240ac37e804b018a02dc91f9209206a15cc2c9859507f601c40bf91d5267e489c055800682ff0504025857308761aa40f987728157287c476823b1ccd015603c848b063e02ac02a817e8157000418f8079091619a421d80ef259610e421086a9028240ac37e902d009602dc91f9209206a0adc0279237064602aa0bfc06126a505be95b80ec816719248e84079800202cc0b7935707fa0504025848d063e1aa421780ef00f20544131933f02fd098e059816f26ae1aa41fe848d085e48d403c416f886a00041fe8141017a02dc062804b205619ec246864307d202cc18f831708720a3c13180ef02de001c1a985f119e6316c0938d5e86a73504619812719810a3e0a080c5017a02dc022804b20561aa421780ef288e18bc8878183051e4cfc7ff84f3000e0ecc476823b06a50a3e0a0804b221e031405e80b72056097c0a98407051e001a203c5e904590a3e0a080c520560bbc14743fda28600021f4c00101660c7c354843b085e10e408093f91e82512433d8141205618bc025803503ed0f664878929123a241c49b84d9096e12621dec43906250a3e082843902020ecc14741f3885e07ca1d2c59326d90d4e7328d41025e30ca1a1c42d08f50c8e24e93c115fa4e24476431f82060002055c101000f2f647718e1d1dae3b8473080ab000d0c5e94583170916034a18bc001028231c411891df21fd0c4e00c824f062d0a3e57e88ed04764d62059c68b2209029696a864902d500060688000800716b490784368003000400180a503520a62052c00300021aa405286d70db610e421d842f0f5a1bf4a04922f0a9a150c05941a39752069c0f5910f0c5d029605280030002068c1a180f90dfa3254a048669030e05ba100c1eb0495068e21c800300020294393815b21aa1bf20adc3771ff102ce86a837707790296001843b085e000421c805f8db21aa402f94490a99017e36c86a90a0a18bc0a686fd281216fc98a404fa5aa00d425c403d8346060a001c0010526000a005c2010165000e0ad80010016000c38e83128007002c0ad86db0dae1b7c02f80010d5210ec2178439086a04443d68003007a018402786fd206a163c2c985950c5e0c5c052802b00ce006412e815107b208ac11890e6814b4e3c05281f70dae1aa43ab831e809f1eb4030804f09de434c36d86d70dbe1aa437e9409206a092c2c785950c5e4e3c11981a11e6a0a3c74782fb1d990a3e277938f0766287c4a58b8b059e318a027c231091e013c37e940904a5027e08e811b18bd000e02f815b0dae10ec2178439086a002c088809f00021eb41d986df1bc2000c01e8061271e1dbc2038a2309de123c024828f00ce50941f5922916d100f60058435000200f2001cde31be62ebc6da8c9b000636d40ca8d88813f1aa404f8b7b064650cc8684323813e05a45bd862f0056019c942942504ba4a1c5b4431394f613bc20841b3836637846f58de31be62ebc6da8c9b06160e7c0cc80d721dd0a8e15181170226330a151cd43023a31da0f6d3c1129623b412c85d3037e17d49ed82a2836700a40128d0c82b313cc94392c28017056c36f805f00021bf432384cf0d7610e4293806100160dcc11380f901760c22030c3770f5a07a2005c05f0016056c00086fd0d7610e426783b303660804323852701f21eb49c780a500c20c4c17f83e880c31bf4323938f014a0c8c10084cf06a60e9417f80608017056c00086fd0d76191c02f86d70db60b0c21c8527281210bc07c8393091213bc0d88ce902b2002a0d8cabd0ff105663d6938f0496149c36d86d70dbe287c18491a702b22d1417d8b1882b31aa431781b116961694991400b8872133c1d994090f5a4e3c12586470a4e1dbc7c0842f01f2002c147840700560fac1c681ec80170ecc5768df3175e362464d8de307fa34c46f5839f004a22fc02b80c90616281c48881590015101e2038a1f1bd22ed465185571b7511ee19c833287b313ac0764007873e001a0adc0010526056a052c5690149))))) (q (q (q (ReplayFast.packedGroup 6 0x98c3548439087610bc05f862f0822068c2a28111054e018c293807c80c7018c0d9452795fa4f0447685ef1fb9103e0308001219a433c2ce858d0d5219842cb810303fa447c21c843b085e02fc317841104aa103c29389cb111d103e21d80010cc2103c0a0452581f23842254c377201d0e4e29a8392891f302c7849216886707cc6dc82ff07273294701813518510af60bb821b23520bbc9529196845b08b41c9423987b2430c7d1422da7f2233a0facec921563a220f9c1f31c91028621980a083e739c498c8cca830f104411c414b8232045463740a58a3614dc04acc8b023e35ea03ec07d268d018603080f7012a018407d87e30d5200040308661012a03ec21c843b085e156405f862f0dd20ac405284ed0289029604a843900c203ec00080f9076603bc2469243057a018407d809508720ecc24692430e46198400080bf0dd202d41dc85950d5210ec2ac842f0c5e0ac491a822d0b922af488785c10b5203e4077889f2516134c0f982c9150622fc052854718e63db2052c9a3113a224c3e388d0812b22a453d8061000210ec21780a509da08c43d6818700ce50940a58094830f13b42f386a907d2161c1fc876f0b4a03b407c87f30dc622aa052c8a900c2029411890d0829703e48a240a5915201849458001091e441487e80ef014a141446740a580c222a4077848f21fa441421d8439251600040c386e3014a052a0c3c061115213cc077848f21fa10bc254908f220a07d421d84392516000435488b10297149446740a5915213cc24790fd085e0184254908f220a07d40c3843914f64a2c00086a911621b847b280a501de039c0a593230e562202458c42f087618bc0a6923c91571aa437289e49153198403080010d5210ec2178a0724ee18bc45485e709da1ba415894249153018450380f900024bac86890d300960a44708489f81f603e4366488f97ca2a0c45588a9113e22c4108888e940f018400080f9251603bc2b3d4531b9d149e2b3910f0a4d279631782b12851272e0d58034934f2a74148498996aa169a467c8c1143e31ca460ca1f1c0922064608c731e0617c4226472191e223ac25b88e28dd70ab41634239889a08e4781421185ce0842226c44d1bf1103e025908c863b0ddc2b881ab25bd02d61c2914881470e0428f40618146494c00080b5099a103c041814101a602140518393200213cc39080610345028e05a900100021984375848d0c86103c04184f30bce1aa40a0888107c610bc06986d5063a028c31748818cc202d420780830002050480086eb010a42cc4409279043641fc06981a30d220b1c7084881816a103c04180010282034c501440f816a133420787e3a4a610e41d9440f816a133480084f3000242cc35486610c861bac21c842f07660da42ac862f081e05043f181108dab51c453e4433815e3492055c5c9015610cc1da43bb8b9207f215ec6911c21056621c8109076502fe2c693ec816b10d405a40bd84fa4aba05ac159017a034c05a910514f600040bf8187046200040d19273077502f68a180b5891a190c0ac80bd022210bc33080010d5202d405f86d5119e41fc02392131312423205ac0d31942280c0d180b51c2102f60008661057a1b9481580bc8e23213c43d84b710d502f600086610c861aa496081410096031405e89e501a610e4217862f0e2241fc39dd23504be054c116471197ca269c11d88e28dab02fc7d28047119d1b3631f86c488df31ac6ba81271a350f6610d8fa28777515473c41a391822bdc0898d990a5e17c4691417f8d9a34ec65281291bbd0566000817f0346123c118810321fa44140698435087610e41c9846f02b24c841ec83ba82b305641ddc3bb1cf10ff61fe8ddd194604a469d417f8002068c53d9105086a2bdc24790fd030e2794217843b046210e435480d30daa056494385e7020605fc46046d581a600040d18a7b220a2bdc08189cb11811b363668d6b023a322a366c11721ed0f662f3818704621aa41c9927303e21bac30f83d683eb0124247417f83ea044c371862f02fe32c450f8d2287af0fac8db41f583ea23021ddca1f21490af637486eb0b364b0a0facaf705460ff408b85f11df5068e21c80010cc204340fa86a90c8612342178f2103462f2499690eb0d9a16342c785c70dd218bc12582c901a60a9c10d82178e220d2c73c83d907320e7c4408b8e834710bc24686430872198408686a90346085c27692c320261f642c9859b0a4e1ba4153903b246a1a54188905e842f0424081848d1e4210bc32184390cc2043435484f30dd6179c15e82c703e2085a0fac66100021aa40fa837325f24a74208804b0c8610bc2f383d707b60eec99690eb0b1e18bc16192b3246a4fc483043bb8cc2000420893210dd610bc21c85e70c864a74022804b0d524eec31782a725661a540bf923527e244dc163417f82fe443a0fac43901a619842698001140e4c8437582c9020604245f283bb03ea43aca0482c307b3243c4df88af25fe26320fac00108721984503932102122f94081842f0c86034c4878a03005607d42828aa50daa3f0c9548545115e0e3439d88e283eb4c8437582c90d5218bc12a82a714060b1c0fa83d9226e2d94954863d17ca26344e389b901c64402503c661000213cc5f38b492026166c3ec86e902120a9c95c83a5058d06ce00588c11b4a2ebc348801b0365) (q (ReplayFast.packedGroup 6 0x16340ac83fb0072122c3b78647099e1b042c9858d058a43ac85982c302b2040c07c810908724b0c059845d08b613dc37482c9042d02ce07c803909161dbc8598071058a092c8628456815721f44248821146a20da01cc071205602ac0a592cb0df202cc22d8459091207bc01580b907e60fac7808f31034e062410a809308660b1c35681f5055a055401c831283eb00ac0e883bc83df02ac059845d02964b2c37c8071205629c20c4c0b900561cac1258573093102ce055814b25961be4038902b02b21224175802b01723c0479881a70166019c1ea821508660b1c15681551eb207d2059c071091240ac96586f905d63c040d3847b22f600ac24580b3012610cc16387d703a23d6453740b384960afc0598188829701c481580ab02b2052c22e84ef0df214dc10d8489140603fc04c8462829701c481580ab02b2122c37e90b90a6e086c1fb8461014902ae24586fd00e202ac22d814b00560f6480b90d3043e1ba400984f703db130c1c9414b80e202ac22e848b01f240ac37e8a028157122c37e848902b201c411a902b069210a48628ff1223e07bc100824b0b3612a415f80ab01662d944608a1f029607b478d4349805602e480b90d31f4611ec798801508664e6c1a482c714de1f5a231c2a90971115e038848b200e056408692bd153e278478c82ab1d8d10a6038902b09161bf417584290a6d087e10f8fa28853086c1f2c0d101490f7e2e68964842717a40e68183046506ce30d9166831323cc50f8efe82b301c41b992431e420e040ac85c503124b2c32390b509161bea0c4c6a708c6084c10e85a682b340b403883732486115c96586f9031206cc0ac8a70836701c41b992431e4240b422b92cb0df206241c080c70a3600ac1ef83e50fe6153c2f784a9206e10a49508f310366187431192f3093216541258155012600622f7c6651179153e3358fd5245a147228dd2cb0df229c222bc45700021be222bc07106e6490c79080c70a9e3f540c4902d091612a481b88cf043641641f292a525e1062603883731e42490c1c0845d08c2115c35385c5058a092c0c48f5e88c70b14125445780e20dcc921846108ba118c22b8f210702146c1258f5f0bde0b1c53786ed0fad17be30a861b07b9146e816807106e6490c22e851b25961be401680c703e2078c2b9929f05d515ce7b08acf168e2c7228dc46108ba01c41b98f2124860e0428d824b0ae61aa485c86dd093115ce28d853784960afc17a451b84363d7a25cc2c708660bd2238cf0d115110ee05d929c83eb3f6c8f141a58a6e146c568811f08e101c621a80710f5a122c0c2ca51202905661f187c680e30344081815900e2122c0d281f5021215143d680f903090aae14693c0830b11f421c8be51b3214bc2f7849d138e061448741f580e207d20d2c07109161eb487581f506ee15cc2b481a50cd63d0c2c6854308b203e404a41f58f5a03e40d1415982b201c624587ad205a01c494e804b01760a6478180f913a901c61b9848b0212108421c843b0b2201c44f285c11e9a12e41dc931f008a3f1c33593c480e3042421c8591087603e444087ad00e20da4163809508b6114c15389ce80e3122c1b99037087610e421080f9021222043d68419157a1f1c0228a0903ea287c2c880bf0cd614f4027862f0a7609b40a882c726563f1c155807093cb15a48bc8abd034a3f524e7c30907c60f7c95049cb815a2e4a4b5c5cf14ed24f6266940c8a6b14d496943cb8c8e0f2a2a7c1a10a9d14de0708536874f0b841d348ed8b6637b22cbc0dd16810e5e2d783968317062c8e143e987d2165a468c1a902cd2336322914680bb02a402e46b98c761ae2458c6ad119922ae4f6840313911e4e3c98e9c915330d45f781291805227e6c081d7174922766cd8cbd023630c242cd3ad10b22fbc08e8c1691270b9444943fb8b0e11641fd488f911e39ba449cb11053d223e9a88da08e3b42cc162831a8b4700a438e45918b22168c1dc488189161dbc85947f38c264e8a3f1c96b1c611f1e05d921c8b2f167c2cb83fa8f5b122c3b7c0010df51bb6356916284db17241d283b884d709b41358cb8851f13d427c838b258508c614782308dc33ecc7df87e08a4f41b41ce839f1d5114962c68595045505d60ba8db48867091c1228050882b036c06a8cdc879748248d7831a87273f2c961431d805e05442ab42bd933612dc4d4423980624a9c1a083ca845b475c2fb40638b5616c445f406180020184031823901f23ee4116861f0c46179c37680d3063a0af41c9440f8176439a18ec22d00c200040318ff30526149411cc061000208b406980958472025408981191a4108e669d8ca50256380a118c93d139d08b6031806100023fcc8a1406381a6018a0d9c1a7211229d2031c1b308720004030911f00c608c42548239045908c6031823124a6018c0008061223e0c7420a840f237a034c44044158202103e21a80630fc608c6000806100c606cc069823106e6061c20a8a09086508c600080630366441406982310346434444041b380c6450a0c3c37325ed018e000806100c640ac0698239014b029407c856680c7000403180d3020246f407b8a0280c710d4031800100c2034c20790cd0b3a163435485970cc203e40fe915b219e424c9968439087610bc05f862f0562061a031c0610002433420780d30b2e433c8ad8661223e) (ReplayFast.packedGroup 6 0x1eee0d592648f5717ac3dd47278092011420d442d885a2e9a2a4c49d10e6152443a4469a8ba297c45f44658092011c7d040d788ca2ad406b8a7e88cb035406d8a86863f0f8c2084129862e07dc18f8fa902d501e62d38a3f00f1045e08b8129023a34a208bcc91022e31e2151c2a30e4e323a155c2ab08ca30640938c9088cb04540898bf088bf02d41fc4441807201820fec1f7239207f2111c223147d081610287aa86d711a4232836a861711dc048844084e306740cb8e0e803b065c00e426b84e209ac66e420986160d4494d833a840b081410442079c72396c1038c5088ab117c22a48058be21032400d16d1f2e08a2256c0dd09591fce3d693328fd3066c9c347c792f625f42ee89788f8b0b5c32c9049240d1eb62b08986841308246164773927e1eb2242c35f09090dae1b587728f6b2bfc37e47ad838e171c18b831f0b4d1eae7178c328f3f23ec14289248f2f17244804775a3f606ac2e089888b6f09f4146896e83bf05742db81de8edf06ec35293608ac7158c34c4407883e101a3add2490d251d662a5828505a61dd430188048eaf18cc31d89248d7309f435c47558bca4dda0dfc1bb037e2252039d1f70bee01cc1bc94068e6f05ec2b19332888b0b2c319825b088a4d3a2e1c55d0b863f3a397c5e502fa150a38ec7b10c6e16ac2a893d70ced11162bb90c9088a1d4453446f584fa511236ec5e326651a5e31186968da71c1c40091848a7318ec29c46d192ba1b1e20189628d1309bc228468582ae3d32152c2590549168e30f85a28d0318cc24e45c3a20e170a33cc63b0c7224ba315c6630c8247d230ad23724051596198856489ab13544f345df8bbe372a308c6230d29121e26084868bdf34ac0958c928bbf3a4c17f8e64836306c42084499a03246a20d6c499035a4c5a2edc021063231b22e6c2d9059e0b5446d45bd894212c22d1c6170c5618a455741b183623de455d45738ae61cba2adc55b1a66375c0948c9c8b2f185c30f8698839f073c1c3458b8c8650b21b8c371161d0f6e1ed86f88b1316b48ae45818d121a0431742f99b7e0be46d745738ae6045c0898cf88ae7358c08e8c80885b10b45e0455b99f6320a127c24f201915564ed8a0109c627b210fc21f0eae4e522a7c8af116e230a27ccaf305ba26aa1f0c3a907c112e62d9863920ed12b606c80df1921124e78e8d1d08963c3a0e4c621088107162e4831f1eb60ee40e481c52015121e30892c288c717ac3aa42a18d0a19e4317405b809a1f1202cc05b00b2162a037c2a100de118c8ed88c9146208fc91f8a2712722c0c27a84b888c70a840378647275219b479585a923b6482491f8b0309ea118c24380e10222034c1e581a4890f121c2e7823f092612b44fb891d09730574732908b1c3d12b620f858120f61cdc4048fcd093e16241be89bf212e243a249c23f0b9e284449489f310ce21a416e86570dc21b4c6e58ee70aa61554145813f0e25121e4fd8a131386195c20f837d0f3e4c42231c8bb1172226c45f86570c7a13f43ef88a0880f173c9ef849e80df44d4150923f0d5e3cac951920923b6191c2c98423095612c488a8091092203dc069840700de37246498dc309762a6c11ec7970f5501be05584f909a61bec336809101ba01bc25d85a317b633bc76e80a906aa112c7ca8a0113f6247445c811d047a0a242e786d280df03743d58797090e165c037835502363b6c1f18c52880f371c676811d05e63b3a1edc6c70fde1bea150c407226a101c37c83db054212b4211854f2196134c24942a193fe26a451b88c705a2195c27281bb095a1b447a582a087b712e437c86ab07b628044c989fb05ba16b42e784ad1daa1d64984846305ea06d44fb838b0bd6177a1edcee90a9e376c0698cf50892112c7778edf07b613e2256c4ad1b9d153e22b80e10926134c86d841113b63b9428dc8ab1461124e28d89ab146224e416784928a6f18ec880451b85ba1d6c4d289070c7625aa25cc6f913fe26a451b8a2f09ca0b449aa88091e9226a449b8dcf232a12b608980d319e912a6321911488c7276c3ad4461832e156a22bc423051e12b2229c643227510a61bf879f27d11056383849e880f1be458184f51ddd0ff6010801d0fca2b721fdc9ab0dea260a1fac021073e0e6452a43d995be2c540ca8021158e296420a89cb16b90ef637e880e857b0af44c6434994060f8c27b42eb9a26348c2958cbc855731e4602811b1a51085e10b8406843f087c08e811b18c1087e67e812117f5085e10b811d0226359a10bcc85022e33f210ac02106ba0d445ac4201859e0b043b4944c83eb0a144aa41ef805600c41fb41e19e1e3c8c7234189a15e284a0acc5b70f6901c62ed85bd037647ac8b890270c0a42c201cc0390b1e01c40ac818903c21dbc7a141e18de240ec3f44189807205642c7848b0df63d0a0acc0390a0a141c24586fd143e40520a5c9150d8102ce84d81e0807300e4353815900e20b0c162824b0912122c26786470ede43ac8598ce90166086c8d3871d2736052c7a8902b0312117422d8453028a0d0c5f2823107f906260388039029640ac245876f099e191c36085930b1a05641fa80f908c202520a5c03900e20b14125848b09121dbc26790eb19d202cc8d3939b2166401c0ac807109161224674848b153e287c78d82ab1d9102ce01c848b0ede191c26786c10b26))) (q (q (ReplayFast.packedGroup 6 0x1cf441985310b9e16c40dd8a93047e1ef40ed83010bee0c140ca836101b601722a4c7990a63502444c452185ba50244e189b70cae3ecc4048f4923d622ba174c2e90cb218ec12b827d0a421acc2ba8fb12332202a290c2e90cb21ff43fb88030ea63cb43b6918322ea047c7ab406ba24201ac04e450f8cca190c210835a8a17096431d93e3086d14260ed815711990ea6a17903087470ea41d1836e814b112c2248eb4812b029404a450789fa18f40294267850a095c13345058ca64602035c06b06dd088e070918a814b439c05240218042088a03cc02100f11386010877488ab008422a449980421262265c0210b0106c601081b0835b00840d643e180420f82150c021054112f601086ec87af00841eb430d80420c32002c0210009119e0108466895f00845b144658042205204bc021012d11860108a3e88a70084533443f80422a021eec02107b910ee0109362884b0084a14440780423f4a036c02100d90ff60108fec87eb00847bc43e9804230721edc02117ad0f66010843e80cb008403243b5804242f21d8c0210fb10eae0108f28873700847ba437380423e121b7c0210b4d0d6e010862e86ab034457f435381624cba1a1c36103223e52027c60f009d0c8e0908cd2850f034c184427f8c7618e4488427185aa29a2130c5cf0e8e19ba11cc8ef155108de879849a81673e8c01080b9016508c6142849c845f17bc08c811f18f5089e1c580eb04ba257a10ac61b0d2d063e4b68fb0830f16dc3cf418586c220120b6c4d7080d05a62de84ae821b109422940d78bca1cda047c4b71f6a1f342fe837d0c0e409424b407f86de0d0a03dc653050d014e32f87de809f196c298402986aa01ea013c6230471008e2f187a88043009c011810d01ae008418c858f018a0dcc0808226804f023c01185050a16040c0808f4102da009a011c0230a0e00a4017803108ca013c5b08874809f00a401185050a0e1524014802308ca00b454c802b023629e2014c0d700420c64014807f031e05a402980d7160a15140868021009e0e7c52281871e8206120c3c187277603e41f18a430232296a0c7c16900a60d6c03fc50b0a12035c0b4805300322c142a2810900fe0616285850502da185c06b858f0d9208dc954405382d200842858509011e2b2c09f801900a6061452e839f00ee1c7c3b280230a0a141c24e89bf1382243c97a84bc830b042459c4169821a05a406b8b6b004629420b4c0d700461414283945b06ee4aac580410d8c4a168c06bc4cf00461bf40118184811f1414011822e804f176c0118021063214142839459046e2ce411889cc8047008c81680232056043401380d70046023c0b4868b031e1414285816d02020c8a0c7c58f07b6008418c83b10a0a2ccc595823700020e644e6416980420c641d8858f0046168413081f902022db41fa8a83115d023e06b86910d1e008c9348101011d0436082802281af185c0118021063218a4a1640278206008e10a827f004e04343458023005e063c01680d7175210d40b48395137a09c407b83f507b109c6015802d0da908de0108ad90a1e2ce2011c353004e08540108319004626f4014c4cb1f85008e10a8ba90052009c086868b04fe00840118ab916122ce45958271149e036c4e5402380520854013835300420c641d88ba9021a1a2c13f866d003e14142838509091650dc11b802307d22ae45848ad916722cac09f80db0a1e0d34230418f831e06740c88ae6831f2c640c78af486a710d4013427f804e1a3c086416982d20084283850909161f94a1b8b5924c20ff2130c61f0a0a141c30b87bb0d290856013810d00521a3c93d410d967600a60108319021a0ed42838509004e122ca1b802900464a5c08680210b3e042413f868f0d1626f410a839b06a6098449f86f104962d3427084f116be296c58b8b6f15924a4c77e4261804e0434014827f252e141c284848b286e008c084868f0d1626f410a839b07ea243c94b85050a0e213c4df89c1136e271c4dc93bb2102196c34f841f0f921ff41d5867716320984570439b81f200845638b5d162a148452c8aab01b60e6c02e427f8052187c30b843b04fe11a221dc0290c3e185c21d8469a0761a5221dc027021a00a4084837708f62db41fa884f2775061e1b98419030e01149dd4029804e00a4086802106320ed421d872727750ed6084855886a703e4809402986a6043401083190762009c014868f1602492c084835b87ea013e28285070d3a270a014c353021a008418c83b10c3e141430b8695154a2db4027810907ea00a44e64353821a008418c83b10a0e009c282868b24ca06ac5b6810907ea16842c781fb14be22ba047c5a10b1e07ec01083190a0a11a2014c02120ca2b8a013c0270add008e01187c9011d009e01480270b2e500c086810b1e8100a6086927b004f18942d180fb0c4a168c1da810d021649a41a980270d1a00a2013c3b5021649a4086861f0c2e1a4c13f9465004d00a6a308820804f008400f8b2f154600a45278ad915f62bac1ad81d7004e2a121dac6250b46043455c880f10fa0434346866d00420c642cf858f076a14142838b2f28b22cac59c869d0ff521f60868b3a809f008418c861f0c52189428286170352013a410cafb004214145278ad919762ce2209c049008a104a407c10b0add00a655c80dd165d008e014802314e5) (ReplayFast.packedGroup 6 0x218443a809f06120cdc20180e9109e21346ed82cf04a6208c11f8e6a803b087436d86df0022007402281410d5e00ac0168a47010e1c4418480fb043d021e018802b08be13ca00ecab10023026443d866d043a0114017800d002200ac0238049003a116c4e992130dbe133ca0483ff04a6021c1998229102620a440e88350c12214222dc66d0df61714268821d003a19b4022802f0056011c02492130dbe35f422d82992812094c1148813195a21041428e56803b274c90988870cda50241ff882b107a0074441409990f60874235845d006200ac2c390350d7a0262235c6f10939027e022802b005a050404f445d8132132427b445b801e011c32291e92639105694887d10f31104e172942287ff16fc322800f008e502498e421d87fe20ec42080310056011c13e829104390ffe015803107ee216a128c045008e080c11d825087f3132c14b43ed81d24fd21f3c4eb06a90f8626184a887a314bc33086f122dd0e8e33086f123110e4e27384dd143901d69a18075023e044c6aa4231811a08c21b4c4cf14810d26165905c867f4a5424e423d8702067411e430b8702133488e83a305550abe31b863512810aae042836884c700ac01881ef07fe1c9a11ed03709c23d32118d4350f0e085e2e8837b08060f420f4c38b21b61aac9818ddb07520f820cec085099a0cc41b441998c8610d43ad943882ff098c6e986928297376c981836d010a2af49218a630f2d046685684b70da503f61bf80fc80e7173c2d8823f03764a4454987d100e503f60718575059e1fdc4038ce50ec2180420a409f9ce6027c07e40a79b7a355c08c8ec680ff19a42108647099e052c00080d108e901e60cc819d0be901ae311815080cb133c005403980ca0e3200ec28d22ed002e00e806b0d7616fc2e286470072002c11e810302a211b4179817e80d71084005807909ee007401c86470d821bec52386a70cca040c287810921ca0fb419f846b07de0f9c1b782af061100e60058647091600e437d86c08073002c03c84f7003a122c22c848900d600e422e85c50b8e1aec1a48587063610e45f289c280d7191c96086fb21661b043928586803b002c00e8647042d007603c800b09ee191c87c801d241204445b88079001613dc32390f9003a0444904923f01221b242c9858d25820fe200ed209247e024432386c90796493c2c3400b8c8e19a40059209247e054432384ef0016482420886c50de201e455f923f087e08f42218459091207a4000897d08720b541188293246a3a7c74d8e9d1c663a8c74c852b07320822005c647087e13bc334823d084201ac36f90b321d610440a8845d09161164244844121f607a44be82ef093a191c36085c721d642cc35382930a9a01fc1188103021248d415580a70436002c76488cb064a227c09e8e1917ca0074757415181a20542035c6470cd20adc36d86bb087e13bc11e86a716960344081825f246a054c991806b06110ade43b86c0847b08f432384cf05860adc36f86c4847b133c323823d05864bb211ec6470c460b0c904923f01a2054410bc48b27510546210830a80f3108426084b10d4e191c9d384eb0b360544221807908b6121c08180d1098212c416184c109221abc14982f3042e428c184421785e6085c2ad8573095a0d7c25d823d090101e65a484870982108425886a70722191c7a79001274e13ac209859b0b4a0d6c1c9825d01a21aec353810300f1104e209809880f348d4179932300f20c220a8d0011e9e1084332850f0916291c87c80d108ee0e4c7c98e2d02a24cca157c2af02a60bd41c680188b430e748544509836e14222c0ccf10226372a24cc21b093114be245806088e713ac03041cf8bd23fdc1768cf68127024c04081ce87cb1334127416d86fa05b20e4c61303910f0e1e18c4f008e0a421e1c02f005a1604420425184a20c9206fc35f01be1c3a192c325078636b21f1c3e314190f0e0818e6886cf0dd458743258276034429780f91cd1087610e8c4b1d720f1475a421d843a31141e18c46843b0f1c19240a5814a336a04bc4cd043a101c15f85a123aa48a40e387b71fca069c9108097018e29d4077805106ce1cac17680d109ee11cc0374097810a13341d985a30b42004c0e382bf23aa172410e84071fca1ab404b92290f6e053491083e509ee1b8c1ec43e581de0f922d1c4cd2812087420382bf0b423f943569229038e1edc0a680850b46502c36c8abb07b20eca2d1c2ed0df108762cd82bf0b4248a410e84cd223908767f2821d057e071c3db81a7018e09422d0c1c7057e021449e91b086970d2c154933083db03a40f6459f891650c22cbd46b24621a622c7c6f70dbe4ea22c0cc3104de2ffa253c5e72642129ca19443f8842191c21f42f785ee3ce221dc665087515d67ae80e3059e27f45b3456f8c8219942ae8fcf08b21a4a2acc63919c9152619884cd21f114262d8823f0e7a1ee4284453182ba387224ac5af26b5017e2eb84ff06fe1a942dd81bb00be1dbc38a87f7092a455a290d23f235e22fa0cac25905a2173c13e888d155a1f143b38dfe80bb2574a0489b7138601740ed8195083e243c947881d0fda22b20edc2c3116906564db865713860b747d9880b121e095c3508677251e22fa02ec98d05ba26dc32b852112263ecc40687b90a9214844db82dd1226195c7d988110eda20247a4880d0f72)) (q (ReplayFast.packedGroup 6 0x97c4518907133608fc31b828d0c1226842df842500ca264c328841f022a15142a5935f134504562d7867324021fc43f585830e7a1ee47e681dd0b4217e203dc9a500fe264c378849d03ea2554067856b1336034c14984d919bd01ae010806b132601ec35780d10f6901ee03589930cd21abc010839509a61b7c27784eb1322266c15e842100f6127454f89a50822045431d8906822b430411b87ff0f021e141d083cd042e0c6419a8089022a04b42c5908680f716e431990c11f361ff430387b100f607d433a407b8c6643043fb879d09361ff43d887530ffe1e142dc8f9b0c1e181c4c984211092212c4aa837b050a0b5489e826704ea01ec202834280d7046412f899a804301ac85c89930bd209c4866806b09da266c01089551342141c48340218bd209c4866806b09da42e433086e90592134c354864101a605fc0cc8693151e14642128021181a280a0bfc17f1346264c4cd86610d46107c1b58955019e0d8a1b5c41f06fa42b424b879113510d8e3d0844f22aa241a0ccc061134905fe32086610aba1a4c86a8061132a26bc08c899c80d7097c138817f134617a486686610d520e54279856f0c86122c287819900d505fe2f48271219a1984354852906c605fc2798421130a122c068836b08ed05fe0bf85e92732264a1b1c64304e105fe1388643088614a433080d302fe264419b8d13019e2552138c27113521274a0484cf21d6228c4d089070c122692138c6af04be12744d4899b04e218cca004271932643147bd8271135205160328145087d09c624e85b90d5e17a41ca863313263dec33490b9218a1ba426982c9057a212c4248955133607d44c890c10ca60df47cd84210ffe1ff43fb860f0f0a1d4c3d8879d04ea01ec89e913f093606441b1926d04cf44fc138847d0196049c23b8335079d097e13383c513520f9436b86df0d52191c211835b144617a45a581cb84be48d40e5932287cb130c32386c501f22d221e2c56b1351099e1e2849d120e18cc4aa8f370ffa1d2c13343c58b720f9c4c989070c761acc3fe8753231e2552175c23f05d50f0e02e89c8875703b408843a9859e0c0a1a2d02d02210cce02e89d6813345a41768098862b173c20a43138de21b32175c24b064907a611d8324801b00340f4414b801a052a04bc00d012d0b9e00683e483db00340f642d3801a0ea2166c00d20610b160068b5a851f00343f94263801a1eb2130c00d0ac905a60068168849f0034127406f801a01ba0e2c00d038909460068432849b0034189422d801a155a114c00d095d087600685788417003423241f9801a15f20f7c00d259107860069134830300343f6416f801a24f20a7c00d2609028e0068f60813f00342994099801a1282047c00d1f910236006900280e7003418a4051801a0eaa024c00d1fb501160068fc68033003400c4031801a0142017c00d1faa0d14112817d16ed00b62e7822c801f3c7c8da8f10801b00340079409108220ec411928f10f100ae2e2807280230194147400f90f6003441d88410c760b5c9588878801b21fc0178011001e0114018800d005600b4024841904c6285436f80ed008f0504184402f8022011c0178045001e012420d84190bce101c12682630dbe00ac0168141010f480c42c402f85da0872008c87f0022484c354800f008a011c024802f011a179c85c841b21662224445886500c208f40438884811b01140078049083100be0078045009200bc85c8418805f003c02280490832218490988750d5200c401580470092179c50a886b005e413c43c823d00c221cc043c56d0a8e0262017c861005e018443c402f806200b42494011801e011402484cd0835003e046887f006200ac0b7800f0146216c0078011011a053c015803102de028c27b848e801f05bc0088879010e003c047802f0416216a017c0310056161c0f7809f09a60b249aa880d0f7206042d7802f222621ea0c0c857058a2152017c235006200bc3f085450a7e21d42a28031005e0784267887a811f05bc0a788790d5e1c44105885b03de027c26982c904c1003e0b780870386053c0088879006200bc01582290f563dcc9f382c90b1a003c38881810b5a023c32a86b10c02216c26d886a83030044043816f038600bc01593e70b1a003c01887ab0416217a007c00f008e0b1436181f882df00440c08878829f004443c8251006200ac105885b0716147c4174087802221e40158045006200bc0238253064a204c11f87ab010e207a047c0310056214c436808f1eaa134c1fb885c813f00c4015814f0a3d0236008820b011a0114018802b005a011c02481411406027c0b7420b8022021e5248086813300c4017802d1e26391422582ea811b026410e882f242621d404c8841011a00bc8a840999082484c176820b110e20c40b98045005e00ac016809884170bb40c0c251105d02360c0808d05a62112046c1810592484c0238049011a15c41699213005e00ac423820b10850236164802b0cc21ba42f382e7107e02341e1418185920604417821d829e2bbc1fe4181830220bc166884c8417152c105418185921aa4022802f0056011c114814f15de17a40c0836e813f285442d409982822272043c02b006237c41e1802d089a046c1e28d12803b3d1c49a401180221abc37c821d008a00c4015802d008e484c36f801d142a13ac0a0887910b6) (ReplayFast.packedGroup 6 0x1b6c36f81030d4e171413592090586109408bc2930fea034c08b426784ce0192099c441099e0004951411b8236324460c81331b6109c6168905c84df0604470424394221274a0488bb0c12284a0f4c587068203220ecc49d13620b3c4a688d3147640bc4d8406384de018a0e0c52726963aaa0afc24b03d1051e9c287d280f30b442e791bb0d9e47dc18283010fa20dfc03c80db0bea17dc2a9835280570e5c015805c8227057479f936703b1037e204865702da107c0898a61164e1142031c8bf00c618d42a8851705ba48ec8ec919d0ce21934406880904860904146905b1e92225c40b851301be1cb40e0815f028e0a720bed39b23fa05f4995406b812201ac0bd854282c7058c0ec426f847e0b748ec426ba002099e07c920884c30e4c4f184df13e1097e07182a4844b0b3c97f4215882e25fa109ce930dbe3a2a103c02111c10816102820683f3174c2e888d483af17a47d540a5814a336c66f844719ad05d60ba81d70f2617c40f7cea3023a33820ebccbf023a39320e2c2f91d160bf47254117822e353c99d8db08243223c0908139024a305a090cc39024236a208dcc4102360c8a095cd3f1caa04ac65f41af8cc615020cfc1a10a39063600487028317158402685e50eaa0a3c19e817d0031050e3469376826f3cfc8f281de807317ac01c41318206006a094d1e121d1004626080112579047e12f8137027204c45f540d9a45204a204ac10101b2015c37c801a80af071c02b8623057603bc02b8661062e062c33480d30db23f9c08f8a090129047e02b831703161b647084057862e036437386fd134e0c5c0e381f7241a03640c5818d057603bc906831701b2071c1dd81f71fce067c0c586e7031a0aec0d793330d5a0a842a1805701f603a408f842d0a1e050c20785348287050c954839d09fa243c4ae89c7137226dc13f8052823f177c6e4811f1d0a0bfc66e41b3a68236720d7c317038e07dc90680d90316063415d80ef062e071c0fb920d01b2062c0c682bb1fce06bc8e680d121ce14d20d7c6ad0337190c1ad842f0d31064e321835a831b1b9c158803513b206ac37e92e526ea10d4088418ba75644aa0c2d037066217047f483b906ea44ca0bcd22f020905de0698ce282c30e141304149858e006a082c543068e14f207ec61b0c21037635287a48183137407e40a58196029205dc085018101b61f980ba807301b401c40d98d5a1dca02bc62700ad0266310809881ab1ebc38e40c985da084a062c6bf0365030626681c4817702e41eb40af86ca0c3202bc61908cd010e24680308083039400c403b842a186c31181f90d2900961358e4104d633f41378e9e8037006c01280ef1ac1009600d80d119ea049c020401b8036373c0688cf50226010a00dc01b01a233d46e780fb0226358200dcbdd1dda015c77481111b9e02a400d803b01a233d406a8025023a159c76a872302ee3b94192839d06be0bfc74b80af1db210c405d8ef103361f3c0c240bb9b9e02a400d80d119ea03540128b3d07f20a5c15892350cda38f40c68712815f0e7405489cb25261e24120840c80af2f7421c8ed9007604440688cf51b9e035408e85671daa1c8c0bb8ee5064a272c17f819b1d2e0a54778404381ee358201dc03b1b9d01069608c5c807f0754175403b9dde047c0688cf4806717043248331244a40dc1c084cd0772401406083750061007e019803b04ce007c590803306da0344544812b024e2cd41f18a6c807700fc55b403380662cb400f82b880672ca40208ab70086015c1af803300761cca021c041156e0344544804314da049c133404381a22a2422480431669015e00d827080832ca40688a890226046c08f8aa114da2cd407d8b3101ee29340208043803e2c840688a890886112c9418b2480830344544811d163e044c550811b14da05dc57c811f01620d7c01986050afe16142ff801b073a010c17f878d0efe1e6c2058185008212141e986730f621e0a020c50109fe112c19d401f803e140427e8041166e0d741904041803e140427e83210a0613f4020835906a22ca4592809f15f200fc55b8057018a1cc47b8872915ae05840eb8270807f034454481130236047c5508a6d0e462cd200fc0d115121ddc39a803f156e007c1a7804106b20d745948b37015e02ec08d8a6c815f0344544850309fe07bc5878b0702f22ba200fc03f156e1de400f804381a22a2401280330226046c08e8aa114da2c7c0bb8af9015e010c0c6819b03262ba459b8ad70292089487a405781a22a2427f835906ba0d445948b37164a03141b382c51ee22ba4583818b15ad00fe3b8801f0077034454480250a06140408080ef149a2a8402b80c90dfd00de0d7808c806700cc55b80d515120374596803f0a0213fc27e80d308fe110c21c8b250efa2c82019c0ef154200ec01b80330a06140408281011662293402b80d1151203640648b2d0dfe1c6495a82b988722c82138c1011499099e0778aa084bf097c097812b17e9097e603813518f908de16e82d51305084621b890e809f084406784e3066e013a0fac6c121d6171c45f41dd85a206ec9db419985c60dfc26e80e30f46182c2ff86050c1a1e9a0bfc2cb04fa4e02096c4d90fcd04660918c56822b18fc161912480f7074c07282b880d7024499b9110804301ac01085e90d5226a4378849d134a01ec26986d72812)))) (q (q (ReplayFast.packedGroup 6 0x4d54080854d05e647ac81388110016386c0ae841313dd019600393c100b6127431f802703022bf4a04854f0a36017421d84270992053c0098f8d095648d417981530b26166c99186c92126092c90180f3024101768f590271022155402e935500e2461c4ee4027804e13e416480650c7e1bc433084c9056d019601382cf05aa23d402d8956804f0b0c243856b094a48fc1648007004e0b3c16e806500ce18fc18987ef098a46bc28d858d0b2a10449948181114e14c44d6406780b60b3c16a818112ad01960c08906804f0b3c16c826e800f13240138181000e241a013c0272812001c44d402794463d440038027005624e2013c007129a3d4401384e513f5009e032897c8023195c88c40078992068c0c780670302502408b89a5000e230c09d82cf04b206ec14e8f5d0ece0ea413e897c800f13240d1818f1ea2045c1c58259059e001c19985c5002206ec14e875f20b61cf409b8a208023502408b88c2800f0b3c00884c90346063c7a881812812045c1ca800700de0f6c01386bb0636034c17989e880df0b3c12c940905ea06fc14e875f20b61cf451088c30e9a3cfc0ef839f1bb1009e00885eb07b61aec0134007859e0964a0481b5000e0a743af905b0e7a2884461874d1e7e077c0ae839f1b15009e00884c90346063c7a89409022e1a9c037927f0cf61a2c1ee80e101ce436c013919509a628a481388110baa234c52b8a3a802313240d1818f0302502408b90eb002203844d282591462230c51080750c7a28b2008c1a30992063c00841a380b6127208bca2309923d4408b81a32812016c24e88c9044a019c51341a38992502401582591172139444980e10021063e37884a6822f060408b81a300b6063c0c088e10476502412583250de226aa0d1c8e10ba608eca04824b0d960b6c17a83250df6068c03b8e5b0a122b6c4069440822f06dc0c0940900b6045c45388a50de213b486741178302016c08b818f944626ca08bc117031d06de0c081b703734a3c4aa41b78302068ea0488a2831f06044d541798baa4d545144175a12249244c2416383c24f1c07484a3011d058625f816080ef04a403b85dd02c61e642a2817502f245ec3e3928f126105e64b1928f122d05d60ba82db031e05e4408418f8b9e481c5538fb282f31e642a28203007e1b2c37d807705b61cfc3849301041a05c436e891682eb177416d85cf031e203439e93011261058e16d87d10e8208340b88f2d1f66195c2e7920702521f4c39c930100ee05d40b1896282eb1f4479685cf240e04a43e987392602177447f41639faa23ea03bc1b705b613f42d885cf0d4201dc93587d30fa21f2c796874126aa0f241074077836e0b6c27e85b10b9e1a8403b880d26aa0efc1e387cb0e86408a03bc1b70e8a3c2c1e0820e80b316c411f865905ae1b842e79313101a1ee47d7836110221db440587530e7a4a3c9588059104a209c1828603037a06e41418281016209e4386871b0e5201dc0b1412992f24a3c49740ad847e0c54138802b0a8a09ec2cf4059847e16c42e786a10f2a209c989865905ae0a0c406880b25f61cf43dc87530bfe180c412931b1f5e09e40568a9700b230bc820411f84fa0d2208bc6f1047e0c9481d83d08203199431f86a70aba04047d6839b08b20534468862a820315742a0922f1f59029633281150c7e133c2458150804f009c29d407584b20b9414f400b899e03e400540678b7e132403387ee80cb0b849388f4b08f1018e7a6832b02f1016e031806500b6019e07c801080c7018c336805b0df5018e02d866d2812133c7fe90eb0486018c51388c90c120762031d0af1342018c4d24065a7fe016e3369409099e016c9c680650586294c81a9209232228842c689c30b6a28a41498667287a383a032c05b2812230c32389a504b20b3c817897514421d742df87c112f9016e336826700ea029402d80f900ca034c08b8065099e502436f86e30dca43ac5a48a0309e6126418f83ef064a068c90191170ad1016e336807504ce029426792a30dbe40d4a04805b00ce034c08090070fea046a080c61510b1019e26792a30dae22d4099864702a1016e03a813304ce133c95186d7116a191c0a8866d00ea029426792a30dbe040403386d7116a5024069805b200e092c80b80550046287c3fa81ef1b75016e069866d00ea099c05284cf25461b7c0808067063e03dc36b90350b26047c292805b21a24a149d883ab24520a4c3fa824d06e205d202dc66d00ea099c05284cf25461b7c18f88b51412016c1468174823f22d4a0493932126439c1f7804d00b643ec50f8e668203133c032811107960a1a052d4090c8e4b94a1380ef02062eec0a08065206a1b7c05b80d30c2a11c203ac2670c6e01d4077866d0c6e099c03a87f5099e40b4353807f01a602949729409284e1f6c2b58101020604ac0a09035116a480c05b805b0b1a090c8b4873b184a0f6426c81c1136d029626792e52812509c3ed81330c8e199c0e48f3b0fea2eec61281410db202dc08f40758cda01fc03a866d00fe50249ea8133099e0da42df82730c96199c06881c91ea6287c14987f50632029409489f684e715ac03f80d304e645a4a128293116509cea0483690b1a1b9c35d807f01a64e4c12581f321ce28243fa93411b3d099e90480f90cda099c03f827300eb0a4c3fa80d300e9099e90490b304ce) (q (ReplayFast.packedGroup 6 0x1bca0d9c0071449069e00388708347001c437419f800e25620cbc00712ed063e00389708313001c46c415d800e218a0acc00713bd0556003891a82a7001c5174151800e285a0a5c007133105260038908828b001c4cf4137800e286a099c007130104ae00389368253001c515411f800e28da08bc00711bd045600389668203001c4c540df800e26a205cc00713fd02c60038a3c815b001c4e340ab800e27aa052c00711e102860038a0a8123001c4f14087800e0b1a03fc007120501e6003895080ef001c4934075800e24b2038c007129101be003896080d7001c4634067800e172a014c0070052019c1638423098603e40848819096240ec1d2405b9032016a033c67d076209740f6406383a205a41c78391003100f6355842b067100a634783e128ce19f41d8842300ca206403186870d1e1a3421e8a2301a20f9c883938f007a019c07380ef01ee01ac8f384ab0dbe1b6c1d6822d0296054c959903b264643440508205105a480c014406b8846019440c86870d1a2a3429185930b2a12ac959903b0dbe434475f808680cf4004961830f0b26148a014ce631cce382c72f8cc1032e00a2032c0070df1018e07491d503d9016e95f8154805b0d2c10f402b8c560882013c0070291004632480628017001c27289fe800f009c02d849d000e0044378802b0b1a3fc40058fe08057001c3788f42804f5024013889a8023004401394091171001e0138011281222e4013940900ea009ca0480071176009c015940900ee42bc451402ba722009e008802b005a019c500802700ee26aa016c011005a0194037806b24120b0c08b406b80de19a42678647093a045c02d81db126604cc0a8406580de133c3239409000e047c03881db1fc60b0c099823f00f2449481a858d0b2a061c14980d300ca01fc07280a50dae163c27982b52452053c5868b530032092c80f809103d201ac05c819f13f224747038968814b50247f3824b036501fe1618fe328124cfc89181110496496c18d81f280cb0b0ca0480ef267e448c125925b025500b6008802d00ca068c48e4079923e016c5024071893a016c49140658536001c0a28011005a127402d807f126500b626786f106264cb42c690cd0016191c33086f1056e0b24875802d047e0f4413d891d04ca27da016c065124500ae01580110d9600b403889a513f601de0ed80a480e33ff408b405d8cb2460a016c007031100ae008864700e200ac016805b00ba1272038c6cb03b63ff4052891d251e25a2016c6cb0059017626780ac80571b2c015823f0b62001c4838929107206ec1cb91f706fe01e44878917006624ba013cffd004d00b6a048101135500aea0480aa8023133c09b864708865024003802d00e2004401588c9114622ec46186a10cae0b0c4e28115083e4f7429085950786202c0b682230ced00ae008813700e200b4003802b1426269451886a3083e0b0c0ed8657003e28840c7897c805704dc016801100e219b42218007047e16c4015805d0cae173c7d986e1101a202c408905b0e7a1ee43c7876d104a3ebc180830506c20a2c14480b100ee266c4259239083e30bc3898a6101be1e2c214937a80ef08fc0ed811502520f0c0ae94171e7d01760038a1913561a8c20f82c303b6007c51389830cbe063a015c071046d004609b80710bf604dc038802d2812001c01588c3142628c48f584d7002100ae09b84cf005a01c422180770056017203bd409000e232412f88ba80e300b426786470de242d47a1858d219a134c03786610de20adc16490eb2812001c03881f51176141c450406f899e0c4c16186f121d6191c85a9409134a01bc4d08133128d01c600381bb02b228443b189be805b24cc016813300e100b60038929083e133c4999409113616c411f8443161624e432b93dd005600b44068809120e10043dc8fcd0586076c4e281150f3224bc03b858d0b26243c9e085450a8e235c854816d169a24c41cc80e101224ccc27a912323aa3e3c73d4137893a016ca0481371136069c161811723de23f20d3c49d00b604dc2678647224a40d445a93fd0b1a24bc09981a70f62292c47e41a7893a016c4978551000e24a4487837d2812226c2d887a10faa481499a893111ae199c0358b53025a438408b418f8c7a1d3a0c0d2b906b505e60d38034829f0be40e282fb05fe396a0a3c5e70615047e482805b132d040645189a50372241a033c93900bb28c411f811f1305009e485805b1365001e13581812812019c0038933120e243c44d83971271001e03381812812001c01388c3138628c44d281dd13cd009e00380272812060402e8067020226ac4e488c913da47ac9ed941e8203060401380070b9e04047d787d11e5a4a44a11899082030604a0488a3032a2282033c067020204de24e805b1265040603381810202045e24e805b120d04060338027000e1a9408081bb047e16c424e805b122e243c2e88fef06f6051a080c067281201d624e805b1135019e26481812812009c37893c300ce0184038c3d124920e8a037c907131a26844519069040d019e4d286f121d6230c49980658cc21bc431f81591441017626481812812009c00393c115fa153c02d825923d612747ae863f00ba1bc433090eb15ca0d34510405da812001c2a780272782060457e91eb204e204402d849d0c7e1a9c28d805d084e199403284d302f2) (ReplayFast.packedGroup 6 0x3ec03dc109002a1ab403d82ad0a1d01ee125807b021103ee00f800f01f608fc015806a81f7039400a80f9008d0396081801480f7071430d9192809b007c901804781a20a8a00fc2bf002b012c027813101c200540e3912b01ca03ec37486ef009a06dc2698135003e13cc02390d3048e08cc03d818304c605f200fc01f009604c4070801501ca1ab402780fb009a1bbc269813524520124231812b1252243c893892e827b08647bb851e803f013c02580e501f61ba40db866d0dde134c007801f02a225cc4338869086e0b5413e82130ffa200c380868d28be1d4c3b6813d027e3b4c767918f0fd20c0200fc00f009604c4070801501ca1ab402780fb009a1ba437784d3026a06dc89581c72452007c09982d504fa01ec0af932309e6104402381df03063a74995814282bf13bc02484630172014e28381b2803f18ec21b801f0a72200c4ae876d05aa09f40298301136e08d49658046826b235c05288eb0a72238a07dc5e90bce237447588e500360b5426e86db1da103968b98014808318ec9bc4015826248a4020922901ca43842f4821d036e073409886ad002a03ec00c861b001e14bc5a9832d05ce0c9c0e040e58496012c072413180964cfc8d0824b01cb237490182d51cb5013691482288097012c101824b01ca01341ea902b057e0b6409840e58406012c125804d07aa057c36f902b01a20afc29a404d8096080c12580d102be40ac39581b7001e1efc79c903b0dbe069423d800126e9012e007823b01a20134081815f0096036636f8134816f332c6a38127187101360af804b0dbe034403e82a90e2d012e05b804b01a22162025c0b70406013c356927901a20a8c072909321ce179c94c83ef07d6013402580f92452036400c824d045a0cb40e082b307b102de1018169016e040c519416981a203bc23841359cca330438b8135258d057e007801b057e057a0b3c0e902c24b120afc20302bd05960bb812a82c718cc0f041478d52051a0b0c2bf02c5056e17681d682a708747bd405180a2073a084c04f03b9003e49981530c76003c3fe874b03ea25f2007c153001e1aca07bc2bf01d7019400d409b89da073a041c1750939003e0a985b30b12003c510405f8cca109c2748a6f01d622c411340318136280a008c0e902d1003e01980450062020c86c8f4d206e06ac1988649072a0cac1a381ed00be15c4294801109e206d47888f070412034c882800e8023199c2f0801080bf3d3481b81ab02ce00c404190d9093a0cc41ba855f099a0ecc07b810923aa017c4d24083810601167a681650089020e461903702c240cc01885450106248c4958945129e2462041cf4d02ae054c31d8f470ffa1d2c134825712f900c601886ad084240dc7a686490a9205bc245815b13a2457a018c4210061011602284cd033a0612018c6491e9a40dc19884cd0a9206ac1bb848b02b600c433580830b22060204ac2bf012908760278fd0841f39849b48e64831b0d5c0c640b384fa04aa036c06d016507a684084371285017e51489e702a6230c50989330c9e18cc12c805e814f09740534187836e0c920bdc0992261053e03293bd00350486a0a80f7099a364c3309299282a17a455d902d2126167409080f91eb6480a043c4c308ad00ae00288c911360ba44504005830e1aa40f4850f04aa001404388c3114616b416780e30a6e226a002c1e911420b54354850f04ba19a43218421091600142f4924105da07340a784bd02060714115859702f619a4068829108ee00ac2cf41c5a07603442cf80550611053e176933f008e434c8158130808f4cfc17681d725d64344959814e800b07a402388a105aa1aa4287824b000a480c72d86df05624cf446187011135001645086690842190c00284bd0206034412582d524063e72023c6a90a1e42e4848907f0036034495981c5054e026c02341e98cd206dc10781dd1fa207a2107c1b7004d021e04388ba8403109c7a7943303cb038425a86b481eb454c07a93d2810f021c448889b11421bd44614087830e109c27593b3039e432c45082c9114622bc12d85b91136021c31d8201220204ec07080d103c9061e45c88a11136463c3a88705086e230a0bbc90f096e24a204ad02b012905ce17792ca82333bac6e49279023104c606889e8814f18b41c180188143369c664811d1cd9013e02786610142188c053917f02621b5c10e81770fea05cc24e8633030e136475082d505b223720c3c8eb11761f744b941778cc20a4a098c0a70cc219a409882930fea36f4752811d02ed029e33086e30db2006c154810305261fd4053404f8266013c0508669019e0b540c386d7043a054426c80d319fd061e0698d02809f04cc3338129014219a437186d905da0294067804f158602ac26c8a2302a1028633481871172188c05086d922fd0286330849d0cd225a4142866705aa4ee417688e913f60a143ac80a120f224820c3c20f0cd219840c3896911d202e43ab87dc841f188c0b9d0e101f2464a027c1730bb2013a106c643040b1a64014869283eb095c9b841ef836e006a0f6ca1309aa27ea0f4d2030649079611785811ab9001e003826083c3001c15741cf800e073a0efc0072791077600383bc83b7001c39041d9800e414a0e2c0070dd5070600381e4837f001c4c741bd800e4dca0ddc00713e906e6003904a836f001c37e41b5800e))) (q (q (ReplayFast.packedGroup 6 0x5e00f801303c608d40068097007600fc32184cd010a1aa42978147002e1cac0fc803506322aec88e903b06f21a642a28024806b0ecc5a980c7013e028c0cd40258b5613f447685f50292062406e87d0802f007c00981e3028e00ec297800d0c8602141228247002e0a4434c4017899a2d4401b83b280270094006803f0b5600ec02284cd010a172402381c301ae17940fd816b006a055c7c8801700261cbc29e818b0a8a012c18c84b90a2a1ebc3ea804d0d52388440d8078809b143c1da404b899a021415585910a1e0412023c025001a007c01d803f0c86011426680850b92011c7c881e7009602fc15583b90b2248ac2a18311029a115487c404b82ae190c18c84b9031208ec1928001009601342a29333035e166428780ae809b16ac28a87b32669012e01a89d90ac5011e2668085008d00962668085004a011e136824906520b32000c00100c9009604284cd008a0094006803b0c86011c297804a808f00ec0068085099a0114023802583564734012808d06ea0eca025c8190d31011e32180652131003604b803b010a172431086610cc6011c11a804b2252431c1c282d31bb60034073837305e61c8c0fd88010bd9012e02382350076198c3308045099a02142e48065009604340e4832f059a07ec40c80250d35012e01d86650cc2025c0328047046a187400f86830206374458583e909e23a1a023c01f020600ec3318661003e025c01f8045010a0754032832503d6011c24686830cfe094447982f10ef6390c5f18ea51bbe3bfc71180db0152154c53540478cc613340e4832f2076417c34d401f807603ac3218045010a19842978047003e07dc3cb81a90d31011e02384cd0a5e043433080850d52011426685c901de0b340ff817907b20d141d94047899a14bc0868661012e011404285c9022202ec16681ff236205e400983b101d900fe022892e8077011449785ab126a15440228163099a021401f90e90a260c640ab83b304da100411a85f90faa1f4c3d88705007500fe2d585510f5e416c3fe87f100771acc89e807e807318f40d9402d93d21fe490d8c92804b06ac2b6401183aa08fc192803f002203e40124011805a1fd40ea823f064a40ec013800505ba0b54080801110061db4183811d01a2338a016c1d5047e0c9481d8027000a00fc01687f51d4a0c0410d912d0ed61da43b38c4f1aae1d4c3828f2d025e049c008935500f2040428280b0805b075401f823f064a009407c801a804b009c81d80250fae00b434d848b01a640ac501402d9d66030c501909101a5009607e803b01a20154501401f8b92021426681fd20e90076213921480333d3c0f28f50802b0cdc34488c480233c5400e400580220054125801920560afc06880051f4600b2002c5e70032004400a824b01a20afc002902b0096009400f83d5005b006c36f8534803f092c15f81db0f7e475446b8255041616a405286b911b900660088015003e092a00ac2ed002a0afc00882ed205601ec008902b043a06dc002800f05da005422081cf0bd2009402786ad003218b48c980ff005a164c01c81ad008d00e600780050022009410e81b705da0054220901f2056006402786190c5a464c07f802d0b26073c27981cd0bd208cc0d0813d04a64acc34c402d8d5a18b48c980d3039e13cc0e682ed08a61184039805b023600b40b2827d0045006601281cf09e6004410e81b7000a003c17680150882013c356903b008e0134033845300720e240c9825d0031013602786ad152a18ac064404780da01549bf8066804b0044002804f0d5a003c01282ed043a073c0288099002a06dc014847303e2019c3208a950c56032402a8204804b00440b3824a802300441f680470022059c901832501d21b7c0128062808f00440748005009e003c17685e9043a073c49d805101364c9499f917303a206dc014847300ce03143158596802300440e782ed01f6004410e81b705da005415f800f0882073c002815b0bd224ec0e6804f0d5a11841f780671f9e19042cb80f903a1008e4ae8973096e04ca008c0110046480c192802501a2011c08380d8808f1b7c03e80ff01b1009600a80ff020e011a011c2bf0022008c00a86df0035008e15f810b00ad004605b82bf002a012c00281db00361b7c02b80950231001600282ed01ca00142f4809705da00540e7817b0022013c35680b501a60ff42e0804d01fe03cc10f84f3001e00c4015823f0142120c01181ad004a25ec47e932712f1013600281cf016a0ff40bd84f301a60bb400a9193009a041c08783af06120e341f780a6809b00148c9861b05da073c0bd84f3001e005422080928063054409980b900a604aa002c04b014a003c04b804b000a020446e4011801e00440db821d012e092c9c98186802312d4007804d070a4ba4030817b0022034c81e80e922621b7c27692ef256605040184011896a0042026c04d02124904007806105da005425a864301f2024e0e88093049d042602685e7080e02de025800f014a2374448808191ae0b54020404d809a04240258643001e14bc25a86ad012e092c9c980b70102424c158850f01a613cc0f9902d041e2392040d1d5049e074c0408111233e0e1a05bc6ad054e0aa428784f301a601f48cf80b711ca1374475404d8212005400f80e5049613cc09081030099042617681cf01f713cc072c01f01ca) (ReplayFast.packedGroup 6 0x1b2c350801b00160074010807f031e47c432b841f033e0afc04b8035007e0df4070801723aa0bdc12a80490bd619dc7d489788043006c09580030022202c3a9918f0171007616e81970376017403a401b8006004440587530036065c03a906702e23f5409b80030d96001403a8197032a051400682570022202c3a982dd00ca14b200dc0130256000c008880b0ea6001416e86cb001a019409982570a5a442c0944013800642bc06f4011a62604ca002c005002201aa002c00500050046001802b000b1b2c03280108007006c0018025000a011c00985ad000620e441b804b126a00740b2823912510076511802d07ce104448b80d3123a138c067801c8027000c000802b20421c2c3428678800b006c01280050026000c16a812b04fa4b64010815123e21d747ae874b0ece0294180823f00d6172404281c3008a00e40bf4021800609f496c80210149009600d800501be000c0128035120e0b5431d84370dea09f402087fd10062384015874b0eda070c9c140258006081c37a89068037047c00280650b5a006c012808707f6020a00dc00500ca009c50c801b008a00040f487f713563d748f8401b83b2006a012c0e1127226ac31d8024803716b435b87f711de26aa002c005003601940758011057e00aa00dc005023d0046008801a805301940ba4021a002039c51190c707ea17a401381b70dae1b7c0e583b0803f109c365838b09d2053a00bc7bf22fe03841648215243d004e08f80df0266004c05c8017005a033c00f84110156138c01080d3009a1b7c90880b88043034c68b401f9446005a00ec04d1a2e1b7c68d401782a2004c05c8133006a005c103825b006a0df416580e3248e04b200bc13301be08ec05e812a8027007420881df002e010c01a85af00260084177801f05aa037c5a18b73014900861bd837d0121004e7bd81b7005213ac75c8427279a0bbc04e8e9d01ea004a00fc19700a2045200ec173002f010c00f81bd09de005c96582c9005e00d401081b9025604a4001815123e21974019875c802f4b2c16484ef217219a4016842727a20e2c014801d277a3a3c1f88016803f007c275815306aa06da00fc035004204cc0558151009e007c1bd803723e215d43b087490e0e127c30081f480a3067c0cc8116809f13740a84043816604ca01ac0ad008600d44e4404b8ca60a14319825b05964324222934f0ea21da43f58275060644f40c8813f0af5010e00780430ba200144c6800304b60b3c2d6804b005a013c070829f22021d7c31887b90be61a042a286610a5e0812027c04b000a2634001825b059e4fd448784eb04fa0b044db875122f9012e002898d008603044dc4043800a2634001825b059e16b44da804301c6012c8804043808618ec511890c808700144c6800304b60b3c2d6910101c226e410084b3136e1074021404d85be033c67c404b8c76243a01ac00f009602b401a827f05ba02b42d68fd912d6139427389c1136e29944da404b806a02b416e804d137618e4025404d85ba02b401a84df04fe25aa01ac2dd0a1a00d402683ed01d2134c9628161015a013c31d889900b223da027c96b01590136026935510121c1410880ac809b137c4dc404ba562256a01ac95d131a02b4566890e805b012c9cf8423009a012c2008ddb005a2a2c263912901e20e141db92eb01e6001400d86df009e03cc91b8034809f4b94a13402d809644a407c801b01a6013436f86d7009644a407384c708022a2c1c2802d21a6424c8de8a0f0a4a0ecc0db9107063a0ec2026d0c70097288c9e0800f000a252c0ef8003008f09f428540438aee000a01fc101032e063c0b6806e80671d4c8f98afe804b0b3c8844003800606dc09980030d0200fc85c869f093a23f44b48a230ca225cc26c841f004a00cc4bc90810ffa0354007403f801e010c01f813312c603044b94037806e04aa021c03f0536000c35481b7004e010c09d8047070a431c6ed82d30b920dbc55e81b10dca0a643f14047800606dc24e8411008e0a4c8b28ebc808f1b440074043836e0a6c00d8027059e12740218411020637e401181df051a0b043b483a8808703e4800403f800a2552001c00f000a04cc001803b92aa23f416785ad0c7644240718972806f24a40608916804710046ed93c08007003c09980230cc20f9c0308037007625e432082050a8a15741ef803f114223f400184011bb6257201fd219007b18ec47e403b800a15643ff905b0e7a00ec200895d098e376c450823f007a044c47a403d844a23f201dc0050fee3d7401d87ff0f7216b433085f30a8a083201dc5830ba2254c47c82cf158100de03080050cc20e5401b8643098600f410291f9095100de3638641040a15142ae83df000623f201ad2030b9a396a011ca23001e04cc2d680050bce1aa44aa8973059e08e40718023047a23f433c9108804b25744b490bf12e5007e0718021037d005e6d78213024630fa009c139024a3062006c2bf03dd000604284cd0076190c0068013002e000418c82ab07664914032943b0d25000600b8013046a025c01f85ab00021514476814900f20b443f086e10faa17f43d78510800300ec0098001048a091c021801e8003004c006803b0c86009401a800108d1009600b8013046a025c01f84cd010a17242a2809f223a0de49a688e7004900d601d801f80260034321903b0d31)) (q (ReplayFast.packedGroup 4 0xc27284e71326007c4c8400b8002001c00182dd007a25aa004c0010076001a000c007000a000c174931310121c14337800900020592004c003000e0ba40028001000e000c2d6931310121c1419f86cb0052000c00380090d960bcc174800501a610440118907009a2472004c00700064c4c40487050cde12d416e86cb05e60ba47a8806501a6501448e40078006001c06f812b032a04ca003c007000600444058753101a1e1400282dd0d960afc0068097278e03a401a808f00ca134c09581330cb2463c8c180b90196017c0ef8411015611bc0448216800f000c008880b0ea620343dc8785000a0b742e786cb0016001c00484430026065c03a81a70346024432c9067230606540668145012e00d4118808b1fde12541e682410319004e00480030d96002c0028013001a13dc1aa4009800600444048f4910161d4c00e8009002a005c03f83a70291005e8c791f1033d005603b91f10295002600186cb001613ec008880b0ea60074003880d0f721e1400282dd0b9e025c069803500d2005403b818f02ba0564833827d04ae1964118808b1fde12541e6827704820d5c00480cd0e05005616e800d06fa0044405878f0ea620343e185cf0cae107c00b82550062170c099918f22fa055400a80708017000c00888091e92202c3a980050b9e) (ReplayFast.packedGroup 1 0x1e000c00080050d9603da000c0090002001c00182dd0016139c272800d11fa258c4b4863b16260062006c0090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26201 : (runProg 6 (evenMask 217) (s26201,get4 s26201 0) p26201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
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
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h48 h64 h74 h78 h91 h96 h106 h112 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s26201 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1128,(R (R Z5801 u48 48) u112 112),Z1128,Z1128⟩,⟨Z2030,Z6917,Z2030,Z2030⟩,⟨(R u57 Z2917 57),Z7486,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4679 u120 120),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u32 Z1399 32),Z6178,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2264 u42 42) u48 48),Z7182,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3087,Z7674,Z3087,Z3087⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R Z5324 u90 90) u91 91),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6478,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7263,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3321,Z7801,Z3321,Z3321⟩⟩,⟨⟨Z966,(R (R (R Z5492 u48 48) u91 91) u112 112),Z966,Z966⟩,⟨(R u117 Z1900 117),Z6749,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2728 53),Z7400,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3675⟩⟩,⟨⟨⟨Z88,(R (R Z4161 u48 48) u112 112),Z88,Z88⟩,⟨Z1167,(R (R (R Z5839 u48 48) u112 112) u120 120),Z1167,Z1167⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6940,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2937 121),(R (R Z7530 u30 30) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1471 u30 30),(R Z6253 u30 30),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2322,Z7199,Z2322,Z2322⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7702,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z5385 u90 90),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1736 u42 42),(R Z6537 u30 30),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2607,(R Z7291 u64 64),Z2607,Z2607⟩,⟨Z3382,(R Z7848 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5566 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1945,Z6780,Z1945,Z1945⟩,⟨(R u117 Z2748 117),Z7425,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u32 Z1200 32),Z5962,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2183 106),Z6983,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2974 121),Z7601,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z5173 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1535,Z6322,Z1535,Z1535⟩,⟨(R u106 Z2380 106),(R Z7228 u30 30),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3205,Z7728,Z3205,Z3205⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R Z5406 u90 90),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1803,Z6574,Z1803,Z1803⟩,⟨Z2663,(R Z7333 u30 30),Z2663,Z2663⟩,Z3536⟩,⟨⟨(R u53 Z1041 53),(R (R Z5688 u48 48) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1981,(R Z6819 u30 30),Z1981,Z1981⟩,⟨(R u117 Z2785 117),(R Z7445 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4596 u48 48) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1290,Z6034,Z1290,Z1290⟩,⟨Z2224,Z7005,Z2224,Z2224⟩,⟨(R u121 Z3026 121),(R Z7646 u30 30),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z599,(R (R Z5228 u48 48) u112 112),Z599,Z599⟩,⟨Z1566,Z6394,Z1566,Z1566⟩,⟨Z2418,Z7246,Z2418,Z2418⟩,⟨Z3254,(R Z7755 u30 30),Z3254,Z3254⟩⟩,⟨⟨Z887,(R Z5452 u91 91),Z887,Z887⟩,⟨(R u4 Z1837 4),Z6666,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2700,(R (R Z7361 u30 30) u64 64),Z2700,Z2700⟩,Z3595⟩,⟨⟨(R Z1102 u30 30),(R (R Z5725 u48 48) u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2011,Z6852,Z2011,Z2011⟩,⟨(R u117 Z2843 117),Z7461,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1137,Z5808,Z1137,Z1137⟩,⟨Z2046,Z6924,Z2046,Z2046⟩,⟨(R u57 Z2922 57),Z7501,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z281,Z4704,Z281,Z281⟩,⟨(R u32 Z1405 32),(R Z6193 u30 30),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u106 Z2270 106),Z7186,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3093,(R Z7687 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R Z5338 u90 90),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1659,(R Z6494 u30 30),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7269,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3339,(R Z7822 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z970,(R Z5506 u91 91),Z970,Z970⟩,⟨(R u117 Z1909 117),(R Z6754 u30 30),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),Z7405,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4175 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1176,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1176,Z1176⟩,⟨(R u121 Z2123 121),(R Z6945 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),Z7555,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z345 4),Z5127,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1476,Z6274,Z1476,Z1476⟩,⟨Z2336,(R Z7205 u30 30),Z2336,Z2336⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7706,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z717 15),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u106 Z1743 106),(R Z6545 u30 30),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2613,Z7296,Z2613,Z2613⟩,Z3489⟩,⟨⟨(R u68 Z1010 68),(R (R Z5570 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1962,Z6784,Z1962,Z1962⟩,⟨Z2753,Z7431,Z2753,Z2753⟩,Z3743⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4393 u48 48) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1229 u96 96),Z5982,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2196,Z6988,Z2196,Z2196⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7632 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5177 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z6338,Z1553,Z1553⟩,⟨(R u78 Z2384 78),Z7234,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3209,(R Z7732 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z840 65),(R Z5410 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z6602,Z1814,Z1814⟩,⟨Z2668,Z7341,Z2668,Z2668⟩,Z3563⟩,⟨⟨(R u117 Z1059 117),(R (R Z5692 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1992,Z6825,Z1992,Z1992⟩,⟨(R u117 Z2789 117),(R Z7449 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4623 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1313 u10 10) u30 30),Z6050,(R (R Z1313 u10 10) u30 30),(R (R Z1313 u10 10) u30 30)⟩,⟨Z2232,Z7024,Z2232,Z2232⟩,⟨(R u121 Z3037 121),(R (R Z7651 u30 30) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5278 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u15 Z1572 15),(R Z6409 u30 30),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2438,(R Z7250 u30 30),Z2438,Z2438⟩,⟨Z3259,(R (R Z7762 u30 30) u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z913 u66 66),(R (R (R Z5474 u48 48) u91 91) u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u68 Z1853 68),(R Z6686 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2713 u120 120),Z7368,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3615⟩,⟨⟨Z1108,(R (R Z5735 u48 48) u112 112),Z1108,Z1108⟩,⟨Z2016,(R Z6880 u64 64),Z2016,Z2016⟩,⟨(R u117 Z2847 117),Z7466,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1155,(R (R Z5817 u48 48) u112 112),Z1155,Z1155⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6931 u64 64),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2929 57),Z7515,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z317,(R (R Z5066 u48 48) u112 112),Z317,Z317⟩,⟨(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),Z6206,(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96)⟩,⟨Z2295,Z7191,Z2295,Z2295⟩,⟨Z3098,(R Z7693 u30 30),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z702 78),(R Z5357 u90 90),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1698 65),Z6510,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z7275,Z2581,Z2581⟩,⟨Z3353,(R Z7831 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5535 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),Z6760,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2739 117),(R Z7413 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4240 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1180,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1180,Z1180⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6970 u64 64),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z2946,Z7576,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z352 4),Z5133,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1485,Z6298,Z1485,Z1485⟩,⟨Z2346,(R Z7217 u30 30),Z2346,Z2346⟩,⟨(R Z3179 u64 64),Z7712,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),(R (R (R Z5398 u48 48) u90 90) u112 112),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u106 Z1755 106),(R Z6553 u30 30),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2639,Z7301,Z2639,Z2639⟩,Z3500⟩,⟨⟨(R u68 Z1016 68),(R Z5583 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1971,Z6789,Z1971,Z1971⟩,⟨(R u53 Z2757 53),Z7435,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3756⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z4492,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5998,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2215,(R Z6992 u30 30),Z2215,Z2215⟩,⟨(R u57 Z3002 57),Z7637,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),Z5185,(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91)⟩,⟨(R u32 Z1557 32),Z6350,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u78 Z2394 78),(R Z7238 u30 30),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3234 u64 64),(R Z7738 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5417 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),Z6622,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2677,Z7345,Z2677,Z2677⟩,Z3574⟩,⟨⟨(R u117 Z1067 117),Z5696,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2001,Z6833,Z2001,Z2001⟩,⟨(R u53 Z2809 53),Z7453,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3826⟩⟩,⟨⟨⟨Z225,Z4643,Z225,Z225⟩,⟨Z1358,Z6070,Z1358,Z1358⟩,⟨Z2236,(R Z7035 u64 64),Z2236,Z2236⟩,⟨(R Z3073 u64 64),Z7658,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5296 u48 48) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6426,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2448 u112 112),(R Z7254 u30 30),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3291,(R (R Z7768 u30 30) u64 64),Z3291,Z3291⟩⟩,⟨⟨Z917,(R Z5479 u91 91),Z917,Z917⟩,⟨(R u68 Z1860 68),(R Z6710 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2717 u120 120),Z7385,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3632⟩,⟨⟨Z1117,Z5752,Z1117,Z1117⟩,⟨Z2022,Z6906,Z2022,Z2022⟩,⟨Z2878,(R Z7473 u64 64),Z2878,Z2878⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4133,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1161,(R (R Z5822 u48 48) u112 112),Z1161,Z1161⟩,⟨(R (R Z2081 u112 112) u120 120),Z6935,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2933 121),(R Z7521 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z330,(R Z5076 u90 90),Z330,Z330⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6226,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2318,Z7195,Z2318,Z2318⟩,⟨Z3102,Z7697,Z3102,Z3102⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z5369 u90 90) u120 120),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1712,Z6526,Z1712,Z1712⟩,⟨Z2598,Z7281,Z2598,Z2598⟩,⟨Z3372,(R Z7841 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z987 4),Z5557,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1935,Z6767,Z1935,Z1935⟩,⟨(R u117 Z2743 117),Z7421,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R (R Z4287 u48 48) u90 90) u112 112),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1186,Z5854,Z1186,Z1186⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6979,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 Z2951 57),(R Z7588 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z5158 u48 48) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1497,(R Z6310 u30 30),Z1497,Z1497⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z7223,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R Z3183 u30 30),Z7720,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u15 Z725 15),(R (R (R Z5402 u48 48) u90 90) u112 112),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1787,(R Z6562 u30 30),Z1787,Z1787⟩,⟨Z2658,Z7305,Z2658,Z2658⟩,Z3528⟩,⟨⟨(R u53 Z1030 53),(R (R Z5680 u48 48) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1975,Z6795,Z1975,Z1975⟩,⟨(R u53 Z2761 53),Z7441,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4524,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1242 57),Z6014,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,(R Z6998 u30 30),Z2220,Z2220⟩,⟨(R u57 Z3012 57),(R Z7642 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5206 u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z6362 u30 30),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u15 Z2414 15),Z7242,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3244,(R (R Z7747 u30 30) u64 64),Z3244,Z3244⟩⟩,⟨⟨Z869,(R Z5429 u91 91),Z869,Z869⟩,⟨(R u4 Z1831 4),Z6646,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2690,(R Z7354 u30 30),Z2690,Z2690⟩,Z3589⟩,⟨⟨(R Z1097 u30 30),Z5707,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2007,(R Z6842 u30 30),Z2007,Z2007⟩,⟨(R u53 Z2819 53),Z7457,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3830⟩⟩,⟨⟨⟨Z251,(R (R (R Z4660 u48 48) u112 112) u120 120),Z251,Z251⟩,⟨Z1367,Z6094,Z1367,Z1367⟩,⟨Z2240,Z7177,Z2240,Z2240⟩,⟨Z3083,Z7663,Z3083,Z3083⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z5316 u90 90) u91 91),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R u32 Z1611 32),(R Z6453 u30 30),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2452 u79 79) u112 112),Z7259,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7785,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z941,(R (R (R Z5488 u48 48) u91 91) u112 112),Z941,Z941⟩,⟨Z1871,Z6722,Z1871,Z1871⟩,⟨(R u53 Z2723 53),Z7395,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3641⟩,⟨⟨Z1124,(R (R Z5797 u48 48) u112 112),Z1124,Z1124⟩,⟨Z2026,Z6911,Z2026,Z2026⟩,⟨(R Z2884 u64 64),(R Z7478 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1129,Z5802,Z1129,Z1129⟩,⟨Z2033,Z6920,Z2033,Z2033⟩,⟨(R u57 Z2918 57),(R Z7487 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4680 u120 120),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u32 Z1400 32),Z6182,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2266 u42 42),Z7183,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3088,Z7676,Z3088,Z3088⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z5325 u90 90) u91 91),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6486,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7264 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3327,(R Z7807 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5493 u48 48) u91 91) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1903 117),Z6750,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),(R Z7401 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4164 u48 48) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1169,(R (R Z5840 u48 48) u112 112),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6942,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2938 121),(R Z7538 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z5108 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1472 u30 30),(R Z6254 u30 30),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2323,Z7200,Z2323,Z2323⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7703,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z5386 u90 90) u120 120),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1737 u42 42),(R Z6538 u30 30),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2608,(R Z7292 u64 64),Z2608,Z2608⟩,⟨Z3384,(R Z7851 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5567 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1951,Z6781,Z1951,Z1951⟩,⟨(R u117 Z2749 117),Z7426,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4352 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1202 32),Z5966,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2189,Z6984,Z2189,Z2189⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7604 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5174 u48 48) u112 112) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u78 Z1536 78),Z6326,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z7229,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3206,(R Z7729 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z811,(R Z5407 u90 90),Z811,Z811⟩,⟨Z1805,Z6577,Z1805,Z1805⟩,⟨Z2665,Z7334,Z2665,Z2665⟩,Z3538⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z5689 u48 48) u112 112) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1982,Z6821,Z1982,Z1982⟩,⟨(R u117 Z2786 117),(R Z7446 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4613,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1303,Z6038,Z1303,Z1303⟩,⟨Z2225,Z7007,Z2225,Z2225⟩,⟨(R u121 Z3027 121),(R Z7647 u30 30),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5251 u48 48) u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u15 Z1567 15),(R Z6398 u64 64),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2419 15),(R Z7247 u64 64),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3256,(R Z7757 u30 30),Z3256,Z3256⟩⟩,⟨⟨Z888,(R (R (R Z5457 u48 48) u91 91) u112 112),Z888,Z888⟩,⟨(R u4 Z1838 4),(R Z6670 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2701,Z7364,Z2701,Z2701⟩,Z3596⟩,⟨⟨Z1104,Z5730,Z1104,Z1104⟩,⟨Z2012,(R Z6855 u64 64),Z2012,Z2012⟩,⟨(R u117 Z2844 117),Z7462,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1146,Z5809,Z1146,Z1146⟩,⟨(R Z2052 u48 48),Z6928,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2926 57),(R Z7502 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4716 u120 120),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u32 Z1406 32),(R Z6194 u30 30),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u106 Z2271 106),(R Z7187 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3095,(R Z7688 u30 30),Z3095,Z3095⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),(R Z5339 u90 90),(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨(R u1 Z1663 1),Z6498,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7270,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3341,(R Z7826 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z973 4),(R Z5508 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1911 117),Z6755,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2736 53),Z7407,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4176 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1177,(R (R Z5845 u48 48) u112 112),Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z6957,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),Z7562,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),Z5129,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1478,Z6278,Z1478,Z1478⟩,⟨Z2342,Z7209,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7708,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z5393 u90 90) u120 120),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1744,(R Z6546 u30 30),Z1744,Z1744⟩,⟨Z2623,(R Z7297 u30 30),Z2623,Z2623⟩,Z3491⟩,⟨⟨(R u68 Z1012 68),(R (R Z5571 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,Z6785,Z1963,Z1963⟩,⟨(R u53 Z2754 53),Z7432,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3745⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4395 u48 48) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5986,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2198,Z6989,Z2198,Z2198⟩,⟨Z2999,(R Z7633 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z493,(R Z5179 u120 120),Z493,Z493⟩,⟨(R u32 Z1554 32),Z6342,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u106 Z2391 106),Z7235,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3211,(R Z7733 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5412 u90 90) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z6606,Z1815,Z1815⟩,⟨Z2671,(R Z7342 u64 64),Z2671,Z2671⟩,Z3566⟩,⟨⟨(R u117 Z1062 117),Z5693,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1995,(R Z6829 u30 30),Z1995,Z1995⟩,⟨(R Z2805 u120 120),(R Z7450 u30 30),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4624 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1346,Z6058,Z1346,Z1346⟩,⟨Z2233,(R Z7026 u64 64),Z2233,Z2233⟩,⟨(R u121 Z3039 121),Z7653,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z645,(R (R Z5285 u48 48) u112 112),Z645,Z645⟩,⟨(R u15 Z1573 15),(R Z6410 u30 30),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2439,(R Z7251 u30 30),Z2439,Z2439⟩,⟨Z3260,(R Z7763 u30 30),Z3260,Z3260⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z5475 u91 91),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u68 Z1854 68),Z6694,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2714 u120 120),(R Z7369 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3616⟩,⟨⟨Z1113,(R (R Z5736 u48 48) u112 112),Z1113,Z1113⟩,⟨Z2018,Z6901,Z2018,Z2018⟩,⟨(R u117 Z2848 117),Z7468,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4124,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1157,(R (R (R Z5819 u48 48) u112 112) u120 120),Z1157,Z1157⟩,⟨(R Z2078 u112 112),Z6932,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2930 121),Z7516,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z323,Z5068,Z323,Z323⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),Z6214,(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96)⟩,⟨Z2299,(R Z7192 u30 30),Z2299,Z2299⟩,⟨Z3099,(R Z7694 u30 30),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5359 u90 90) u120 120),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u65 Z1700 65),Z6514,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,(R Z7277 u64 64),Z2582,Z2582⟩,⟨Z3355,(R Z7832 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5552 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1919,Z6761,Z1919,Z1919⟩,⟨(R u117 Z2740 117),Z7414,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4267 u90 90),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1181,(R (R Z5850 u48 48) u112 112),Z1181,Z1181⟩,⟨(R u106 Z2173 106),(R Z6972 u30 30),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2947 57),Z7579,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z353 4),Z5136,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1490,Z6302,Z1490,Z1490⟩,⟨Z2347,Z7219,Z2347,Z2347⟩,⟨(R (R Z3180 u30 30) u64 64),Z7713,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R (R Z5399 u48 48) u90 90) u112 112) u120 120),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1761 u66 66),(R Z6554 u30 30),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2645,Z7302,Z2645,Z2645⟩,Z3501⟩,⟨⟨Z1018,Z5585,Z1018,Z1018⟩,⟨Z1972,Z6790,Z1972,Z1972⟩,⟨(R u53 Z2758 53),Z7436,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3763⟩⟩,⟨⟨⟨Z175,Z4496,Z175,Z175⟩,⟨(R (R Z1234 u96 96) u120 120),Z6002,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2216,(R Z6994 u30 30),Z2216,Z2216⟩,⟨(R u57 Z3003 57),Z7639,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z5189 u120 120),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u32 Z1558 32),Z6354,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2401,Z7239,Z2401,Z2401⟩,⟨(R Z3235 u64 64),(R Z7739 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5420 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1825 4),(R Z6626 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2678,Z7347,Z2678,Z2678⟩,Z3575⟩,⟨⟨(R u117 Z1069 117),Z5697,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2003,Z6835,Z2003,Z2003⟩,⟨(R u53 Z2810 53),Z7454,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3827⟩⟩,⟨⟨⟨Z228,(R (R Z4652 u48 48) u112 112),Z228,Z228⟩,⟨Z1362,Z6074,Z1362,Z1362⟩,⟨Z2237,(R Z7036 u64 64),Z2237,Z2237⟩,⟨(R Z3074 u64 64),(R Z7659 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5297 u48 48) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z6430,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z7255 u30 30),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7770,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z935,(R (R (R Z5481 u48 48) u91 91) u112 112),Z935,Z935⟩,⟨(R u68 Z1862 68),Z6715,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2718 u120 120),Z7386,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3633⟩,⟨⟨Z1118,(R (R Z5789 u48 48) u112 112),Z1118,Z1118⟩,⟨Z2023,(R Z6907 u30 30),Z2023,Z2023⟩,⟨(R Z2880 u64 64),Z7475,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4143,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1163,Z5830,Z1163,Z1163⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6936 u30 30),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2934 121),(R Z7522 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z332 u79 79),(R (R (R Z5081 u48 48) u90 90) u112 112),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1447,Z6234,Z1447,Z1447⟩,⟨Z2319,Z7196,Z2319,Z2319⟩,⟨Z3103,Z7698,Z3103,Z3103⟩⟩,⟨⟨(R u15 Z710 15),(R Z5371 u90 90),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1715,(R Z6530 u64 64),Z1715,Z1715⟩,⟨Z2599,(R Z7282 u64 64),Z2599,Z2599⟩,⟨Z3373,(R Z7842 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5559 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,Z6771,Z1937,Z1937⟩,⟨(R u117 Z2744 117),(R Z7422 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4288 u48 48) u90 90) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 Z1191 32),(R Z5859 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6980,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u57 Z2953 57),(R Z7591 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z5165 u48 48) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1498,Z6314,Z1498,Z1498⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z7224,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3199,Z7721,Z3199,Z3199⟩⟩,⟨⟨Z758,(R Z5403 u90 90),Z758,Z758⟩,⟨Z1789,(R (R Z6566 u30 30) u64 64),Z1789,Z1789⟩,⟨Z2660,(R Z7306 u64 64),Z2660,Z2660⟩,Z3530⟩,⟨⟨(R u53 Z1032 53),Z5681,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1976,Z6798,Z1976,Z1976⟩,⟨(R u53 Z2762 53),Z7442,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4528 u48 48) u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u57 Z1248 57),Z6018,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2221,(R Z6999 u30 30),Z2221,Z2221⟩,⟨(R u57 Z3013 57),(R Z7643 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z5208 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1562 32),Z6370,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2415,Z7243,Z2415,Z2415⟩,⟨Z3245,(R Z7748 u30 30),Z3245,Z3245⟩⟩,⟨⟨Z879,(R Z5446 u91 91),Z879,Z879⟩,⟨(R u4 Z1833 4),Z6654,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2692,(R Z7358 u30 30),Z2692,Z2692⟩,Z3591⟩,⟨⟨(R Z1098 u30 30),(R (R Z5718 u48 48) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2008,(R Z6844 u30 30),Z2008,Z2008⟩,⟨(R u53 Z2820 53),Z7458,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3831⟩⟩,⟨⟨⟨(R Z253 u14 14),(R (R Z4668 u48 48) u112 112),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1394,(R Z6098 u64 64),Z1394,Z1394⟩,⟨Z2241,(R Z7178 u30 30),Z2241,Z2241⟩,⟨Z3084,Z7664,Z3084,Z3084⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),(R (R Z5318 u90 90) u91 91),(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u32 Z1612 32),(R Z6454 u30 30),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2453 u79 79),Z7260,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7786 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z950,(R (R (R Z5489 u48 48) u91 91) u112 112),Z950,Z950⟩,⟨(R u53 Z1874 53),Z6725,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2724 53),(R Z7396 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3642⟩,⟨⟨Z1125,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1125,Z1125⟩,⟨Z2027,Z6913,Z2027,Z2027⟩,⟨(R Z2885 u64 64),Z7483,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1134,Z5804,Z1134,Z1134⟩,⟨Z2034,Z6921,Z2034,Z2034⟩,⟨(R u57 Z2920 57),(R Z7488 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z274 78),Z4688,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u32 Z1401 32),Z6186,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2267 u48 48),Z7184,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3089,Z7682,Z3089,Z3089⟩⟩,⟨⟨(R u78 (R u74 Z691 74) 78),(R Z5331 u90 90),(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6490 u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7266,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3331,(R Z7814 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z968 u91 91),(R Z5496 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1905 117),Z6752,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),Z7402,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4165,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1172,(R (R Z5841 u48 48) u112 112),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6943,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2939 121),Z7540,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z340 4),Z5112,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1473,Z6262,Z1473,Z1473⟩,⟨Z2325,(R Z7201 u64 64),Z2325,Z2325⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7704 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z715 15),(R Z5387 u90 90),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1738 u42 42),(R Z6541 u30 30),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2610,Z7293,Z2610,Z2610⟩,Z3385⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1954,Z6782,Z1954,Z1954⟩,⟨(R u117 Z2751 117),Z7428,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4356 u91 91) u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1209,Z5970,Z1209,Z1209⟩,⟨Z2193,Z6985,Z2193,Z2193⟩,⟨(R u121 Z2977 121),(R Z7626 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z5175 u48 48) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u78 Z1546 78),Z6330,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2382,Z7230,Z2382,Z2382⟩,⟨Z3207,Z7730,Z3207,Z3207⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5408 u90 90) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z6594,Z1808,Z1808⟩,⟨Z2666,Z7335,Z2666,Z2666⟩,Z3540⟩,⟨⟨(R u117 Z1056 117),(R (R Z5690 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1984,Z6822,Z1984,Z1984⟩,⟨(R u117 Z2787 117),(R Z7447 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4616,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1310 u30 30),Z6042,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2226,(R Z7008 u64 64),Z2226,Z2226⟩,⟨(R u121 Z3028 121),(R Z7649 u30 30),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5261 u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u15 Z1569 15),Z6402,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2420 15),(R Z7248 u30 30),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3257,(R (R Z7758 u30 30) u64 64),Z3257,Z3257⟩⟩,⟨⟨Z897,(R Z5459 u91 91),Z897,Z897⟩,⟨(R u68 Z1848 68),Z6678,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2706,Z7365,Z2706,Z2706⟩,Z3613⟩,⟨⟨Z1105,(R (R Z5732 u48 48) u112 112),Z1105,Z1105⟩,⟨Z2013,(R Z6862 u64 64),Z2013,Z2013⟩,⟨(R u117 Z2845 117),Z7464,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1151,(R Z5811 u120 120),Z1151,Z1151⟩,⟨(R Z2056 u48 48),Z6929,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2927 57),Z7510,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4719 u120 120),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u32 Z1407 32),(R Z6196 u30 30),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u106 Z2282 106),Z7188,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3096,(R Z7689 u30 30),Z3096,Z3096⟩⟩,⟨⟨(R u78 (R u74 Z697 74) 78),(R Z5355 u90 90),(R u78 (R u74 Z697 74) 78),(R u78 (R u74 Z697 74) 78)⟩,⟨(R u65 Z1689 65),Z6502,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z7272,Z2560,Z2560⟩,⟨Z3351,Z7827,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5525 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),Z6756,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),Z7409,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4225 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1178,(R (R (R Z5847 u48 48) u112 112) u120 120),Z1178,Z1178⟩,⟨(R u106 Z2164 106),(R Z6961 u30 30),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2944 121),Z7567,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z347 4),Z5130,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1479,Z6286,Z1479,Z1479⟩,⟨Z2344,Z7212,Z2344,Z2344⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7710,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z5395 u90 90),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u106 Z1746 106),(R Z6549 u30 30),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2634,Z7298,Z2634,Z2634⟩,Z3495⟩,⟨⟨(R u68 Z1013 68),Z5576,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1966,Z6786,Z1966,Z1966⟩,⟨(R u53 Z2755 53),(R Z7433 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3746⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4396 u48 48) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1231 u120 120),(R Z5989 u30 30),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2207,Z6990,Z2207,Z2207⟩,⟨(R u57 Z3000 57),Z7634,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z499 15),Z5182,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u32 Z1555 32),(R Z6346 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7236,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R Z3232 u64 64),(R Z7735 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5414 u90 90) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,Z6614,Z1816,Z1816⟩,⟨Z2672,(R Z7343 u30 30),Z2672,Z2672⟩,Z3568⟩,⟨⟨(R u117 Z1064 117),(R Z5694 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1998,Z6831,Z1998,Z1998⟩,⟨(R u53 Z2807 53),(R Z7451 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4632,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1347,(R Z6061 u30 30),Z1347,Z1347⟩,⟨Z2234,Z7031,Z2234,Z2234⟩,⟨Z3052,Z7656,Z3052,Z3052⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R (R (R Z5294 u48 48) u112 112) u120 120),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨Z1594,Z6418,Z1594,Z1594⟩,⟨Z2441,(R Z7252 u30 30),Z2441,Z2441⟩,⟨Z3261,(R (R Z7765 u30 30) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5476 u91 91),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u68 Z1857 68),(R Z6698 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2715 u120 120),Z7373,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3619⟩,⟨⟨Z1114,(R (R Z5737 u48 48) u112 112),Z1114,Z1114⟩,⟨Z2020,Z6902,Z2020,Z2020⟩,⟨(R Z2857 u120 120),Z7471,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4125 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,(R (R Z5820 u48 48) u112 112),Z1158,Z1158⟩,⟨(R Z2079 u120 120),Z6933,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2931 121),Z7518,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z5069 u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u91 91),Z6222,(R (R (R Z1444 u76 76) u90 90) u91 91),(R (R (R Z1444 u76 76) u90 90) u91 91)⟩,⟨Z2302,Z7193,Z2302,Z2302⟩,⟨Z3100,(R Z7695 u30 30),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z707 15),(R Z5362 u90 90),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1703 65),Z6518,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2583,Z7279,Z2583,Z2583⟩,⟨Z3357,Z7837,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z984 4),(R Z5555 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,Z6762,Z1924,Z1924⟩,⟨(R u117 Z2741 117),Z7415,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4268 u90 90),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1182,(R (R Z5851 u48 48) u112 112),Z1182,Z1182⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6973,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u57 Z2948 57),Z7584,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z361 68),Z5137,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1495,Z6306,Z1495,Z1495⟩,⟨Z2348,Z7220,Z2348,Z2348⟩,⟨(R (R Z3181 u30 30) u64 64),Z7715,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z723 15),(R (R (R Z5400 u48 48) u90 90) u112 112),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1765,(R Z6557 u30 30),Z1765,Z1765⟩,⟨Z2647,Z7303,Z2647,Z2647⟩,Z3505⟩,⟨⟨Z1023,(R (R Z5656 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1973,Z6791,Z1973,Z1973⟩,⟨(R u53 Z2759 53),Z7438,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4499 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,Z6006,Z1235,Z1235⟩,⟨Z2217,(R Z6995 u30 30),Z2217,Z2217⟩,⟨(R u57 Z3010 57),Z7640,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z5197 u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z6358,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2412,Z7240,Z2412,Z2412⟩,⟨Z3237,(R (R Z7740 u30 30) u64 64),Z3237,Z3237⟩⟩,⟨⟨Z859,(R (R (R Z5424 u48 48) u91 91) u112 112),Z859,Z859⟩,⟨(R u4 Z1827 4),Z6634,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2679,Z7350,Z2679,Z2679⟩,Z3577⟩,⟨⟨Z1076,Z5699,Z1076,Z1076⟩,⟨Z2004,Z6837,Z2004,Z2004⟩,⟨(R u53 Z2817 53),Z7455,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3828⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z4656 u48 48) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1363,Z6078,Z1363,Z1363⟩,⟨Z2238,Z7173,Z2238,Z2238⟩,⟨(R Z3075 u64 64),Z7660,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z5313 u90 90) u91 91),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6442,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2450 u79 79) u112 112),(R (R Z7256 u30 30) u64 64),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7772,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z938,(R Z5485 u91 91),Z938,Z938⟩,⟨(R u68 Z1863 68),Z6716,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),(R Z7387 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3635⟩,⟨⟨Z1120,Z5794,Z1120,Z1120⟩,⟨Z2024,Z6908,Z2024,Z2024⟩,⟨(R Z2881 u64 64),Z7476,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4144,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1164,Z5837,Z1164,Z1164⟩,⟨Z2083,Z6937,Z2083,Z2083⟩,⟨(R u121 Z2935 121),(R Z7525 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z333 u79 79),(R Z5083 u90 90),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1469 u30 30),Z6238,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2320,Z7197,Z2320,Z2320⟩,⟨Z3104,Z7699,Z3104,Z3104⟩⟩,⟨⟨(R u15 Z711 15),(R (R (R Z5383 u48 48) u90 90) u112 112),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1724,(R Z6532 u64 64),Z1724,Z1724⟩,⟨Z2602,(R Z7289 u64 64),Z2602,Z2602⟩,⟨Z3375,(R Z7845 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z990 4),(R Z5562 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1939,Z6775,Z1939,Z1939⟩,⟨(R u117 Z2745 117),Z7423,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4300 u90 90) u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1195,Z5872,Z1195,Z1195⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6981 u64 64),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u57 Z2955 57),(R (R Z7596 u30 30) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z371 68),Z5167,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1499,Z6316,Z1499,Z1499⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z7226 u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3200,(R Z7722 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5404 u90 90) u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1794,(R (R Z6568 u30 30) u64 64),Z1794,Z1794⟩,⟨Z2661,Z7312,Z2661,Z2661⟩,Z3531⟩,⟨⟨(R u53 Z1033 53),Z5685,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1977,Z6800,Z1977,Z1977⟩,⟨(R u53 Z2763 53),(R Z7443 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4536,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1279 121),Z6022,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R (R Z7000 u30 30) u64 64),Z2222,Z2222⟩,⟨(R u57 Z3014 57),(R Z7644 u30 30),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5215 u48 48) u91 91) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z6374,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u15 Z2416 15),Z7244,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3246,(R Z7750 u30 30),Z3246,Z3246⟩⟩,⟨⟨Z882,(R (R (R Z5447 u48 48) u91 91) u112 112),Z882,Z882⟩,⟨(R u4 Z1834 4),Z6658,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2694,(R Z7359 u30 30),Z2694,Z2694⟩,Z3593⟩,⟨⟨(R Z1100 u30 30),(R Z5721 u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2009,(R (R Z6847 u30 30) u64 64),Z2009,Z2009⟩,⟨(R u53 Z2821 53),Z7459,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3833⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z4669 u48 48) u112 112),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1395 32),Z6170,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2242,Z7179,Z2242,Z2242⟩,⟨Z3085,Z7665,Z3085,Z3085⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R (R Z5320 u48 48) u90 90) u91 91) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1614 32),Z6466,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7261,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7795 u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z956,(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),Z956,Z956⟩,⟨(R u53 Z1879 53),Z6727,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),(R Z7397 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3644⟩,⟨⟨Z1126,(R (R Z5799 u48 48) u112 112),Z1126,Z1126⟩,⟨Z2028,Z6914,Z2028,Z2028⟩,⟨(R u57 Z2914 57),Z7484,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1135,(R Z5807 u120 120),Z1135,Z1135⟩,⟨Z2040,Z6923,Z2040,Z2040⟩,⟨(R u57 Z2921 57),Z7490,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z277 u66 66),(R Z4696 u120 120),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1404,Z6190,Z1404,Z1404⟩,⟨(R (R Z2268 u42 42) u48 48),Z7185,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3091,(R Z7686 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u78 Z694 78),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6493 u30 30),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7268,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3337,(R Z7816 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z969 u91 91),(R Z5500 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1907 117),Z6753,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z7403,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4167,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1174,(R (R Z5842 u48 48) u112 112),Z1174,Z1174⟩,⟨(R u121 Z2121 121),Z6944,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2940 121),Z7553,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z341 4),Z5114,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1474,Z6266,Z1474,Z1474⟩,⟨Z2334,Z7204,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7705,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z5388 u90 90),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u106 Z1740 106),(R Z6542 u30 30),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2611,Z7295,Z2611,Z2611⟩,Z3488⟩,⟨⟨(R u68 Z1008 68),(R (R Z5569 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1961,(R Z6783 u30 30),Z1961,Z1961⟩,⟨(R u117 Z2752 117),Z7430,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4360 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1211,Z5974,Z1211,Z1211⟩,⟨Z2194,Z6986,Z2194,Z2194⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7629 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z5176 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6334,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u78 Z2383 78),Z7232,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3208,(R Z7731 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z819 1),(R Z5409 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1813,(R Z6600 u64 64),Z1813,Z1813⟩,⟨Z2667,Z7340,Z2667,Z2667⟩,Z3543⟩,⟨⟨(R u117 Z1058 117),(R (R Z5691 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1986,Z6823,Z1986,Z1986⟩,⟨(R u117 Z2788 117),(R Z7448 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4621 u48 48) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1311 u10 10) u30 30),Z6046,(R (R Z1311 u10 10) u30 30),(R (R Z1311 u10 10) u30 30)⟩,⟨Z2230,(R Z7021 u64 64),Z2230,Z2230⟩,⟨(R u121 Z3036 121),(R Z7650 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z634 78),Z5267,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u15 Z1570 15),Z6406,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u15 Z2421 15),(R Z7249 u30 30),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3258,(R Z7760 u30 30),Z3258,Z3258⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R Z5462 u91 91),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u68 Z1851 68),Z6682,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2707,Z7366,Z2707,Z2707⟩,Z3614⟩,⟨⟨Z1107,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1107,Z1107⟩,⟨Z2014,(R Z6873 u64 64),Z2014,Z2014⟩,⟨(R u117 Z2846 117),Z7465,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1153,(R Z5812 u120 120),Z1153,Z1153⟩,⟨Z2060,Z6930,Z2060,Z2060⟩,⟨(R u57 Z2928 57),(R Z7512 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z304,Z5061,Z304,Z304⟩,⟨Z1418,Z6202,Z1418,Z1418⟩,⟨(R (R Z2293 u76 76) u112 112),Z7190,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3097,(R Z7691 u30 30),Z3097,Z3097⟩⟩,⟨⟨(R u78 Z698 78),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1692 65),Z6506,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z7274,Z2576,Z2576⟩,⟨Z3352,(R Z7829 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z978 4),Z5530,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),Z6758,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),Z7412,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4228 u48 48) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1179,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1179,Z1179⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6968,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u121 Z2945 121),(R Z7568 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z5131 u48 48) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1484,Z6294,Z1484,Z1484⟩,⟨Z2345,Z7213,Z2345,Z2345⟩,⟨Z3158,(R Z7711 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z720 15),(R (R (R Z5397 u48 48) u90 90) u112 112),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u106 Z1749 106),(R Z6550 u30 30),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2635,Z7299,Z2635,Z2635⟩,Z3498⟩,⟨⟨(R u68 Z1015 68),(R Z5582 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1967,Z6787,Z1967,Z1967⟩,⟨(R u53 Z2756 53),(R Z7434 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3749⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4488 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5990 u30 30),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2212,(R Z6991 u64 64),Z2212,Z2212⟩,⟨(R u57 Z3001 57),Z7635,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z5183 u120 120),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z6348 u64 64),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7237 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R Z3233 u64 64),(R Z7736 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5415 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z6618,Z1818,Z1818⟩,⟨Z2673,Z7344,Z2673,Z2673⟩,Z3570⟩,⟨⟨(R u117 Z1065 117),Z5695,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1999,Z6832,Z1999,Z1999⟩,⟨(R u53 Z2808 53),(R (R Z7452 u30 30) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4641,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1349,(R Z6062 u30 30),Z1349,Z1349⟩,⟨Z2235,Z7034,Z2235,Z2235⟩,⟨Z3072,Z7657,Z3072,Z3072⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z5295 u48 48) u112 112),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6422,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2444,(R Z7253 u30 30),Z2444,Z2444⟩,⟨Z3263,(R (R Z7767 u30 30) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R Z5478 u91 91),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨(R u68 Z1859 68),Z6702,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2716,Z7375,Z2716,Z2716⟩,Z3620⟩,⟨⟨Z1116,(R Z5739 u120 120),Z1116,Z1116⟩,⟨Z2021,Z6905,Z2021,Z2021⟩,⟨Z2875,Z7472,Z2875,Z2875⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4127 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1160,(R (R Z5821 u48 48) u112 112),Z1160,Z1160⟩,⟨(R (R Z2080 u112 112) u120 120),Z6934,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z2932 121),Z7520,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z329 u79 79),(R Z5074 u90 90),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),Z6224,(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R (R Z1445 u76 76) u91 91) u96 96)⟩,⟨Z2316,Z7194,Z2316,Z2316⟩,⟨Z3101,(R (R Z7696 u30 30) u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z708 15),(R (R (R Z5366 u48 48) u90 90) u112 112),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1706,Z6522,Z1706,Z1706⟩,⟨Z2585,Z7280,Z2585,Z2585⟩,⟨Z3359,(R Z7839 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z986 4),Z5556,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1928,Z6764,Z1928,Z1928⟩,⟨(R u117 Z2742 117),Z7417,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R (R Z4285 u48 48) u90 90) u112 112),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u32 Z1184 32),(R (R Z5852 u48 48) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u106 Z2176 106),Z6978,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2950 57),Z7586,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z5141 u48 48) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1496,(R Z6309 u30 30),Z1496,Z1496⟩,⟨Z2356,Z7221,Z2356,Z2356⟩,⟨(R (R Z3182 u30 30) u64 64),Z7719,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z724 15),(R (R (R Z5401 u48 48) u90 90) u112 112),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1782,(R Z6561 u30 30),Z1782,Z1782⟩,⟨Z2649,Z7304,Z2649,Z2649⟩,Z3527⟩,⟨⟨(R u53 Z1027 53),(R (R Z5673 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1974,Z6794,Z1974,Z1974⟩,⟨(R u53 Z2760 53),Z7440,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4508,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),Z6010,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2219,(R Z6997 u30 30),Z2219,Z2219⟩,⟨(R u57 Z3011 57),Z7641,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5201 u48 48) u90 90) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1560 32),(R Z6361 u30 30),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2413,Z7241,Z2413,Z2413⟩,⟨Z3243,(R Z7742 u30 30),Z3243,Z3243⟩⟩,⟨⟨Z864,(R Z5428 u91 91),Z864,Z864⟩,⟨(R u4 Z1828 4),Z6642,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2684,(R Z7352 u64 64),Z2684,Z2684⟩,Z3586⟩,⟨⟨Z1088,(R Z5704 u120 120),Z1088,Z1088⟩,⟨Z2005,(R Z6838 u64 64),Z2005,Z2005⟩,⟨(R u53 Z2818 53),Z7456,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3829⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R (R Z4659 u48 48) u112 112) u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1364,Z6082,Z1364,Z1364⟩,⟨Z2239,Z7176,Z2239,Z2239⟩,⟨(R Z3078 u64 64),Z7661,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z5315 u90 90) u91 91),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z6450,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R (R Z2451 u79 79) u112 112),Z7257,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7776,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z940,(R Z5486 u91 91),Z940,Z940⟩,⟨(R u68 Z1864 68),Z6719,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),(R Z7394 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3639⟩,⟨⟨Z1123,(R (R Z5796 u48 48) u112 112),Z1123,Z1123⟩,⟨Z2025,Z6909,Z2025,Z2025⟩,⟨(R Z2883 u64 64),Z7477,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4148,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1165,(R (R Z5838 u48 48) u112 112),Z1165,Z1165⟩,⟨(R u57 Z2095 57),Z6938,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),(R Z7528 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z334,(R Z5090 u91 91),Z334,Z334⟩,⟨(R Z1470 u30 30),Z6250,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2321,Z7198,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7701,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z5384 u90 90),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1734 u42 42),(R Z6533 u30 30),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2605,Z7290,Z2605,Z2605⟩,⟨Z3380,(R Z7847 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z999 68),Z5564,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1942,Z6779,Z1942,Z1942⟩,⟨(R u117 Z2747 117),(R Z7424 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4328 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u32 Z1197 32),Z5954,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6982 u30 30),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 Z2973 121),Z7599,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z5172 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u78 Z1534 78),Z6318,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u106 Z2379 106),Z7227,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3203,Z7724,Z3203,Z3203⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5405 u90 90),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1802,Z6570,Z1802,Z1802⟩,⟨Z2662,Z7332,Z2662,Z2662⟩,Z3534⟩,⟨⟨(R u53 Z1038 53),(R (R Z5687 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1979,Z6818,Z1979,Z1979⟩,⟨(R u117 Z2784 117),(R Z7444 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4548,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z6026 u64 64),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨Z2223,Z7003,Z2223,Z2223⟩,⟨(R u57 Z3015 57),(R Z7645 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5220 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1565 15),Z6386,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2417 15),Z7245,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3247,(R (R Z7753 u30 30) u64 64),Z3247,Z3247⟩⟩,⟨⟨Z885,(R Z5451 u91 91),Z885,Z885⟩,⟨(R u4 Z1836 4),Z6662,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2695,(R Z7360 u30 30),Z2695,Z2695⟩,Z3594⟩,⟨⟨(R Z1101 u30 30),Z5723,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2010,Z6850,Z2010,Z2010⟩,⟨(R u53 Z2822 53),(R Z7460 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z4672 u48 48) u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1398,Z6174,Z1398,Z1398⟩,⟨Z2250,Z7180,Z2250,Z2250⟩,⟨Z3086,Z7671,Z3086,Z3086⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z5322 u90 90) u91 91),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1623 32),Z6474,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7262,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3317,(R Z7796 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5491 u48 48) u91 91) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1885 53),Z6728,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2726 53),Z7399,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3651⟩,⟨⟨Z1127,(R (R Z5800 u48 48) u112 112),Z1127,Z1127⟩,⟨Z2029,(R Z6916 u64 64),Z2029,Z2029⟩,⟨(R u57 Z2916 57),(R Z7485 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26201 ok26201)
