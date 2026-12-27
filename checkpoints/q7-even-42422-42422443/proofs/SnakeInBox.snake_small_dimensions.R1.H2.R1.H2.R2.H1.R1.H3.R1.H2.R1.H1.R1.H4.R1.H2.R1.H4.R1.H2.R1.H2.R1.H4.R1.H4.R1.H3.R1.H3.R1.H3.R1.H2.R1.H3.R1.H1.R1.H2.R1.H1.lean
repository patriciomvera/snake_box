import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s36823 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1040505) (lf 7674692289463813898254) (lf 155653)) (node (lf 8486322024707362447494) (lf 981902375571374166) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 139650796044462) (lf 8043618185729653817398) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332555767885) (lf 1022399588717477908) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 13624254603) (lf 3375405) (lf 8117459186528457113620) (lf 13624254603)) (node (lf 34637770711055) (lf 95665565057054) (lf 34637770711055) (lf 34637770711055)) (node (lf 8486466157489704943750) (lf 1144016568390189114) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280612) (lf 1130524463487221792) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 12013723795) (lf 3293529) (lf 891813891624452152) (lf 12013723795)) (node (lf 103916265447589) (lf 125352379449374) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322920481182758518798) (lf 1144027563506466894) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1126030763894587562) (lf 1044959922079203408) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 1279072875734892564) (lf 131950321729566) (lf 8117396146029278461990) (lf 1279072875734892564)) (node (lf 11585104751532957909034) (lf 95665833803822) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 102762974726248130400518164) (lf 1144034160576233562) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1859763) (lf 6936804511016068513804) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335443) (lf 3326211) (lf 6789077440436839301140) (lf 1335443)) (node (lf 15637749927) (lf 1035951068658057312) (lf 15637749927) (lf 15637749927)) (node (lf 499745) (lf 1144014369366638646) (lf 499745) (lf 499745)) (node (lf 15101288663) (lf 124804905746454) (lf 15101288663) (lf 15101288663))) (node (node (lf 7527046280383705464964) (lf 3408183) (lf 6493974572352735019030) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 100063611633694) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027399365) (lf 963882478497087564) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777095) (lf 1022421580158320678) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 47832447049751) (lf 3457383) (lf 1044949473094860880) (lf 47832447049751)) (node (lf 34638441930791) (lf 8264961094718503436332) (lf 34638441930791) (lf 34638441930791)) (node (lf 1712209) (lf 1035951066443415636) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 5903624713299868942348) (lf 8523735087) (lf 8523735087))) (node (node (lf 270353) (lf 95665833492485) (lf 8117423173124600873008) (lf 270353)) (node (lf 4094124077) (lf 1080959576402952238) (lf 4094124077) (lf 4094124077)) (node (lf 14430134423) (lf 1035953266943115364) (lf 14430134423) (lf 14430134423)) (node (lf 8523817079) (lf 6493920524759159963662) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1171591) (lf 3326221) (lf 6493974571253223391252) (lf 1171591)) (node (lf 11611234443) (lf 1144039658738401380) (lf 11611234443) (lf 11611234443)) (node (lf 55530236715075) (lf 1080963974449463350) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332555800657) (lf 137999447965728) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7600842263877932630150) (lf 3195205) (lf 8117396137233185439766) (lf 7600842263877932630150)) (node (lf 132503030849705) (lf 1080976068271767582) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698537163) (lf 9371981929517390020684) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642341) (lf 1022420481854636088) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3825410069) (lf 3506547) (lf 7674674284960909033504) (lf 3825410069)) (node (lf 105015642841255) (lf 1008900882853265452) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556937) (lf 139646433460308) (lf 123709085556937) (lf 123709085556937)) (node (lf 7583965233) (lf 6789077436038792790028) (lf 7583965233) (lf 7583965233))) (node (node (lf 1351717) (lf 102263507550266) (lf 7674701321951836094524) (lf 1351717)) (node (lf 103916399665325) (lf 837768495059386420) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709622509721) (lf 1022395190134030348) (lf 123709622509721) (lf 123709622509721)) (node (lf 1144050110474928310) (lf 8117243010447808053262) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1187973) (lf 3522845) (lf 8560081965106489327636) (lf 1187973)) (node (lf 103915728511147) (lf 139647037456504) (lf 103915728511147) (lf 103915728511147)) (node (lf 1630279) (lf 963872582892437562) (lf 1630279) (lf 1630279)) (node (lf 123709890961617) (lf 1022407286104293408) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11879456911) (lf 3211601) (lf 855771900465889312) (lf 11879456911)) (node (lf 12148170915) (lf 8322187294) (lf 12148170915) (lf 12148170915)) (node (lf 121510062301387) (lf 963883578277150798) (lf 121510062301387) (lf 121510062301387)) (node (lf 893003) (lf 1022424880303865918) (lf 893003) (lf 893003))) (node (node (lf 120409073868939) (lf 3539325) (lf 8117450185926272122912) (lf 120409073868939)) (node (lf 8120639541) (lf 819750798014988334) (lf 8120639541) (lf 8120639541)) (node (lf 6107619411) (lf 117656066654294) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 1044919785341386764) (lf 811059) (lf 811059))) (node (node (lf 8412526037914533249156) (lf 113258624155726) (lf 8117504248913009967172) (lf 8412526037914533249156)) (node (lf 8523341855) (lf 1008905280899776564) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439131) (lf 1044959917515800588) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389566525) (lf 7674566188674247294990) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 548899) (lf 8389599345) (lf 7305766415188206534670) (lf 548899)) (node (lf 3288670247) (lf 1080981567373705302) (lf 3288670247) (lf 3288670247)) (node (lf 4228358193) (lf 8043699250522946633782) (lf 4228358193) (lf 4228358193)) (node (lf 6510321741) (lf 1022413882368851988) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476885643) (lf 3522861) (lf 8117540251321749930004) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 1008905279020367902) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5973286983) (lf 927853681478058060) (lf 5973286983) (lf 5973286983)) (node (lf 128108474179749) (lf 1022418281489170468) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7748434236364146507923) (lf 3440987) (lf 891816090647707708) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 126451891093534) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912858300559) (lf 1026938369496236116) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693645) (lf 1044959922884509788) (lf 7315693645) (lf 7315693645))) (node (node (lf 34636831121423) (lf 8926494750) (lf 7969849215037097885734) (lf 34636831121423)) (node (lf 103916399648939) (lf 963865986091106350) (lf 103916399648939) (lf 103916399648939)) (node (lf 12618104419557713788950) (lf 1026943868396666976) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389599349) (lf 8117396131735627300876) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 106501) (lf 3547567) (lf 8117243013746342936596) (lf 106501)) (node (lf 12416589993) (lf 123154228805728) (lf 12416589993) (lf 12416589993)) (node (lf 401441) (lf 963870384137617462) (lf 401441) (lf 401441)) (node (lf 17114603735) (lf 1022413882503069718) (lf 17114603735) (lf 17114603735))) (node (node (lf 25840603766799) (lf 3277113) (lf 7674566193072293806102) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 927843783054671902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15638077641) (lf 8855419052257054507084) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 1022435873809694758) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 84023517546408279848181766) (lf 3359083) (lf 7010510433512864399392) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855654) (lf 837764097012875308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 101553901350691461298487368) (lf 1080989262411497556) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175194319) (lf 6936642381429482881036) (lf 16175194319) (lf 16175194319))) (node (node (lf 15033704600) (lf 1144009971924451374) (lf 8560280138883256778800) (lf 15033704600)) (node (lf 4094124077) (lf 1144009971320455214) (lf 4094124077) (lf 4094124077)) (node (lf 9076770979996205891734) (lf 1144039658134372452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 7969660050658608447502) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 598023) (lf 3178773) (lf 7231844334202947633172) (lf 598023)) (node (lf 12550758563) (lf 126452763689062) (lf 12550758563) (lf 12550758563)) (node (lf 55531042086981) (lf 918836586618650682) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332555735073) (lf 124806919045176) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1140973581) (lf 3211591) (lf 7231979443291280621590) (lf 1140973581)) (node (lf 797232803100295312) (lf 113255335444510) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8043708269824413548682) (lf 112158508515404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789404873) (lf 1022431476971077688) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5973155865) (lf 3408249) (lf 7010609512704666730528) (lf 5973155865)) (node (lf 135802505322647) (lf 1144008871808794668) (lf 135802505322647) (lf 135802505322647)) (node (lf 132505178579089) (lf 8855446079352376918102) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 7674521151578461880332) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 55528894341157) (lf 927853682484691020) (lf 8117450201319434911804) (lf 55528894341157)) (node (lf 103916332548268) (lf 927840487338524724) (lf 103916332548268) (lf 103916332548268)) (node (lf 119311374549144) (lf 137999045197836) (lf 119311374549144) (lf 119311374549144)) (node (lf 8121032761) (lf 828747003361427470) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1253521) (lf 3473695) (lf 7674674278363839266836) (lf 1253521)) (node (lf 103915728511141) (lf 139647037456508) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217785703672605851654) (lf 981886981670387770) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013430876934635680) (lf 1022420480244023328) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 14026940557) (lf 3473749) (lf 972865490777735200) (lf 14026940557)) (node (lf 12550824099) (lf 1035945568885194782) (lf 12550824099) (lf 12550824099)) (node (lf 121509793849485) (lf 981897976786665550) (lf 121509793849485) (lf 121509793849485)) (node (lf 811051) (lf 1044959920871243838) (lf 811051) (lf 811051))) (node (node (lf 119859250946186) (lf 3441023) (lf 8560226086891635212320) (lf 119859250946186)) (node (lf 833265998702641304) (lf 8855274920576303972398) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14698569923) (lf 1008926171352268890) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 7010483400919983849484) (lf 2056437) (lf 2056437))) (node (node (lf 88858040197222780681601030) (lf 119855693643860) (lf 8117540284307098763344) (lf 88858040197222780681601030)) (node (lf 69823216705583) (lf 9371972909123995729972) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224362949183415074970) (lf 1022405085873045518) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852565098911132447113276) (lf 8117306060842591354894) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335429) (lf 1024113) (lf 8117450176030667472910) (lf 1335429)) (node (lf 3825541157) (lf 117656066375685) (lf 3825541157) (lf 3825541157)) (node (lf 516153) (lf 8043708257722201391158) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 1022421578950361108) (lf 8389369941) (lf 8389369941))) (node (node (lf 3020005387) (lf 3457327) (lf 828747003898298390) (lf 3020005387)) (node (lf 97318524510351) (lf 1144013269854748702) (lf 97318524510351) (lf 97318524510351)) (node (lf 7047028805) (lf 1008918473160163404) (lf 7047028805) (lf 7047028805)) (node (lf 1044961022799544484) (lf 1022425978070679588) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 83418980840614172431630340) (lf 3318163) (lf 891817190159335486) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 131949717749790) (lf 134702322458773) (lf 134702322458773)) (node (lf 131405666967695) (lf 117656066375764) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315497005) (lf 5903597691702104670220) (lf 7315497005) (lf 7315497005))) (node (node (lf 10551816850933027094542) (lf 1080958477495304236) (lf 8117396151526836600880) (lf 10551816850933027094542)) (node (lf 105015911211163) (lf 8855446057362144362542) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441748119) (lf 1035951067919859808) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 8117423153333391573004) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1155205) (lf 3227913) (lf 828747003764080660) (lf 1155205)) (node (lf 3154485291) (lf 1035953267681312868) (lf 3154485291) (lf 3154485291)) (node (lf 13624713411) (lf 1008906380142968886) (lf 13624713411) (lf 13624713411)) (node (lf 17114554575) (lf 1022424877619511318) (lf 17114554575) (lf 17114554575))) (node (node (lf 81605370651179753903570950) (lf 3440955) (lf 6936723451720333836310) (lf 81605370651179753903570950)) (node (lf 8781505959233624260750) (lf 1008908577555300382) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231115) (lf 1008918475039309900) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266394278) (lf 1022420481317765168) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 963870386017198214) (lf 3506539) (lf 7010555469509138186272) (lf 963870386017198214)) (node (lf 105015777091763) (lf 981879282807242796) (lf 105015777091763) (lf 105015777091763)) (node (lf 101553901350691461298454544) (lf 1080990361923141716) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911023) (lf 7969660049559096819724) (lf 16040911023) (lf 16040911023))) (node (node (lf 1335331) (lf 98965107212340) (lf 8117414170323392626744) (lf 1335331)) (node (lf 499765) (lf 7896026217641687826484) (lf 499765) (lf 499765)) (node (lf 66526963769431) (lf 9372026979807314968678) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 6124994650483552600078) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 598033) (lf 3162391) (lf 8117288049742616723476) (lf 598033)) (node (lf 24741897609229) (lf 131950321827952) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115943860034904068) (lf 927843785873408058) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510288929) (lf 138001461231678) (lf 6510288929) (lf 6510288929))) (node (node (lf 2214731789) (lf 3375437) (lf 8117423158830949711894) (lf 2214731789)) (node (lf 1080961228892078224) (lf 113257751363614) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 51132727140365) (lf 981897974504915022) (lf 51132727140365) (lf 51132727140365)) (node (lf 1080992019110461608) (lf 1044959920468590648) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14563877015) (lf 3187075) (lf 8560136014899087638560) (lf 14563877015)) (node (lf 9076626847213796245654) (lf 6863008546213539004462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8265082710607389065360) (lf 1026938370838528086) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507124760752) (lf 747682209934393356) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 88255274414894044227608580) (lf 112159246712908) (lf 8117504244514963456060) (lf 88255274414894044227608580)) (node (lf 4228341807) (lf 98964100251700) (lf 4228341807) (lf 4228341807)) (node (lf 12765696388745191374922) (lf 1022413881831981068) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1024123) (lf 891797398144729102) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1646745) (lf 3195173) (lf 7231970434992514236436) (lf 1646745)) (node (lf 846773498580123812) (lf 94566321848350) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 118211393151171) (lf 1026922977944174650) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892579) (lf 1022424878290599968) (lf 1892579) (lf 1892579))) (node (node (lf 7674638256168252850316) (lf 3424599) (lf 855775199000772646) (lf 7674638256168252850316)) (node (lf 33538930286613) (lf 1080983764853276702) (lf 33538930286613) (lf 33538930286613)) (node (lf 121509793800333) (lf 8855464089352839921742) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056431) (lf 1022438074846249028) (lf 2056431) (lf 2056431))) (node (node (lf 6241394709) (lf 95666571690014) (lf 6789194542823244169252) (lf 6241394709)) (node (lf 101717040758936) (lf 8265060175009817395246) (lf 101717040758936) (lf 101717040758936)) (node (lf 51133264076869) (lf 1026940570130219098) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056439) (lf 8560009903114404757516) (lf 2056439) (lf 2056439))) (node (node (lf 100617059377319) (lf 123154362794068) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216607263) (lf 1080962874669400116) (lf 69823216607263) (lf 69823216607263)) (node (lf 68725987057755) (lf 1022418280012775438) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114783935) (lf 7010555459613533536270) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 1597575) (lf 991329) (lf 8560280120191559106574) (lf 1597575)) (node (lf 7046897705) (lf 119855693889626) (lf 7046897705) (lf 7046897705)) (node (lf 4094107681) (lf 1026920777310175286) (lf 4094107681) (lf 4094107681)) (node (lf 15034196186) (lf 1022435872601735188) (lf 15034196186) (lf 15034196186))) (node (node (lf 81000834017446539126980612) (lf 3375413) (lf 891797398681600022) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 100061195714590) (lf 131404458762415) (lf 131404458762415)) (node (lf 13490512069) (lf 112158239785036) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 1044959919126413348) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 810731505810817156) (lf 3457381) (lf 990899680496549956) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 139646433460254) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 13893165199) (lf 1080983764853276756) (lf 13893165199) (lf 13893165199)) (node (lf 8523735143) (lf 7969633027961332547596) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214846481) (lf 963865986829303854) (lf 7674692308155511570480) (lf 2214846481)) (node (lf 9224218816401005428890) (lf 1026916380874407982) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135804250415303) (lf 123153624793184) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 8560280119092047478796) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 122887) (lf 3178765) (lf 936833394821169172) (lf 122887)) (node (lf 3959775243) (lf 125353386246244) (lf 3959775243) (lf 3959775243)) (node (lf 14161633475) (lf 1026920778920919094) (lf 14161633475) (lf 14161633475)) (node (lf 139653010899150) (lf 1022438071759241238) (lf 139653010899150) (lf 139653010899150))) (node (node (lf 113811198713999) (lf 3350935) (lf 7010555464011580047382) (lf 113811198713999)) (node (lf 7583703085) (lf 1144016568389681182) (lf 7583703085) (lf 7583703085)) (node (lf 13758980291) (lf 9371972922318135263308) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243941) (lf 1022425978875985968) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214797335) (lf 3359091) (lf 8560081971703559094304) (lf 2214797335)) (node (lf 135802505339063) (lf 963864886579478572) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912858316945) (lf 131949717749844) (lf 114912858316945) (lf 114912858316945)) (node (lf 1974385) (lf 5903633720499123699724) (lf 1974385) (lf 1974385))) (node (node (lf 12013838499) (lf 100064484589622) (lf 8117459206319666413624) (lf 12013838499)) (node (lf 1024061) (lf 819754096549871668) (lf 1024061) (lf 1024061)) (node (lf 103972048106303450790821912) (lf 131949717815408) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114783927) (lf 7010438366023221690382) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1187975) (lf 3326231) (lf 8117315071340380995604) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 8926494840) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412634141899923931268) (lf 102262903570490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101304993) (lf 124809066528856) (lf 15101304993) (lf 15101304993))) (node (node (lf 5436088337) (lf 3408207) (lf 747685509408800800) (lf 5436088337)) (node (lf 3959840803) (lf 125351037141022) (lf 3959840803) (lf 3959840803)) (node (lf 100344827939109294114947084) (lf 113258019848270) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992018976014504) (lf 972880880249536572) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12416458905) (lf 3416479) (lf 7969849211738563002400) (lf 12416458905)) (node (lf 3825655861) (lf 8043600166933097791534) (lf 3825655861) (lf 3825655861)) (node (lf 8855446076609772716176) (lf 1035945570361720918) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958515) (lf 855768600991481868) (lf 958515) (lf 958515))) (node (node (lf 99517413531813) (lf 1035941173053407310) (lf 8117450202418946539582) (lf 99517413531813)) (node (lf 4228309023) (lf 963869284357554228) (lf 4228309023) (lf 4228309023)) (node (lf 1558312547387064394) (lf 1022425976460066828) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2089211) (lf 6493974567954688507918) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1006739467) (lf 3211559) (lf 7231979442191768993812) (lf 1006739467)) (node (lf 1433647) (lf 963865983540641822) (lf 1433647) (lf 1433647)) (node (lf 7896134315035445444742) (lf 1080966173204283450) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731139018789) (lf 1022435873407041568) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403094675) (lf 3178841) (lf 936845489851727920) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 123153356161054) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990904631520952460) (lf 1080977168320561230) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859755) (lf 1022438074980466758) (lf 1859755) (lf 1859755))) (node (node (lf 4093812749) (lf 8926167070) (lf 8117360117232259432486) (lf 4093812749)) (node (lf 94905178124558541550665770) (lf 927837188803641390) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 102762974726248130400632900) (lf 1080983765390327898) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056419) (lf 7231916387398939181068) (lf 2056419) (lf 2056419))) (node (node (lf 127005875364007) (lf 9060679764) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551833775) (lf 1144013269855338548) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241869909) (lf 1022431474152505358) (lf 6241869909) (lf 6241869909)) (node (lf 8523849825) (lf 7010591488410552565774) (lf 8523849825) (lf 8523849825)))))) (node (node (node (node (node (lf 155659) (lf 8523751521) (lf 8117414147233648443406) (lf 155659)) (node (lf 8486322024707295297670) (lf 1008923973335646294) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 139650796011694) (lf 837769594302578742) (lf 139650796011694) (lf 139650796011694)) (node (lf 68725987057749) (lf 124804905730068) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 10403045515) (lf 3391789) (lf 7969930269934786052116) (lf 10403045515)) (node (lf 91276186993368266130636814) (lf 95665833492510) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1646665) (lf 1144016568390221882) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 1044959918857977888) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14161207443) (lf 3342681) (lf 972878684917268536) (lf 14161207443)) (node (lf 103916265447573) (lf 125352647884830) (lf 103916265447573) (lf 103916265447573)) (node (lf 12322920480632667160590) (lf 1144027563506499662) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194661) (lf 990910671921840216) (lf 7584194661) (lf 7584194661))) (node (node (lf 1279072875734892556) (lf 131950455947294) (lf 8560118003799113007142) (lf 1279072875734892556)) (node (lf 105016045559987) (lf 1144009971320127534) (lf 105016045559987) (lf 105016045559987)) (node (lf 1761367) (lf 1144034160576266330) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 7010591487311040937996) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597587) (lf 3416479) (lf 6936651393026784149524) (lf 1597587)) (node (lf 11879653541) (lf 1080987064931844192) (lf 11879653541) (lf 11879653541)) (node (lf 3825606689) (lf 8043744286519220420662) (lf 3825606689) (lf 3825606689)) (node (lf 15101288655) (lf 1022405086409916438) (lf 15101288655) (lf 15101288655))) (node (node (lf 918828891447050372) (lf 3424567) (lf 6789122477532624715798) (lf 918828891447050372)) (node (lf 131404458746023) (lf 100063880069150) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564270277) (lf 963882478765523020) (lf 14564270277) (lf 14564270277)) (node (lf 131407277777063) (lf 1022424878693253158) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 84022336846697872777953286) (lf 3506535) (lf 990910675612827736) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 819749698503360556) (lf 34638441930775) (lf 34638441930775)) (node (lf 53331750412365) (lf 123153356161108) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 6051198665889813790732) (lf 7449731119) (lf 7449731119))) (node (node (lf 794657) (lf 95666438111278) (lf 7674728336952530599984) (lf 794657)) (node (lf 499771) (lf 9372026949020989390894) (lf 499771) (lf 499771)) (node (lf 16577650887) (lf 1080989262948466788) (lf 16577650887) (lf 16577650887)) (node (lf 8121147495) (lf 6789068429939049660430) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1237127) (lf 3162383) (lf 6789122476433113088020) (lf 1237127)) (node (lf 11745452195) (lf 1080990363466727526) (lf 11745452195) (lf 11745452195)) (node (lf 55531042021443) (lf 100063880609846) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510321753) (lf 124805576867876) (lf 6510321753) (lf 6510321753))) (node (node (lf 927837190414786694) (lf 3260741) (lf 7010609507207108591638) (lf 927837190414786694)) (node (lf 132503030849681) (lf 112158239719454) (lf 132503030849681) (lf 132503030849681)) (node (lf 13893197963) (lf 1080976068808933452) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487591464) (lf 1022421581366280248) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5972893717) (lf 3539315) (lf 7969822190140798730272) (lf 5972893717)) (node (lf 105015642841239) (lf 1035922480349102124) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178579145) (lf 8855419057754612645974) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 6936651388628737638412) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 55528357404707) (lf 102263507845178) (lf 7969849227131725791292) (lf 55528357404707)) (node (lf 103916332548268) (lf 8265060178308352278580) (lf 103916332548268) (lf 103916332548268)) (node (lf 123159866687688) (lf 1022398488668962828) (lf 123159866687688) (lf 123159866687688)) (node (lf 8121147481) (lf 720660612304338958) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1253509) (lf 3359007) (lf 6936804515414115024916) (lf 1253509)) (node (lf 97318390292621) (lf 139646433460229) (lf 97318390292621) (lf 97318390292621)) (node (lf 56630687899719) (lf 963872583160873018) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709890961569) (lf 1022408385615937568) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 14026940559) (lf 3244369) (lf 882793498230161440) (lf 14026940559)) (node (lf 12148170899) (lf 139646433132574) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082829) (lf 8486484171881704013902) (lf 114912724082829) (lf 114912724082829)) (node (lf 892971) (lf 1022425979815510078) (lf 892971) (lf 892971))) (node (node (lf 102264984453258) (lf 3359103) (lf 8117459193125526880288) (lf 102264984453258)) (node (lf 94300641405253634983526424) (lf 9371765740242601426990) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14698602707) (lf 1144031961552978006) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 6493974566855176880140) (lf 679987) (lf 679987))) (node (node (lf 1368103) (lf 113258758373454) (lf 8560280149878373056580) (lf 1368103)) (node (lf 34638576148527) (lf 8486529193584326639668) (lf 34638576148527) (lf 34638576148527)) (node (lf 14698569931) (lf 1022398488803180558) (lf 14698569931) (lf 14698569931)) (node (lf 8389501021) (lf 7969714093854136991758) (lf 8389501021) (lf 8389501021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389599329) (lf 7674701296663068655630) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 117655797940229) (lf 3825541159) (lf 3825541159)) (node (lf 4228358177) (lf 918834387595395126) (lf 4228358177) (lf 4228358177)) (node (lf 8389402717) (lf 828743701940862996) (lf 8389402717) (lf 8389402717))) (node (node (lf 13624369291) (lf 3359023) (lf 8560280123490093989908) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 1080962874132037662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7047028807) (lf 927853681746493516) (lf 7047028807) (lf 7047028807)) (node (lf 134705543946405) (lf 1022420480512458788) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1220629) (lf 3473755) (lf 936852086921494588) (lf 1220629)) (node (lf 134702591025301) (lf 126452159528990) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027448519) (lf 1035945568885194836) (lf 14027448519) (lf 14027448519)) (node (lf 7315693613) (lf 5460875833932270125068) (lf 7315693613) (lf 7315693613))) (node (node (lf 34636696838159) (lf 9060712478) (lf 8117423167627042734118) (lf 34636696838159)) (node (lf 103916399648923) (lf 8855419035764380090414) (lf 103916399648923) (lf 103916399648923)) (node (lf 12618104419007622332438) (lf 1026943868665102432) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131109) (lf 7010609501709550452748) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 172037) (lf 3383707) (lf 720660612706992148) (lf 172037)) (node (lf 15637815465) (lf 123154363023456) (lf 15637815465) (lf 15637815465)) (node (lf 11806195463340117327904) (lf 8855419040162426601526) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 17114603727) (lf 1022418280549646358) (lf 17114603727) (lf 17114603727))) (node (node (lf 43432789811215) (lf 3309881) (lf 7969714098252183502870) (lf 43432789811215)) (node (lf 8781442908838841073806) (lf 102260219002910) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15638143177) (lf 981896877006602316) (lf 15638143177) (lf 15638143177)) (node (lf 131407143297191) (lf 1022438072832983078) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 819738705199775878) (lf 3391851) (lf 8117315077937450762272) (lf 819738705199775878)) (node (lf 93696104730989123407855638) (lf 9371783753541599313964) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 101553310987325458780586000) (lf 125352379449428) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194287) (lf 7010429357724455305228) (lf 16175194287) (lf 16175194287))) (node (node (lf 15033704592) (lf 819754097153851444) (lf 7010609525898806263864) (lf 15033704592)) (node (lf 68723570860077) (lf 6863008549512073887796) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777753) (lf 1144039658134405220) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 8117234003248553295886) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 598021) (lf 3195157) (lf 7305631310497920057364) (lf 598021)) (node (lf 12550758539) (lf 126452897906790) (lf 12550758539) (lf 12550758539)) (node (lf 97926090784102505085681668) (lf 918836586887086138) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321697) (lf 124807187480636) (lf 6510321697) (lf 6510321697))) (node (node (lf 2214731791) (lf 3260743) (lf 7305766419586253045782) (lf 2214731791)) (node (lf 1080961229026328744) (lf 963883575726948382) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1679437) (lf 1144026463994839116) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 1022435875017654328) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10268893333) (lf 3424633) (lf 7674692299359418548256) (lf 10268893333)) (node (lf 7010591510958326464662) (lf 1144008871808827436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353737) (lf 1008923972329013334) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507124957392) (lf 7969669056758351577100) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 88253503491431971867082756) (lf 963882479503720524) (lf 8117459208518689669180) (lf 88253503491431971867082756)) (node (lf 12685050028) (lf 981883680853753908) (lf 12685050028) (lf 12685050028)) (node (lf 1008925627905540248) (lf 1022405085738827788) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8120901689) (lf 846761401870942222) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1384593) (lf 3490079) (lf 7969822183543728963604) (lf 1384593)) (node (lf 97318390243469) (lf 1008900880973791262) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821732469624815622) (lf 1008908579166224442) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827491) (lf 1130506871300915232) (lf 827491) (lf 827491))) (node (node (lf 11879587985) (lf 3490133) (lf 990879889287249952) (lf 11879587985)) (node (lf 12550824083) (lf 1080981565829988382) (lf 12550824083) (lf 12550824083)) (node (lf 121510062301381) (lf 8855446074954330406990) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 1022425980218163268) (lf 614443) (lf 614443))) (node (node (lf 981886983751221386) (lf 3473791) (lf 8117540257918819696672) (lf 981886983751221386)) (node (lf 101717040857256) (lf 837765196256067630) (lf 101717040857256) (lf 101717040857256)) (node (lf 14698569875) (lf 1008926171620704346) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 7305631306099873546252) (lf 2007267) (lf 2007267))) (node (node (lf 88859811084653856798556166) (lf 123151745449989) (lf 8560280156475442823248) (lf 88859811084653856798556166)) (node (lf 69823216705567) (lf 8855473082258443518004) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 1022407284896333838) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 7010510423617259749390) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 1024097) (lf 8117459183229922230286) (lf 1597573)) (node (lf 7046766629) (lf 117656670666838) (lf 7046766629) (lf 7046766629)) (node (lf 516145) (lf 927841586850152502) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 1022424877485293588) (lf 8389369933) (lf 8389369933))) (node (node (lf 3020038157) (lf 3506479) (lf 846761402407813142) (lf 3020038157)) (node (lf 105015240155303) (lf 837769590141796382) (lf 105015240155303) (lf 105015240155303)) (node (lf 5973352521) (lf 1026932871938080844) (lf 5973352521) (lf 5973352521)) (node (lf 9003056068993060733092) (lf 1022431475628900388) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 99516071190675) (lf 3514795) (lf 972881983452151870) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 1144046255204073502) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 13893198023) (lf 1144031961552699476) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 6493893502061884063756) (lf 1957999) (lf 1957999))) (node (node (lf 1288063580368977934) (lf 94566926450732) (lf 7010609521500759752752) (lf 1288063580368977934)) (node (lf 9224227824150620029098) (lf 1008901982096457774) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384967) (lf 1080987063925211232) (lf 14564384967) (lf 14564384967)) (node (lf 8389566517) (lf 8117459182130410602508) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1220741) (lf 3260681) (lf 846761402273595412) (lf 1220741)) (node (lf 3959791659) (lf 1080989262411497479) (lf 3959791659) (lf 3959791659)) (node (lf 14161584323) (lf 1008906380411404342) (lf 14161584323) (lf 14161584323)) (node (lf 17114521807) (lf 1022425977131155478) (lf 17114521807) (lf 17114521807))) (node (node (lf 81605370723237347941498886) (lf 3473723) (lf 7010510428015306260502) (lf 81605370723237347941498886)) (node (lf 1450033) (lf 1080966172666970142) (lf 1450033) (lf 1450033)) (node (lf 6107537483) (lf 8486529206778466173004) (lf 6107537483) (lf 6107537483)) (node (lf 8781695141208057757862) (lf 1130506872374657072) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 963870385950048390) (lf 3539307) (lf 7674638256163890004000) (lf 963870385950048390)) (node (lf 101717107957911) (lf 1080958476085788716) (lf 101717107957911) (lf 101717107957911)) (node (lf 101553901350691461164236816) (lf 126451891093588) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718415) (lf 8117234002149041668108) (lf 17114718415) (lf 17114718415))) (node (node (lf 2617548835) (lf 927841587856785462) (lf 8117423177522647384120) (lf 2617548835)) (node (lf 8389107765) (lf 8043600170231632674868) (lf 8389107765) (lf 8389107765)) (node (lf 66526963769429) (lf 126452159676518) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 6493929531958414721038) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 335897) (lf 3211543) (lf 8560009907512451268628) (lf 335897)) (node (lf 26941055082509) (lf 131950456045680) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907840311491) (lf 927843786141843514) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510223393) (lf 124807724351556) (lf 6510223393) (lf 6510223393))) (node (node (lf 3288473613) (lf 3440973) (lf 7674728322658879438870) (lf 3288473613)) (node (lf 3691421747) (lf 113258019799070) (lf 3691421747) (lf 3691421747)) (node (lf 51132458639373) (lf 1008919572671791182) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855486620552901755048) (lf 1022424880169648188) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10805780629) (lf 3219847) (lf 7231979448788838760480) (lf 10805780629)) (node (lf 9076653869361651826838) (lf 7527091332868290822190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855378520966094717072) (lf 1026938371106963542) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132506722107568) (lf 792718206208180236) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 99517413499043) (lf 112159112527948) (lf 8117540273311982485564) (lf 99517413499043)) (node (lf 4228341791) (lf 98964368687156) (lf 4228341791) (lf 4228341791)) (node (lf 1558312547454246994) (lf 1022418279878557708) (lf 1558312547454246994) (lf 1558312547454246994)) (node (lf 1040507) (lf 936833394418515982) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646761) (lf 3227941) (lf 7969840197942238478356) (lf 1646761)) (node (lf 792728653582860428) (lf 837765192095219742) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 127007486173379) (lf 8855473085556978401338) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859779) (lf 1022425977802244128) (lf 1859779) (lf 1859779))) (node (node (lf 1204243) (lf 3473751) (lf 990883187822133286) (lf 1204243)) (node (lf 31339638464533) (lf 119854821228574) (lf 31339638464533) (lf 31339638464533)) (node (lf 990906280989769924) (lf 1026933972792016974) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1958091) (lf 1044959921273897028) (lf 1958091) (lf 1958091))) (node (node (lf 4093911053) (lf 100064618266654) (lf 6936768495413189017636) (lf 4093911053)) (node (lf 101716906541208) (lf 8855355985369596788782) (lf 101716906541208) (lf 101716906541208)) (node (lf 51133264076821) (lf 8855473103149164445786) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023651) (lf 8117315066942334484492) (lf 2023651) (lf 2023651))) (node (node (lf 100617059360931) (lf 125353386082388) (lf 100617059360931) (lf 100617059360931)) (node (lf 105015911309487) (lf 1080962874937835572) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321755) (lf 1022421578547707918) (lf 6510321755) (lf 6510321755)) (node (lf 17114718399) (lf 7674638246268285353998) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1204363) (lf 925793) (lf 693636815919431700) (lf 1204363)) (node (lf 11342766245) (lf 119855828107354) (lf 11342766245) (lf 11342766245)) (node (lf 499769) (lf 1035927976699134006) (lf 499769) (lf 499769)) (node (lf 123160135155916) (lf 1022438071625023508) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 112711552835723) (lf 3424565) (lf 936833394955386902) (lf 112711552835723)) (node (lf 131403519221903) (lf 963870381587218462) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027399367) (lf 112158508220492) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798918) (lf 1022413883576811558) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 98966046916740) (lf 3506533) (lf 990900780008177734) (lf 98966046916740)) (node (lf 9002857884217955877012) (lf 6862999537914772619308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131405532684431) (lf 119854821228628) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927759) (lf 8117206980551277395980) (lf 7449927759) (lf 7449927759))) (node (node (lf 270367) (lf 1035923580867362862) (lf 7969840213335401267248) (lf 270367)) (node (lf 9224227823600260169882) (lf 8855473078959908634670) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441649815) (lf 1144037459111116896) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 5534689832924518449166) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 188423) (lf 3195149) (lf 972862191840198676) (lf 188423)) (node (lf 11745468587) (lf 125353252061284) (lf 11745468587) (lf 11745468587)) (node (lf 8338874188302428700867) (lf 1035927977907241014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139653010866382) (lf 1044959918186889238) (lf 139653010866382) (lf 139653010866382))) (node (node (lf 113811198697611) (lf 3522881) (lf 6936804516513626652694) (lf 113811198697611)) (node (lf 91882494582086001678942224) (lf 112155823800350) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698520779) (lf 8855473095452583051340) (lf 14698520779) (lf 14698520779)) (node (lf 66527500755045) (lf 1022431476434206768) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3825410071) (lf 3391859) (lf 6936804522011184791584) (lf 3825410071)) (node (lf 101717107859607) (lf 8486484153190006341676) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178595529) (lf 1144046255204073556) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584161873) (lf 6051207673089068548108) (lf 7584161873) (lf 7584161873))) (node (node (lf 11476983971) (lf 100064484622390) (lf 8117504242315940200504) (lf 11476983971)) (node (lf 68723570810925) (lf 9371765743541136310324) (lf 68723570810925) (lf 68723570810925)) (node (lf 103972048137830297584074776) (lf 1144046255204139120) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577781975) (lf 7305586271203111387150) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1253511) (lf 3375389) (lf 6936768486617095995412) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 8322482183) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1026930679425286276) (lf 8043744288718243676218) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101272273) (lf 124809334964316) (lf 15101272273) (lf 15101272273))) (node (node (lf 5436219409) (lf 3440975) (lf 792721505682587680) (lf 5436219409)) (node (lf 3959840787) (lf 126450682986526) (lf 3959840787) (lf 3959840787)) (node (lf 100344827939107644646129676) (lf 8486466157483194499150) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909421) (lf 1022435875286089788) (lf 909421) (lf 909421))) (node (node (lf 14563942553) (lf 3441021) (lf 8117423164328507850784) (lf 14563942553)) (node (lf 31339772813353) (lf 8264961095818015064110) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728595) (lf 1080981566367072342) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 936833394284298252) (lf 974931) (lf 974931))) (node (node (lf 125906229502117) (lf 1080977169327194190) (lf 8117459209618201296958) (lf 125906229502117)) (node (lf 8523341879) (lf 8486484157588052852788) (lf 8523341879) (lf 8523341879)) (node (lf 14832853203) (lf 1022431474018287628) (lf 14832853203) (lf 14832853203)) (node (lf 2056411) (lf 6789122473134578204686) (lf 2056411) (lf 2056411)))) (node (node (node (lf 9597722763) (lf 3227943) (lf 7969849205141493235732) (lf 9597722763)) (node (lf 34637904994343) (lf 981880382318559262) (lf 34637904994343) (lf 34637904994343)) (node (lf 8486430125394151096454) (lf 1080966173472718906) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930162274341) (lf 972865488697360416) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 12013707411) (lf 3211609) (lf 990888685380272176) (lf 12013707411)) (node (lf 101716973740197) (lf 123153624596510) (lf 101716973740197) (lf 101716973740197)) (node (lf 990906280989720716) (lf 1080977168588996686) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056395) (lf 1044959921408114758) (lf 2056395) (lf 2056395))) (node (node (lf 6241296397) (lf 117656804573214) (lf 6936804525309719674918) (lf 6241296397)) (node (lf 11585104751533025091634) (lf 927837189072076846) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 102762974726248130400632852) (lf 1080983765658763354) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056403) (lf 7674638245168773726220) (lf 2056403) (lf 2056403))) (node (node (lf 6715398561535624495238) (lf 8926494804) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015844192430) (lf 7527109351664846848054) (lf 105015844192430) (lf 105015844192430)) (node (lf 68725718605901) (lf 1022435872199081998) (lf 68725718605901) (lf 68725718605901)) (node (lf 1040509) (lf 7969822180245194080270) (lf 1040509) (lf 1040509)))))) (node (node (node (node (node (lf 286731) (lf 1040497) (lf 8560136005003482988558) (lf 286731)) (node (lf 1384489) (lf 1026938371845161046) (lf 1384489) (lf 1384489)) (node (lf 1144019321196298414) (lf 837769594571014198) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510321749) (lf 1022405086275698708) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476787339) (lf 3440941) (lf 8117504222524730900500) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 1144009971319816222) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 4899528773) (lf 8043708269816829296716) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644037) (lf 1022408385884373028) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 12013756563) (lf 3359067) (lf 990893083426783288) (lf 12013756563)) (node (lf 134702859493557) (lf 1144039658134208542) (lf 134702859493557) (lf 134702859493557)) (node (lf 114912858300615) (lf 981902372551442516) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389533805) (lf 1022438076188426328) (lf 8389533805) (lf 8389533805))) (node (node (lf 18144022421519) (lf 8926461982) (lf 7010609516003201613862) (lf 18144022421519)) (node (lf 105016045559979) (lf 8855401021365870575662) (lf 105016045559979) (lf 105016045559979)) (node (lf 48934106488855) (lf 8486529217773582450784) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056518695862450) (lf 7231952416195958210572) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1597603) (lf 3449251) (lf 7010438369321756573716) (lf 1597603)) (node (lf 12416524453) (lf 123154228772960) (lf 12416524453) (lf 12416524453)) (node (lf 466993) (lf 8855401025763917086774) (lf 466993) (lf 466993)) (node (lf 17114603739) (lf 1022407285433204758) (lf 17114603739) (lf 17114603739))) (node (node (lf 918828891648401540) (lf 3473719) (lf 6936696430122569564182) (lf 918828891648401540)) (node (lf 131404458745999) (lf 1144014369366392862) (lf 131404458745999) (lf 131404458745999)) (node (lf 15638012101) (lf 8265123241897275113548) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288199) (lf 1022425978204897318) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 84023517438318590189256710) (lf 3539303) (lf 1044956070164627548) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 8264979109117012951084) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843434573) (lf 123153624596564) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 6493920523659648335884) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805772432) (lf 95665833492487) (lf 8117450194722365145136) (lf 10805772432)) (node (lf 8389107771) (lf 95665834098734) (lf 8389107771) (lf 8389107771)) (node (lf 14430036119) (lf 1080989263216902244) (lf 14430036119) (lf 14430036119)) (node (lf 8121147479) (lf 6936642382528994508814) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1368199) (lf 3244303) (lf 6936696429023057936404) (lf 1368199)) (node (lf 12550791339) (lf 126452763656294) (lf 12550791339) (lf 12550791339)) (node (lf 55530505183301) (lf 1144014369366933558) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332555800609) (lf 124805711085606) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 927837190347636870) (lf 3342661) (lf 7674692293861860409366) (lf 927837190347636870)) (node (lf 132503030833321) (lf 112158508154910) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698504387) (lf 1080976069077368908) (lf 14698504387) (lf 14698504387)) (node (lf 108807751488355205353373736) (lf 1022424879901212728) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3825475609) (lf 3252619) (lf 8117396142730743578656) (lf 3825475609)) (node (lf 105015642742935) (lf 1080958476622889004) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353741) (lf 981902374564741206) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 7010438364923710062604) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 55528357437477) (lf 102263507877946) (lf 8117423179721670639676) (lf 55528357437477)) (node (lf 12685099188) (lf 918833288083767348) (lf 12685099188) (lf 12685099188)) (node (lf 1008925627905540248) (lf 1022399588180606988) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121131065) (lf 747682210068611086) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1384581) (lf 3408159) (lf 7010591491709087449108) (lf 1384581)) (node (lf 95119232770189) (lf 139646903238780) (lf 95119232770189) (lf 95119232770189)) (node (lf 56630687948871) (lf 8855419042361449857082) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890896033) (lf 1022413883174158368) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10805715085) (lf 3342673) (lf 891800697484918816) (lf 10805715085)) (node (lf 12550856883) (lf 1008923970718318622) (lf 12550856883) (lf 12550856883)) (node (lf 121509793849541) (lf 8855419053356566134862) (lf 121509793849541) (lf 121509793849541)) (node (lf 909355) (lf 1022431477373730878) (lf 909355) (lf 909355))) (node (node (lf 119857170497674) (lf 3383707) (lf 7969930276531855818784) (lf 119857170497674)) (node (lf 101717107974313) (lf 837765193840148526) (lf 101717107974313) (lf 101717107974313)) (node (lf 14430134467) (lf 1144031961553010774) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 6789122472035066576908) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 30239724216359) (lf 117656670355540) (lf 8117540278809540624454) (lf 30239724216359)) (node (lf 34638576148511) (lf 8855464075059188760628) (lf 34638576148511) (lf 34638576148511)) (node (lf 14698569883) (lf 1022399588314824718) (lf 14698569883) (lf 14698569883)) (node (lf 8389500989) (lf 8117288046444081840142) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 1138821) (lf 1024121) (lf 7969849201842958352398) (lf 1138821)) (node (lf 7046766631) (lf 117656670634070) (lf 7046766631) (lf 7046766631)) (node (lf 516157) (lf 918834387863830582) (lf 516157) (lf 516157)) (node (lf 68725718556749) (lf 1022418280415428628) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 7453250302387237781643) (lf 3408175) (lf 720660612841209878) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 98964099989534) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436416069) (lf 963882476215369804) (lf 5436416069) (lf 5436416069)) (node (lf 1099005867797004484) (lf 1022421580024102948) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 5704458261) (lf 3490139) (lf 972880883940524092) (lf 5704458261)) (node (lf 103915996881045) (lf 1144040757645852702) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912858267791) (lf 1080981565829988436) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501005) (lf 5534662810227242549260) (lf 8389501005) (lf 8389501005))) (node (node (lf 1288063580436160534) (lf 139646903238686) (lf 6936804530807277813808) (lf 1288063580436160534)) (node (lf 103916399583387) (lf 981880384332185646) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384979) (lf 8855473106447699329120) (lf 14564384979) (lf 14564384979)) (node (lf 8121131093) (lf 8117414146134136815628) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 303109) (lf 3178761) (lf 747682210471264276) (lf 303109)) (node (lf 15637881001) (lf 1144037459715145824) (lf 15637881001) (lf 15637881001)) (node (lf 4765294659) (lf 981884782378696758) (lf 4765294659) (lf 4765294659)) (node (lf 14698602703) (lf 1022420479572934678) (lf 14698602703) (lf 14698602703))) (node (node (lf 43433863667727) (lf 3359035) (lf 8117288050842128351254) (lf 43433863667727)) (node (lf 8781505959783715651726) (lf 963872580610506782) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262142083443769540) (lf 981896877275037772) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 135805189808295) (lf 1044959919260631078) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 963853893275631750) (lf 3441003) (lf 6789194540624220913696) (lf 963853893275631750)) (node (lf 93696104730989123407757334) (lf 8265060173910305767468) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 101553901283135817486237712) (lf 125352647884884) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718439) (lf 7231790286609372577804) (lf 17114718439) (lf 17114718439))) (node (node (lf 123156108083344) (lf 98964972961844) (lf 7305757431078695960632) (lf 123156108083344)) (node (lf 8389107771) (lf 7600878312461798129716) (lf 8389107771) (lf 8389107771)) (node (lf 53332287348821) (lf 1080990362460094566) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800631) (lf 693636815516778510) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 204817) (lf 3277077) (lf 7674566191972782178324) (lf 204817)) (node (lf 1417261) (lf 1144040758115811430) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 7896134307331279798330) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510288977) (lf 138001327013948) (lf 6510288977) (lf 6510288977))) (node (node (lf 3288473615) (lf 3293511) (lf 7674701301061115166742) (lf 3288473615)) (node (lf 1080961229026328720) (lf 1026933971449659422) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 51132727140421) (lf 1144026463994871884) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789388489) (lf 990893079735795768) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10805780631) (lf 3449251) (lf 7969840204539308245024) (lf 10805780631)) (node (lf 9076653869361651925158) (lf 6715425586424339398702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506252353681) (lf 1008923972597448790) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124957360) (lf 8117243009348296425484) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 88255274378863047984037892) (lf 1035940073541779532) (lf 8560181066288524214332) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 1008905279020630068) (lf 1564735) (lf 1564735)) (node (lf 123159866572952) (lf 1022407284762116108) (lf 123159866572952) (lf 123159866572952)) (node (lf 66527500640313) (lf 855768601125699598) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1646737) (lf 3522847) (lf 8117396136133673811988) (lf 1646737)) (node (lf 103915728511117) (lf 1080958476085461022) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821735768226848774) (lf 1008908579434659898) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 843875) (lf 1022421579755667488) (lf 843875) (lf 843875))) (node (node (lf 14027071633) (lf 3359063) (lf 1044923084815794208) (lf 14027071633)) (node (lf 1482805) (lf 117655797940254) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 1008919574282502222) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133264657432618) (lf 1022431477776384068) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214764557) (lf 3506559) (lf 8560280130087163756576) (lf 2214764557)) (node (lf 101717040857240) (lf 837765196524503086) (lf 101717040857240) (lf 101717040857240)) (node (lf 981902380672499858) (lf 8486529214475047567450) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007251) (lf 7969714092754625363980) (lf 2007251) (lf 2007251))) (node (node (lf 88859811120682653817520134) (lf 123154228576340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638307647519) (lf 1035926878395613236) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332555817045) (lf 1022408384407977998) (lf 53332555817045) (lf 53332555817045)) (node (lf 14093884496544902529086) (lf 8117315068041846112270) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1138823) (lf 8121098337) (lf 8117504219226196017166) (lf 1138823)) (node (lf 3825606697) (lf 117656804884566) (lf 3825606697) (lf 3825606697)) (node (lf 516129) (lf 927841587118587958) (lf 516129) (lf 516129)) (node (lf 123709890977997) (lf 1022425976996937748) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 5167521805) (lf 3522863) (lf 855768601662570518) (lf 5167521805)) (node (lf 97318524477583) (lf 918834384642424862) (lf 97318524477583) (lf 97318524477583)) (node (lf 7047094345) (lf 1035940071327039564) (lf 7047094345) (lf 7047094345)) (node (lf 1099004218327990436) (lf 1022435873675477028) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 810731505810817156) (lf 3375461) (lf 990896381961666622) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 8322482206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 13893197967) (lf 1008926169741606996) (lf 13893197967) (lf 13893197967)) (node (lf 7584211023) (lf 6936615359831718608908) (lf 7584211023) (lf 7584211023))) (node (node (lf 1318945) (lf 94566926483500) (lf 7231970450385677025328) (lf 1318945)) (node (lf 9224227824150620029082) (lf 1008901982364893230) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577667287) (lf 1080987064193646688) (lf 16577667287) (lf 16577667287)) (node (lf 7852564565) (lf 8560226075896518934540) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1351813) (lf 3293449) (lf 855768601528352788) (lf 1351813)) (node (lf 3020251147) (lf 1080989263955099748) (lf 3020251147) (lf 3020251147)) (node (lf 13624729795) (lf 8486529194683838267446) (lf 13624729795) (lf 13624729795)) (node (lf 123159933796558) (lf 1022431474689376278) (lf 123159933796558) (lf 123159933796558))) (node (node (lf 81605370723245044590043142) (lf 3506491) (lf 8117315072439892623382) (lf 81605370723245044590043142)) (node (lf 3288719405) (lf 102262634922014) (lf 3288719405) (lf 3288719405)) (node (lf 6107553867) (lf 8855464088253328293964) (lf 6107553867) (lf 6107553867)) (node (lf 9076870067985174806694) (lf 1022421580829409328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1253401) (lf 3285391) (lf 7969786161343779700768) (lf 1253401)) (node (lf 105015777091751) (lf 8855401020266358947884) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573325) (lf 1144040757645852756) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718383) (lf 8559955859918876213260) (lf 17114718383) (lf 17114718383))) (node (node (lf 11208532131) (lf 100064484294710) (lf 7674728341350577111096) (lf 11208532131)) (node (lf 499757) (lf 8264961099116549947444) (lf 499757) (lf 499757)) (node (lf 66526963769417) (lf 1144040757646000230) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114783975) (lf 6789077437138304417806) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 598057) (lf 3227927) (lf 6789149498030877360148) (lf 598057)) (node (lf 33538393350157) (lf 1144046255808168048) (lf 33538393350157) (lf 33538393350157)) (node (lf 125907840344261) (lf 981886979388637242) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305049) (lf 124807858569286) (lf 15101305049) (lf 15101305049))) (node (node (lf 5435957261) (lf 3457357) (lf 8117450180428713984022) (lf 5435957261)) (node (lf 3959857203) (lf 117653516222494) (lf 3959857203) (lf 3959857203)) (node (lf 100344827939109294114947140) (lf 1080977167783460942) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1049465172316979368) (lf 1022425979681292348) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12416393365) (lf 3375485) (lf 7305766425083811184672) (lf 12416393365)) (node (lf 9076653868811560468630) (lf 7600878309163263246382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855446076609906966672) (lf 8855473100950141190230) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958563) (lf 828747003227209740) (lf 958563) (lf 958563))) (node (node (lf 125905692565667) (lf 1144026464598868044) (lf 8560280145480326545468) (lf 125905692565667)) (node (lf 8523341883) (lf 1144013269855010868) (lf 8523341883) (lf 8523341883)) (node (lf 1558312547454246986) (lf 1022420478901846028) (lf 1558312547454246986) (lf 1558312547454246986)) (node (lf 1007707) (lf 972862191437545486) (lf 1007707) (lf 1007707)))) (node (node (node (lf 7379454317793767374980) (lf 3260709) (lf 8117414150532183326740) (lf 7379454317793767374980)) (node (lf 846773498580123788) (lf 927837185984806942) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 127008023044291) (lf 1035930176930496570) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859747) (lf 1022431475360464928) (lf 1859747) (lf 1859747))) (node (node (lf 1543675923) (lf 3490135) (lf 846773497304154160) (lf 1543675923)) (node (lf 33538661720085) (lf 119855089664030) (lf 33538661720085) (lf 33538661720085)) (node (lf 936861435992506508) (lf 1026933973060452430) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958059) (lf 1022431477910601798) (lf 1958059) (lf 1958059))) (node (node (lf 6241394701) (lf 102263507337246) (lf 8117414159328276348964) (lf 6241394701)) (node (lf 1531963) (lf 918829989817319470) (lf 1531963) (lf 1531963)) (node (lf 48933972254741) (lf 1035947769116541018) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 6789194529629104635916) (lf 2023635) (lf 2023635))) (node (node (lf 127005338427555) (lf 126452897726548) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866551) (lf 98964368982068) (lf 140200551866551) (lf 140200551866551)) (node (lf 51133398294605) (lf 1022424877082640398) (lf 51133398294605) (lf 51133398294605)) (node (lf 1148555360443678910) (lf 8117360104038119899150) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335435) (lf 3162371) (lf 5903633724897170210836) (lf 1335435)) (node (lf 11879653543) (lf 119855693922394) (lf 11879653543) (lf 11879653543)) (node (lf 4094042145) (lf 100063611879478) (lf 4094042145) (lf 4094042145)) (node (lf 14832845004) (lf 1130524462681915412) (lf 14832845004) (lf 14832845004))) (node (node (lf 774698310208405636) (lf 3506485) (lf 972862191974416406) (lf 774698310208405636)) (node (lf 105015105904807) (lf 981884780365135902) (lf 105015105904807) (lf 105015105904807)) (node (lf 14564270279) (lf 1144026463994544204) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 1022418281623388198) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 98966248267908) (lf 3408231) (lf 1044943975536721990) (lf 98966248267908)) (node (lf 9002857885867424645268) (lf 8264952087519248678956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16040714383) (lf 119855089664084) (lf 16040714383) (lf 16040714383)) (node (lf 7449927727) (lf 5534689831825006821388) (lf 7449927727) (lf 7449927727))) (node (node (lf 6509830175) (lf 1080959577006932014) (lf 8117414165925346115632) (lf 6509830175)) (node (lf 1548349) (lf 1035923580129165358) (lf 1548349) (lf 1548349)) (node (lf 135804250415255) (lf 1144037459111149664) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443539636) (lf 693635716005134350) (lf 16443539636) (lf 16443539636)))) (node (node (node (lf 319495) (lf 3244301) (lf 990876590349713428) (lf 319495)) (node (lf 11611234467) (lf 125353386279012) (lf 11611234467) (lf 11611234467)) (node (lf 1613893) (lf 1035927978175676470) (lf 1613893) (lf 1613893)) (node (lf 139652608213198) (lf 87971265798176) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 783705509597364358) (lf 3547567) (lf 7010591492808599076886) (lf 783705509597364358)) (node (lf 97318524526737) (lf 981896874993221662) (lf 97318524526737) (lf 97318524526737)) (node (lf 13758980235) (lf 1035940072535146572) (lf 13758980235) (lf 13758980235)) (node (lf 57731273498665) (lf 1022435874480783408) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5972893719) (lf 3424627) (lf 7010591498306157215776) (lf 5972893719)) (node (lf 135802102669479) (lf 981879284820557868) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353743) (lf 8322482260) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584161841) (lf 6124994649384040972300) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013854883) (lf 100064618840118) (lf 8117540271112959230008) (lf 12013854883)) (node (lf 8389107765) (lf 8264979113515059462196) (lf 8389107765) (lf 8389107765)) (node (lf 103972048137830297449857048) (lf 1144046255204171888) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16577781943) (lf 7674521152677973508110) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1384583) (lf 3473693) (lf 7674638249566820237332) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 9060712568) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1026932878448541828) (lf 8265105217603160948794) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101272225) (lf 138003474497628) (lf 15101272225) (lf 15101272225))) (node (node (lf 9731956877) (lf 3457359) (lf 828750302701617184) (lf 9731956877)) (node (lf 12282405043) (lf 131948912214046) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114897932) (lf 8855401038958056620110) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893027) (lf 1022438074309378108) (lf 893027) (lf 893027))) (node (node (lf 14564139161) (lf 3473789) (lf 8560145022098342395936) (lf 14564139161)) (node (lf 66524279136309) (lf 8486322024702932336686) (lf 66524279136309) (lf 66524279136309)) (node (lf 5839167571) (lf 1080981566635507798) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 972862191303327756) (lf 974899) (lf 974899))) (node (node (lf 6641602578041397330052) (lf 113258624122958) (lf 8117504245614475083838) (lf 6641602578041397330052)) (node (lf 4228243487) (lf 981883682867068980) (lf 4228243487) (lf 4228243487)) (node (lf 14832853195) (lf 1022435872064864268) (lf 14832853195) (lf 14832853195)) (node (lf 2056379) (lf 6936696425724523053070) (lf 2056379) (lf 2056379)))) (node (node (node (lf 10403029131) (lf 3260711) (lf 8117423157731438084116) (lf 10403029131)) (node (lf 26941189316623) (lf 1035923578652311582) (lf 26941189316623) (lf 26941189316623)) (node (lf 8486466154191170060422) (lf 9372026955618059157562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 64328208785445) (lf 1130522264463933472) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 14161191059) (lf 3227993) (lf 1044931880908816432) (lf 14161191059)) (node (lf 103915996995749) (lf 1035953265466703902) (lf 103915996995749) (lf 103915996995749)) (node (lf 1695823) (lf 9372026966613175435342) (lf 1695823) (lf 1695823)) (node (lf 2056363) (lf 1022435876628267088) (lf 2056363) (lf 2056363))) (node (node (lf 6241624085) (lf 119855827861534) (lf 7010591501604692099110) (lf 6241624085)) (node (lf 11585104751533025091626) (lf 981880382318870574) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 102762974708232082422267924) (lf 9372026973210245202010) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056371) (lf 8117360102938608271372) (lf 2056371) (lf 2056371))) (node (node (lf 8486285992611741450374) (lf 9060712532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1144019321196298414) (lf 7600896327959819272246) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6241869901) (lf 1022438071222370318) (lf 6241869901) (lf 6241869901)) (node (lf 8523817073) (lf 8117396132835138928654) (lf 8523817073) (lf 8523817073)))))) (node (node (node (node (node (lf 286739) (lf 1040481) (lf 7231979438893234110478) (lf 286739)) (node (lf 2751782949) (lf 1035945571099918422) (lf 2751782949) (lf 2751782949)) (node (lf 4228358201) (lf 9371783759039157452854) (lf 4228358201) (lf 4228358201)) (node (lf 68725987057741) (lf 1022407285298987028) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 13624270987) (lf 3457325) (lf 8560226080294565445652) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 819754091852234782) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436416071) (lf 8855365009061525962828) (lf 5436416071) (lf 5436416071)) (node (lf 134705812644005) (lf 1022413883442593828) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14161240211) (lf 3391835) (lf 855787293628678204) (lf 14161240211)) (node (lf 101716973625493) (lf 1080990361923141662) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448523) (lf 1008923970718318676) (lf 14027448523) (lf 14027448523)) (node (lf 8389501029) (lf 1044959922616074328) (lf 8389501029) (lf 8389501029))) (node (node (lf 34636831121431) (lf 9060679710) (lf 7305766428382346068006) (lf 34636831121431)) (node (lf 105016045559963) (lf 963865985822670894) (lf 105016045559963) (lf 105016045559963)) (node (lf 12618104419557713788998) (lf 8855464099248444571744) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007157) (lf 7674674273965792755724) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7969669061156398088212) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 123154362990688) (lf 15637749925) (lf 15637749925)) (node (lf 466977) (lf 963870383869182006) (lf 466977) (lf 466977)) (node (lf 15101255887) (lf 1022408384944848918) (lf 15101255887) (lf 15101255887))) (node (node (lf 1171471) (lf 3522871) (lf 7010483406417541988374) (lf 1171471)) (node (lf 7010555477762724118670) (lf 918836583665713182) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564335817) (lf 8412697194487219961932) (lf 14564335817) (lf 14564335817)) (node (lf 135805324288167) (lf 1022431475763118118) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 84023517546404981246148614) (lf 3309929) (lf 7010501426313609642016) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 837764096744439852) (lf 34638307581975) (lf 34638307581975)) (node (lf 62128917192781) (lf 1035953265466703956) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 6789068428839538032652) (lf 17114734831) (lf 17114734831))) (node (node (lf 123156108083344) (lf 95666572329006) (lf 8117504237917893689392) (lf 123156108083344)) (node (lf 68723570860085) (lf 1144009971320422446) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577650839) (lf 125352648048740) (lf 16577650839) (lf 16577650839)) (node (lf 8121147447) (lf 7010429358823966933006) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1630343) (lf 3260687) (lf 7010483405318030360596) (lf 1630343)) (node (lf 11745452171) (lf 126452897874022) (lf 11745452171) (lf 11745452171)) (node (lf 55531042054213) (lf 1144014369366966326) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321745) (lf 124806382174256) (lf 6510321745) (lf 6510321745))) (node (node (lf 1187857) (lf 3162439) (lf 8117414151631694954518) (lf 1187857)) (node (lf 132503030833297) (lf 1144026463994478622) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698504331) (lf 9372026965513663807564) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404901) (lf 1022425979412856888) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5972959257) (lf 3375481) (lf 8560118000500578123808) (lf 5972959257)) (node (lf 135802505322663) (lf 94566322470956) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085556881) (lf 981902374833176662) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 7231799293808627335180) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 55528894308389) (lf 102263642095674) (lf 7969876248729490063420) (lf 55528894308389)) (node (lf 12685099180) (lf 8855364995867386429492) (lf 12685099180) (lf 12685099180)) (node (lf 123159866687640) (lf 124804905664524) (lf 123159866687640) (lf 123159866687640)) (node (lf 8121032793) (lf 792718206342397966) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1646725) (lf 3440927) (lf 7305739396888977145876) (lf 1646725)) (node (lf 103915460059277) (lf 139646433460231) (lf 103915460059277) (lf 103915460059277)) (node (lf 98530627489893313900199942) (lf 981886981401952314) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709622460577) (lf 1022418281220735008) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11879456909) (lf 3424597) (lf 936836693758705696) (lf 11879456909)) (node (lf 12282388627) (lf 1026938369496236062) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 981897976518230094) (lf 112713566560397) (lf 112713566560397)) (node (lf 811083) (lf 1022435875420307518) (lf 811083) (lf 811083))) (node (node (lf 119859250946194) (lf 3408255) (lf 8117504229121800667168) (lf 119859250946194)) (node (lf 101717107974297) (lf 7896044228741662457902) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430134419) (lf 8855446081551400173658) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 6936696424625011425292) (lf 2023669) (lf 2023669))) (node (node (lf 56628540203047) (lf 117656804573268) (lf 8560280150977884684358) (lf 56628540203047)) (node (lf 34638576082975) (lf 1026919679140855860) (lf 34638576082975) (lf 34638576082975)) (node (lf 14698504347) (lf 124804905680910) (lf 14698504347) (lf 14698504347)) (node (lf 8389369917) (lf 8560009904213916385294) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 1204357) (lf 8389533793) (lf 8117423154432903200782) (lf 1204357)) (node (lf 3288670245) (lf 117656804851798) (lf 3288670245) (lf 3288670245)) (node (lf 4228325425) (lf 7896134305132256542774) (lf 4228325425) (lf 4228325425)) (node (lf 6241820749) (lf 1022420479438716948) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3440943) (lf 792718206879268886) (lf 1155085)) (node (lf 105015240155307) (lf 98964368424990) (lf 105015240155307) (lf 105015240155307)) (node (lf 5973286981) (lf 981896874993287244) (lf 5973286981) (lf 5973286981)) (node (lf 1099005867797004452) (lf 1022424878559035428) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 5704687637) (lf 3539291) (lf 990895282450038844) (lf 5704687637)) (node (lf 134702859460773) (lf 131949449314334) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448463) (lf 117655797940308) (lf 14027448463) (lf 14027448463)) (node (lf 8389500973) (lf 693632417335984140) (lf 8389500973) (lf 8389500973))) (node (node (lf 1288063580436160526) (lf 783720902088310828) (lf 7010591507102250238000) (lf 1288063580436160526)) (node (lf 105015911276699) (lf 981880384600621102) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441748167) (lf 1035951067651424352) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566565) (lf 7231979437793722482700) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 565253) (lf 3211529) (lf 792718206745051156) (lf 565253)) (node (lf 1400875) (lf 1035953267547095140) (lf 1400875) (lf 1400875)) (node (lf 13356277955) (lf 981884782647132214) (lf 13356277955) (lf 13356277955)) (node (lf 17114554583) (lf 1022421579084578838) (lf 17114554583) (lf 17114554583))) (node (node (lf 81604190059559036492267526) (lf 3391803) (lf 8560009908611962896406) (lf 81604190059559036492267526)) (node (lf 8781505959783715618958) (lf 981886979388424222) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 1008918474770874444) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 1022418282294476848) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7896026202252887867526) (lf 3457387) (lf 6936768493214165762080) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 927836089292013612) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 101553901350691461298487312) (lf 1144039658134208596) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040911055) (lf 7305577262904345001996) (lf 16040911055) (lf 16040911055))) (node (node (lf 123156108083344) (lf 98964972994612) (lf 7969840217733447778360) (lf 123156108083344)) (node (lf 4094074925) (lf 819754093865517108) (lf 4094074925) (lf 4094074925)) (node (lf 66526426882133) (lf 1080990362728530022) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 5903633721598635327502) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 335889) (lf 3326229) (lf 7969714097152671875092) (lf 335889)) (node (lf 26941055131685) (lf 1144040758250029158) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115941660810297348) (lf 8855364999165921312826) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332287299617) (lf 124807321698366) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5435957263) (lf 3342663) (lf 7969849206241004863510) (lf 5435957263)) (node (lf 1080961229026295952) (lf 1080977167783411742) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 44535388872717) (lf 963883575726997582) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 1022438074040942648) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12416393367) (lf 3473785) (lf 8117414157129253093408) (lf 12416393367)) (node (lf 9076653869361651925142) (lf 810743598491795502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855446076609906966728) (lf 8486529212276024311894) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367650955440) (lf 720660612170121228) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88255274414891845003001860) (lf 112159112495180) (lf 7969930291925018607676) (lf 88255274414891845003001860)) (node (lf 4228341815) (lf 1026919677798547508) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 1022408384273760268) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 882790198889971726) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1384601) (lf 3178789) (lf 7010609506107596963860) (lf 1384601)) (node (lf 103915460010125) (lf 94566053412894) (lf 103915460010125) (lf 103915460010125)) (node (lf 118211393167559) (lf 1026922977675739194) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876195) (lf 1130507970812559392) (lf 1876195) (lf 1876195))) (node (node (lf 14027202705) (lf 3408215) (lf 990882088310505508) (lf 14027202705)) (node (lf 33538930286629) (lf 117656066375710) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510062301325) (lf 1008919574550937678) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958115) (lf 1022435875822960708) (lf 1958115) (lf 1958115))) (node (node (lf 4093911061) (lf 3539327) (lf 6789149506826970382372) (lf 4093911061)) (node (lf 833265998702641304) (lf 9371783754641110941742) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 48933972369429) (lf 1026940569861783642) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007219) (lf 8117288045344570212364) (lf 2007219) (lf 2007219))) (node (node (lf 88859811120685952419553286) (lf 123151745449991) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 69823216672799) (lf 9371981916323250487348) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332555817037) (lf 1022413881966198798) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114783983) (lf 6936768483318561112078) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 1204359) (lf 991345) (lf 8117540248023215046670) (lf 1204359)) (node (lf 7046832169) (lf 1035947770123173978) (lf 7046832169) (lf 7046832169)) (node (lf 4094107697) (lf 981884780365381686) (lf 4094107697) (lf 4094107697)) (node (lf 123160135155916) (lf 1022431474555158548) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 5167751181) (lf 3309873) (lf 882790199426842646) (lf 5167751181)) (node (lf 105015240155279) (lf 927841584031383582) (lf 105015240155279) (lf 105015240155279)) (node (lf 7047159881) (lf 1080976068271833164) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 1022438072698765348) (lf 1892455) (lf 1892455))) (node (node (lf 83572884127876) (lf 3424613) (lf 972885281987035204) (lf 83572884127876)) (node (lf 9002857885867424759956) (lf 139646433427486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040714439) (lf 1026940568519524436) (lf 16040714439) (lf 16040714439)) (node (lf 7584210991) (lf 7010402336126691033100) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214846489) (lf 1144008872412823596) (lf 7305757426680649449520) (lf 2214846489)) (node (lf 9224227824150619963546) (lf 1026916380605972526) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564384919) (lf 9372026976508780085344) (lf 14564384919) (lf 14564384919)) (node (lf 7852564533) (lf 8117540246923703418892) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1613957) (lf 3326217) (lf 882790199292624916) (lf 1613957)) (node (lf 3959808043) (lf 125353252028516) (lf 3959808043) (lf 3959808043)) (node (lf 14161600707) (lf 1026920778652483638) (lf 14161600707) (lf 14161600707)) (node (lf 139653010899158) (lf 1022435872735952918) (lf 139653010899158) (lf 139653010899158))) (node (node (lf 96216999387275) (lf 3522875) (lf 6936768487716607623190) (lf 96216999387275)) (node (lf 7583703087) (lf 102262903357470) (lf 7583703087) (lf 7583703087)) (node (lf 13893214411) (lf 1026932873280389196) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 1022424879364341808) (lf 1908841) (lf 1908841))) (node (node (lf 1677910037) (lf 3482023) (lf 8117360113933724549152) (lf 1677910037)) (node (lf 105015777091735) (lf 963864886311043116) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178595533) (lf 131949449314388) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040714415) (lf 693636815382560780) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476967587) (lf 963870384875814966) (lf 8117450199120411656248) (lf 11476967587)) (node (lf 8389107757) (lf 819754096281436212) (lf 8389107757) (lf 8389107757)) (node (lf 103971162662587912732344344) (lf 1144040757646032998) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783959) (lf 6936651389728249266190) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 79791760605869320014184452) (lf 3277079) (lf 7010510426915794632724) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 8322482181) (lf 33538124849165) (lf 33538124849165)) (node (lf 918844288368394372) (lf 1080966172667183162) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101305041) (lf 124808529657936) (lf 15101305041) (lf 15101305041))) (node (node (lf 3288604689) (lf 3490125) (lf 8117504223624242528278) (lf 3288604689)) (node (lf 3959873587) (lf 119852807913502) (lf 3959873587) (lf 3959873587)) (node (lf 100344827885064449117683724) (lf 113257751412814) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080992019110232232) (lf 1022431477239513148) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14563877013) (lf 3391869) (lf 7674701306558673305632) (lf 14563877013)) (node (lf 1515577) (lf 7896026214343152943150) (lf 1515577) (lf 1515577)) (node (lf 8855446076609906933904) (lf 1035945570093285462) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958547) (lf 846761401736724492) (lf 958547) (lf 958547))) (node (node (lf 125906229436579) (lf 981897977524863054) (lf 7969876249829001691198) (lf 125906229436579)) (node (lf 4228309039) (lf 8855401024664405458996) (lf 4228309039) (lf 4228309039)) (node (lf 12765696388745191374922) (lf 1022424876948422668) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1007675) (lf 990876589947060238) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1138699) (lf 3162407) (lf 8560136008302017871892) (lf 1138699)) (node (lf 846771849111306380) (lf 95663149137950) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 127008023109831) (lf 1035930177198932026) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 972865487086747680) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 3539287) (lf 855780696558911536) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 1035951066443415582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990906280989769868) (lf 1035941172315209806) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1859787) (lf 1022435875957178438) (lf 1859787) (lf 1859787))) (node (node (lf 6241624097) (lf 113258757996574) (lf 6936768496512700645414) (lf 6241624097)) (node (lf 34638576115755) (lf 8855364992568851546158) (lf 34638576115755) (lf 34638576115755)) (node (lf 51132995510293) (lf 1035947769384976474) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023603) (lf 6936768482219049484300) (lf 2023603) (lf 2023603))) (node (node (lf 127005875298467) (lf 8926462036) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551866543) (lf 1144013269855305780) (lf 140200551866543) (lf 140200551866543)) (node (lf 68725718605909) (lf 1022425976594284558) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523849849) (lf 6936804512115580141582) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 1597579) (lf 3195139) (lf 6124994653782087483412) (lf 1597579)) (node (lf 12416524455) (lf 1026943869403299936) (lf 12416524455) (lf 12416524455)) (node (lf 499761) (lf 100063880314934) (lf 499761) (lf 499761)) (node (lf 15034196172) (lf 1044959918052671508) (lf 15034196172) (lf 15034196172))) (node (node (lf 918813498284261508) (lf 3522869) (lf 990876590483931158) (lf 918813498284261508)) (node (lf 105015105904783) (lf 1035927976698888222) (lf 105015105904783) (lf 105015105904783)) (node (lf 15638012103) (lf 8486466156383682871372) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 1022420480646676518) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1237015) (lf 3424615) (lf 990906277566316624) (lf 1237015)) (node (lf 1499191) (lf 810742499248603180) (lf 1499191) (lf 1499191)) (node (lf 8781587041621250719886) (lf 1026943867054456916) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 693635715870916620) (lf 8523735119) (lf 8523735119))) (node (node (lf 6509830175) (lf 95666438078510) (lf 8560136023695180660784) (lf 6509830175)) (node (lf 4094124085) (lf 1080959576134516782) (lf 4094124085) (lf 4094124085)) (node (lf 14430134471) (lf 1035953266674679908) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 5903624714399380570126) (lf 2023543) (lf 2023543)))) (node (node (node (lf 581639) (lf 3293453) (lf 1044919785878257684) (lf 581639)) (node (lf 12550774955) (lf 1144039658604183652) (lf 12550774955) (lf 12550774955)) (node (lf 42336097181763) (lf 1080963974181027894) (lf 42336097181763) (lf 42336097181763)) (node (lf 1843297) (lf 124805308432416) (lf 1843297) (lf 1843297))) (node (node (lf 927820697673220230) (lf 3178821) (lf 7969822184643240591382) (lf 927820697673220230)) (node (lf 132503030849709) (lf 1008918473160097822) (lf 132503030849709) (lf 132503030849709)) (node (lf 13893198019) (lf 1035940072803582028) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642343) (lf 1044959919931719728) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214797333) (lf 3473779) (lf 7305739403486046912544) (lf 2214797333)) (node (lf 135802102669463) (lf 1008900882584829996) (lf 135802102669463) (lf 135802102669463)) (node (lf 132505178595473) (lf 139646433427540) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129454063665) (lf 6493929530858903093260) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8338730055520019054755) (lf 1144014369970962486) (lf 7305766440476973973564) (lf 8338730055520019054755)) (node (lf 8389107757) (lf 837768494790950964) (lf 8389107757) (lf 8389107757)) (node (lf 123709622509769) (lf 139646433460344) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577650871) (lf 7969669057857863204878) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1646727) (lf 3490077) (lf 8117360107336654782484) (lf 1646727)) (node (lf 97318390292645) (lf 139646903238776) (lf 97318390292645) (lf 97318390292645)) (node (lf 1026932878649892996) (lf 8855401027962940342330) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15101206689) (lf 127558583795816) (lf 15101206689) (lf 15101206689))) (node (node (lf 10805715087) (lf 3539279) (lf 846764701211131936) (lf 10805715087)) (node (lf 12550840499) (lf 8053751838) (lf 12550840499) (lf 12550840499)) (node (lf 114912724082885) (lf 963883578008715342) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007725) (lf 1044959920737026108) (lf 1007725) (lf 1007725))) (node (node (lf 120409073868947) (lf 3506557) (lf 7969876233336327274528) (lf 120409073868947)) (node (lf 8120639543) (lf 819750797746552878) (lf 8120639543) (lf 8120639543)) (node (lf 6107603027) (lf 9372026971011221946454) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 990876589812842508) (lf 811091) (lf 811091))) (node (node (lf 8412490009117514285188) (lf 113258758340686) (lf 8117540274411494113342) (lf 8412490009117514285188)) (node (lf 8523341871) (lf 1008905280631341108) (lf 8523341871) (lf 8523341871)) (node (lf 14832853147) (lf 1022438071088152588) (lf 14832853147) (lf 14832853147)) (node (lf 8389566557) (lf 7010483402019495477262) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 11476770955) (lf 3309863) (lf 8117450179329202356244) (lf 11476770955)) (node (lf 34637904994319) (lf 1080959575597105182) (lf 34637904994319) (lf 34637904994319)) (node (lf 8486466157489772093574) (lf 102262903865402) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280644) (lf 1022438072430329888) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403111059) (lf 3277145) (lf 846777895350665272) (lf 10403111059)) (node (lf 103915996995733) (lf 1080989262411497502) (lf 103915996995733) (lf 103915996995733)) (node (lf 44535523106831) (lf 113258020143182) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 1022438075651555408) (lf 1663147) (lf 1663147))) (node (node (lf 6241624077) (lf 126452897726494) (lf 7231952430489609371686) (lf 6241624077)) (node (lf 11585104750433446281258) (lf 95665565368366) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 102762974726246480931749908) (lf 119855089909850) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859795) (lf 8560081960708442816524) (lf 1859795) (lf 1859795))) (node (node (lf 8486322021408760414342) (lf 139647037456468) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139650796044470) (lf 7896044233139708969014) (lf 139650796044470) (lf 139650796044470)) (node (lf 8389369947) (lf 1044959917650018318) (lf 8389369947) (lf 8389369947)) (node (lf 8523817057) (lf 7010609502809062080526) (lf 8523817057) (lf 8523817057)))))))
set_option maxRecDepth 524288 in
private def p36823 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c64a2883100ad4d1e2989319a632015a98ec057263a072a9a2c917129a256a9a1c14f00e94d0614981fca67f132c30e485192a2214299ec237251d4cee490890aa6470564991493b92b224ec3b2533991f6212e4a9884a945b1fec4098a2ca66f17c499b4ca59a2a183465253378bf617dc648533581ea0492999d333266a32c42fa8d24a66b17b42f78c9aa66735ac65686011a394cc60a8812aa65f153403a532d85aa0b5c5dc48a3929a228a58fc3b1076a2c7a995c7dd078d1e5e3cb893d929a24f43b2484392a2210a994c3ff05514c9e3d7858725261a6a992c8e11077254c41d532381d601d2990c0ed00e94c7e2a68750a63b21c4417531b8b7a20ce02b883311fd4c6698c883091fb23f498cc94511c54c5e163807494832114439c94510e528fe51f8a4100e94c560ae807482d31f6c3ee816782d2006c0b3531384da0f1a988c23307560df2987c2bf261b1cac156530b86fa22dc2ec530986aa0d3407f814f02594c1e97685e90e0215ac2b48241047a009a982c2eb05d24a9295ac7d90e6a4ad245bc8b7117a243a981c7d90f6a1cb43fa432f8f660cba96ad2d50fe94c06484858b11e3253447852ff81de01d297ec8bd116d4bee4528921926e248297cc2b5050d4bde3eb82d707ca0de297ad20b12a947de3eb91f6a4371f5c1e992f306f61bac90d52f387a647ca978d29f0e014a563369294a5df038405f52ed8dee1dfc2f4432f82420cba975c4650d354ba60b89034a5cf08a41b952e5812e112426d52e3a0fa05bc8ad52e1815a066c0c752df8a6e147a96ec4b709e54a9e2528074a3e31f748f6839923e20ba417592a68ba315842e852db9066015a8f6c7dd0dfe092412591ec9157244445552d98ac2162296bc6a90da94b563bb8392a5a71cac3a8492f925e1bb2968c4c125794b3e0cd8121015a06424abc569004d208e4118956a59b0914380490592ca2412965c06d00e2069a964c47703554b1e4098bdea58b1ca492952c381fe04ca2e3c5ad0b11170e2e180710b8d4a0e941888a859b08ac16442cb859a01ac16552c182420fb40f390b2a57f066c85352bd8e521c02261c4c3097e009a34fc66d0d3d4aee338872f08ee1eec35a52b9896e494a95bc7fb17ed4ad61fb87f4a5670fe43fa52b18442086c34752af8cde1c02494c6710cea07f2415c82b12521bb2495c6ed050a24ac4ac888ca55b087414982c8921b496413882bf03f9209e413890ca557256448352a7898e4a9a954c08b02be4a9e2628026a54b12f425c80268aab155448352a380460592950c08b0872041c013529f8ce619d401348d5926e235294ec55f0bea174244ac245055920a64148894a537105c19452998d3a223c48fc94d123d4a5e11b828486db0db4376529588ca1a7a949c921126e23ca948c0e7059d4a3e376890b126e24ba946c23705ae0e0226cc4d9251724144b288d0a51305741b95287818a030c04180e121ed4a16482928392ca2552448c93711214a06448893712d549fe0fd873103fd49f602281fb0e624892419c935106549ee217847a863b00d410d81b503c10c4e189876f063949e607581aea4ef011410e829303f50276018826d013949d607e80fb0f0949ce16f8392a4e31cac04e8081048e1c02937c2dd069d06ae3de81aaa4db197c3a8526b8b1a16543c252698066055403a45a38d52127c2d146ab8ce21aac38052678f360c5a932c1b503bd498e18b83130f36089c36a5261808e10d425b8478a4bf141c32d8550a4bb011411d823d03f9496e8aa848b22b9496610e821b04e1495e289843508f11b46368925508fe11f4285842f09e5495624c849b09e51b4628986d0a4a71f7411f8700a49f0574255924ea4a312dc380523b847648ea2d1c0450b45493e022821f00e9045607c8114a49b0fec39a83fea497058c0b283912493179c380524781f2055408a52458fb648a404f92438476490625d87008b4707fc012847c8b3f168c2cf8784a47f05640d2523d8936142c2ab523b8e620aaa91cc047093e01d28b4c73d0e8245a291bc26d05a148d633887d90f6a1e12919c26f245148c61808368a45f09c4914522d870e058a915c0e5034948a6018809c90e3254c4385223808a488a912c21b2449489e0ac81aca44b01140da81fea44707fc0088074a443011410e8200918f254446348af915e256443248ad8fa21d5c2ea837b120a1d6441589550fd11d5e3e888ad116a20ac4138955121a174c2ea87570dc21fa290fc3e7243b02b40c7521b8ec6175a90cc7d30f5a0fbc3f65217895201d290ad2130fd2255441588ad12720de43748764a4271b74371876506f2484649e894d1161221607b811a904b1f4c1f5920123fa1fb212ec60f08921e5404b866b0d06245c412888511a60974907c6eb09b5483603485c4a417259445645559046259a2a7c54f00da155212ec71104b948260ed8272a40f0b7c18d468d8cde1a32902c7bf0f09480e3ed84bb0bd148063e983eb075208cc1be48bb905222ea8ffc121031936c64038db0a3fb259c8fdc959115d097604b825ca3f30b541bc436d92b224aa1b5c36d00de0daa8fbc2d706fd47d63ea855f0bee17428f9c7d506f9258e4b28962a3e317a43c18398a3df0ed404b8182a3db17a42b4856b004d06ae338873103f21ad20d4c1a900d206aa368c43509011b3e36780730da1) (ReplayFast.packedGroup 6 0x4d2638387e8a68308dc1c0533584561b5a993c0e101854c8e217847ca623029c97c4937896624da985c03f27794c1e3ed9306a59f0f6496753098fae4c2a90ac7d124294bae02093b8a5ab19bc9ce52b38a0e4e6294ec2e727214a663369326a4e34e2c984490d808a2432922c03124e1484e01892448dbf1b7c909528d8cda4a6292fc7af25d548de3ec92d48da3011c368425d8e220972918c7d3273d48b63ec936ea3f31f64959496582e24e4a4acc7dd26ad254e0b7936892a31f5c8fc494d80764cd24a5c66d269125160229340928708a499149418fa64db249fc7d7262117463ea85d092730f8c94649378faa4a7249ac4a724bd24be1129230925b01f4916491381ce48da1bec7d706f919fe335867e8d3719b434d41cd805a07320e7c02d039d072e01681ca889b00bc226444b805e112a227c02f089d02660148098824f00ec093412580760492094c03b0251048e01d8122822300ac08840af807202ba059c039016502c601c80b0816b00e405a41eb807a07aa0f6c03d03d907a601e81e888a300bc22841d1805a07420f7c03d03dd11a601f846888d700fc2354467807e119a236c03f08d91a76336869c9107256444148ed92ca24b2465c96511d9218e4b28862918724d4461487d926a21f243ac93510e9211e49a8846917b24d4465487b928a21ea42ac94510a9229e45e88a6913f22f444f4889917a2222436c8bd10d9218645e886091eb244c47a48eb922623aa46bc91311ad21ae489886a90bf244c42f4927926e24ba48bc94d1295226e4a6889a91cf253447348c5929a245a45cc8b91189240e45c890291cb22e447248cf9172233a488c911124d225e488889690ff244443f481f92a6207a460c953118120764a8881c90ef254443b476592861d92499c9410ec924c649f8764925b24e43b246ed92661bb241bc9310dd920d649686ec80af20dc02b482f906a015a416c82f00ad2086416805680172084005481f903e002a9e4c4490e121e5426d808f04ee070434153c787d60dec3b187d306fa1bac3ae86e50fda4f164b3890792b2241c2ec43798fae0de21c0c7d707010dee3eb837a86ff1f5c1bf47e98fa21fa23f6c7d30fd917563ea85d48bb31f542ec45d38faa174a2ebc7d50bad1a0633586808d0719ac34153a980824ea2998c0432661460e3ec9182a5df0104977534f8ce24d3a987c23b261d49f610d927ca4ff011493f409d81ce0272958c66f256149ee023927aa587010c96152738fba49ca92bc04724ad499610d9264a48f00cc92345a38442168a08ac033022907ee02281fa83fb01140fe41ff808a07fa101c045040511f6023847c8903011c240447b808e11ea23cc04708f111fe023847e8feb1f643fa4201808a08020efc03503bd0e6e3ee839a8bd31f6c2f440a38062028a04fc031013d06fe33a81be887719cc21d411b8066046a08bc033022d030602080c0818b010406246b58ce21ad2442c033110904b6021812c825f010c0974133808604ca098c0430261030e02080c2817b010405e40bf808202fa050c0310141029601880a4823300cc08c412b808604aa08ec03302391a3e337868e8d2719bc34946b38ce21aca358c6710d611abe33886ae83bb00d40ee41e1806a078222cc03708b1115e01b845688bb00dc22e445b806e116a22fc03708bd0e4e3ee8392872b1f741ca43978fba0e5a1ccc7dd07311a4633786908d2b19bc34a53ab80824eaa9d0c7d127414bb63ed92ec9253011449453c38eae47ca40ec81d00154ef606d93bca78319742e253bfa6be0a2a9dec487268d4eee5c2812114fd4ee605e8085010e1c029dbc62502cd4ed62ef8166a7672e9415b8db8886f11f433984370f09473e37c824b04921e142b2c5650ace009a8a5d1cf229619348a651cf8ca619448e753b1a2ee463419290b6a75f4ebc89d8425225d4ebe213842923191326011801b09914eb621c84c9003615b29d5c0e30a124ea604380bea74f09141f982aca74b010402282aaa7471c2c0e48258a7431f543e98d82a73f1c743d487eca73b19d437c81e104e54e6e1639380a733151431084c8a72f3e4483e816d22b54e560ad81aea70f4e1c64d85f919594e4e0b68f5ea7234e2c01080ff03fa0d529c7cf69208e05ec8ad538da2aa3f7c27f9156a717010c0228354a713005400b8164a70f183c2fe8d1ca70b066c0d18afaa7071ca429b8750a7031ca429f87508d5719b438e87b103ce1a72282c5050d55221e49b8886a6ff00c401b937d8a8a13ea9bdc4b523e94de60cd8e3ea2df19740d6432987ae0b4c1ac866b0e3a1ec40f3916f06521adc453869d117a24929bbc23723ed47e611b91f8a6eb098438053738e5214f43a853718e4a1d329b7c3f523054db62b085d291bb24dc46e4f8f806600c401b907922a605b47c7536ba1be4da60b68f56a6c702b46f452fba5f64d8a9b3c233074247da9b2c031006a0afc11d8272a6c70b4c1ac8328a6c31bd43a8535f912222ca9aec3c504ed48469088764a5331c743d881e725320a22445c96511154d6e33381aea6b3081c756535785220a5c1cd53558e5214f43a553538e5609141f982b0a6a3018403282c8a3071c9c3fa517f806200d43a686f504e545be01a803722de460c33c917ea69f1c94358534d85ca0d3248cc93712314d2e3ec87dd052e10029a4c7190d35)) (q (ReplayFast.packedGroup 6 0x33ec6ae94bd02421ecc43388f10b8e34e2a64c2e5069d359e5998d7b1026359aa63d2c3214d53164b68b33297e35ec6de83e10ffe188c3108cfb1aba530e38f94c18f561fb2a5fc95f0bd61fec6be83b928ca185469d8cc728e71e44a3954bda94a4e749678ba129770fdc12292b50eee0e6aa5cc3bf27b552de6aa8d391aba36e4a5ac55d28e14f6e3c893daa94b0b941fa94a5294d52ce1ca83970eee1bd43fa54b185ca0fd41ca54858e124eeaa3cc3a30336437aa2dc069059d51261f99443848a0e6aa1ac4b309b54cfe482885a98e7041c2b6801f02c92cd61fb9434966717aca3c8b3318e62cd463d890b1212243c44888a310da4bf499f83d30c5218ac6ae8cfb096a510c9ce91f9174208dc90f92f3083a5172a21c3d305ae04843d9837b28b610641954c73966631cc99fcdbd100236e2639cb3328f217ac314862b1aba33ec2b084b50bae242c484890f1122228c478886d18e64e748fc8ba11b2f066ca214c7387b204843d9858b08c211946d787b50e5a1ad495a81e317420cb405687230322108c1444b33a8f217ac5998b35121e209c97e895f18e61fec63e8d970eb251226cbc3a5292e4bca639d47916662cd44878861121223c445186590cae195431f85eb0c5218ac639939d23f2173c2f5816703360ee40c190e721d2437c24983c7049a365c99f932581aa14cc99280989b2f01dc03c80c51f8531ce1ec948518be313c2b081210f66162c230846518e61ed439686b503c60cb41af8c7896672ccc3fd8d96966751e42e787eb0c522ccc17287b907ea529c8fc93030dea0e6c938929d00de087c1a794af81fe04b294ed29d03fa00740b254ad86b20b4c19554ab87ba08c4a2e548587b25212a54c23725e551261d283d32891529e3dc83f50fe9529637a839a99d733ac6de544387ba510aa42c3a52909528e1728784a94301a408b549f8e5e1eec23b86aea93b12ac36c547785a624f2a28c6eb07012cd659a862728a251da59ac5eb1669526ea3287ff9b7a1ffc6ca51f98f721cd48fc549987ce4d02a4bc6e30fd1525611d8274a92708ec15654918f361e12a47c23b0e0151e62e78618a8c3157c2e9545ba91e1752599cb331b2d4eee22486829b2f20346dd4d4983b60c6a675c8131b2d335625a87230a052f1e39686b4972320346c94b358ba617542af84b519a92cce9ce8b910c5218ac1ec85eb273a51442e9890f10da2ccc6758d489667209c4af890911e20fdca1a930328f2516c1ce8bc70fd20f043878b33168a51c459a4d49a7763522675cceb28bf04846a4c19b031933ae66e819b28c12e462f5861b07b21f746758b910e6a091495a87730f6e494431a4ceb8ba617542b084b51026517a5c8c90f10da204c5c8819b28c2063467581211a91523ea1f818ca91b130c380548b815a12c4145948990521bb29f0c79b27c1521e1d69448a90b0b5ca245483a39e0e62a40c7bb0f0951fe3cd868ca8fb1b9c2eb54678f261c3ca33547b80f6009aa3cc7b10f4e36b2a3bc5eb0ba550163c99404a8eb1c7c90c54738e1a1fa2a38c1210b1316bc2c44d558f661e9c6ad4bd78e1a4f725e3cd550fa2242441388f112be2f1c1698793127a1b74a024bc79aaa2f1c5eb8beb28df0484232858a9aab1ec43d98d54a8db052c095546b85be0e623ffc7ff1b711a3e0ed868ea8d3079c142546787761fa2405c2df07291fe63fc880b1b755196a32880b0fee365aa32cdbb0ff2364aa31c6b70d6151861f69442a8bf33ac6a4c6331a914bde11983ab25ed51760568723050d516e3c487911a6d516616b832ea8af01cc03785cc926724cc2c445c78aba171aa2ac8b70ba9514e09092d8a8a315842af8d0ca89f04843d985ad25b1513609087b325b1512e16b837aa8931d5c1bd544782a204c2a22c3ed07ca2da2a21c4b5015a1754a20c18f287f21b4487489f81ca13d23b2c89f0ec950f625b8634a877087c100543980d601bc0d354378ece1dbc3fa86f5072550d639a8245246d4bc60b0815f07224bc2a19c06d035950c60ac8370a85f01a42ac542d85be0c5aa15c38702cd50a60a6812aa8031574a00542783b61a52a12c3a104660df2a11c38707fd508611f8392a83f0b7c3c2541d87324c6612284028a5b4c64296541b810a0312a0cc23f24e5505e03f9228a82b074c13854138866115aa08c1b903b9503e217847891d31c242d687950aba1804224857909aa2354474539da73a30fa499c8f5126550363c585610b5e4dbaa05c72d0f6a127425586ae816f091c05b82aca81308840fd5407a556175aa02c3bd0fd1500e22588b900ad50062d78586a7ff208c477445588aa1a329b7c44926dd4ff604180bca7f7053c09553f9845a1b4a9fbc22d0dad4fd61148368a7e712d42b0890712394fc615682af048607fa9f7c58727db23c448453eb848a0e4a9f4d08d27cf43942c290e8a7cb020c06253e3a4ea04629abc70926ad4dbe2fa936f126d4f860ed8314a7bf259c9558936a7bb4a143f453db8e1e1fa29ecc12710a220829ebc08325dd4f5604180bea7a701ec05f53d18bf24e4a2f7c5ef096617429e7c67f0af223ac48d53cd846e0eb43f492f506f94f2e07180c2a77b237448553b98ac217ec9cfc4b30bad4e764068c40a73308ac36953938abe4e4625a85d6a6df15e44738908a6db03fc0955369896617529abc4490cfd) (q (ReplayFast.packedGroup 6 0x4564238805100aa120c1169517227a455c17994ff03962904059433f88e6456423884830106545c8ab848722aa10bca7d833e887f023c0859518836311c42418045044201d4a828f8e80ef496c025c47322b211c424185930b910126239915908e2120c024915d24b61254248915722a610bc294845680935474823807722a612348ab80e31fbe01e4242915500d6094c239915908e201442418049088a026441f8839112e06c407a90a70b361722024c07722a612348ab80e31fbe01e412980510096012402a951f039a1104437887301e6207441e843f0131547e03b9153091a455c242915500d611cc8ac8471090606cc89486a90b9a153436b5519aa0a4e3a220c48d2a32455a0d8c48522aa0144025804900aa120c33b8441103a06c40d991290d5207f436982790e720aeaa8ec4710b1f045c07c90e081e3160c2e2407788e203c403b80791fbe43840719157090e45542c7951b81f2045a2c7c483085e53ec0479047271e05e48a4833f890610bc22b847322b211c47368e6f0b9217342c785990c2a1e141c5810502d50cce19f83330f0921068aa848722ae14a62a385cc81e3094c02880f10996026442088e508ee18fc2a3915729fe1d0429440f18906115c217915501e2121c7ef80e322ad5466047847322b211c42418117271e545e33085cc81e30acc04780a701e2542e23991590cb611de239915908e2120c2e64473892612248ab915508e6038c7ef84770a16542a23bc49322ae11cc0748f6901c63f7c077913100d6123c8a9848922aa10bc24b915d090639b473784cb09be14e423d86970d421aa4380912908ee54640d99127254f1a2422d4477849a094c8938689036e077a239c477214e123c8a9848922aa10bc023849322ae125c8ae8471090639b473792a70442089c116822b2252449c89e913103660c94a8d84cb09da137c7b482532a2e3f7c286847b0d4211cc380551780a2015413e80792a2e07a2a8dc42f2a221162a85c49722ba123c8a9848922aa10bc24184590d12449c33b849322ae015423d95010d2e1aa407480ef22523da489881b304fa542a23bc4830926455c2449155091e454c2178476aa17094c0f5950b03995466028805504fa01e40f59517813220ec43c44778a16169423c447188ee11c48ac848f22a612248aa842f0926455c24b915d00d2120c22d850b08f61b1c2ab551580fa027aa89c42f0d0a11642a286d8aa23142ca80550f81120592a80c47b0d8e154a23bc47122b2123c8a9848922aa10bc2499157092e457402a84831cda39bc22b845b0a6a19dc344868508f211ec89386970f761aa489481b308ee411c0a5815524ea429c89e832503da21e443881cf05da046a23bc47122b2123c8a9849322ae13ac8ad84ed02f63da2239c085017d11c602a848302a205740ab90a7227a411c23884772a02455c243848d092a45548a9915d264611cc354869722520c9422d86770d12449c17981b3039e54360f6950b90ee21baa80c4710cb6170a23bc471090611dc8ab950b22a612448ae950100d2543432d8556aa1b15142e1550182ba44f40349500aa1711c423b915702ba44f40348483281e496ca859501aa02154aa85c47108ee455c0ab950a88ef120c243848d22aa503c8a9447182ba01a424185c108ee11c42a89157090e12348aa91532a1310bc22b447782ae11dc8a9950922ae542e27584ed271d5426243859322a911de2e0815d227a01a4037848309221214246915d22aa455c23b95010aad11de23b85370dad11c689e84832a1211c48ab95010ab111c62418487091a11c48aa55098906457492d849108e311c422b9152aa031d24a80550780f202caa82c48522aa12348ab848f22b2164c33085c2aa0744f4a80c425226153fe24184fd090e124c8aa9159085e53f62c98478a9f71a1422d54f980f6037405f54f78f021dcc1a854f580fe53ce074809ea9e3088c0f054ef844a077aa76c0eb244d4a9e01b92a6a9d71a2422f54e98ac2157468e4b25964a0edc63654e78f4e1e9461454e5819a032c89954e382aa0c0c1b954e181b2033c7ec452f841207ba294c52900a214baa6fc4931e0153760aa831aa9b73bdc75486991e0d4d2e070829726964baaa6cc33702611b1648886c4a9af0cdc0a78370a98b08dc143532389324c8aa5fc1b3039552de13581dea867387c17a8e9896370edc1d283b31635487619a8293287548161f38237243e22bc1be4d7d8fba0b949024cfd82ae04725c8c23f072d2cce0ad94330b891ffe6be85df17222ccc3ff86230c4233f43fd8cfb07c2066ca62886b11ea52dca24921d174152dea5b939c99fb36f467e8d5f033652fc43594d728922e8c1ee921ca9af066c9ce94d587b247fa675c0ad1e211ffe5c88ceb0ff61ffaa24c2e52891534e175839899d72e4467554d181ca0292a67c14d0261533606f80c28e5f1cbc38054bd80fa05926becb33172252f46be54cb81060592a5ec8011af151c61f887210fd90be608782f897232ccc5c886250cb218a43158ce51a86066ca3893031ae61194a5e939d07b204848aa90a70902008c09954bd99ca52948fc93e517160f740568fdea8e32ccc5c886250c5218ac6728d4307ea0fdc9ce8b8b259e219c4788d19273a1ecc2ae94711af1359e1cd82eb02652e466b38b911b29359e6b385df294a4e7431786311026) (ReplayFast.packedGroup 6 0x579e09b8cbd81ea048a5f2c67117ca579c2248cc317cf1ae465e4be58d821aec65d84491a612f8e337867117c62f9c35f8be4ac0b5814779848d1e014d66b0393591d31586617a94beac2f051c09f8e18ac2b0374b09c07b0179584676081731ba553c6337867529e1583e0ab85cc8b1f19bc3388d5b0b1e3542b06c14b01ee045a5f8c153035d2fb65f88becac170c945d742efac16383c1778e06ac170bc41798e8aac1313bc04f54dd86d653741b85607842608347425605892a1244776531d83664c72b01ce4b02de380ab00c0d101b2376aaffc4f108b934266848d0eabf357e46ea816d1c1d57e60b795f8abfb0c1c6c355fb807a00e46f640c180f60302afcc1731b8557deafb8ebf04123ab2afbc217041a3a6aadac49d2b6957d670c864f1c2d57ce3a493f8abe338542c28e00abdf01ac0348372abdb01c40398372abd705340d255e99c2215d477055e78cde19c469b95e59a561ae469955e39932325435d8c92abc303e408d4bf18d722fc2aefc0c925b5577608a805b2b05576e243882c976b0d7c5da558f894256e26c6c66f0ce208b436a807106e5361e33786752b1d36166c38d850d8236326c3c6bb0d7e361aaecc01b013d575e7248e4305e6380aaeac6791ce1574e09c8124aba3230c42b4e33807e00ec71955cf813e342e00d81189a1319bc3388d0b0d763422ae6c7730efe19c433985a92b97142c23d55c9ab921f1c3e48ecaab933b443e58f06ab5356dc73f95a91cf156deadb864f0c923c12adbceff0c8a3bf297dd2fb2b6d571e37585d6ab8b19bc33a822703c14f3e3848449279d570e73885751cf1570628794f8ab7f15842e955bd858e1d42addc6531dd956e6337867308b556de73a864d1cf12446488882eab6b19c4339859308f956ce0748750a5f719443298efc8f631ec41eb86ab03ce4beaad8c4eb09421162ad7c2c52b5b08b43a655ab864a388aad4c6411ce9560e0199582ab4f3a6470f82f31da156960aa811cab47015c45c8450ab433c2474181712b0a397c70f805b0229567eace8ddf02da386aacec17102ea370aacdced108463afaaccce890cf23b12acbc1ff0551565678087411d7d564e0748550ab2321dc410558f844a0782ac6ce671cc20bcc702558bab16399c2128e64ab17109c2148eaeab130afc3a6558788921194775530b89fe4c2aac2ce5f1e1205c40ba8e1f1bc2560e07c807d253d560648792fd06f555fe25a85d4aafb20146cd468f8f361a3a96bc49f25ad20ce41985b6a5af088496b557b885e116aabcc5b7089e55de46188feaaeb1ab40ff5573843e07faab8c1b503b955be0739228aadb0b943de834eaad70ba41248392a8131ad4a0486aeaad31a54113868caacf055c08a556581ce03bc27a489f81da227aab1c54901ca13daab0c0df27f9557e3a38700aabb03ac9ca555b8ac217625ebd3b90bf62f5aaacc5450e95497e336925eaaaf062c7ee5555829a04b28f6c7830bb617948f6839aaaa744cc8ab840f228155460a78130a3e317948f854a38fba528aaa7c2230591553616e87bf069d552e1719275063555264828936aa8f1eec357554585ca0e4aaa1c6c72a831c943a5553f8f8e15e2a9ec927126154ee48c890aaa73235c48d5537894a117a476c2d311d954d63ec87b92a670b743c255318f7a1e12a97c1b503f514d629a92dc87df0fbc8ff552d85be481c18a8155022d54ae07681acaa5303b49ad5527850207a2397c47d08f249843975525820604043c2552380f60374914809f29f202f4a90c4b70e6e523aa8fc0df034954762ba951981ea0442a8bc4e90e01542e1748249073154260a9811683d71a640f55505a4a2115aa7fc87703d253ae13c80bc8d4300a406a88208a371a8428d847a8b331a942cc847ca8b71bfc27b525b8e861c020e3c1c7089d19863308750a47b015402984ff0316119c09488cf919e21625e7c575085a112a44bc10b05e615d418c8bce857720bc44b82ba9f1f01bc2e54e6f80e629060388370926b01bca2d492f8246001c0f44873893e11fa420c6f309ed20fe45c884e9073056c2e5458f8d72355a294c159125d11de245883088e701cc16744718f7a1cc40fc86b0888b1bfc138435389c61c021a5c3530eee0d2a220c22d29390cfe0a180f50b0a049a024c483009244c419f80ef22ae121c246915522a610bc22b847322b211dc32a848308e645640249131067e03bc8ab848722aa039c27b859324c10cfe0249131067e454c2488485091a45748aa91570e9248f419f9153091a455c239865b22b10cfe024913108e200dca859157090e12548aa915d045648e2025c50d018101260259155090e455c0248f69090a454c27680e9067e11cc8ac84831cda39bc32d89350ab21d0c380807f0142099c20f9148887f13b4074801f013d0cfe241915d24b61254248915722a613b4a84404988e6456423884830092457492d84950922455c8a9842f08ae164c2e2853508f101260249127006a11cc8ac84710906089c19f915329d64a9c00c842f108201d219fc48500964552188c1050f0906e60dc81e08363089c0109275062202ce34381e080ef1a2436c404988e201242c79046809301dc0248253011e11c4241810b271e05e48a490e1036244a40d9843f22a63e3c19f8fdf00f209f4059923900ea455400c848708ae13ac8ab40b388e6)))) (q (q (ReplayFast.packedGroup 6 0x2134461844e8883596c82d85052aea0bb43569197038e5a0c85b8205001e008401183090f3645ccb4c8207232a45dc944927f2336057492784ab08824c7c2e6565b8a0a55d417181c7040a00847588eb301fa0c2cb2d878522ee1a9c0ff52898b0a0154029951d0aea2124426884f118e230c48192890b6d1416b4190b7038e1ab48cb957505da00848cf821322e60814106917703f649fc183905b2d62077c282919b047609d4a18912f2cda5a0c85b805301e6008c7588eb32c8205c4429919d1096545ca8e845d23295aceb39919aad63071c102919f042645ccaba81db06e2467caba821322e60c1c82d806902b244bcb16816d1eed58b600d9228aaf301540299578aaef55dc2db5575838e0daaaa5c1ff24fe1aba356c1c7040a00847588eb32a96466cb16957520b650c41b5912f05da0b8c18d96b1233e08348bb81ff0d5a5a5ab58d683216e015402980f300464a9c8ca85752a3a2124427885112065ac4ae9819f0b6d5ac60118eb11d66160c34586a52d2d5abe39d8b0eaaeb071c10280211d623acc0aa927506de596caba9176ad5b126c2858478ac5b071cb16836aad5707ec8bb565fac623fbab16c76d0ece3ac475982fb0f3645cc103821322ee4b5c8cf554b838e14161029672838f003c011850522e6081c1099177233e071c354849f08f64fdcaa59381249d552e7598eb10a0a45cc1039177067a0b9c00d8021001e005c0118213233e071c354868b0aca1e1496b8685232a19dc0799683216e0c7c0298583024e127c23d919b2c5a18b4313850b0a2646742798606838f465c2829173040e45dc19e8213233e0b9c18f9683216e0154029820501e6006c00b800f0042008c7588eb3038e0574255969f0b061594093878510ae53ec45e9195085a11ac34b86d52922597a0e3d197038e466a944c055040a10b4233846b08961a5c29186d5095246620e3c0f32d0642dc18f80530b0a049c42988c1109614148b9820722ee0cf4109919f05ce552cb559195085a4a2402a80532a3a15d40e356ab80463ac475984a508b61a14b4b554b8a0a45cc1039177067a084c8cf9683216e014c0118eb11d660bb4aa5879b0616416ca8e91952d33129422d4505863e5a0c85b805301e6008c28287bd067a1efc8bb820d233e5a7c8cd868b232e1614093885310962304b4c82ed060e416ca8e96a9a54e4652b4cc055040a00840f086770d124654216844f0aea4a26ad2905a8d17127c23e450585ce0c7cb4190b700a6081407980211d623accb4c919f2d2a0bec3c281e10cee1a2c8ca85050b06049c94488591206160c7598eb10f0a0154029919b2c5a46742b896a58f8e16e2282ceb31d620b9cb4c96950f0a008410282fb03c21a2c8ca8677233e08348bb833523260c7cb4190b700aa014c079801b2512466cb5291970a0a048c0c3818b225e3fbc06f8519017d1416010820503c21a2c8ca867703ba01540118eb310a62304b16919d0ae2114426684d323323ddc24d826508fa141423c562d90a62304b4180552c5a416c084857508a2132cb53c5df0c395a962168585024e214c460844f0aea58b482d56a38d1a0782b50c73b0a655a76278809ead335a74b4c569f82ba5a6ab4eceb11d665a5417d569b89561722b4cceb11d660b9c102802103c21a1cb4bc7852d2b041c87a5693802e003c2509320ad23132cb47c0e5013d59deb3b8feead1b0394914568b817e3fbab44c4cb099e027c7bb5687830a5a1685b968381fe43d2b40c57508ae4652a48c2dd292110be217849908ad59fe8fc8735260655cc154567d890e119ab3dc22d00e959e63dc87f4acef0a848c95675aa4a04b2b39c15d06e10d0e1a183490f0959c624e8478acdf2c3c3fb8b10acdb3ac475981852cd7548c7f74cbd81ea01ac65e811105da57bc9d74cbd9092214465e831f06e24ebab34c07b01ba027ab33c4ed013d0cc619c83310f0959961139238acc7337cb30c80d19c1597e1168372acbb20346bc565b8416081c8c6830722e558de07c963688ef00fc23b5659801e005c03a5657801a005403a5655a4ea045a17dc30905f61e12b29c06900da1732078c03b026e208442880f1024d594649d891d0d3d53f6253850b29f9593e2788456a80700fc2169402ac9b08b436a52478606491ab25c07f01021c02b24c597266d591e25381510b2e1712b22c68908b14a9e25292a6aae3086cab840b189fe02c29c3c42d0d3211a204cc079099e026299bc151295d4cce06e9228994b00c407280748a1314242888700991f12142168467089623044644951873e0f444a84607a66e4ccc65286030c0e323a99bd33726650a6e9c386110bfe184c647429185220a6c3805643890601b445f8bcf0996027ab20c585024958fe129809880ef129403b563d8cb2069ab1dc1510b2e04b243fc87f03d958e62d08103025958de0ab8116ac6b146423c520d80da4832b19c01d0179073e10381b3039d58c628c93d4a42f03bc90b562f805e123c96d562d861656924a9c9531e3d58ae72581731b8d58a6138827701ce027ab13c6f90cde19d4b0d809f00d6039c0f08270ac4b161471d5259a4b225141a781feac47020c94f5433a8663b7ab10ce590c9e395ab0dc6f92c35587e021804529ed0bbe1778e891d820bd4706561d819637e2b0dc27729e209d2b03ce05028639e2693c6bf1a4d) (q (ReplayFast.packedGroup 6 0x71c7bb817b233a04dc01d917300560154079815b02b2466c8c6831305e60444426887505f6072c0e894bf001219dc8bb835b25ae465a1adc48906b50bee02a8093012e4b6cb178493232a46642758665178616d45e241c7826e45cc02a80f30036005c0108ca501ca48a40ad8159245e09348cd918d04760bcc0888849109a214443a94bf22ee07ec92e831f0d520cfc8cb41b1ad0a02ce255919b094a465424f9197085a12a48cc848300da006c2c280b3118e59f427e84ff2d15012e02596848343198c2e64099acd63dda025c0230362465c0e391950096123c246919b29fa4662025c1b1232e071c8ca849f20b604dc01d802b00aa005c0108023009616640d08069018e20844188851107a0bec233912f194a03b406f8f7723323fbc04c824d03ba077c171926685f7006c00b800f00423ac475988cf2d3e0c7c2b282fb06dd068609b803b00560154007923902b644bc234885703424b6a234c15b225e0574233c49f023e03cc011859308fa58d43548fef27625a1c091404b8362465c0e39195093e416c010919b0aea119c33b846903ba146c8c685530cee15d424f8137007600ac02a80f30036008c7588eb30b7a114445f88c11172214447d882d109e54740258265013e1cbc2c1812706ba16e2025cf7704ea0354064823b2332012c7f745bd893e006c01184cb013e3ddc26795112331154e2ba8137007600ac02a80f3002e031c410805725b6214448188b9109a1144a8e86ad225e05b47bb80e92cda4664091864f06ba16f228dc02103ba19dc24f8137007600ac02a80170a36208402b885111721144265855300d21ab434b912e8d5b01a465280ed1eee133c8cc4697826e03cc0b68f772cda048c18f836e8aa7006c0079239013e05647bb816d225d146e24f800f00463ac475980c72472056489780d101b2032c7bb91991fde0994286851b06a65402234c4670d0e19dc82d81b1232e071c8ca8575026e00ec01580550036003c17682e303b6547418b884d11864b6c22880c7099648e405081591eee034489744678362465c0e39195093e416c09b803b023e00ac02a80f30042078417682e32a3a2124426885110ee4b6c063846724c60c5c34b86a90eda45dc9d88109024607bc054965e88cf003c06392390042078424f80231d623acc0ac912f0daa036406586a523323fbc17d850d0ace11e20d8d05b00461ab40d8919b2d5202ae2c28137007600ac02a80f300360084216857506b6547417681e10cee113c45f88c1118e2144055882c86b7161401d805501e6006c424884d118e214496d80ab88ce590406384fd01565a2a0d8c6ad03620c7c82d81370076047c015805500423ac475984ab038e46542168553104211a446381e105c60d6c9d8926324fe1a5c23586d90b0655d22a9c31f023e005c0078021018e01d40ae815b231a4ec4897832303f6032cb3b44698cee10b418f81370076047c01580550042208402b88c71172113426584690aa607fc1b893b08aa712ac34b846b0b061722234c4ab063e047c034815d231a4ec419181ff03f6464c34b86c7054211a47f784fd09fe154c8cc46ad890a071c8ca41b1a0b604dc01d802b00aa06c48cd84ab038e465421688cf117a4a2402b88b90d5a19dc2278577233a195491e85c48d5b008435681e0a513006c00b800f018e01d40ad912f01b2032c8cc8fef0a1e02fa91ec15b275d22f621684ab007601540798017001e160c093866110a6215c34b88c1117a4b6c23380c709fa01d40ad85c1225e1b5406880d90cee3ddc8cc844d0996564a467c4ab00760154079815d2cb25a7c063858327b11ab6171905b0362466c0e39195085a12ac09b80f31d623acc1ad92630d2e1b6439286610b06170c32d87508cc3049c467846a86b70b8c255801b002e003c010969f06121b542b29480838f008c95341b18042008cb54833f10a6212c09b95d12a3a19dc17681e0816704dc01d8055003612a42529199232a1a84b218f7680ab008410280552d0642dc0e3918d042208648b9919f0166127c25584a5232e466c8ca81b120b64a24176835b03c219dcae841b1ad0642dc0e3918d0432467c059849f232e12ac8cd8585094a465421684a9233201b41089173041645dc02a8053040a03cc00d80211d623acc0d886a703fe0c7c1a381272326215c91e88bd1fde119c27e80be816702cc173c0f921e902ce0e3918d0432467c1089173041645dc102802100463ac4759905b254e465433081e1016619dcb4b81ff05ce5ac4b4a87850d5a1b5c3df9574ad6308140e3918d041645dc01081ff05ce0c7c10c919f2d0642dc02a80231d623acc8cd95d1232e167c34555d18aea10b419f95d1089d5a5e0e3918d042245cc10c919f041645dc01082050cc21a9c0598eb11d665a5c08290f48d47056c65246618046071c8c6821122e608648cf92a7232a416c10591772d0642dc02a8053040a03cc17682e3062e498c3b6879b0d2e1aa435181090db2465c2169289233655d42c1846b1192212c0888577233a1984b2dc5df0c3155d62e485c302b619848978171233954c601081fb03fa0b9ca98531f84ca545c04f46ad8d4607f439586d68a0b01a404f44418d121b520e3c1c72d0642dc10280230d5a465caba82ed05c61414b2d905b08820c6c95391952d664a26216805500a64a24a8e85750cee) (ReplayFast.packedGroup 6 0x142c7f79199092643d408280f920b600ac96d883110ae238c0e88123089e0c7c10f8225045a1ac43b3831b06d5074607c905b009601bc035968703a244ba227d18d01e216148cb8023009601cc2c184790a16466424980550076026487a80f920b600ac96d8857023e03cc09193b1043608848b98313233e0bcc3e68a8c839f0a040e742e784ca1c0214ec00903990746b1e919d03a205ec7bb41d180d65454a1c84cb0c7e14aa078c0f1225e012c086c06f00d60692078c03b023e012c035805501e6006c011813921ea041c08280f920b600ac0e8919901b203c496d882110ae231c4a68127030e5a1c8c98fef27fa0a8405f963122ee4ec427e9197045a043423641d1a1ea03e482d801b08cd06860d981e882230d4c04f410d8d32467a025c2e7009503c62418495090e467c8cb8eb11d6612342499195233653ec2cc878480975a0c02540ab8cbe069a04cc51b0936466406a80cf1eee3fbc28c94f8809742dc01d804b233e03c48cd84970222416c015805501e6008404c91970b0a068489780ab232a043406380e501be03b423b88211eee3fbc8cc8845118e214427f950708da049c13c8699063e5aaa055c0f123361614025919f092e044482d8575085a02ac8b98679089e230447d96a4821b012c8cf80f12336125c088905b00aa006c011810d23325a4c2508159231a1f34b338f7702f6467433284eb2d02156422c85b90e7219dc3628900821b012c8cf80f12336044482d801b03a201c40868f772d3a154c8ce410d8096467c078919b02b246343e680710076125c088905b00560154079802100463ac475980d502f61a8496d919d10a223fc09385b9063e0434191968124fe07ec8c984e5053a1c020e8c03b092e00ac02a801b08d215cc8ce969d1eee035496d88ff034e18fc3e385ba8343467c8cd8497003605b40b8846703423ddc8ce84ad00da5a7204cd0b700360744036849b093246648ca9689013203c48cd905b0aea00ec025919f092e0444015805500424b6c416884d1182547422882ed0cee19e40f0917288d300ec01585bd08d244ba2dec0d90cc511a601d802b013220cc31f81a681333ac475980d5019e02620e8d0b70076012c8cf80f12336125c088905b08d2160c0d085bd225d068601580550036008c0b6817108ce43d47bb919d233207440d086638c9e20ca2dec4690b0642dc2a985b52339154e01d804b233e03c48cd84970222416c015805501e6006c00b80211d623acc2b9817b1eee548c65280e51fde0564914809f231a1f342dc88f911fe214496d8127019e0c7c086919924fe07ec271948e88d342dc01d804b233e03c48cd84970222416c01580550036008c23c84fd08d2154c41888e30a1658d48cc8fef2d0e44bc2da919d02f619047bb96910a5516d632c81a88aa7008c28dc4790a1658d48cc80cf1fdd11a601184790096467c078919b0a1646643a987c72d5d03c6088804b233e416c015805501e600840118eb11d66071c89780f1232e1274234919901b21254b41816d216e3ddc01d966d1042210c42881250246160c18f847909fa146c0fd8279016a59aa28dd3b102ba1722234c0f1232e008ca7e40f18036416c0e3912f01e24664233c16d02e23ddc8ce835b81d2582217dc50f01c602fa0e7c69903dd03c682d81c7225e008c078807100d2054485b81cf232a05b40b88f772c9e46720e7d05b005600fc025919f0916015408880d9105a230400d842d2d12073c22640f1a0b600ac01f804b233e122c02a8111038e44bc06c882d1182006c0789659094646542169689089a5a140e7c03f00aa012c8cf848b0222416c01580d91042214446380f3003600847588eb30cee19e48b981df02da05c47bb919d2cda548c98f81231fde0c7c27f927f270e45da078d05b038e44bc03680f102e219548ce40f1ad0a012c8cf848b20b6071c89780d901e20c7c82d81c7225e012c8cf848b01b203c408f846100420dc49d8927f03fe551c2e240f18056015407980f0838f19740d441b1893a056c2c993c08223416c09b9684821b05340ac93b08167143405f404b809645cc82d8111021a043c0d881c71eee05ec87a919d01fe041c08290b70166073c8cd866302b617320e7c0b3007600ac02a802100463ac475985752d024654275845b233219dc34280d509261e1496d882d10ae21c40e791770d4e07fc18f87bf067e1a2c8cb41c78036005c072809f038e466c2ba8573232a13c48ce41c789561a8a0d8c10d00560154079801b004644bc0b6817121ea3ddc8ce80ff03a242dc01d80b32cda06848cd964f232a06c48cc848d25b6215cae985832d3e4eba0d8c0e909de53d491741a18aea5a0427891948223012c8b9905b003606c4b4190b7034244bc0b6817121ea3ddc8ce966d038e466c0e881110926123c8cc919509d653ca088c137007600ac02a80f325b6213442b811102460bb4179831f06d646320e8c0c701b254542779198838f44bcb3681370056015400d80232c9e46540e8919705f6027c03481c685f7121426584ef280603648cc41d1826e03cc0e3846902ba214c8c6884b05e604420e3c137197a59620d0d05b03625a0c85b804b22e6071c7bb817b233a0744b2c82fb0342466a17dc0ed2332031c09b803b00560154079849325b6213408882ed05e657bc8c641d1a0b6012c0d89683216e))) (q (ReplayFast.packedGroup 6 0x544cb78c8b10bae1b9c49e56efaa2624dab76c7af1279518e0f19462a3330b848cc56eb8e5a1ed4358457b8b5e15eab59c22f124d544e3eb8909121e24f497e86e907014fce9f9925ea92317d425996b2a33308f4a8944318cde48f421896ec83eb07d40df468f8abe17d4259919923e5162600f802302c510ce91e868f292210ccb7545418f4a162222dc54108b55bb691e868f2dd7129422b56e9896e13dab73d6e7156e0f44541416b813205aab73c3d307ba2db26a4c79b1a915b968dd84cf1f115b8e07382c8a8ef1e9ca3b56e18f764d3ab6fd5ef247d096e04b871104b55b76037806905915b6e189831704461e6c0ef56b3a51e5acab6cd0751f1a05b48a756d78b5e3592b6ad45d27a25b4e955888cada31c2ca8356cf84520b22b66c0ff06215b2e0bc817b229d597eb2f9102ad9346bc2b991b0ad8f0554a8d56c5847e0b7c1e08398a8330f04a0c56c3896a1762b60c06b00d20dc2b1fd63f17ea0d64621563f86be58fab5fd23f00d650c2b5ec3f7048a0e5ab5dcdb91b4a1aec6d756b98d8236ca83dc57720f55ade5858aa303ce2a0a273c4e70e01510e1fb9442ad6b228419546838f2a112434196b38abe4e7ab58c9352cd95abe17582e502360dac83156ab9216246446a93c8ad53592c04f56a5a356463c20e913cac5358a403e82768d0754ec341443188621c02b4bc0e701495a5637984f2ad2710c422e569184520dc2b45c43d09e55a2687d902f02e2436ab43d003229e061486345bd87e616f2951c01f25455a162188456a83b50741ca539780da01c40d2538f8bf243ea795d397271e05c40ba8f2a97772eec5fb8359188911d60238475004d5a0e10f81fcad0303a4256567d85520a9c39b93d4acef0544096566d81d60692b35c0812451599e04c816497770d841af8bba8adb5024379843a887310e42b6565fa20a15cc81849578fba0e6c3c2809902c2255ab28c2a925de0ac2958d2b103fd593e00f80beac8f0ba4a6c839aac8b17240a8815d0695590e95881fcac8359041eb83d91505590655183dd16c158fe1b08bb8ac330dc418c560991ea162aab4c6952ad20772ae9c9210d3d501ea038966aa5b01f405154ef85be54b407c920729de0c5aa96c2df2a5a077c0378225022e0c5aae8c8911149505611e9414ab2720343fd8d3eaaf709149395577a7ca03140428398aaeb03dc09655078e460ad41189506aa8f12ec978553185661d4aa97c4bb24a554a601a80650066018c1b88312aa3b537418a551383a606fa4fac67113ea4a7aa88d1fb0701541e25a9489a9125172a80c23f04e153f6a6c950aa7470ebc15a8231274553eea5386f5233553ce24f8478a58b130496254e58e4202b42ccc5990fd953861728398a9b300740108164a65f152c9974d278d82349a94ed29d0401522e391948aa97f19b4b2854838fba520a978c7dd25e1112e247844aa8071214a0151cf8fba473a21bc047086d4a1e02092869203125c48041cf841a073aa5cc9292a6147c62ed91f0a96f126ca8954b58f6652d2a43c5ff290d4dbe3ca936ea33f1cb48cf472f80861cba2f9c4ef0be55256069963e8163033c05854918cde5242a40c13d2c81154e2628552a8ab081cb0c542782a654a25e7c489179d507e09e951c83d708340f547f9901e1fe2a07c4a30b9111061138440a783143c9e54875895221d29c3c65b2c8d01de1138076a6671294b225321840e52fa92fc71b24bd4c7e25294faa62b1844a5c5299844652da944c0cf29c949f606d94e0a4f7053ca6c494d826e25324a5c7a91295251610e894492731f5c49c49138452244a933c7b92459499603d9332a4c7086ca97525d82a6546a24cc4992af5030606e80c0a4a3128cadc523d8f36509a91cc499281d48be0da927ca433126493d5217806a49928cfc7b52811466e1fa9544909f0b8c4275199916a209c2eb46cd857e525222ac6cd08a9465e692880d1a4546560cd913aa32751541be518d8aaa1fb28bbc7bd0d6945ce11493149d67088c0ee46d989521d2411586d88d8b055408e830b2ca9190632086c49043124c06d88209d6303a40524cbd8936142c23f4441894a1102648c1dd28fe077a0e6c20d0cf206cc0e64bc58e520b3a5e1c0e30a1e4f524b7c7370a3d240610c8149106123ee07384ac919f03849fe48c381d213bca8a48bf8456485a45ec08b01121c0243ac7492669213e1708026909b00940ef484b8e524942424c15f004d20f638684b30bf61352397c14d26411b162468571099a112eabb844a8d5b1edc8c146a78fba507a351c2910d430384975469789621352342c49b08f50abe0a981a4854f0abc37a82a6850f1c5c1434665982a18ac61946638ffa36521f7c3ef10da25bc90c45f38fb601f4976964a8b7b0b949f545998b32063a2dcc0df27a91666435896c8ab3054c08b951b01fa17a22a9c01f004615a40b185e88a371dbc1a744eb81ca12b603e9228889f17cc22744779a2a18446b5446984820232233c6130c223242228c4650d764a62227c5ff0bf23492188c14f066e04aa0e8d2db11fe16ea025c04b2d0903c63e682f317b1015605f81310c4e06b2025c04b00de01cc078858300aa04f40e8405581e2160c025807300de01540e8c5c923350266083831080ab03c42c1803b009601cc02a80f3004616148cb84790a2e11f404c963509fa) (q (ReplayFast.packedGroup 6 0x2c96448971694d729acbcb4abf88ce183c6584a6ba26a2c94535861f157e2cb42e18ed92eae20346588b95056a183cb7a4ed985be0dac5da96c92d5d2cb6317843094d706a430f8b2d168229ac306819b229d2dc64b18880957f2dc43478abe96e320345a04abf964a44d4bcb85bd29620fd4a96861f1db22afc3079702957f2dc41ee8abe9db306a430f91c52292119c9c24ecdad820292677c03500660c6a592d797101a10c489a878d164a32c46368b410fae1c44119862f0b8635342ae85af1db24d9c61991f92dce2bec5ca8631056a33bc2588723291135ae0a59574903b44c485c81851fe11a3e1da93c888635e5c218880d103a1a3c89a878d0c0e185cbc08d6b17c2499c3ea855f06c20dac6198ecd28ee242449b4431901a207434787dd226a181c30b97811ad61c9c25996b3078208fc2188d8b2d5624dab59c80d2f02499c61982df226a2d04b598b9507ee510c0d4952d012e3dbc20a8f90ad670ad41188afb126e242c484889111e25c5ca5a8cef0c663532a55c2b5295524ae336871d03ce24aa9e4c3b91681207689a82db901a32c216cc8d5123219ac38496b32791072e16d82d9103a21bc0e5540d8d6e1f3a58ed53708be12843a5468f963a5e5c347880d186635acbc38c6c8d1f0e743474b1daf2e44d430b8607281a2c741b58bb523625e645de83b318d92c763478b1d2f320934bb58c6c8d1f44d440691f9196235ac6368b952dce1a3aa06d40d2ddd5bce1149430addf5bcc89a878d101a10346198cb11ad631b43d382d72ddd52461dc83a318d95036b798b250fb21ee489a84330c0e1e344068cb11ad6362ca069490964b5e4c59256f3a26a181c3c6979d101a30cc6b58c6d0abe5bcabcec7b92f3a0f3440b880d23063652bced1350c2e181c8e283f9101a32c46b58c6d0d1e2e52bc3c3a30f1a157cbc3572f8fae47ecb974243a5da090c2f457758352066c0879774ae7f14dcb9f9766a4871f6c3959242af37212c31c45558aaa4e4289ad1352f2d5e661d2839f17c12c7658e8be1075e2d0258ec3b3076e2c72966c72b25995e5e400880d1b39523e395948eaf2b08741645793874a0e845a057918fb21cd4966578f82c2057c94f578d8b0e1184ba9578b901a31b2bc4c80d1a9911ce0368472aeb71f6439a9242a26b203489a975aaf0f17e4b79578587ee4c0abc0c80d2eb7205c6ca5135a26a5d6c31785c3101a31b46a692670b5e30cc1af8afb0242066c0d4976fa15655448a151358e4e5d6c31785c3101a1f643c68d4d0b5e1e9457d83a306ea06a49c2914d1cf20f1c920822f04c215a43a6913511621adc21289170f9d5bb61e691829b231e941e987d717c22e54677836105aa5dbc11b89510e4602b4446894911620a2c3e796ed03c61adc9a78d90aeb75d6cbb9c80d15f55d6e406975b0352170c9c28d4d0b5e5dca979c7cf08364bcabadc80d0c661ab43db83cd2eb65e046b557838bf25e0abc0d78119de113c5ca9783a8c250fc9705781a56a31b2bbfc0c300d20472badc80d2eb55df62fc9460aef7066c86e577983364812badd3852eb55dde11b9760aeeb450cad2904eaee718646b5844f22d55d6e1ba86191ad6113cbad5733ae660e6abb8c38d0e015dbe8fd87d7073e0b541e9972fae5e24eabb6c6c70e9d5dae1ce83b3177a5d6458e5769856a2d6a2b4c3d306f9090e2b4856b04861c02bb3c5372dd15b4eb69945caecb403c868818522b55d8e29b84b709e95d869e897232daa243c20e886d243d5c8e25a83d3261152466588d4d1b1612cc49b890b123223549e4822f04762e54384866b0faa24dca48890b0e3a1c8c48c8d912e4633bab79c7d70f4e0f3c16b96f32e0905ae45e816aaebf05e47a7575dad82489abadc1a902ce43aabacc23f23355d5e1fb93ea91db1e9c47657558bda4e4aba9c72d0d5d5c8eb91949eaddf157cb775751806e00d434a4bb586c22ed29b7c55f26dd5d3e26380a28af715742bd45418aba1502ba6c3d115095d2eb2881f325515d26122872b057e4e949b287db07e65124154816102be07cc94f92a9291d5d1e0da8272ae8b151430a9743897613da660c6bb19815d063958402a39f1efc8e7573fa4ca147ab9ec19b011e060ab9dc231056a096ab9cd64b01455cde0cd818288b713dc22d84f8a42b0b5c3c89214ae6b125c0e85733847e0f2ab98c84f0f095cbe374876106f148562ae9214ae5b047c0f18354ae570e6c1cb82df0795113633c844cae5317dca305727892a20c2b92d15b070e453ab91c6b726ad5c862248696ae3f12c4493571d8e46249a90ac7b324295bee90589050abe5bea90dd20b120a0e942fb921aae37011402386b4ae331bfc139487d83d221f442b571787ba51720c0c19b03015c560da81fcae270fd4a0c56098f5e19b425a84652c1220dab76c66d2dd9576603495d8ae2349d408d4243848e090c013570f8a4a1a5a9b3c7d705ae4d9c3d99210ae1b0f4411b837c88ab1e6c22a570b9242497ab84c57522d55c1e385867eae0b0f3ca255539aa7250d2b81c0971f191a3e11b868eae0322dc1be56ff8ac61e12b7ec71b105550d62fa9434aa93552448a5569804a114cab456f5812e5bd2b7dc5d70dd60df2b7cc73709821c0240fc86f10ee07a2049c81f012620b27c3c01b022d3e167c384cd1f095bde19c86c4adeb4674b4b8f8cade7) (ReplayFast.packedGroup 6 0x20345814d718e564902696c39125e258a40e992a899eb5b4c9bd4c719216237466a4c398c2a480a581c79b1b4e34b4bd9879b1b4e2c0c4008daa97331ff46d24941a31a2502581c79b1a5a1d9c3158cf5187231c495a8b99160618946b893d12fab243c43695e587ba4b8261cc79b16061e6c6968da7127a30e48fc8b990c5633d411b83e70c5218946a98d710aba5d82698c55d0f560b5c49d4d299a5234dc35d8d309a4f349caf24c77a792176263ac6bf0d72369a488cc77101a31d2361c9110d855f4e49b953b29095f460418162af9f03ac16857cd8c4e35aab3dc4a92cf55f2e2ff97c4af930acc3a857c785a61e6449d5797843a06ec14681faa63b25ac705c8dd0a0524be103931c90f7215443d892e9b1701e40574bd584d255c25e2c0e10d422f1406148eda77622766cc87fb1b35226613688fa8ecb054c08a40fb81f62f522becf6502f6410a17cc121217903eebcb839d0f1a0d7c07d85af0aba1d94169880d021e0be444e88eb0af615f42f597a90c1e10f49dd9787199a151425d84f281f703ec3b2c80d17f103ee07d97c9277503ee1699797078a0f2c11f878d063e0dac1af87a70faa157c40697c70eca226408d95e101f623b4010839b0cd619b46d58db72f0e362c6b247658abe1f5408797c71c161d92be4d7c9101a5f0abe4c80d1b055e5e18f836b06be5e5c4068c8317f20ec408790630236578407d941caf8f0ec417c5467896e14dc279495b814654b412583988777006c034811885ef519c1dd81c905ee256abe2c561272154c6395823b057e54c29b4c5fd26d15e5e400893d2f2e3502a98d53105555e5e49e9592907b235441e53bb90325e5a966c7dd25991e563ca93baae770ed4b9d444d89221132b65c16d2d95591e1249646adf31f6cb7c52418fb64902a42c79529094d5e3ca9356a7ef12ac9fb489786ae225a5cecb89173a11945bd57c38c423592be0c35f06555efe31497b2af7b17dc3068ca8af77205c6ae4551894e1542bdcc55f0bee5acabdbd1fb26ed5d4e3da9752af6b151427b84fb108212e4b4c9558af631514aac87530e565b72bc3c8171b7924f649e97b29b3b15143a8493d901a24f43c687a705ae18a4bc3862515ea351cb8e83e506be0e8c2ae97b0927b20043c68b1907ca0b5c3d38d9d1b0618846b2855d02421e9c16b835f07465ec2374c909121e24f497e86e906fd5ece40c8430af635cbcb5a57af902e35eabd6c81716210eae38783aaaf5718443078ca2af5317e46c157a78376080abc6c7b52f195e961f18a7e8a47112429157a3815a403abd0c6c70d211a5e03485508a47148c34b579f85ae0f941bd579da2b2061480656b387ca4bd29b2d48f04764d9415f93a50e9a1d44b59844486f308dc1bc5799857e1d3abc9c3a3289508f611e81faa8a347ec9559450af1716c468855898e565622bc4c7290a3d5db6392976ca91b1ca4a465451a8a21762b8fc70d2e3d5dd6bba817f02ee3da2bbad15b02e63e426cec7d70f1a157c6ce576b8a8a12ac25196952ab14f7e9ef87ec8aab15546c8571d95ea04846a357038e560aaab7ec5210ea14e7e2fe939eab8f1ca4ae356f581b620b2b78c23b05555bbe379874cad931eec39886b0ad67089c99746b38e4a1acab57d04702ee41ba229d2a508a6009ab55c14b025d114e22984f2a79b18449e65469815a3352a29c23f05914b662fc855f0f4e16bc96c52818e561d2a93bc4b7250136762fc95131b39362e3928d8b0d8e1eec93b934e9fe31e347f852f78f4e16bca2952f585ae1f549e48d9dade251a21d5c3ab25ee4bd43f4489b8e4a362a17bc89b05ed1a3e98a868f12a915ee3c6857a8cc751943318d9cad1f251c3e755d38042058aa3ec95b12aa24f4482947cab8f14dc3a55575aa4a04caa9fd5d311e554c6b348272a9cf1844a48c3ad24294fc6153822127e152262548550a8cb2024a325477846e3172a34d5c707014b6609092d927da174a100c221040148461f282d70fae157c9e485d90dcf1bac373921107014f261f282d72a254cb603e968ea5031ca429b973f093213ca26ec09708921c2c48c88d5110e4d5c26e825b0d6e1484a9851358ac635f285cc8bd02c53fc6224953f26ad3c0e05382b09d9b517494094709b231c7c3f64d8b8d8e1d3262ec723096220aa5dec4b52e392e563fa87330c692bee37a8274957f114c21d4ab18cda5bf2347c90528c110ce905837e886310cc3478bb506d6203421891351d9a170c6a685af0c3e2afc8de468f8d1e5e5c93397808d1f1a3c7f88c5d0b5e10cc5de83610b865dd4558468faf2e20347f8868f08662ed43c6979918664cb4a738d4d079e1574b9788a10656048457d468f9fe210c43dc91f90c621a3a5a0c3a32ef11a3e40684330f1a5e046a68afb0aba16bc6c844338d1e10c489a8433078206a430f8abf1d9a170cbc485af23a610848b54433af1644d455f94910c3e10cc3c687d71fe2170c4068c3329ce353416b855d0b5e3c0c49e88b12e0910cebcb868f2e2610c43ed91350f7210cc30f855308ba20340d4861f1962362c9c2860f08924582347cff10b8620343479135078e5e5c30f978119622d046a69267012e183c2d78c331f2e0d7c5ca4ff19d9a10c276cceb12d2e1d42766c62f2f2d2e5676691bc965b1edc3c2493fa5ea24fa535c231056a51a2347c68f14d5))))) (q (q (q (ReplayFast.packedGroup 6 0x1da416c8d7f0982523c5a381ab1b661ea438c882488e316b42bc41ab960634f41278cc909ae2c542eb8cff04ba31fc3e983ab0cd61e1c3b381ab12324d5c35b8471293e20ac6218d611a6222820d5cb031a7a093c66484d7162a175c67f825d18fe19ac3c388f311a206ac96484611ac21eac2ae85870b5a24c63118d9891a31f4c621862d0f5a0b5c6b0855d126120ae238949f269e310c6b081e328b1175e38487d30cd61c7c258882b124e24544b5935728ea1fb435b8c430f5211c46d944d784ba0f5463f425d89ae093c3e98d3d07562c0c335878704ba332422487090bae35fc58a860f10ba188c67f871f096220ac49388d112d6136ca3a809718865d245a3485d900e36622ebcd3d1992296c52b873905b312cc2fa855f0e1211243e9866b2fa624dc9b7890b1212246446a892711ce4d5c26d84d50e3215fc109849501aa050c361425d848a0eac395824f0fa634f4581866b0ed61da4425924119fe35fc38f84b50abe17e442e93932832242c5a3870b124d093e69e83ab16061e1c3b58769045e1b8c1278d7f05b22d1c1188ba50e5617e412e8251012e33244258cff2726242c48c86810d6e201caac8d9884bb097426bc3e11629097626b830505b22d1c1188ba5046631fc37286eb049e35fc69e855f076a17e412e885d1f06175c4878861084e060a42ec3f318861eb4a0387ec89af0b645a38231174a08cc63f822f049e35fc69e855f076a17e412e83ab0ede1dac3b493eb0b7a3e341e68c430c3a1eb4425855519fd09761d582d9168e08c45d2872b046631fc69e824f1afe157c372822f0ed61da493292450bf20b0c9d382ad18860f343d6855519fe4f7c12e42d99a7a093c6bf822f07560b645d282bf09ae0e7418783c104e631fc04785f907aa5bec42d97371629135e1d582d9174a0afc3b4876b291e1cac69e824f1afe157c37586e3045e2c0c3c3827104ea070404784d71992138c3a785f90d6e175ca9d868089af1124a9c948485b308dc63f9419079a0f0469e824f1afe157c37586e5045e1f4c58a85d91216243c43683ab1a7a2c0c3b587690bf24b8416c8cff04bb212c664424f845e34f452c8a5d07562c0c3b584d718fe093c58a83e104ba2d1c96294192d8a0f04ba48cff174a066ca7287a91b661c949208d2c849f135c63f86eb0dca1b8c1178d3d07562c0c3b58c430f5a093c1e08b4704620f6c5d2872b24823324224860f012e136c46889630fd9093e26b8c7f045e1fac69e83ab16061dbc3b58393049e09745a382bf0805097658a86eb0dc608bc1188ba50e564904664819b076a112430780970306136c46a885c849f135c63f876f045e0e6469e83ab16061dac6798b4704622e943959241199254b41da809704ba093c7bb4cf389ae31fc3b7822f07320e4c3f58a5914ba0eac3b58769282a4aa4a47840289af1bac371822f1a7a0eac581876b0ed208dc1198ba5168e1cac921948f057e3324263844919e6111413a81c1011e1e5448d88d72dfa135a679c237174a0eac1198b47057e1cac117830f04e656cc04f4b45aa7e162a301c6b91611149e2d68d6087570eac3fd83ab100a36e21d5c527075635bc2938603168a330e4088d92968b18ac6d1480f8c5618c46b446039026149a1d5c3ab25162c3a1d5cb030a4e1c1c6d187870ece0eac9458d3718f2180c6bc85f726f6243c413886d12be4ad43f48b9f073a02b4a1b83cd0842063a301d28b0a4e368c3128d2a87572c0c29387070f0e330c1d585f726f6148e413895f074a1fa21d5ccc3101e33cc29385231b461e1c3b5928b273a2e7c6bc86252eb6364c5a286030755330e6618526901f33cc58185270e0e1f446d1866b046e4bd499e880f183a348c16b86251a362ef44599498a67b2c0c1f385270e0e1e1c9e652f587ce2c0c29387070f0e4f3469b4cf39606149c38387d11b4619ac679928b1a6e364c31291f91af22e7c9bd84b50e464cf2945c8110a4d33ce2938cf3101e34da679c52716061c1c3c38cf3101e2e7c8c6c3e7279933ce8fc8da292671f5c16b81210f6624ca474c63119fd149e47485271afd23a66dc8da30c4a33ca293cd3d1b722c546d18527174a0f74474978319fd23a63158cf28a4f34f43c38767256a47e463f8c4324221ecc6b0862919e5148e6d18b030a4634f46dc8cc90e0611242938cff0a4a12c44748d7f0bea24dc945970e91d318bc3128d6111d23662293c527096618c46bf45279b7218ac3198d991ac2149c47445238a46330e4088d368a4720448c68b030e0e368c6618d790c1a4bd44ae88d50c6233e429186251b254bd63068b030e0e1e1c978c3b90fd1463658187070f0e157c2fb88111986112449b890b1212209c46a88e712be50d42bf81790fd13226657862b191136963069357268a1fa26d1cdbb102236fa6b7c81119f134ae4098d9299e7206c6cc4b97ae16242a581c79b160636945cb8d6f0ff6204c6d486251b1131be8fd8823292e0df249fc93f26292e5e3cd8da516062e5c3fd8da88d1f17dc3474b9796061e6c6d28b9719e618ac4098d88972f2c0c3cd8da51a5617dc2af87870ece12d44088da30e4e460c1e6937b1216209c44888dd12be204c6c486291aa22c048c68b9707f24ad461b8c6f0f664bd28c6cda516061e6c3c387670e4602b4281846108ca367c35a81e305120a2c20f94969b4b) (ReplayFast.packedGroup 6 0x36042fb87e912aa486c58b44d58ff606aa16cc24f05b223b40d587fb07561cac127879b0ed61d9c26a8ccb0a8a12ec30a95591b3a4904279822b051a126425285ad8d6a1b5226ac24f1a7e0eac39581ab074a2c0c38387870c1a11246d287e90d6e257446a85ad0dd608cc26a8b490a425e622d6c7871606093c69f81ab0e0e0e9430687e912aa482c1be824f07a62c5a16cc1ab074a093c58187070f0e1fecac98ba72e1a4bf44b086110fd1093e58181ab0e0e1e1c12785ad0612348c57c83d30b8e093c1848d2305b235a43178d4b0aba16b458181ab15f20f4c1d2866b0f0e1dac8fc8c3126ce485459f860d2eb632ba2f6d72d0b15171e9e68b928b5b06ac2d6881305b2093c6b4863119d916b616c824f160606ac38383ab0cd61e1c2f683091ad231ac2d68caf0c1a112425885c707721fa44ae891911aa521426d81c10b9e025c59f45cfad8a0f04b1445c78fa208bc122823f17262cfc62e83b712aa1fa22d6c72715f21e1c3b584bb248254bc96683b90c2208bc59f8b930fd20ad4592895c8613204c0d542d9849e06ac2d6830903562c0c383878705b1148e11b8bbc86130c240d5824f10262be2184c309049e06ac319881319d90c262f685230612173a291c55f049e06ac2e38b030e0e1e1c29185d28b9f093c0d585cf10262cfa2e7c5ed0356093c2e385cf07561c9c581879b0ed61d9c409918319da31ac6a583f52d8a494c95c8c3125865a4c30b8c890242112486a45ed849e16b40d545c78be217dc6914309849e06ac18485ad9026348a184c68f0355093e3c38b030356189431583090336093a238d37b0bee4f72184c70715be2b4457982d9a6f617dc413895f25e1093e1d5876723060f3431586250c522c0c0d587070f0e093c95a91f90b5a0b6466b8cdf18a20c2460942d98b5a11c443292ab05b25f2c68745ad9a8a346c63394e7185911c625a84710bfe0eb4456447198c247fc601424f87561d9c8c183cd0c5618943148b0303561c1c3c3824f08e22dfc5c38b8d26f617dc487882710da257c0c687e902420e741d68b5f29f62daa238c0ad07561d9c8c183cd0c4a18a458181ab0e0e1e1c2388d0f05b221949704471831e219495582d92f96346a16cc8230c224bc2127ccd719ce337c5bc855f0bee1a3c9e685d3165e3144487971310da47fc60941ab835636fc23886250b5a31fc2388b1505b22e9412781ab1b7e34f41d587671b32067c2f68d6123060fd462187b30242171c47b886d032202b447445ed88e206ac3178dbe8baf22ac1b145ad85b22e942388b15049e06ac6df86310c4a33fc6cc819f046e487c90288691122107ca2e44719afe2c542388c7f05b22e9411b8d3d0abe093c2d6976119fd16b62388c7f1afe2c5416c8ba5035636fc69e85ad0c5636622d6c55f0bda174c48792fd074652a2238cd7f162a0b645d2824f035636fc69e84710c5236642d6863319fd16b60cf80ad28825d52238cb1505b22e9412783ab035636fc69e87671ac2460c1fa8c43024211c46cc862b19fe02b40cd819110ca4aac9e844718bda513c47792ab28c10b6616c8b1486131ecc90842d985b231fc12781ab1b7e34f4581866b0f0e0c24312862f1b3235842e1819d0aba16b44998c4307f206a48ac430998fe34f46bf85f90abe174c48792fd23f25e4c62142d9835636fc12ec7672569093e1d581ab1b7e1d9cb7641ab83562e941ef824f0bae2d1a127cb1503562e9416c8cff015a34f4127825d1afe11c463f87210ede1d9c11f83c127a25b54485890f104e0acc448886d12da09c4145819328ea0c240f1811f06a2310a2ebc2d919fe2c5412e8d7f03562e943e98b030cd65b4216cc3ab0f0e2c0c39c8a5714b634f4127825d1afe0b64664847118fe06ac3b587690e52212c95c824b0bae5d8cab793828baf14dc25b87290f361dac3b484990a3e1a849c1425d9606175c0d5824f075609746b08cc90e122e943e9866b0c02245462e862d19fd180658a8cc90e122e9439087d31a7a19ac9ab86b70c5a33fc258948b124e078c4b596e1246236ca12ecb151606175c66487091a7a11240d58ba50e42093c3e9866b0f0e1eaca38896b12d2249c47384b119fe24c4300825c8baf11c463f81ab174a34f41d5879b0f0e1dac3b485d7258a212c93b824b0c4618b42f58d99162a35843d5947112d24e0c473956f04ba10f4bb145d783562e9438c8b1519fe1eac26bc19b29c911c60d58ba5162a11c46b087ab28e2259c8fd824f07460df2238c24f03562c545d28d3d08e235fc310862d1b3233fc0ce94e5243e1d74a88886488e317e4a30890f104e4bf44b683810eba51c212ec55d08e106ae58a81ab075609742a2885c84bb135c67f825d18fe1c7c1d581ab049e34f4581876b0bae35fc9218b47104a1eac38ccd610c4221722ebc71f0e561f4c33584b527a2242c3a88927057e1c2c5a344d7875606ac12e8c7f1a7a2c0c3c3876b0ed2548425b8537168e1c2c26b8d7f162a175c45988b52502246441386b728c219fc2f5968a8baf0e849e344d78ed21dac0d59521168e097463f8b1524020eac0d58537162a2c0c3b4876b2a422d1c38584b704ba31fc3c388b3116a246442f92810d6e19fc21e976309e6023c2f586151b3206741d4818283572c0c69e824f1992135c58a85d719fe097463f83ab14b6295c39c87870ed6)) (q (ReplayFast.packedGroup 6 0x356436482790ed6494cb62926129b203ca2e3c00b03865efc0d545798612070c00581ab0ece5efc40685788b5b2abc49e8a9c8ad315a4614457f988224f463d4579971230a495a8569927a318a184c1ab101a0c22291c1b32a1a4c82223c03d125d0c260d581c3061e10c4005862b061218a4670430980160c241fc83f5079a06ac0e1830f0862148c22386251a8d148e314800a888f157c6318b892eee2bba185c7d704b90c263e9800b0356070c18784310ece189431491f9230618ac581866b15de2e246a38d5d19c21f54381825d18c65c4c59c830587ba541a146c7270e95070e3e981c283e307c42ec425d896a148c459890b046b0a34a4c41c384ba2e040e18c5915c20f9c11b8235001618943148d1d1a2218aca748cd92e4612d40fa85d9083a5b4a12ec235001618940058235038606ac3c3830519b209743d38d1d096a316457086291a2253a463b4305801618ac11a428d8ec6176212ed1f9183d07d625a921f10ca4aac8fd85d90ec64d020e1c00b0356070c3e9862503e909462e396c4846b06ac0fac8191a49070e0d5880d038507c648781c590da064a0e1c00b035634740e18b8110323494314862b15c2344466c95e529d212d4483886483870974005c00b0612060eac98d40801706ac406800a81e71c94a044093815a31c49c94091893e11ea005c3090016340c0488d830c461f0a048c30906162c0c04983090016340c0488ba90e6e06ac3cd876b0ed212dcbc393830a6e0b0c148857f093225ba048c2790612002c681830b03562c0cbc393bb0122024e666954926ad024629e87290f361dac3b484b72706571c1158bc50c4e147c24c85790afd002e184800b175207c458c97d51189002e18488e91b7a2c0c0d581f11b0617c466684b5274213f45318a6514ce29a4185866b0f361e1c3b7876d0ed61da43b3872b277622b4aac8d9d118a1c0416082bf121624244878827097a2d2c48c8921122e218438597070d02111c22181c10386071404886c90956127c6db87a30e361a7434d88370b9e078c1198251046a16a4b2881bf1906535c95283f301e603dc623800b2db60d7c45c809d0f9e2f3c79340918e56367415f8b4b05860b04aac8a6314ca299c53486d500ea07d409a92a501e60a34bd483b503060244049428d83362c620f8c1ab27760c244748dbd09fa06ac581879b0ed61d9c0f888d10c2a188424c97b5051a2ea439185cf0e4a1ad492095591b3a088413196e2851b1e6c46884990ed61d9c39592412ab2367425282c1051a16b20f8c30911d236f418581ab160619ac3cd876b0ed233343849357096224541828c83127a234c62388d7175215a411782331696523c15f95890ea2152c9d582ab03e207e436a456986121f5c90584fd16322ac4475839d0ad123ae5d48c471b6e07e458c88eb16960afc36694f9247523ae1e9942491af1f5ca3b430586162c0c1848ccd26ae246c46b84b10e12183c97283051696177cb6248e9861206ac39c978691a71f5c39487250e56340c6db8ba9096208dc55848ad8612340c1848b190dea2c0c2a2875111d2234c44692ab115923a62a286f506121d449d086ff045e23a448588ac91d315141858309160619ac3c38919177a19fc5d4843d058615fa469c2b30dc61c2c5a582bf2e2e2ea22e7cd031b6e173c6b248d18a8a22aa462cd83115b5ea49c948ab89761854279485f84c655ba3e1d3bb0355171e69694188b0355942bfc76b0ed21c0427a964b04c648a22bcc06d24c25592185c7d3061515be7f2865d202d136e3d2940086f7320c49e8c46861706ac1848d41061610c4187c81903550c2e1858b03061206ac3608dbd0a8a33346a0860f16060c246a08545199a1c2429e8d030a425c8446988e7118a06ac7f883091a82157c2ae97c31b050c2e58181ab0d761b0435b83090fa636f4aa08db6860b1e1c58181ab08921c249ab891b11ae5c8425884db11d6132c3cd885f2a6e4b9418787cb061646dc2bf830502f24722187c787160606ac2b793571232253c48d88eb122a482c224870909960c242bc85810f9e1d8c0bc8da523922d2c18785c7190610441bd456f8eb61f0c9e7430b83561f2c2b791b7061641fa42fc4fd23c6126422e845f23ce007c03684ff017e406242ec30910ba06ac4068ccc90bb1f4c42e81ab1936312cbd9893d181a18a4651862523f24c0c315855d195a2dd41e68c8b2eee2b1242ec30903561f4c6668c9b0e5a217442f8cad115618a465194a70c562b146068c8b25ee4fb49c948ab8fa606acbd98c9a90bf0c243e98c9b03565ecc3128ccc90bb0c243e98ccd193606ac14d86051057189421847d3901a06aa38cc6bb129518062d984308be324dc9b7890b0f8e24649ab45cf8b5e157422844dd8ffa34e2184c80103570c240d544d587ce0df21d5c72b057e367216cc6590bd1093e3088613193106ae0d587fb05b2093c58181ab0e0e0eac3c38d3f1b36320426a8d81077218443f4895f10be137466585450976185458b973d09ed137658181ab0e0e093c69f86110f0e1fa44ae88d512320eac2658449290a07042e38b4909ba025c90745c7847e173a26ac24f1a7e2c0c0d587070f0e17dc978824f05b232044aa8905049e1dac1d581ab1a7e4dec680872909aa1a3c5a444d5a4a612bc8fa42d9849e2c0c0d587070f0e0e9416c84d51a7e) (q (ReplayFast.packedGroup 6 0x5dea12dc1db167e0944a248b93056a2be42f881a90336096c6c982cb22620fd4abe425b8af22be40cd81a904a217c40ed8b3f0fba096c6b490e11c7e0e141fa8639109632bc340c4b30d01096e57c819b035217c412d8e6d07ea23b212dc57915f2066c0ed8b3f076a06a4128944917260ad411882e50be21a6c1cd83f51b361c843cd9241195e096c440888b262249040ed87dd0e025d3c34e479b8e4a1ca46c78ced0f523b3234ec1db167e1f743809241098232bc676809719d51a6e57c819b035209442f8838521c115e657c819b03b62cfc1da81a921be09460ed8b3f0fba289c512869b1ad205840af8af9253e15e41c883870352066c1da825118620fcc34e8b9284a31a6c6b48579144a289c0af8161253e0c7c1288d9b0806179c40292cd1b25094634d8d6903b62cfc1da81a90af20e1c0af83f704a11e5681181851f4915e644e869b1ad22be42f8862f1a9615e461892c302422be40d492be8af3499c2bc47699ffe45240c290c28e6f0c5410f94dc8e17002c18d8317044a50c2128cb3f17260ad457c82510e064ff446796c1275d1c0e381831102565b749d74703884e1b24b6096cf216e06147f746c99fee061485d4251967e2e4c15a8c3115f244bcb6e88cf02563f7485280ad04a11a6e2a08d9b03b62cfc3ee83b50d360e441c383f715f206a45c9819b1cd21a7615a912f059623ec4678f671fba025c0568caf109633b234dcd990a82366c34d88112306364a34dc1db167e1a6c413895f262a348a34dc7b71a9615842ff85d28be317c46cd83e115f11a062fe85d5267e47ba2f8c5f1172647e434046838e364a52340cc3107b22be22f8c3dd15f1173e08d95e129a5110e1f084431b35171e13c80ad018a3f6a0edc5c71b32076c57c81a9033623b45ef84431022364c9338c3106d60d6489e838721b9110e1ee83d90885171e476823f233630c40ed8bdf06d60d641d88af9035246522c0c3c12d8a0b7c6a496c727c1076e0ed85799986366226bc07d004d094667681210c66352a0edc4d7144e0f04512857904a235a465785fd2d8a08fcb1481db1b12070438486831a45135e3938d9b0e4a363c3d4872919da1cac5c99419079a135c57c457987825064b62800b0fba289c51295470a82366c57c94fd254606a40cd85791cd20ee46cc4579944e289445e80270fe202622a0c7eb11d903ce1e080f28a471c841ef87ec88a31f6cb7f4443972647e4618436d87460ee4641430f801600d401983188397002c03280350066018cb0c41c3955a24f454d41ab80160c54362831a81e7002c16f8cef04a1002e00581c30356072cbd9400b838606ac00580f30fa60c3c674862b2f650c3e0e181ab0016206441540f38fa603ca184d0730aee471a11ccfe3031642aa079c1ab03865ecc07981ab06da002a079c0f3038606ac005830f08620c24312926718d103ce0d581c32f6606ac0e180f300162c0c3c3876705da0c241b69183079a08e21b6c6252f5d08e68fc893d0fae16bc2ae866b0c4a1c9c57a8b8f015a1c8c11b84510472367465687090962235ca45836d122a22343ca935725f2084c29142398b5e15742288d77171e1c8c05687a505665314447889311e2245c435978d0d6e1f3c213818e83971f4c005830923f21d9c31581c301e615740d587a50b5e2c0c17687870a821c9c8c19267079a17c42bc84510472072c6ce82b312222adc5b680ad0886242c9e844438e46224446e828919aa078c23091768397556435b84b50396106c2e7423990ba32fa0e5c4b52ab21adc0e58a83046e4c220e5d3d12e46544c48589090dc608dc11c82331232245c340867f134a26843e782110886072a2bccb030356070c005876701e618ac18487d30a8217c48c183cd24ce1c9c8fc855d0f4a16bc3c38ad319162dec6298d9d0a8a556411b86b70af224641d193090dc212bc33f843d0b0115e6459894f25e51506bd68541102e33ea2a0c55d0b5e11442bc854088a31c6c2284579896a47e43969303294e0f3440b8c7b174208dc0fa84212611150640b8dae861306ac406800b0ece18ac0d581c301e6205c18492b50af24e74bd68cfb174204842a088f710da4b3a2bcc00b0ece4ad4b20862b038603cc2ae81ab0b5e160c581866b0ed61c9c31285790faa17c42e38c1516c2303455187232ab2114461e86c90d365b44591469bad8a494ca6c9257233d171e00587270c56070c079855d03561e942d7878706be171c5698ac5096a556435b85cf8f9e241c4a445c780161d9c39381ab01e61e940e185af16061e1c090944d11ee232c4538947065a1f3c0f186b70d7655643588cbe8af359040e180f30aba06ac3d285af0b062c0c3c3876715ea33a45c78c2f2e3a52d4391835f11ee232c22888a7128e35dc19694630f9d0c260d5881700161d9c31581c301e615742d78b030cd61e1c2bf87270c4a460c1e683fb06122bd46348933185d0c2640b857f0be20c2460a8c05181a4f446ce890f057e4bf4a128b2286131e942d7893d06be2adc625944d2ab2232c35b968e81e706ac2e387d32f7606ac0e185c70fa615e40058b030cd61d9c8c183cd15de2064218862b0c4a33846a387d501e65b4459c40f38356070c2e387d30ece002c1848569103210c43938b030c4a351c2f88ca32ab215e435b918315de18ac67080ad079a30a46ce82b3251a) (ReplayFast.packedGroup 6 0x3b0254ecba91632340c0cd936291db20543778a57044e23b2533c8150dde19bc33a892f14ce09643a64a67925e2054377874d03b224bc526c6ef11d911662768458944f19bc33a803504464c5c0ef499d8ce219cc2cd847c919f25b43c0876b29e224bc6b5831691133a1433c8ea2838319bc513866f0ce207044698db48383222452f896d0ce22934b0f86b7102a1bbc3c0876b100e0704a78892f04460c5c0a5932f0e9507060e08671133a22243c0866f0ed6299c18a8e8b0766233a533c88914be1aec4b68815162e299c338866f119e2a741e541c19112297c35d896d102a07045338b17038219c433788cf03922d2454ec2c7110a066caf5958c94cf25b43c0876b14c7583418c49698ee61e0415f82c504da24a44b4834c94bf1adc52dc81514af1bbc3a64a4d949a1aec52f49a59982332a444c6b7102a1bbc3a68229133a1adc40a87730dde1dfc33786710ce61d2c52b89a511a6201c4448db50a7a4cbc2a5955908f634040ae814f08b2332c2d495932b0e358a52bc66f144f19c44698da8934b293c35d8a60934334d435d8d3e933b19bc3388dab1b6e1aec6df496d8ee61e043388675069e2514a7b496babaa39824b4c6f904e60afc20049638df209cc15f82c51251253e6d581c91695252e73a84291d752056331863f1029252670485751d6d251e40b81da8da719bc338806d00d61b4a048c6710ce6024249bd59b1d0524ce3b98781052e0a541a6493190362052497c66f0cea09a4493c22303bd24962b09608924713dc22e491d89fa030a48dd5c90511245607f9622920b12ac36948f79d863ad42118e6c88df1bbc37b80710a7604b4237851e91eb594c253855691db1d44475c4a90af1235e5fb810f1a7d194e46b86530ca247a2474c81910360a2246bd16b0c9a459a469c8d3101a36da469c6bb101a36aa467cbf717d21aec5f748cb902234ea462cbf9021e350245cc6f50e99205640a97871b7d2056408880d0125137626e8d3c8ff31cac9d346638ff2519440a86628ff31fe40ed4815902a36f23fcc7f91b7d201e47688072776204c6df48ad81d65b3a453c4a7265e173244ec60b089e181468e488391062232445d733072907de01281f708f522264068a5e9103297c4068a6490bb20043fd8a5885730ad415c899c90b7216c48285d286d30c0c1b448378e52011c02084b725bd20ae39687b52e35203e02d805f0b911fb639485070e95161e2b0891d12464aac47a97c50c86161a3f5c0352cc91f4e40c82888f87203414447a385224baa3cdc3f129c91b9607b946c8ba31c8c16b83cf0f66079c341891d124a47ec41488a726ee4a6c94b428b865e5744145454183c63c0a221c4b50ba24cec341441d829e52ba195d1c920ea15d48e942898126204c6dc4093812636e20c8c5f90762043c0c040938ff636ec0ed832b18f210746ad8289187e35540498b9f03b62c3c1448c3f02420fdc2a08d790ac24c0c3158dad19f212d423293010bb1024e587841d1ab6076c6dd832b18f20a2461f81211aaa024c3cd81908127076c6dd832b18f20a2461f8d37161e15046bc81e303ce36b43da872d0c561ad467c8461012617dc6dc4191961e0f740ed8289187e110c14186e51212243c451886d065a108c0c846e59a6e076c2a08d792e5236e2221cb0f111e224c451886b065a109c0c8428987ea110a141c2890dca0a0a3cdc0ad0c5633e220ec1db0c5236ea195cdbb161e076c2a08d7907a60cac61f844307f22e7c3158cf9033607d220cc3d303ea12d411b97230bb21074592890a86572c3c1e981db0a8235e46dd82d70c5218ac6ad8d5519f2158409084b528a2219445085d9031a0cac487841925fa512a142c71d05091bb611886ed11125cea381c70f077e1fa22a0cdb90c4a1502221c7eb0f72110c48588dd0c52356c3158cf923f21fd49818b9f0c4a1c4c6d68b0f1af2119405684b50a0517c625a97c5277a140a2a0c7fb1b75110e6dd86290c4a18ac6ad8d7919f21584b614435893611f20edc4431862076c5c991f911d9076e57c81db18d617c421a886b11da203c676819b243d110e57c84430be235a421a886b0a82366c317945f1a951ac635b925e8d071ebc341469d80161f6c37b84c72e611a6e11b945d26be47ca2f8c435104e5df469144d5846e13522bcc6710cde1b5221acd9903b631ac45a83a5086a5c345c9443583b631ac1d288ed23f230c4bcf8af887c71c243c785fb0fd10ebe076922686df1ad4358843529e50a161f1937703ce4d7c142425b845a0dba12cc22703bd0946b25809c83b71a7412d825111da1a6cb5e83af0af20d5c618835917be002c18a9263038250b41cc86ff0df21bd41ca81db167e2e4c15a82312a162be42f887dd0e060b2c35082230592077c03680ef1b321c3c12c888111165174676851f0fe218ccaa184368e07012ca3693b08af31a6c12883af0732092c1ca81db167e23b4b5e8b93056a06a412d8af90af25b04b6780bd0d3a012c381912e8d3b076c59f83b71b310ebe0ed8b3f04a21a6c12d8c3105be2f7c1b583af06b243fa34dc25b18621a7434d8bde8d3b23b40d48af904a217c40ed8b3f0fba0b7ca218d991726066c3e8870f056a438471e90db1c7e0e1416587270d3a212c9208ced2a0e35a234ec25103b62cfc6579697012e3d3a34dc36b06b215e60d48af904a2)))) (q (q (ReplayFast.packedGroup 6 0x56e40c18e6e881b1034739449593aa125c24a8efc93ab537c783467b8cde19ccad8440d9cc61a6474143a18922125c77743698742060c206867b02aa0da2206c81514821bbc20649978ce219d4ab9467d8ce219cc23e862d08f519ee33881830cea290440a86ef0e9a08a40ff83a1125e39bc33d866f0ce6265c33e88d3100e36a46da935513aa222434c847b1dd527fe77586791d21265e4cb867a87430e8440349d58cf226fe74a85751c0d26866eb8ddd0aea370a1d0c67d0cf6205452081830dde19bc338874d2ab208a41d09691286205544cb88d31b521124738842116f1265e3378671134234ba33ec15d102a29040c186ef2d221d3233dca41102a1bbc3a6822903061d2c73780ef1de619bc33a89bf2b12077c74c8b7502ba293c51f8a69132e19f433d8a2d076e55644ea8da513fd2dd652088150dde1d3411481830e9639bc77986710ce63c1c403837126aa05540a7847b1c3e38ecae68efb0aea161468949bf948219c40c18675102a1bbc3a6822903fe3ab43a58e6f01de3bcc4df92691c3e293c783857516ea2e0a527ca410dde1d34114815d038126fe4df8a4f03ce26a25cfd5c31c092e4e18195a4971f15d470f4b7f92d63a0a5bdc40307252de676d8ed30aea383a465c8cb1a8125264a48ebc96eb34d40f38c2096c710a47384b3f8cde19c425495f29657053cb2c8310950b2d8c1ec8a84948319c4337822d0306290436a4b1bacae48a2587c4ab08dd2c16b06896c958f38fc52bc16d1c052936377874d0ea2562c4d2c22d11d511be1158578874319bc33889a5197109563378675124d07063778b0f0e95060e526825514d2060c23781c1102a1bbc33786750e9a1d2c1149299161e0d9c0aa8bf9074250ca526c255030611bc40a87810cde19c433a876b045a363436a806d093e12ac526929914ae2b1c18d4a5794d21be43c0958329c60e643b9877f2c1a0db471685a91db63b542c28d64949b08b4526425780da150c04f425588de20540e0818304aa19bc3388257045a1b54a71805f2b060f0c72542578dde095c206c2290e99095ea71825687871be43c0958307320db21d0c0e704da22641d083c284ab0954206818308de205452b80e7158f09b444c894fad9e21dea2483c6881b070412bc3b91dbd09560c1846f102a095c12a43a1a8925b3a12bc25708de08b40c188150dde19bc3388d8d0daa23ac1e0806d095a5124b67875084af11bc1168183102a1bbc12b88eb26261d4212bc46f0306205412ac22d0dde1e0433786750ed63634475831b25321d420c1c46f038219c412a894f06ca095c0c183a1088221da1d0c6750cde11bc12a894f06ca095c0ef881506021b340e08edf081a0e8243bc6f70cde23ac27a8ac72b260e9458241838cea19bc2378255129e0d9412b81df0602205436681c10ce2320c5d483d1074211040c143a188023ba20c1c255190619d4337846f129e0d9412b81df102a0c043668ba907a21be413a836714d2289c18384ab0305095e2378255129e0d940e086f70cde19c443b8b1b29c6095c36a88eb094a13d45958b4b190633341d08dd51da6133c76b4b2b8dee13d45918dd51da63b5c2678b25901a332a591c3a5076e2caa12bcde11d323b7c12b8b4b074a2caa58dc87704aa253c3c0876b063609541e34b0f91024cbc403487788de09544a78365102a1be4337867104ee09cc18182bf10ee1b5425284ab158e2ab41e881838802060a582c791101a36a466587071b49060e77395e903052b1e6418963901a320243bc8150df209cc15f8255129e11bc4b1824d05da070418f8e991d5a4d6499081b310de21dc0f48ac7066e3ba41ee83d115712b1e3b9878108020d524a7c46f03821be46c38d8d26ba0f0c4a78b1b1dbd2ab65d4880d174d095612a819b115b2c643fcc80d162d0956237881504aa51242de92470ff248fc23781c10dee19bc3388e831b96381411686d5094a12ac2548e7109ea570c73a84cf19391fe637782c30ff2038c3a8425588de070440a866f0ce22ab4126825500da59343778e83115a03b43a74255849a5b3c12a83cb060248fc129cdcb1cca094c7304255a47e372c73482551cc92ab623786f9155a0e741dc83b116962fe413b8275060e2b8c70281791b952ab62378aad15c62b1a581c1df060209d2571c1592cd92b1e40a86ef24da06a2556c46f03823a0c7348a9d0782363254ecb4b14c720345a4446f953a11bcac549699c8e39242118e3e923338846f381851c7d19fe11081fc88df2a74237896d0cfe1dac3c08315110a0bbc5568bf88cff25b454e846f038220543b98781073a298c1368963069a25a41e08387110a19fc9bc8a908cff5634ad387490dee19bcace819b16322c143c987070fd2257448c867f087a13d45638da515c52be6255857892d32054531846f12d12ac610e892894c725b423787810ed6298c1e5494f8cde2d2c5fc8c830742253c7454a9d953a25b4557c14d2cd92a7640a87730dde1e043a880ed153a57ac1a84a9d8dde19bc33887510e9a12a411086d494cf3abc74482531ba523b67468ec305e63842467c6ef0ea111be40a86ef08de53c4ae2874c88df00d4b0f88150ee61e0433786750ed6299c18b88ed12da088c0a580f703be289c94f82bf058e24a41a688cf0802520c157808308de2a74556caad077239a2556c3b9084e) (q (ReplayFast.packedGroup 6 0x29066eb92991d6d09560278207041208347478eb71de624bc59f8254944f053c021866f0ce201b45208207041208347478eb71de6289c9fc4a41818e01b401e866f0ce220b4297c3a12c9a3bca231c31f1d4600f443c885300561dcc3c087790ce21dac7188355026e03d4af381270b0625bc75b82091522290403680c7149e10dc4168df51dd609f4231852e948329045428df5030a39c2548c13701ea049c2c187730f021de4338876b00e2057421b8eef067e3baa527c7730f021de4338876b00da031c0718437149e20b2520ca851ce2035c4168e5317863bb4b188a40950b06b432e865f1dde3bb424996f492df25bc6fa80e1052e4ff47294a67a47e39c24b7c18512d32b8c73848e1845219c433a81ff243a24a419d8295063e3b847188df50316579a3f5c03d041a20b2298c03d00763a8c19d8e3084ab042c76988e1084239c40ac92e701d6056477687810cde19c43b5831b2c9a1b3c4c682550fd612ac39c82bf1dd63bbc326853109fa13fc9938df492b303ac4ac832512dd25664ac80eb03c625a40d28e8f06ae1e043b58153029a384c18c94f705e62eda531d6131be9297e06a80c91dda37d402088be94b7054cb364a4f9dda29062438eea8743120c1d0848b133b26747754a2d8f021dac497831729e127561b1895992b211bc25587cb1ddd2636241846f2c0925beaf58e3092d324bc20d8ed292b31f24779493780f6027224bce532c6e125a47bc4371dd51ae62118e7086d3032c06b8dee85531fec5cc8da683c3088447541838d761ae414440fb830624dc07d83cd0dde1be40c188f7150a0ac44ac82a903c20da43c083d911a62634548839b06b2245471583271d39256637786f90082011415848f783c20f5c07d42a983c203ec1eb82a901f6060c54242a981f60f340c186ef0df219c447b92250552256412a48f781f60f340c186ef0df223dc4ac8b750551256615f881491ef060c47b8937945a0f0c52d48f786d21e043b58319062a03ec1e686ef0df20aa4158804111da0af2469c3d9079e2ae215ec959078d07860c181c081f7060c07d81e1188d07060e08c4683c3060c07d81c1901a311207dc80703c220540c183c3057a24bc4ea83690dde1e0433786710ce61dac49b874b26aa152c23d896911a62e9c5308db5057e0b045a481c1149e03ec47b831902a61032469c3690cde19c4469835f1da125a66d5880d1b5124de4ea8aad03c211bc038818307860af449783690f021dac49b8bbb084e0c64b3686e5148124de0f0846f093e20543a483690dee3b0c7648ec7052e37c44b784ff1a02203468148f783362c5a1e1c6710cea08740ff42539482399a0f0c183155e297c58683ff057a060c5578a5f161a0e1c37c86ef0f020da40f083c30cde19d43b580fb078223dc49b8a2d04b20aac18c926512d20d7c58b8b490336094a4b4c36914ce298a47bc2bd03c203ec1e08183155e297c586838707860654406836903061e0433786750ed62d24129831904b2397a1e1c1e117f21be43778aaf057a0da40c186710cea0f0c4b4838705520ab447b81ff01be01bc0d2496987822d2c1b481830f0219bc33a876b1632066c129831903be01ac03781a51c7d094e186896924ca094c5bcc0df055d25a637786f90ce219d415581ff00d601bc0d28968878707845fc86f90dde2abc9d282bd06d2060c3c0876b078e0f0c18c82732b060ffc7274b75945a296a1e1c6f90dde19c4912932883c30bb437c86ef155e4e941b481830ce219d40f0888507860aac0ff806f022a0d6472443c391da393c15083c291db00cc33a8673010603e401341e185da2abc15e866f0cea2dd4476806f03c22de25bac2ed06d2060c37786f90ce20ab4155922516e923b637c86ef155e4e9415e8369030623b45bd8bbc91db19c409588ed006a489494f8083078523b647695d7070e5f425ded4f905da1bbc37c866f0ce219d4007801b017e01ac0ff81e125aa0aa4aeb8b83870e0f225bdc2ed155e0af40c186ef0df219c405c8b79244a0aa41b483c5034a0e1c4b44b7985da0af41b488ed16eb575c591c38707892c3637786f9055228b47744aaf93aa2ab207dc0fb17ed28fe0b68dcc945b19c433a89a9844207fa15ec2bd06d23b041ac818306d226a4760835f17ed26a63c08ec10ce21dac18a8317244a28b215ec2bd12630ee41d88bf88787391471083251c910af60c186710ed60da43c08315244a275437786f90cde19d415e805d008226a40ef82ab057e24c452a42bd86d21e043b5831713aa1be415e8399147e0e9459183c316de1b344088c7c947f1e0437c89d5057a0e641d18c82857b0ee41d1878103061be415e8b7b16dd0af61b48781061e1dac18b80f9253e020c0c18671062a489437786f90556095415e8b190dca0abc0cd8a3f148356ac7314a2d8dca28b24eac671030619d413c820314820ff475083691d860d7c4ea4a4f86b207247444a418ce219d40c18279040629042018ea09483290413c8369030619c40f38403161a3b0c0cd83251cda2abc7174a4184f20da40c18a41149e100c47b8eb52ac209f46f94a4f830609e437c878108060e6a520c6710cea060c13c82031d3619c433a818304f2080c1b484251d3928fe7608e6702de5844ac18e0c945b38b41928e9e86f70dec6a049d59b6a31140f38ba6892f1944777436986d2) (ReplayFast.packedGroup 6 0x7fc05781e51d4519f6004960d1c2517167778eed092602e431f80091c261bbc3e585bb2c1a38c414a8ef30e96024e39d809280a700240298e128a5f1dcc3bf8043008e16a2245c04128f5108e0048e1302ee05d47698dd71132491c75b84231d8911b613983ca852b19c433985830b0a1a2c77540b9817239c414a81db0012384cadd8651091507b6277861e83d7055c25385ca817307b40f580091c261bbc37b866f0ce2054c05c81a7259650e407580ed01be19f436a8eb71dda37d428f8eeb1de61d3c39f84ff08da36c40c18cf089af2444630846518a102e60048e1302a61bbc3378671034e4b2ca1c80eb01da1b5475b8eed01723bca0f6c1ed035239c20f6c1eb0c5e00247098d6b1c6214c4318852f09ae07b457245318012384c0c28e53015237d2297c67103da2bda26bc6710ce6120477584d70012384c6b58e310cde16142328eef159a055c2e586bb09563bca26bcb0915da119456841eb8c3207ac2278ef0892f19340ed42958012384c3778819052a3bcc23687c70e96122e7778483894e583a14ac6ef0012384c33786710d9e120c77787cb1d8a593411684a90ea253b4a718294890719c433784ab08de15e4b2694392b1511b633786711b0910d607b929e87433e1c914431d82a654aa14aced3084239c20f5c1eb0c323bc212ac4ef1d6107b600484971c2507ae44e84768153010447640558ce219cc21a405382725834718400980123b140298eb70d7206a402a8dd701ca1bdc32c865f1de213cc054405380a6375c02ac16d02f60154738405380123b14338867501ce07ac4ac8ea3043a07fc029896d03da05340558eec83d739c4729816f11323b4a029c1eb00123b140858a2d1d1e0bcc12a8141005619c433a821d03fe0c7c4b6805325b622a44ea40538ce20e840298ef310ea3bb20f5c03d007207aa12ac0091d8a042c10a82111d6e28b474741ef8cea19cc01884d683db002476280c701b6033c06a80d91d6e37d46eb8e7112b201ec7518295017907ae6fa8ea303d3087414a892881731d3c39f828880a7120c2498487133a3bba004c05312d2394c004816d02e2375c4618ef0816b0a5c9fe40098012014e75b805316c502a60bd8e532a2a375a02ac5b51de1014e91f80e51bae06a40bd8052801300244b440538cb23bc2004c0550012226472940098cea19bc94c8e8f00a63a8c00488711da65154126956f00fa394a02ac16d1bad014e02a8eed043e24a402980db019e3adc14a8df480ab120c05c405380a6265c19d8e31026e0cd4770853100564b6c42b88e103d1014e10f892904f2265c19a8ee1067638c4337867500a6215c42380551d6e0a546fa818b1b1602d46eb84fd09fe4a647758e8f0122084c7794055932e0cd4770866f041e3a3c18e830108123b4a029c997066a3b8419d8e31043e24a418f86ef0df22384af38eb7055a061c10782171ce2394c7478ef301be58c401a8eeb249e0cfc777400980561bbc37c88530012265c10f833b066a238418f8531125238c40f68ee11d6e579c156813701ea061c0938e711ca6160c06f8bc32c623bb477580db067e20b477782172d3e3bca004c02b1d4600f402980551c6204dc12a81ed105a00240f58eec8013002475180551c6204dc12a802b007a07b441680c701ea07bc13c80c710a62324253849b09523bbc7758ef32902161434c80a908da24746fa40099d460154718813704aa00ac01e81ed105a031c02981eb00123bb20f5c0db01b23adcb798e70801301540f68e311d4621e446481ef094e126c2548eef1dd63bcc2c281eb0d32002423541ef9d460154718813704aa00ac01e885303da20b407a87730f021de4338876b03de3bbcae684371dd60cfca4083271dc225bc75b80d714cd07be75180551c6204dc12a802b007a214c0f6882d02ba07bc2c184638cb617120f7c15d01ea04dc4a68127064e3b844b78eb701ae4d6c73841ed8ce219cc24180b9134a3bcc24595cb1dd5073e24187730f021de4338876b1dde1224ae688f6817319bc33881ee80ab01540e78eb680ab053c0298ea3007a00ac37786f90ce219cc159820908c60aac095801b0a5e015403680b901be038c23d8e711dda3bac09f95da80ab014c0a781ed1dc21be437782b308c60aac095801b0a5e3a8c104803d00560154738813f0da620b202ac14f00a61be437782b308c60aac095801b00a914be06380db017e143c776446388c6031c06980cd14c6375a231cea30412118c29746d389060e84779822d165514be751803d005619bc33886d3105a120c29746d3829e04fc0d28e7088c73a8c0a780530056118c77983a10fd6050c77785970261118e030806b00da0acc36988cf0e5e2d8a0f7d64d2c0907b60e781e988263ada0e7c229029e0dc4029cea300a6118a0d8c0d51059014e19b8ee1063e21e4337867103d2014c09f81431ce23bbc0d8963b1dd6006c0e78ef3095659320e7c1cf0d3237d40f780df29d507a619b8ee1063e21e4015866f0cea289c12a8a4f1de60e843f581e903663a3c01a81ed1bea03340648a4083db010c48a8e5283d3549c0f681e91bea1a6413c80c30a323baa527ca27066e3b840a78043063e00f443c822d149e3a3c0d9952703d237d413c827b017a3adc006807b2cae375c2418a5f1059293e116866f0cea00d403a88eb09063bb441680d501b6))) (q (ReplayFast.packedGroup 6 0x372c32f85852aba3772055cdc50126372c05585851bba19740498dcb02a6032e06381ac8157000421680ab1bb6024c6e58153009a031c00080cb1bbe19048b78ddc8197054cb1e40ab8126372c0a980c70155024e06880cb012658046e08bc31b8d036614b93c08127024c06c80c709e2265c49b807b1dae07942058ee489e319d4049866f2532032c0008671024a57046ff8deb0cf21254278852b128a193c2118de68c9f37cc6fd8df70ee61dfc3378de50b5216140c38ae68a57032cae084f11bf612546fb8001012604946ff86750cde4a646f586790ce237b434c8d9f024a1f1c6ff44f18196570424a8df70002024c0928dff0cea19bc94c8deb0cf200c40638671094e4e1c6f284f11bda1a64518917312da37c41928c3489e301141e1917312d91256285835688b314341ab4369800210f44ff869911110d5e33886730d09079614b80bc824b12a443c412390fa048a049c0d706d2297c06c95c11d7500060009251000219bc33996990002049433786732bfe024a0e7c66f0cea57dc94c93588127024c0e781e51246084c22c8205042e0d5cafc892f147e381a1abc6f90cde19d47438b031b0d0bd607080b4839f079422c8001024a19bc33995ff02aa546c0e795fd0426390a0f2c45903ca0bd40aa951b1cb10bd60f28001024a19bc3398e1908ba13c43698ddc83cb0004092867b0126065497d80010cde19cc17a8001024a19ec04989d5024a000433d849508b2248c35e852b1416024c0a383571422193c0f2805711ca23fc70a96c71ca923fe33d8a8502aa5a8447f4a8589fa385c701853309fe1cfc6f193d71c11193e327800094230494000867b092a116449186bd1416024c0a3866f0ce600ac02b88e50da657fc000867b2d42376a295ca0b0126051c1ab80010cf619bc33995b908ba01c4278960103ca015c472852b1bb605b447f41e5805600b401481e51b85282e51388531c65275606389972c0201ecb4e49239246073e0e78de092470004092864f8cde19ccaff44598002049433786731422116432795ff1bc1193e00081251422116404989d50cf61254337867308ba126426584f11bb237746ed8dd3007e1f3432780d9141658346e1802b1245282e6ec803f1bba1dcc3bf85a91b8a161450581d094231dcc37c87810cde19c433a82051422085c10c8213041a3abc7448e9d03be24bc516960d24b1284610286710cea3b4410a820b04223afc7568e9903fe2c14516445988b2073e049800102da387c0e78e5e88b3116404989d50002049433d84950da6024c0688029000219bc24c867b0cde19ccadc845d00e2132c47f8923007e38ccb068e149247015c47296a091ff385ca8d8e568da705b4049445981260004092867b08b205b4afa46bd8da6000222cc0930002049433d95b900e2546cb1041258002563c09241e59b9a57f46e94125800219bc33981250dee248a092c0930002116409280d901ae265c77f8ebb00f602740bb8ed6824b000409295b900be19bc24c81e508b2024c01b95850d7a396c0b88e028d7b19f4b0b877f092a56dc3b9866f0ce2108c2d48e33150a342447f86111aa6356450886bd0d760742542c67d2be205c4428467d9e0a05c470c41258cfa546c0924a678cde19c436086bf1461049633e811d024a024c1818a6291ef01ec93282bf017910d60218434824b299c0f2800108b21bbc3c0866f0cea1dac47b874f2532049418a48f78126079400084591cbe395c72d88f702ee0a24725873f1c8e049604e801b0249299e33e811c94c7396c0bb8e4a8cfb19f400041e583ca000247ec4930a5623f42db4a5f81ae03446e84a4f828e04e471b4a418b0a20ca513c03f007a3a92428c8511df127560a3899d828a3b2a494c20512524d624cbc0d92c3925be69086bb1a3d25a62188bcc92b33c1cb128efa91ef396472f87cd1c9121be3388be311ee060c3608bea85eb132c22e40dd9cda39840f48e63036601ec06e8e050ee61dfc37c87810ed6388c0848355064e2264a7f8e6906360e4c43782f528aa0ea45d5491d845a49a248ac73b2b2923fe377874b1dfe3c2478287c70e760a2247bc67117da2f8a476c153015523863e38288919f3c0427f8efa9193197c18e48798cde19c43a4939890a70cec4cb41a78c52069a428cf050b0a38e2423c7510d9d1fae02d81a68da719bc24c41298efe1dcc2d48ef902523c1235cc65f2a5519f603895b88beb17d464585ff190917d62fe861319d117160a9922a8b1f1bbc33786710d9e11bc3a844598cde19cc25084588a630534a574423808603fc0f740938002563c04942959c0a39fc0bd8dca8127000404993972b71024e00092510125079633786732d31024e00095b9094a3a0c73c8e750dde4bec04941cf81f20492094cf091c721f1c2c2858e824b56e405cc071022d014e2fd8ad6801317d43068af480030024709800101f2394a000ce530002002470995091ce2108c77840018172000432c8e70800300247098e532c6e3bbc00084931dda58340e740018172000432b8eec800300247098e532c6e014c29080091c2602a46fa80cb1dde02e431f86ef0cfa38c42988001052a3bcc049c74b0f8e024a000c0091c2602a46fa81e511f204a44288001024907960048e130b8a5b1c7624129807219c433a88f911fe210c42892db02520494102831f0006) (q (ReplayFast.packedGroup 6 0xf8c50c41ad825e267c018803512aa258490588bb12a2270c11f8273056610ac1e69302834f01940318373025e01840078011006a00dc03389a314b20d840d38a3b08ee1a444fd869503fa292435b87670ede1ec44dd8351025a18a44c48a29035a1734300819f2285069e52c836100ca018c1b9812f1346069c4e2895111620b543eb840b0da6284a205c7a5081615744fd46d38c52171e40c8a28834f04bc4d181c9132a1c9c0318061001a0044032806724ce07ec4dd8329149219c43da940924a6144c92b89e10c52069c4c493850b8d07260978035049a0ad40e4935122e11af640d89468d0b04bc15c82b7131d19ee0b68f52850b08dc142466185ca0d52327c1e70d05190632b87508a5718ac314847889e319ac3368a3b08ee292224dc4d12345122e1c2870088ef00d401b97a088d71c4497244598f1e2f5a097c85d025d114601d93d8889f0b7c0e5444da8920b9496481f90f7a49c2205c66b0f2d0da61ec945e81bb0374a94429d853a26b41ac89b8853b0d7c1b089aa84a756042e941e9a2c25c24828412f910207a4097800f001a058a097c1e904a6270409789ed103227da097d1f9136a0b5c4fb87a700c6003c0338629025e17244f2897907ca048431289e90ac24274a2887cb2d69094e8fc8253053a270c4dc81db0c5228344c287b314b21e44bdc862514310a768fc880d03dd094e03180670c7e173440c863f00c601840198037035a26140cf90e321d215d481541ef937624f44e241e9910252ec44081e907ee091439a806300c20194033930324460ac4030800f001a532c31880be83d31cd4a5341e58f7e002c16e845081bb002c16e8cee81a3011402086ff0de60ac2065c679053a113205ac0290072577a055c3e107a62dba02accfd00165952027c263282d001e02780070cbe015204ac89d089e11da003c007012a031c000843d0dee1dfc27996692a2a17a414d8eff019e37f204ac04f0cb20152048c7fb10022fd202ac1a9009f024c71f80070126000421e866f0ce219d40278e7500aa07bc0268045008e37a40668e65253204945bf840d14610156049804f1cea001c07c80911bd2033402a8e648123024c0278bc31ce901564618e7f1c0a22640be8e68809f001c049804f018e19bc33a80cf01b637a4732804d01524a6405a80dc809b00c433a86730915001e05580d30122032c06881af00aa001c75c8e2901a63af42c280931cca031c5f880d3019237bc0638001087a252404a8e47191e13f49ea400781a2032c0d78055012202ac0648093018e000421e866f0ce204940f28007063e0f0c9138e231bd239e47418e63081a39cc19385851cda353c14b896b27fa57f4563400783ca024405580c90126031c00381e9244e37a2003c1e501a2049406581af00aa0244049804d00a2013c063800104a6489c73c8e63081a39cc216858508d61984466800710fd094e0f280910126031c9138e2283cb034409280cb035e01540488093018e25b41e181e504a6102c733425392da0f0c09281af00aa094cae4866f0ce230dc61d8c2706d22562205c6711cf23a0c20687cd1875094e4768a2c83cb25b41e1825303ca49e20d7c7730efe06bc2d441e592da0f0c092807102a6573451680550816116400087810cde1dac71b8e3b1c02389471581e5112d116622c849b09e23ab41928ed089e319bc68481e502422b6224dc0010cde26fc2ba86011c3e57c433c8d5088b33b2c1928ea8881700043378671093626fc22c94db08163c1a24dc7810ed60c6433786711832306c5d783692b4d116600085750c0257c461340d18196024405580d30192035404980c700021e043b58e751c6a37e475d8efd03d23a9c9138ec912da0c940d681531c2e28b418c85751d260bcc5d740cb81a202ac06a8093019639d2205c6791869032e04880ca81a3031c048939501a1032e0ad80ca83cb000421e8679111256641928e2481a3129c05580d30192024c0638001087a19bc3388de91cca010422c812503d2398c20680d122e600d45bf8a2e81a33a0c71186711cce25b419287c91875024605580910cb60354049865d1ce9024605580d5000210f43b986ef0dee1dfc33780d10b5218a431380fb06ae024427a8f010e96102a068c0ab012603440f284f10a56126c32f8e228a57197c73c44f1800210f437b865709f1126e31f80d30192024c0268051000219bc338865f1bd23994739812503d210b42c2840d08d6327c6a788c7089223e42db41e581a202ac06a8093000210f437b84f51cea38d477a8efd0b0a196477e80011dfe134c2b88c8c81a302ac06480d50ce219cc02a84810a3237e2055c0ab1bb20794068440b97ca0aa20f2c0931b96031c32f8ddb019e3704b188dc6835f126cae640d1815637643388673035e01540688480835f02ac6ec95b50126372c3388673259611ecae680d18a32376c0678dc0815702ac000842d1b8a024c6e5804d087a03446e081af1bb6036c6e881e91b9e102c0f2863f0cb219746ef89a11bba13342c2844a8817370c6e28001087a1e043b5815902b628b46e9896d1342373418c82f32c15079604980cb1b9506be0498dcb01e3197c0d440d1815637140498dcb018e033c0668ddb1ba2197c06881af024a37846e187810ed601c40ac815b2b9a28b46e983191bba03c46e640d1819e376c0668dd10126) (ReplayFast.packedGroup 6 0xc624dfc80d03b526eeb8d8a4693731b1c346423d847608f24dac0eb04d2553a43dc4ed08ad0446b25811089831d0406d853285d70e64a85878105d62622091c24528920fcc06884c0800b0b7418a4003841221ec42280af000600140914815902a264e4008992935f088c18a49adae024e4a4d5c21b2e29268e25b956501c24c8c28f49a1897210ea4cfc0a3014a006ca5049978fba1c04929824b2ad2009a4cac07d02c5264e402828887b70f6c2aa49918d6e55624c7c3ad2e190686016803d2b22068221ac13d028640a2006c00d0869229e00688a68d3b003434e4989801a5232229c00d08a5090e0068242930b00348e74475801a11d24abc00d12ad2606006954692f300344fa4975801a4cba397c00d0e5d213e006884e917f003445f496b801a56824b0c00d2b09254600691ec928f00348f84943801a520a2b2c00d0ac9250600692a0926f00344a14925801a4c12491c00d260d130e00684c2922b003494f4027801a009a03ac00d00e9231e09e8a408e431c84463449b922a126c8d384cf2349126e269849a922b3df47bd84cd1ef123fe2678f4c91fb1c9cba0478f8f1e4d2247cc7d9165923de006877d05d60ba411f948c91db1dfc3ba877b0eda55d2469c00d094e4bfa466c13d0b0a13fc47e42138e362492065c213019513763fd84dc83eb0f9c0fa4447805a111a463c7ab12811e9e3d397c085ef1e4c17b44718f2211c2461c79123191ec639487b088ef022423b489d8ef6015244bc5211229221e1ed88d286df1bcc1b7488187465c32059c0e3016500de16f8036889b0fcc226487f8192362a43ec00b28591a9e00586a690f3002ca9a431580160c5218dc00b06350c5e00583168f3b002c3ce485d801653ba424c8bd24951f263ea947c8f6312dcb9f456d804a15b23cbd5b92a091b663e8971e8da700bca0146cb97ca0002357c3cf2f251a861868bd48d370cec9fd469584d623ea342c3f90e6a524a33bc3ad2f3d19ae2b0858b19aa237447944c1801a058437984c12e951806006978f25d917863fe81da8b8f06240c590a88aaf1d9c3b685a889e33d1c26890d288ef00341248848889f571c9c18537096e1ca4339867100021a2c21e851f2ec6559447b440b857e49921f1d5c7270608ac29b8729096e5d9c27980e7087a000495c92cd05910ece28e85150e010cce1e383cb07160c660058318861f165ca234305829e58e4199812b0262169ca9242b9a64e147435042b5815a1c5c28185010dd61d04a2e425d8d964dc2042d3ab018602fc2ab80850e561c020f7c00d2cf5072e0088d7f0bfa3322008c6130021069e07a94808343083c13d81a0825f01f42ef816481bb2b5c3088af480cf476c80784ff23b901560ab805480c709fc13e918a80c33fd47f6827b201d00de00583c1062900d68a08fdb09fe44fa019d793116e4e7a018c34f128a0d42009c00d00864d0a008c5ff1955003e3c885f727ba47d2006c00d025e00cc4cf400d801a004c40680110062003c01b923d00261f4451b866b0e0e204c0ed86250c56261450c825d13b900c60188993006720340094031801a00c4009880d10260ad41db800f03b62614315862513ba1a6c50c400d8026203400689c2806300341ee83d112e9003e42e8880801b21744408013034e00340cd898510122602006c01100c2018c0058033006a481c0d281cb00ce04bc1e093510062003c00680dc834f019c91681a68397069c1fa801100ce002c0198035240e0f048c1812f05721a144c841a7889e004206ecf632082399486d817b0d4e05942f0913680cf004416f87b90395004e1f189d30022004c0058033006a481c1e08995012e04bc4d182b501ba018c0308031131206940cd8f6280cb3cdc0c28f0e802727140098a5903de27ea009c7d714b2171c52c8013102e2942009c3e313a6004c4ca871110ba299409789a309e218943158a1d13120c144f0401380220b74187885d14ca1ee406e8013006e0194033923d034e29443938629230645fc9b983350daa11e48bb40dd825e268c42e8a6500220acc20583b3145203741ce83c1138a0f4431586251312278434d8a1c881704bc9a843e390ba29940d38a5114b21c9c1f18d9d0b8d0f8e42e8a650022002cba881a714a2019c03283e30daa4c0c06e839d079a15e4393812f134600c401b86d926a2098427d84f5078249042f584af138a287411b919287c7217453281a714a2296439395590b8d0ece40c8a58802300441d987c314a10ece40881a686531bfc27a41ad8312062c85041a7902e2962096c8110f85004600889ad002220344d7401190ba220401a8037025a1a44032806306e6069c406812d035a2914008812f03fa267c3938a37065226e414e89c312a20f4411b88b3102622443a68a250c560acc4c2945d13b90a763dc83f5269906b6097899f07661e4c393801100ca019c33884770f6a4d3c3578a3703f60f8c4ae8955110e482c9d189511326270c92983f505ca495c2d2834e825b04bc032806306e6069c406899f07661e4c35b812d146e06b41f1829d12aa482c4a89267138504b6097899f00c6003c0088035006e019423b869503fa29143b3876f0f6226e41a8812d0c52072640981da835b04bc406899f07661e4c03280670cee072436a899307c606b40cd898487c71c1c3f488130bd628949bf8625139e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xade15b85f58caa1af215bc5c30cba18ac3128cb317da1ce44e187d900a60a6c2fa82b7264e4ea414b87350fea1dcc14842b78b8619743158625196601cc40789f52c76132415b45f5947e17d455d81cb0a4a202456247a38a2a1e8a66bc607147d2fb639c89c30b86189432e8d509667197459948398cba20e24e1c4a70cb6270c2e54a65902e204458a4a5994ca1cf452c42cf859e353a55ecbed21c52aee66b90e680a709b4b4b400980122b840298aba8013002455e80090bee2b126a8c29b00c6447a167c7411aa10ade3ec82d1059e09848fc8735011a511c48a8700850f0adc14349058e7219c43378905112d335e66b911e9aa31cec8d44d4fa34e1cf48f54d4b93ea2b9c0bd81711e9d28fe51f90ea99af05c481c40638e825a22030c06300c2335c8d04897ab2a225c39e8eba9a935cac1e34d3b882a109c8c74b05a2d22c1269bc18703123eda69ac17102ee40ca17ec2fd282134c6856818b1fc933b66988d3502ee33b269acf6302fe44da698d19d225e05d47bb40038276000a697c07d014134b69288cf09a5712f427b4d23897a0232647d00509fe4732646cc8d191e443a679c17f1e9d32360bb8c8c837b48940de831897c72f8c845816d1f312ca61dc83b5165130d661a8cf302ea05c47924d09a07e05b47b04cf982da3d6a5efcbdf1f5533ce7be816d20bd33c637b84f299df103c89743138dee13e2170c31705c20c4a676c1731ef933ae1c383c699af0a048bc4cc38bbe186a660c7d92ccd24563c0877f122932fe427831681ef03dcb554cb9862e0c4c3c082e680070c940014cad85260b3a557c03b155d01ce0398cac996701b403485c88a0b128c22b85c9003e1412657c4ab0dae32b603785c893eb27d484f4cab88e624d42e44a3f92ca40f24a9c953147e5d7c815467b8cf640ba64fcf5502da40c264ec3a307722ada563c2f3146d295e5638dcb14ae371a647c1751ead32360b98f5e99173d340b6902880c7018c0304c89900606245ef473f8e7e3caa642c16d02e23e4a61ad137186a410263cc30d04e531de08a888b078909de37c827698eb098c3804c7189e6027a5bdcb7b18e205bc0bb908a98e347540b8907698d757bc43c96c096f74544829817d22d91b0663586c116f63c840bf905098d731ac0b9816f02ee3cca635d6d902e205d47944b7b82fa5b2c7b746c19ece5b2c82246bf8d821afc6594b2d965a2dea62ec7d9013242e224ec49d08fd30fe1ac8c12986f08eca0d4be382e205d479a4bdf82da05c478d4087810e031239fcbe32aa62f7c39f840f186b05ec7b14aa582f63dc2549c88715260f545524c3187ea5322610d0bb23560c9c8bd4c1b98ea5ae46d04be5805600bc0148f2c83735a8c0dc8be49833061c0c2900a955f00fc5574b7b96f6407409d9042805b00ac01680291e452bf67f38c19215d180e3018b010d7e2bf260cc18b22b92fbe80e904703163e7a5f4c323064e460251dca3b17d1180e3608602922b042448a473fa26e1cfc8b64bcd80762f325f6cfcf030a425a2e3cfbd0b8e43325f5c80d15a12cae06b8b2a97d343847e1818b21192f8e5f1904c95cb2b945954b2d827e2cb2572c0db15c92f9633a878497c7410439f905297bf44b439f914697ab00b433c84912b452f3601e80391f612dfe01d8b7e978b011410e8074977b3fe40c38fb4975700e47e04b998ac25aca5bfc0391f5d2dee0a0813f026e428a51dca3b0312061c7d64b759efe1cec7bd4b3f967e3f825b7d0ed0e76439a5b1cfe10e763f9a59fc5c722ad2cb60a2813920412cae944927d1fe52c16899873b22712996830873b20b9200e53288031f3528ae11182290631206e40d8811145529765828a5d0ffa29a2586c73910292c163fd880914c11bee37d84f69607107c9d74af7a042410c0c28fa2951304fc5444ae79f3a40ac0c2901a95cb03347f04ad99fa6061484d4acd8f764892557c0391f75034e06680d31e212a4607a8126918f00ec4634a89828604dc8554a858272051c8134a65830a06248124a5f883e10a48a84803830e3e9a331c7411f29178639c86631006178252cc741210d29463ec87db0c6d292637b84f482d71c042f3816a91db168447648038c7e200c3314a4584325c9a520c21d03f52616172898492a728fc0b98952947f4dac8194a3ba12a43840c28fcc800709f40014a378336068c5444a3180f23f0a517c4d1099e4042145c1e708ca0a2a516c7350fe928a687390e50c9a164c8744a258ac24fbcbe24a1d801619c43de953283df056407681ee914b17dcb94928527b50a2e0568723065e0a2c45286eb1c1528660db81dc94271bdc377851e94231a244269332941b037cb1a85192c9d282e023849f12390d769ce835d051127fe7e390db030a423a412c7ab104927ee2ae87b328dd27de81a90e102da3d620dec1bd03fd27d687581851fad27b60f3844293d327a43a0873d224127a687c873b21f9279623285f093c358cc0fd49dd83c62f1a4eac0731f1d0a7e14f93ab0e010b8617081de93a7158c47c438183ce1c741f6823705ae4efc1c045878f66079c23285870d0507c605681f086fb08dc1f4837c8d3b131434e49cf8356002c03782252caa0c5a4e2c67309023b8a226c0ad1a0107e6398824507e607e4a24844d2ca2020c15849c380e250ba4dcd217137248924e0c227045a) (ReplayFast.packedGroup 6 0x150c03a469780e21a5a6bcc6470c96190c8b24d6f81f242e2204cd6f0812101c8964d6fad4a105c89842638a6e212cbb386f504c61d426b4c7db25a1355649a93f49a971784a4d4d3b896a4f146c84c8b8c86192c8a64bd580022f543698e908a3f1ca429b851f270530c664590ac97bf2f7c7f24b6986a61d421f5cf7320b205b4895427f98620fac5b4427b9a7609ec13f8fc49a773f3413e90f09a6b000426984cd1bb534b6377858f0e95021607180849a171c9c3a84cf982ba4b9a67bc81310322c52674c18b213d32de39593f10e9932be8488fc9030a4372655ccab21d532b66568187030a403a656d0d103123f02655d09f030e4452647c4ab094e1d4a248c0010922121477d4bad86be0d845d6437b86f636fa51fc1a9147d147e351851e99130e243c24c8585820b0c03a4c71858a0b1c03a4c3195660fa453f4bed93fe109421490dc97cf0f4c1e88a7e94e70f541ef8a7297c71bcc3a843db8f5a0f6a1c0c0ad07012e5693289f496f70074ae94b6987e22da2599c62f0c312c1618c83ca85234ea41484299851e0a6438042db85b6076a581c4291a752bf68728fd1030a4262563c0ff2979158e2b19202957f05c44014aa5aee6076a47bc78111ed11ae307846a84271f5410949c58ce22712548c1372a311276082849c951f04dc5484a858f7230c209fc13f150928461138a1090f7128443d4a5989722afa44ec77511392416395936484871f6c121481d9c3a241474041ad903a06b47d981871fb102ae1ee80aa947f3b3c73f8e1b158e3a5a517c03f0072404a47ad65311ea31c24eacf3902f6407235fcf1102f63e7a331c323064242d2167c663059d107e20f86110bfe3342331ca5902f6198a343cc850d0d15b635f856c93873e1426884d3236924160b88e5c90735384201480f901e40f469a902a901f203c547816f21d5203e40790451a6a41d2407ca8f221d1cfe72681771cb90e3e1c783fe8d7b23ec360469192c23a0a343cf2f02ea420206bca3f01ae3d3c0bd902a80cb05d403245f59a1602f22b6cbe7196d141607c94bc81bb03742fc85ff15c111161e383c504de0c6220fccd90bf233a20b5cb0302d50ade5f1916d154a414a132c6130bfa30ba0eaccf7096a35da0b5c691275d01ce81c8cf921cd018e039963700c501de5178f1a80e7018c3ec82b700e62f0ca7c86310c562754a918905172901ce39c80630bea12ac41c82b72c92170c0398cb32d3e32bc3129303285601dc168816a80ef32bc98185c30c4a50ac3968073293a12ac2bc880f0a0a01dc0b389c3088905ae20f8a6480ef1ed4396807d0fb201dc132868703aa0b9c04c816b004e250492b83f507ee15b22fac5f50d7a196c32e862500c60adc39c81670e7e270e44c8b3519551cfe58282cf02e22962282d25302cd0ade03182b70a0a170c312862b02ce4f941c38b348a0b018c15b86bd0c4a18ac0b394d90a09128e0ff91f903f90ade4e180630fb21ce435e86250cb61954951884109f610f400082b7195e4c7c5bd42b78d7a18ac0318625254659c4ba9865b1386195427d84a31082059ca53945b29b22ccc39c80730b9207fc0ae873f070e0fdc15b473f8e720ac46558afd0e7d2dee3da88bd19812d8e6b081211885270e4e18063276e1af257ec66302da29624e1c6bd0caa197403189c3070e1b0215bccab056d270e35e80630c4a536432a865d0c561ce44e196492606141439c8a651e56322457e8b3f09564cd45b14505a6064f549eb93e500d647e439a82452b2d0ade15b8b04883f4ebc5bd841f0a092dee21384210d912bf657e873b167d2dbe2ef942a96c71d0461a460385d2009a145c3ed0515127603e838b02c50ade21093ae80c70adc2e1865b0caa018c24e87f10fb234b402a449d8b86018c0ab86550cb6197431582b7093a53e4a0784fa893b2dbc6b58a3b0e724c0c657849d02ae172408e8117094651fc00d84fb0c06027488e912117da13fc6478b6302ee40625b7c739260632bc4f44a8f82fa34d486f436f951a2024547406380c6170c32a865b0cba18ac15b8d550fe21fcc65980730fb21ce455d8b6f0e7632ac65682d1051e026c1368d4b16f631c41b78cae9aab170c315806329f2195432d865d056e01cc6598d692c760544a2396590f72128c6aa4d69947629926adc97f03ce25ca6a5d25109cd018e15b85c30cb6195427d84a30c5619742e481510c4a34ac55d8a3f00c64bbc4088d4b15ea17e45704915813624544b24d55ad2a1fd26a9c4bb2879259613387008cf719ec86d49058fb2548cb0a82971209035e4b28a3f02ea3c7a069c0d701a52cae0bd817d1ead2b965958ae4847b08f4931827295b32b6487347ef930e20244c546918842141620d912c856f170c32a865b0c56189459982b70fb21ce414d86932cd201cc6598505013e029400f801b2ce259dc4fa8d530dde1cb43f78055195e2aec0318b7b04d61a443014d53813e020405282410fb21ce4957949d2ea6180c78496a89aa31fcc3804b75852e4c9a5b7d6890e822aea349cc8d21d50ade39c89c3056e055c5ba85c30b921894315865d0caa502c25584a31ad6014c08e811700160c3400d869325de2dbc6a7c29b13e92fb6569880915a12dbe3018b6f1ec205d48924b75856e055cb4d873913861af432a82cf0c4a0a6a331cb750e7a198a5cac7731729)) (q (ReplayFast.packedGroup 6 0x18bc4034ea58dd23a8e39396a901d256f2470c01b0235125e657849721d11cf639e88e09d4327d455e84cd15b110260d184089917059c0d483c5276a201c3f5862f0b86322c74cc1db0862465a645cc8b0a4e474a74bc4131e551d163a288bc8c9b19347364e938d9244ea748c9530bbe1b02747d093030a3f2a746c17d1f3d153e277854e86bb0d745454bd58c0a2f52242c485091e3bda24bc7cb092d2cae595903298f3472c8e884ff20051c863a886878ea61c9436a41458e421a1c825817b1ed504ee07481ed25da31e209cc145027204ec8a146a599de1a94bc44e89833a437a743c06b00de573a742c0f9132939c625182b09cdb443487481731eb9396631a86ad0c713956bb184b72646147a729c7270e5218e2727c7bf06a1392e0b381db0f96392672191229c8b390c3e5864303b5390e7ae817521d138f692a847a9c73025472d4a5181ce2944b548d5318e938be71790fe8ef71f1c3bd4cd78c36335a71bc4251bdd33ce67990fe8dd323a43744e319c3a46ca716d10521fe05f481845bb8f9616ea714c23f282d34263f58b91163d30867168c2121860c948c2416d82da43a23bdcd0921d91db63b6877b0eea1dfcb88425d84ba07ea100c7510ea61c94100423d9c5208f412ec25d040538ae0738e2a9c5f3d540bc90309c5b308419183212161102e20580c09c57013cb544e2983765d1a33fc6a90cfd389602d85649c434b8c8e24e1da0ca05ec7c14be9823a046c034962c8cc72fa433190c09c0f418c7c0817b23613706836914502de46c2492c17502e23c2a088c0e90221000e001910489ef516c27b892507352ed65da81da864f408482a832720c933ce818816f21b90b9e3ee95012b8a0b9a544c7dd2ee104fe09f8a8889771bdc25d4c1d86c2300a5e8d1e9210a15d48f04003a13e3f5c87d800321e52ebe60e8baf17a132368828f5502f640c25a6cb4d06c22d7a4f7c9ef182e17fc60f49ef8c2217e461746938d26323467990de93d7076c21889eb13de382261fc493090e479237dc6fb05352eb67038bad187d2a265448dc1027a40723e6c7cd2e6911d623a820282db40ec0b68f5c828b051c0a2411980e20462707cf191c1e3f8a709d263245e2252708c2172e69383e0b68fa8963f0ee458f47eb87621faa706d1b1227605c4831457f8afe34e24b4c96903b538262498832975f0d7c5d74bb197620d7c5ec4e07975a2f22027c0e7009e545a701c31d02a649e43a84e0196e210444fb41a18412068260ec35906c230726fec35906c2309a3f5c3a307722f022f6c0590fd5156e3c1855b08ca1ebc478891f0bd937ee7b6817b209d37e6844916b02da3e5a66bd66919ad0eee05183bb014937de91c84f3097a498403692289beb436c87d81751ea537ce88290dd02ea3d526f8d0dd220a05c48184def8afa41b48a2816d1f1115f62be817102ea3c9a388c2cd0e951bb638886ec9bdb57843604bb381ae0e1c795447d804a11f24b3c96717660d7c5ee4de38f56378a6f5c8112cb929ae4028cc48e370f5c38e8a6a8d07151427b45418e36140e23288dd1242140c2a0868292cf0d844b3422f8faa1c6c1174de38f5a378a611cc231a0a24f46a2496797ba0d64616439f8f560f54a61839f12cd26b62fc89ac8ad335842b48d109bd30b7418c4d8b9b16333260dcc1b2d7537965d48805174100ce1e78032850f08dc1e882869bc71e846134de1901a318264fc80d18cd17c64068ce6845f11943368561272217c46e6890b014e08bc4908c9f056137764008d7e99ab0a0466a4d81901a36026edc8011749258e4008cfe879309cc1e443e98ff6258a0dfc3e9037d37663fd880d1a01375ebdd8d6093db17fc4f64dd58eae5c326e9c6d9116537461e794e691070f5c38e88829b9f15843d284652722289448589210f8e497a2f6c5ed0d051ba6bc081da8bb31ba42ec4dcd896a4a3cbe24dc5ad060d52441d73b110629aa1cfc55d073d1ba63eb86e8993f078c3414b71993e43723ccc0a524523664a8b84e7010213ca390c68722c5148e1229452873f1e641cf43df8e560afc3a8437d8f56148c5b8973a837f06fca6142e987be1c820dfd1fd06f9033612482e9037d000e0668002816f49fc05b4dc388ca289263cc4bb0bd131de63b8c791a9112ee3ed86f309765aa26e0c13f1512413a293c8130a4d36e60058d8f2ae92926000843d14912d461b08359154125461ee83d307b22d422d9c9510bd1149e6dc85b30a4d36ee112834a9b735e2c69e4db1805600a47944ce9a22a19466748fd68c9b194432641b7836e249a6d6c4a12d0932c665890e89b4b4eac3a386a29b4706248754d3181562a4a56ac2dd062d08e656a823885330a642004cef8dea1d3a326c64d21cd1026204914919de44ea658d11303123f52195c0f9004d0c26184832a995b32b4698976488cf119c658860f1a49368603794ae86130c242b8857320e1367e83d91d6828b04f40a24d9b85ce36660748d991d6105160a490a28273051409c90be9b33505c1a9477d8ee21df41a74d93978a0d2a6c8c0e92a29363e005953295ab061c0c48fbe83872b540e18aec9a5f03a4697413b827642aa121c72b0485362e4008cc89b1319447824d85ac4e01f4b0d4d7982ea45221cfc2d5073e5cba603c3d3180d194e6bc865297c30ee41d88be096530e8c59445498a92) (q (ReplayFast.packedGroup 6 0xc0c06283c7154a28ec65787f10d4e015411e89f5133e391213dc04b018a0f1c40382e704f60ce43178619012a035c5ca8aa484f7201c17380c5078e529402582df001609ec6a984e9097a0c140988133063201a400d95252466125a274c04b05be510c37487270e02092c4ea44bd878e122e55286e914761c9c245427b900e0b9c06283c7294a012c005827b060a04c409980692a4a029424bc7f11c0109ee40382e7018a0f1ca52804b05be510c55286e9092e335c318941b04f5125e0258a3b0fe21a9c24b85db0c35125e57380d713ea02947588171241a5b0424b8aba88132f8cbc443578a2a1ca428786a30ea10ce62d385a10d4d0b9e40386e9018a0b9c1e380f901161c9c54442e7acb6201c06282e708121ba2173c0c5078e0e3417388070dd22a9493386ad258624945e187270ea20ecc9eb42e7818a33aa0ceccad033a191c59f42d38f7a5c5418c41bb837651149ce427b8e4e021a12bd79b0c3509062a4936083db1bd437e8d6e83774e74bd28ab2825f06ec12e40c5818a09b413388070dd21f640978ea281ef0ce41ff40c581ee031440387d90dd21c9c25e937481ef06a406288070fb2012c1e0800b03da0bfc1869719047a21e447c878501ee1fc437487d90e4e095ca4787010482275451d8aa4847b176c30c41ed8dd20314403804b07822a9430c93b50cf61c9c3a68d0b0fb2012c2ed85dd0c5e18c443c925b291e30dc2e1823d07f632c413d89f707b216c2062c1a90dd2012c1e0880703da098416987d90e4e0afc9ba825700960c0c6f982ff0fb20f04005960d154a021c4fa8a3b0fe21e1402a85e3018a392a12bc0f904ad0b4e06b86e90e4e01cc0b341ed8352201c02583c103da0c0c1698df5084a37ca169c04b0782201c0f680f90dd2095e3ec8727217107b6025800b01ae30d4374872718ba1fc474b413b88020ffc1a396f080e71f6c924404b80e6012c3c086f9027607b41cc82572d021bbc47d86710cde12b4035806d0daa1d3c27488971a96466c1694257809604ec0f680730dd21e0437c83992bba201c0d4842323360dac59697572c2a19c433a82032bf63614126800700fa000421e86ef0dee0b9ca7882ef146e095c7308e6306b626342234257a9e206a42658001087a33c4a33825706ae11bc4948a3f12d62f544b442e785ce1d32274c001087a54b4b408cf083db0f2c039804b027609b440387730dde1fd41c381ec8777246455241ed80e6012c14b86e90dde07b43a84297a5da38e2025c07307762fa41dd8b1f052e012c09d880729620dac0d48cf305723a245da43bb900e0a5c1dd804b00e604ec3ee8b91047e1fcca8b8ea487770eec14b804b027601cc40381a9101e52cc3f986e909d2039c71485ce89d31f745b48751047e36621ddc13b00e61f740258297100e06a44078ea507750a5e14b8073079609b409d823f0fba201c09786e888131c9c6cc82510ea10d7631c85630c7504be3938b688097012c374404f8fba0e446a8404b80e60d7409780ff0bbe536466184e9035204ec3ee8e53259a545c544804f24a6505c1c88b1f00d657bc17b804b03f63084204976916410d76374835d035201cc09d87dd0bea201c393926709c20dac329875117c22ed447d8c751c1a03e404545f586ba06a4039813b0fba548cb249567100e2a94393926706d613843a888fb18ea179c04a8dc108365a1a270c7dd2d02364411f835286bb1ba409d8297071a01cc44c87dd16d21c9c40342978dd201cc1e5813b0fba3a8c4034073954a01cc0d4835d14ae221448c813b0dd21e0437c839b09c20a5c1fb977f0a1e34b403680710be90a5e44286ef08060a5c3a88cfd0a1e06bc31d44e1a4ce201a039c0730dd1021e38083b3010d01ce0398aa485732d44543835f151901ce039888502760d7440394bb03521c9c3ee84e10fea28ec3bb977f0736143c15c936089c301cc09d835d100e52ec3ee84e12efe0ae428793610765138603988850276201c933836b03521c9c1ae8caf176a28a43498e8919fa2c7c326925309c2177430d4a298276201c933836b00e622141ae81a9195e2ed439387dd070a33f438080c513ea12f62ee8618818b190c72140738276201c933836b03520d745b88bb512a6035ca5d87270fba0f2c552823f24a606742ee861b1096354c27084bd175a03140398a2909fe3f0a4eac0c505724e0405e45b196be2d5c2d88b5a8a0f1ca438085070ea10d7609d81a913aa1e0437c86ef0ee60d746a58dcb2eae466cb0d82cb06d6562a6e5c3870fe93716afc8dcb1cd205e4702435d827606a44ea835d0bbe000421e86f919865d8c31c8dc52c36466c58f836b1d8239a45da819d1549371609d81a913aa0d742ef8001087a330cbb183871cb12756b2d89d497bf37141a749d5835237b44ea86e88117022c2f3816493ab04ec1c388070e4e2a242f38e5902761f744038727117a2a242f3816501f203fc1c3838d03520ecc4928aa486bb578414ad59f05290bde1a5956d03f90b4e2f587ff15162bfc5368b11273a0d7416982f6924b1afc79581890316275465646bf97be249435f413b99160f1409d87eb0c3202548874aa599ee2a9209dcea7023615ac67e83c5191604ec64583c503523a9c67e85279cda201c31785271d313a9e1e28c8b0352203c2ed8e911d4e04ee0d487eb0276452c74c4ea78b86) (ReplayFast.packedGroup 6 0x1b3c44b80db021215e44a4873d1db605bc70c41098cde19c469440db8ce219bc37787510d9e297c75f408d801a11d201ec5751065003601e8a492d4e00f406d810904fe2924006808d1a5a01b4038861d022e1894311801b01f602fc48c8801037300043378ac315be1124580408d949206e430e400d8dee1be400686e5011a038449997cd018509fe11494e2837319c433786cf1492189407d8e5f0d960aa2084c04d060611b206dca490c3a177c52b403d807a2e4c026826d01ce0e84038806f1a5a0b42026c6ef0cde19c43a886cf112e246a01ec7730dde19bc338827f0c2a00f444c8b6f0ea21fd436780fb112e4ed43ff966e807b1bbc3c0803d125e09b4073804d2ab2244c582404d8b1e01c425c894f2d2100f626585b1091a18fc000843d0dde19bc33887510d9e225c14495c90372013442981cf01b600f451988891d59036e338866f0dde1d44367889701b60004017805711ca14cc4a5404d873a1bbc37b877f0f021de40848915009a24645888add14da2294578427f8b6218fc000802f0dde1be4337867100a659a430e87510c4a188c2ef86210d9e03ec44b82892b92379c72b8e472cde24643ff885324f60aac0e7827f2616271234ac571118d18ee31d80008cfb18a407d467980023a2c33c8ede841b19f410c820d1d3919f6768820b1d5919ee529881314450f2618c83c88c9b325cbde8cc48c971fec53546478416082475741b9800210f43b9877f0ef219bc3b58225060206e2321c6471cf2190c73f46478c963622236c6f91b0e11b231dc5710aee3862319cb8f1e0d17d62d2813081b7024c73a80db1cc90736000802f26b220b40e888711d2a3aa40e68f068b9f000433789cb13ce11245024485890a0002103c4211cc2081c73144f59cd2051c76d44479d16111c74f44e3949e138a247c4f5133a39e2246c001091a123c77e45b1ac2e581a2d0ce5b25da0a6a2bcc001087a2e7a2b2ca631c7d158e76e8e7f02de386a293ce731c2a05c477c44f9844e0c5227ac149028e399a065c8711182032a274c67d1cf1138e73c813d1c45138601e803b1c4d12e63c0866f0cea096458242e7800238d477a8efd05ce385a23ad6031c7d0d5eb158e3e84f713a471f426b8dee1dfc16c82578536396a062c0310096026c40380c504ae0ce493392c2818b012c01888070136031412bc00b0fb25834182880f062e1ddc3c18b331b71031627a80c4835703fc4ca40c5a76a5834360409b818a201c270804b00621c9c3ec809b01ce38acb54880f2c9655bc1358c7514a212e43db82c7109e06aa04dc8070e4e1d4440387d9018a548c270804b001600c439380e904ae3664b54880f282a026c1a984ed0a6e150c271823b058e248c31a80950f6e159413d835713ea363c93a86c508ea000a270c04b00621c9c27a84e105be1c9c00592670ea223ec34a82c529ba00da27ac07d0e4e1f640b381631d0a179c171831b0d2a366c3a844bd84d6553a234c1db086225ba1cac72b291e5ce2163c01700b6045a12bc0e909de5aa20f5c73f1c81067616f87f1072903160188807018a1a4c30c862f0b86149a062d65b08d2012c01888070d8203e412b83bf0c5e18c49eb8e99154a067465681eb058e0312234c04b0062095c36080f9100e0efc31884bd08d22a9225ed3e5010655ec0b1446999da32b420980c4877f059ca87927284af201c12b80f902d21fcc424425782d200c4025800b0d823a449da8e530722212404c87f104ad0c4634c8a06858f32b43218238852f0ea41df8ab684ab0c947a840d983b6287c35d8a20818b5dd46bc8f8a806306a43748031018a1be43c0804b097a24bc06c826d113202746a4801b0622583418c40d9818a12f44978031000210f437b86f90096095427c800d058e036427a8cc30c3602346a4829716e90366234808d01b23522234ccc30bbe2dbcbb18e58858f052c0068043000210f437b86f9058e0afc638846909ea1864661829701860232234c5432782330c23444f984aa010c3c08a570ac628ac18c8cc3029e152214bc62d1ad50956b06829480631ba402580310606201c06286f909f208a414b82550ac609b444c80e7078e0b241fb8d488ac7000421e86f709ea330c52b4255818a0a5c3b9918316de295c1368254852f0a5444c829689f300c406282d38dde0b4c3a643bb80be01742bc4031818a1dcc3c086710cea12f401884f9018a1bbc3a58d2d00da08ac40383bb0ac609b444c83c729760b222b1c001087a1bdc27a861e89f3031425e81250f0219d43b98671006203143b98807230613e41c394bb0ac513e61e3958907f50eee06286750ee6201c8c18671128a24bc27c826d113249941dd44f9800210f437b84f90b6233ac1c385a08b63000421e86f709f24bb427486071cfd1686a9883fa8ac72a949e0891889d3396c0ba8dc6897b293406242d3934a1d4211ec2dd24de0b4c1a540c583520314995823c892f1794639448baf121a943458cee86af16a4712965484f7002c93585930b1a17344d0827a85cf507c41f8bce84f7016c427423d900e0b9c062804b00160f1c16f944304f658341ab862f0c661edc47c823d012a595403480c313ea2a921abc807009603141e382df05ce510c24586e9010f1c9c1ab941b010d122e13d960d100e0b9c06283c7092e354c245449784f6201c173960d0096)))) (q (q (ReplayFast.packedGroup 6 0x214421192ed1a2a10845eb402f807a018c32d83bb008e010c31f80010cde14bc06c802f0a8a02a42e78959011a18342248a3c811b005c00a866f12f227e435d89f2805f036400683bb008e01140218001087a1dcc37781cd011a0c4c0e7802f009a299c2b894db137500be2488007000200bc7838e3b0d2a3bea06cc52f0776011c0228043001a19c47848eab1df221441884063807a0eec377874b00c502a60238043077614bc2e78959008a19c44e889cd019616bca6d4063807a0034000843d19e2073433786710252018c60d86130151018e020804714260034000843d19e20eec7808dff099a233c4e4403d807a196c03140a98ce219bc2b68cb5030632ea031c0db0dde00f43a581af001a000421e8cf101b202a478084cd0c9a192c07d862900c5036601e800d000210f467892ed0c4232ccb1b80d881b7036c01e41af807a04a600680db1e123bfc377866f0ce21d2c60d873b0f85036e377866f0ce22c3c42340cb8cde19c4af140a98cde19c460d804d0d9618342fb8ca6807b0034334803d0196151405486250536036c0068edd1cfe15940b985051bbd036e006856281530034334803d0196036cb0681af0a9614f42a28001087a1bbc3c0866f0ce219d431e92ed0c0202a4b63951b2bc201bc18a86d519221d34ae482bf013e06e42008cac81b70034334853d0a8a153406d800d0c420a6c73f84211db9036e006863d25da0366a8a8294819700f40068669092a1bdc33786730196081c22d95830ac9032e006866901b21dcc37787f50c56189431486710cde1b3c01e84950df2032c0b3919b258604a431d804d0d21036624a80fb01b658340d780d9040f19c433786cf001a5834094829b040e5b1c976403d801a19a43b986ef007a18a4312862b0fea50ac0658b932c1a093c0068669092a081c106827b0a8e4f4a065c00d0cd2032c127c54504ad032e0068669092a1bdc33786710ce61b3c065845b29f2083493d95c91cb618ec20f8d1b009a343c9f98d32841b19c433786cf001a246406e8128819700342d0403d81f60034334803d2c1a06bc06c80ca840f003433786710d9e04a4ae4809e81b30034000843d0dee19bc339845b0a6a560c976863c813f093c664860f1a7900f607d800d0cd218fc06d854d0a8a14f401e8053052900f607d80db0b621254242800d000200bc377874d05a623ac0f08205044e289c04f863d0536160c73f8f051c36024c01e409f801a4bb430095150419003606c809f0bda00320e6c043008e0eec29785cf12b219bc0e6808c81b3196404fc00d002a03641ad809f001a00c41ab85df2711036604f800d0776017c01880d92c1e0a5c15440d98776011c021866f0ce214bc97d8a0301b225620e6ca670d9628e204fc00d00be195432b8d2d011a01040218a5d0c4a4e2448c87ee811b14bc1dd8047008619bc3388a09146a290c0c18958801b0234006804a811b0cdc0e6808d001a53b41038781063a0c5a046c1cd001a081c3c0866f0cea012c04683152532596c1ab408d839a0bbcafe833701de081c00682e705de0554afe809f066e1254248800d0906081c0e682772b0613bc046861b1a9618c42a74337801a027c377874b0dd10bbe00681cd040e0a5a173c2290f021daca6e96cf23f2201a14bc7810cde19d40258dc525320c6a04fc1cd001a11bc03892790ce219bc0e6820708de01c40368125161e1b3c00682e7052e027c1d08356813f123402583570f0219bc33a9299062a0236337867525320afc558824d0df21e041cc92e72d220bb404f88070ee61bbc3fa9615066e0232173d65b08e907360e682e684e3191c74d82151d39073613881cd001a1bbc33786711c061b3a14bc00d2b06292466141cd801a1bbc0e6829685cf0034154c6ef052f1d343744271840e0034000843d0dee1e0430f965b009611d418b889f244d083637c87810791081e0068030839b19c43378109949a1b3a006c6570019036e3fd86710cde1b3c00084dd183618ca006c6550019032e000866f0ff620046648da7089234f2026c66f0ce2349c084400d8cb2013452496a70019023648c8c9c801b00341ab804d811a5834026409f89ea39a40498446809b0234ac1800d091a18fc000802f0ee61bbc3c087790cde19c433a876b000e138c026929901ce036c4b6831507861384103874b2b920834416811d02362fa4038801b049a027c0e684cb0b0610dc4ac8c1b10de032c1de8e8a840f163c038811c81b700340469583009a1bbc0aa80db0e9608a494882a92d21036e006808d2b06013407381552b4a0bb433784e3091a1dcc3bf86710d9e282c2d480e70cde19d494c80070df21e041cc8671040e113c1d0840b01b5081e33786752532001c37c8781073219c4b34969701b72464126890d193a111a026c6f90f020e64377866f0ce21d4402686cf2bfa225c1389265123219c433786cf14da2bfc14b8678811b0034046842308e90236006808d000e16c424687730dde1be43c0866f0ce219d42ef861d0996036c94c88fb06360934103874b05ce0bbc92c886f088e3a0c0b78e1e85cf08a4377874b0f0219bc33a92990ed6537494882a9a3f22052103c24d0f020c6c00385b1091a18fc000802f0df219bc33886750b1e1b3c6c6849f0e7224341778e3305ce111c29988e3040e20c206dc001087a1bbc33786710ea2) (q (ReplayFast.packedGroup 6 0x83205bd60d02360b4c1ef8401147659a412b941b01864c9c17f806918ed007e00080db01f617ac30e86210bbe188c2ee801f07be0aa200fc61d003e1dbc00583cb0236256c748401f8c3a17742ed85df003e02dca248290816f073c05c83371639007e30e85df0bd6007ca24827a803f18742ee85db0bbe17ac0e780b9066e1174a9b845f003e01b4737969d16e202dc20d81e0866f00043ee95431db21c043e08c891d2102e6000811b0d4e1f04aa1845d08be008c05c411b82360474011833681b703ec1ad83a903364ed430e842f0fb618842ed8623074234e463d8dbd1aba33ec1cf83d527ce2fcc870908d0016036a1d0c61d0c4618840cd83a087530d6c0cd87ff0c3a188431183a1900a33346818525021245921bec57f05110d6e07d8357276a17ac30e842f0c4220440cd83b90ff6232c1ad8cc718fa51cc08f83d312aa218c0c6435b833620443fd93e91abd0d5e40887fe866f01c422b431d91021abc54191f915450c4e1e390de805f1d8c0174311831242f2177cb972f890bae0cd83b921bd0b9e7fc8feb064a3ee207dc0fb04d7189430e40fb84d603ea16dc0f311fa50620dfccff1b2e2e9207dc1bf01f50a5e2d7857b021605b214ac3b9162906fe30e87db0bd6177c31185dd037e093e456821990021fec58a41bf80020a54169948f080208640df839d1a12095c0058a3b049e58341828ad4837f20043fd8c7f174a35840df8cfe84330db410c923d05b620340cd829685b732045d397791a010b4e1e38b2905a620043fd8c7f168e358467f871f10490b4e169819b229a203408442d39692320469f8dbf07a624fa14ac001052a523c154d6c524a61c4c39282a910021fec5d28cc91ac233fc6d983e109625304056846526390aa616983b9101a0aa2169cd0302122ea446280ad0336413cbbf8fe285532e9c69f8d011b7e332c6b18db528e602b425884651c16257214ac001259a0a5214bcccd021235046d5844922bd07865a48d3f1a0236fc6658da903c24f6a14ac27b05231fec4008b47174a33241be8d6084f70a441dc827a8523340c6668b4b02122ea4258819b1cf639dc39186ec84f720345a48ba71a7e34046df93db250652aa01ec23f007909de63f83a9168d09c63fd87f884d7188430e425f8fd60862127c401049e09760658a3a84af59a4a0d932704e9093e20080ab147635ac4fb422183361a0210cc3c5041b10040559106840f2b9c2ba8abc83c312c44ae88d508d5073e37a88fd2e5507366b6923d167506e61ec87a6836f205c6bf41299b66310c0fc8ba481b304a406c41af824242320c1d3270002038414840b78ef605b2052c0a52d2e01ac05b4147868a5bc4200412f93ee59a451d41298ff62c443fe8b14824b08840de40b7acd2028c05282a7003a02da084cdbf2dae350207dc61d0c4a205206dc00106860ffa06ccb1910222c4a065c1312bb204ca054cdfd1761027e520825c81275e5c097408d89be36b2031c25f036d013629c89a2807b1f74175402f8f5e2d12006c0cf1199001e35e880e800300040d48006800300bc003800d000210f4031402f800e1974006802f000e1bdc04f829b25da18942ac932d01f6197c31d8d350fee326a017c007001a000421e803d1e12013401780638cbe33c2026c65d000d00be006802f1bbe01340068063000d01360068f05000e000470d85750196133c32f8efe807b0034000843d011a0134678803c811b19c433786cf000e199c2558d2c807b0034000802f1bbe013477f84cf001a00bc003803d00c7497472d403d801a377c78280070002386c1358575028605e401e404d8cbe001a01ec6710cde18fc3398c951926326464d878b0e0e1fa44ae8921007a118434587190cf900f60068f05000e000477c842d0896160c2988850805f0034003932d1cb5001e0068671005e001c0228047077600f473f840d1442182c525403d800e0b1c003805b00be00bc00685cd01b218ec274864513e1001e0068001087a018c678803d094e00bcb078001011a02a4741803d001a10f40318cf1094e132c049802f0dee19c43398e050b9a15dc09a815d02a20134733800728ce08643698e3d0a4d0236031800d000210f4017831301b6560c04640db801a000421e806319e200f42538093005e1e042e6815d01b60c5c04a92ed0c02322a06dc03d00c600bc04980db012a00342e18001087a33c435b83130dde1bdc97685f30c5a22643a688f481b702a40068960815300f43378671161e0422031c02f012602a4337867108d2182403140a9812600f401785c32ca6515c57c8e8301523c042a8862d0c0d02a600084cd0c920b6a049c00d007a00bca2b8af91e1219c43378469001a068c73f408d801a00c453140638c0a032a01ec00d005e19c4337803d0c8611a201ec03d001a1a4201ec00d005e000421e866f0ce219cc367803d099633c42a19467024a26940f0847b0c86123c13881db086234846698063085a1b4c2328093089639e2031cef70f963b1a01ec00d005e00f44d2864303b6119c0068f050f963b3a01ec00d005e56a4233802f001a56a416d86710cde19cc73f8f051dfe024c0a3803d0d16127c96b858308de5934755864713d500f60068001005e076c21884cf1bbe1dcc3bf803d1a0e16a42118e5a807b00bc0ed8431001a3494000866f1a3e39fc2678ddf0f16) (ReplayFast.packedGroup 6 0x4a51427b8002548a13bc00110f109ae000951684bf00041a9425d80024baa106c00124e907360009244837f00042cf418d800249aa0c0c00124a504be000921282530004380411b80021e12043c43d1079007e043811b0252007c30a8629276a04bc68e8af51a8e066c87485af1afd04be00f81290236021c9da86290c56185412e818d00021e4430a83b90fb217ac0c087b923f204bc3938d9d23060acc71583cd193e31bc446820d037e263c11b88b128ba239c14b8ce6825f203409741818302073407d8c9e84bb0ee456b8c5519a2066c90290df16fa20441e383df1a3104be5c68c67025e0a2210cc5ad15e507366118c5a810f046c094801f0c2a021c57a8d1d0c52351c0cd8d7f0b5e06dc6bd9267185e5c741af976e810f04a400f86150432046c00f8615010e06364068af2810f007c094811b0c5218ac30a85eb031a17c40c0808707ee4ad459a93030f3e0e741068001048a0fdc39a87910fa217ac2ae825d11e623bc41193150fd21e3c36d86dd0dc25e44be3850309ca07345ed425da96a27ec6ba4181901a30b2043c0010bd6185431585f10c5206343ec83570e4e0a346ce80870d6e38ac0c0820d901a35120c0c0010fb204840c081bf015a08342d78d750f6a550c0cd879d2aea3eba106cfbf2c1a383a0dfc80d171906366828cd1182e066c09083d9031a2df41fb94c7297506361ec87b302420ee4967886910ce219444888a3104652aca56878f16622f2c2c08d16830327ec949925e823704a400f86150bd6046c0c0818d15c22adca30890f25fa0c720c6cae10c5618a456993931212245c10c8aef15c22a8c3d98b150f1a16bc1af97ad0f9e1adc1464181823604a400f86150bd6060410c8c9d0f7218ac8fc818d0f225184413895f025a1fa440691830dc62b4455a83cd135906365558dd514ed06060c0811b0252007c64e80010c2a059c3ec85eb0c5218ac0c681bf26f611c4484890f0dc61c1447392fd041a1c9c6ce8e2b03860a5c55091f715690836559939d1ba22baa0dfcacb1552374454b418d95562a643ab86ae8303000408d81290fb2007c30a85eb0c5618a41068beb26f6242c413892112be4c540df818d0e6a0fdca5d82452c8e06043e1828d1b3a1d1413541bf8bd6046c106937b104e257c40887c32a86203414a878f160106360c6828d0d6e06fc92f880d161108364068ade837f29e454d86ab15d106360c6881115d506364088a7f273a193c58341818e0a5014404836f283229ba08dc129003e185426585eb0302046c12e800102ce0c7c3ec863f0c5647e40df820d1212243c478886d03365b9c87390e921c2063c0c68493102e1f2c05380cf023e437429996f711c62b9c42a833f151e136ca748c5919b210645c0425d8252007c0c0811b0c2a08661fa964705ca0fd43dc862923f25294981927117be36840fe411b8bd6185408d8167033643a4314862b0ad20834487886d04ba53542d78c42823700042f586150fb218fc3158629041a0864485890f096a21b412f873507ee52ec12296472606046c14688bd04d726a4b28411b8336091408d87151bae53542818c3c84bf066c12f95e5171253545b0425f99c25354332425d9a22535460f4181800204a43ec801f0c2a132c31f825f02ce06043dc83b90336439c86f90e9078e124c126812d0e721c9c6ce91831c564d2c7a78a3126490606314861504be059c2f5825d2afe243c43692fd2bca04b4175880d078e0eac0c08b5e84bf097c3dc83f5230604b212fc6290bd60974abf890f10da097caf2880d1022343c5c387ff0d1e0f7c59b425f8bd655fc487886d121624841ab828d0d6e497c0cd95e5101a53545af978518750976315825d101a337a12ed5bf121e21b40cd880d29aa304a10cccff19c2336496c866483231194a3441818cee2dac5b392d916c904be38288c28253007c30a8191025237740c0412983220604097801f043218542f583e1033604a40b390e10c4e100410688151002243c1d58c7f25fa2ca49e3412987c2200469e86270abe06fc67f83db04f215543d48128841b55fca308cd883231fec0c0c12f003e18542f581811b0635043138b191a06066c9c9890f10c221b445d81912bca2fe45d4820d276a0db486f881507560f1a106c00100162c643138d032bca2ea43ee82df0b3e08341f994491afa591c4a092cd1029083658c819b1b7e311c1af83d9031e029c9c6881511fa0eac6ce8b4b05660ed42154181803e04bc30a8d810ff22c3431395932e521a3c487886d0f8620346808b492bca0eac5d3412f803e185409787fb1bba08643fd863d096e17ac586880100020a246b0819b05d22e9496683df02ce09dc189412f8002185431e85eb025e04246c18b190302066c10690e91cfa20540b3849727061ca495c8a1d11f63952097cd81161a095c097890f104e4bf44af87030f862034000872916920eac95c8ba71102320212bc7890f2234fa0c0cd831aca2c645fc88c529d20ec442d8180841b359458c8c4703360786adf81cfa87e5352097d7292b7e344a08dc7ff162103ee1f294e681b71f243f440cb8dea1d2a00fc26b003d02e66d984651ac102deb34825c803f093c06d80fb003e4ed430e87db0c42188c2ee80b701720f7c20080ab13ee04bc065825f0002002c16e8305088a0c5a05cc0010fb62ca41e38e91072a))) (q (ReplayFast.packedGroup 6 0x138c37f96910b3e0c5411182c90a925594220874a8087010c00a87d90e4e26041ab800b0fe2107a021c727246e52cc8c1877526060b7cbab94a70fb20224a0c956f2ad60b7c246801509c65b7422a969108fe0c5c52c832a80830e1412596dd013a59b40988a3b008215145524041802a59b4194940f003e2a9200cc7d90c6a354c9c1846905d60dbc1258019070a0274981848c80331f6417582490126571c24f8727073e4e0c00c87b508ba123200cc2df00161f6421b859f09c5005600a80190fde260a00ac015003217ca00ac015003229743018a54802f035c36083871249005641586250c5218ac2aa8015002e05942e185f10082010c023865713ea17fc3054047802a005c0b28041008620ac56c8015002e05942e180190082173c0cd85c71f86204427f89da808b11948c34019808a177400c4045813620ac00c86250c5218ac022897f12f625dc4be85ff1b9e261a022c047002a005c31281650c5618a4415801900b6016402e81a50b86066c406804503ea1a642b1405d808e005400b862502ca016c02c8607034a48a41e3811712a5011e312862b0c5220ac00c835301a2011c4b9897f12f625dc4b889ed12f9011e02c805b034a005400b81650086066c02285ef008e06bc4d94047802a005c0b280450b860104232899b0bb63f0a00cc0190135011602290d88033005c00a8041008600644e3855502c6262c2e18a3b28f20f1c30383fb0802011c31482068033016c02c81a5008a010400c898b2712066c31189e30c42189450a8a690f561e6c38f89a707de05b200cc98b00b60164020804300ba017c00c82c713fa035c5738b1b021e5b144d84207942a18ac2e3416da6a626f200cc0430082195c32a8ad90336170c02c801500320104021805f058e27f4573810f13625b149148fc302da13fc10389e3106e115a04dc05900b60694021809a8c1b1c9c094460b8b8e2852303c23b057e1cac9d245c78b8e278a301c8050ff6294a300d63f175e17dc4b340d187ee03422f8c5f1140117ce40d867a8be3285c23289d68b9f28244088a1486a71ee41fa85ce81a303441a945ef936e26640f38a068bdb13fc0c290ca8ac7158c52345dd8ff617722f5c80d03911776530880d14d1176e0568d5a8a071cac28145cf85ca4e2a173c0ad07da0b9a2e3c4651495011e02380450e4a45da2e1c0470082010c57e45b1820a180c0b145ad8ff62c922d4ccc91ac217bc6bf45a187720e8c63f459f8d8e5baa1acc35f06b207822cec80d166d163e07480a08aff002c427811a8af708ec15f86cd29f24c322a1c74715f5147e11b851e83c32fd496381e117ba189495b41e1a58e07845ec80910c522fda0f0c57f03c22efc40983a503b6163c45a88272ab612d42bd42538ac20b5c1f285430fc2094a2c7c1e1177e5c34b828b4f23f22eda0f0cbf5258e07842bfc09117ed07860f0862517b90786546819b17ea17fc408828924ce18a45db81e117b115ee3158bc88aaf22142ab4579967e30642e343d194fe0f44559456d8746066cbcf88af29a90a46148859d288d05262498149105d145e28b92388233006c08c447d893e19fc354847c8ad3143c04244e18e1e13822b2cc2707b22bb22b1c9df141e4fcc50d455d93ea0e1cb4344b7880623f4155445d896e1ca49c182d308ba55ba0faca1713b225fc4cd81f51221155602d80590349007e00f8668897b05649fa40e781ce12f22a8cad1127a2b222a7cb09127a2b6a2a3c6170c0e27d22a1c7b317310a4614893308a731584a2e84b5120e223211ac4b5046914d632c84e682670a4409945338352031228fc7af0a3d14be1d2937b08e2243c37192fd23ed149e41c83968a4b328c4068ca08a3f119433687d70ac212d449d94bf2a7a236466a86de8a132c0c2848411082644b2284cb032a05141e6f287fb174620245d34503a6c20aaa27aca2b059113be10f967c89d30f3ca4844e78caa1252272c00b2a39138eb6e89272d220c52270c3b708e1137e1ef833127564c3a26dcd1918ca0a2449e8c2a8867203464c400f8f220b541d387e9001e255437584328833264c465421984322b5a185c4190ebe0c2a267caa7152a24f456144b99eb2061c79b44958cae007a248cab7162a2b8449e8aa2854b4f2c152829e80e7038c9ea4001800201ca19cc0010671013e000804e891f000492d411180020442246c0011ca907b600081ec8137000404d40c580020312242c0010a0d120e0008a8888f700044b2447580024f8a237c0010f310d0e00083428533000414c446d80023692235c0011ae1098e000826288d3000428f445d800231d222dc0011b31113e0008d688893000495e44478002363a21ec001217110c60009674885700043d1442380025ce2210c00118d5107e0008cc0853f000414f440d8002274a205c001139d0f6e0008996860b000418243d58002139a1d9c0010765021600080848793000447c43c3800222720f2c00103c90156000805487770004b544251800209421d8c0010d450ea60008904874300044c4439f80024ae21cac0012e210dbe00092cc86b7000489a4357800222f21a9c0012f210cfe0008956866f0004b7c43318002523a18ec00125890c4e000952e85d7000442542e980021a9a169c0012c950aa600085088133000404c429780020cc214ac0012abd0a460009524851b) (q (ReplayFast.packedGroup 6 0x21617680d7029a427c01d815b224605646468135207a3d7c00180291cba0844042911f01aa05243e585d680f309a417e82bd2db9000e085808f021e000a01cc0df2bd5008e11694308007000c18f810b011e5afc06b4003811e042c64680d70362000caf5909f064a43cc7eb80b5063e4e5c08681a50352056c8918023108a197c0574023864a43cc0648039016a0c7c0158855120225340d3820a8007023c0858c8d0282035c0bc910f03623f5c03c80c9007202d418f802b00da01ac07580ed026e43ec88f863f041202c4879800304fa533c43f8583108a008c4189123090e166c88d40b18216023c0bc910f03620c7c104911f02823f5c0648039016a00ac0578845108620c4522820f1042121c892909f2246446c2cd85a2815f447c7eb8079019202bc0588279223607ec20180250a55083e0a080c9007202d418f802b10aa20c4522894d090e082e15d9124826f023c0858136836306c4047810b222a035c0ac81a5011e035c075841321f506c6047810b222a035c64681b101d6103c87d41b18216023c06b8c8d064657ac84f40b583623f5c06480b48363042c047810f81ae037c18f810d034a48fc0a68c8d213e0c9419190f3222a0a844f040b58216023c06b8137016a197489140b58216023c18f81370c7e3f5c03c803901ae043c1058023213e197c88f80b500ae43ea011c10b011e035c0869397028600ac0a684f702561cbcb368c8d0046447c87d82150f9a06c47049125107615d488c8457254e132ca4a90ee84170f6488a41378352035a087c583063e0484a67909e816b042c0478fd7007203540bc910f01ae00ac075966d247e06a409a814d02b6323431f909f19d2448c24987cb021e074409080b4821f082c10890f321de0a4c1349794816b00e401580b5263622a4087836280af023c0858fd7023e33a424980d500ae43cc1078137066a1094646413780ae43cc047810b0e820acc06b8179221e06a431f80d50a4203d409b802b273a08243a9930b08a20aee88d85830b45083e047810b01ae05e488781a90c7e043409b802b00760c7c090820903a21f2ca188c8c8413035c10a820f191a14a48774057811e042c06480d7026e1094646827d041200ac01d81a9247e18fc076865d223e448c3a0849300ae0aec4728097098101ee03d8d2a810b143c32f92cb0109096e182800b0ece0cec10f869b0bea096c010954a89ef535c035923e85c70b8c18a41b1828600ac24981b089cf089c344884d254d10fe21f887a802708a425080ef0025138eb57817102fa452223ac211224e085410591310d4244a217fc77705fe11d21cfd0e102de40d20d1c1a31d310a2e174844707fd00be145812108ca00ba013c56b004d0c4e399839e81e70c4c07944d78a6e1ca4388938286d315143438d9c801f17dc007432fadba59b2196c369065e0cb440c862518d90da663f832f865a18942f5432d865a13dc271856123f20cbc6028ab70bfa174c487886d06d10cbe406832d89ce138c2c191f90e6a300c63f8c6718a21ecc2fd85612f8a242445188f1156a04842c5846109ae1ed498186b5079a078c197832d0eb2106c5eb44e789c6139c63f8c672772243c4368ab523f20da460144e79032139a27bc80d18d1139e406862b18d9138e27184e718fe206463644e789c618a463144e38bd618a46f044c396d620345b6425f84ce097a255c7390831127e1ba80ab2e9912563b3851a891b445497490e0890702644ca4005866a001223bc21b1b750a36172828d06a206d402d446986ca0764002445d8f7e111a219c433193507be9b081ef11711156393818080871cac16f800b0b7a09143ee8181057e1b34a8094150086016ca7c811b159a0aaa229c09f0ea110de37a80e304b9005600a85b0883f00542bf401f802a007a1f7c0150a690b6e00a82da87b7005424a43a1802a139a01ec0150079090600a824083df00540f74353802a16ca121c01504850cfe00a8548865700546424329802a31c2163c015197d092600a83da8457005447b4223802a11da103c01511a507d600a891c835f0054453416d802a1a72079c01501e5058e00a83a0824b00542294113802a2612068c015067d027e00a8974813700544274093802a329203ac015117d017e00a894680bb00544a1405b802a250202cc015126d010e00a84c2804f00540134041802a01d200cc01900821514018404180320f0439394a70fb21d443a5822b008203ac164852307ee52ec17593030b720abca1881250561010616f800b0fb2010c0c6804300320f0402c87270ea2010400c4059802a1c9c3a584ab0ea208ac3ec8251294e59cc02c93030caa1b5427b84fb0d1258dc19940598e4e1d2c255875107ee5b742e44043802a0b7c00f8e990ca6010c005840d0c31010e00a8019003e1c9c3a880418782529c3ec8d5306de04a424183b10081006600a82df00161c9c3ec801900b2010a00cc0150e4e0b7c00587d9003201663db840d0792250c2b3804786ae059200cc0150e4e36749c1874d0ea212a43ec801923064c0ca5992370eea21cc5e180472c9a296423b8e5880330b7c00587d900321fc408d4047802a12a416f8317062a089c22085490daa48f44d0811303ae009c22d83570496348a00cc0150e4e3674a5389470031010e00a82df2eae1c9ca5380432a165b141cc809f2dba) (ReplayFast.packedGroup 6 0x1f7400582df0236017c020404785763dba020c041000a002c00c87dd05be046c023804f075e0312027c7270a7a460c9d6865f009e11440c0824b0b1e1a4a023c3ef0c2d01063ee800b05be046c00c800510fa0c5407e843908a203bc02080470cbe05aa023c697022d0106bab81371ad61c9c315853f0a763a64023874d044e33dc02081530a8d011e1c887f4800b0b7c00580050792159c3db805d0e4e10343ee804680870b7c005818100b6074c39b9198800b002c0028075008611a41ad809f035e14fc31c404380ea0b7c0a58399000a1f7402182952a0209d40ec80e9067e5452021c07505be052c1cc9273000a1bcc058887d01f2010c20140b1ab5e0dc203ac075011b15344034075800a0b7c0d7815500ea0c542729691045a5bba03ac1af02aa0b7c0a58399000a2f0c939840311fa0b7c005808d13720aac03a825b2d2202c20d7c2df000a002c3ee87bf06b6102c04f80410a7618e20aac7dd029649cc47e812882970b7c37a8005100e027c12d95ad05be096c37a8315044e1d32077c2df01de096c2914005800a01a40ae814b02aa0564714880707b61b020a5c005048a0b7c11f887d062a054c0d9816a800b01a403882df00161f749398399035e052c0da840303621efc1ad800510fa0a344d58505052a09d444d9216836b0b7c038806902960aa40d7840324e5052e16f839924e65b340a5887c835f0b7c1cc806f0fba16f427281af036a1cac5e182ab10ea0a541ab87ed0bce18e495192b2836b1cac95d96c900e61d2415541af8b7a0b7c1cc927300161f7414981b5244a226c3dd81df0132010a0aec4a705be06bc18b815d0636089404f800b0fba06342e541af82ae06bc16f8157040e086c45c822d09f1086e0ab84a704360b44231421b84360b7c939942700d6055c10384a7080606c40b542d18c521732154c1b11c9d086e16f821b02ae081c253872b048a16f4bab82ab283a01cc29e85cc8437087c10d8314840f081c12dc229135d06ce077954e83630d941b38040834b053c12d417986521d4201bc159029a3d0401b841b1e8500de0bc82d102b205347a08f3702a601bc1548037078e0e1c0d2410586320e2c08281b0806f3d041268269006e3cec18c8b7b0b12084416e8105002a06c4041924d24fe3c347a28f3d050206cc9908321103d0aa60ac814d1e820b440ad82a91e950b460bc8159029a3d040a98f1d1e6e01a403782ed05e20bcc7a18f3b04d20b241688eb3170655c450c872b056216e419b94d882f305340bc8f3e834b10447a2417982b205342128f4081bf06a41f780de823b04743fd880d089a2e9a08ec11d10022e940568cfe823b2ea40568d0281bf59b41b981a5272e043404980df023a05e4076881526c21d4c5f195630836109426083cb04e61d443928441093610da268cf131fea05ec7d04179835205e41f78f751e4e32347c4817d1c0e2c8c2098f8282f303b440a8be30b6a558c27b817920da134421b4179991a05e40bd8e0723222c8c20991b289ef46ec0bd9068825b083c6c08d8281bf06a431586290c4a19741f781a501da037c9cb810d01260dccb36811d09ee059c95194af150a14ac286850f2c7e0bf4096450fa18246e48dd8ffd237a13fc2c296628a1b059c300829b13de0374a2d83d91c3a0e1c13a8b1f1c0d13de27b8c8d294a0ae4b1f8967026217fc88f90fb00ae448a260c4c12339127e055849f157113de1e287eb0165015e7af903d00ae427a1b9c10d06e513beb74845689c7189420044c19eee05ec82d44999f4a3c540bd9002891701ac277448782ce188c2dc40b18d1a02c2237c54f122111463ec860c887b0fbc0624091812224c221bc5ad1b1510be8e290c70316400a01dc03b175510ae8869109212600347e54427a38615cc83743b1876215c41cf43b1a192401c0c29152873f5e7486743639e2e3d140c28f688677184c3088432864f02ccb46880e86470f1c00c83ca85ff4564853858522a90bf69b98d0b0c790b8e891857520790b86312804a857b194c3348e9885773d340c28f1b17863d7a032c19500ca27d2154c7cb03c10a7e32f804a84bb002c14b8ad48493030c394825c841f1fec6ee420b873e441a104c4e31c4107ee5d986c0836305a421e40e18a3a03820d3c76f05fd05261f08a7282830fbcb2d41378dfa10da095c6ff0915049e3ba855a821f1f546e640e181c210aa085c47b197103d619380f520ae0c9481240f586460c8480f401b8cc6006a06ad41708dd02ce595910e81630b8408b8021124e0b8a057c12b0262159c08083c8810b0ec4bb640038006397413d400380062de40018693010a0c0c882842721d5021600188e10d260bec04286690061021667e800280f3144414f8437055101460ab940e8037462c33190d1064a46ca001c0d701be069406b81a9026a035c0a6909f207a3d7c00180f5010a049c42c890302b6448c0ac8c8d02f2443c02880790035021606b815b2246053484f80710b061614506911a80f301bc10a821121f601e487740518c7e01442dd401b826a035c0a6909f207a3d7c00180f5024e215c042863f0076056c8918159191a01bc0bc910f005211443e6962f092612248929119223e446ca5b93ab0a1a02cc90c8499085e0f149e5801d00361cc4124408581ae0564646903d1ebe05e4887806f010a43bc03c842521f5))))) (q (q (q (ReplayFast.packedGroup 6 0x66426f8355039e0f2c10f81e906ce027a0c6c629006a311c3df8143049e066c310812d00260fbc0c681a5039e07a432f85450a96153421b81b10bfa24c4875972502cd07a639583df0cd22d2c57186811b3a33320e7c72b0b8216fc32d81b786561d420c6c6290c4e093c310818d025906966df872b0332059c1b681a5036e0b741a88293054249b45f641b786da0f145fc836121fd069693783c5220d066617283f3069d06366818ba91b2e17e46a040358c4e18a468181431b7e093c0cd8621025a0fbc18f83d906be0dec0a7818d006a066432f83df023a100ca668ff88333007c8a2854501db17f421b40358c4e19742c685930cb6165486e803505d203b20c6c143063e18a412783d906f6053c6df835f033618840968b4b076a1a04666818d0cba437489e942b227506360a18545029e0fbc334818d0796037c87f8153032f13ac703418d8c520b7c0c6941d24ba1c2a0c6c5450c520fbc310818d055e1714075884124d9063609681b70bf2597ca1591b2829f1f741f7836b2d82002c16f923f031a007c002854506060f0475881fa828718a440a408f978616e43344013ac1a004a039cbc30005004e00986290c4204b2009c0730286004a039c3ef0c4e004ca7c85a500e628bc3108ac7011e165c2c1863f003e14840a790eb2246446c81e819703321224015843f223215d42168833089655e425993690e1213620a7c629049d01ce00980730287053491540738bf217fc31085970c52007c14d8d410a8a1372009c62107de0a0c06b816703f6004c0e7403f9bf605c40ba8f30802718841f7828301ae4a8c07f808b02ce07ec19c86270b2e007c03986bf0d8250ac0b485a5028a00fc2d386290b06053c0d282871bf20fac244828100262f9420a82751ede07a40a180c90409004e250801308ae0a9c3418506840b18fc4198205013e1062143c5ff0bf20a1c06e428387de188432f8283051a5b7c00583050df63972146c283029a59b431483ef191a074c212938e85070534310828302cd04f609e85b726722a42143c3e11a810836a84800b04190a0e19c80de84eb3a0482885570729096e1ac8b4c84a71cac1d585451b3a4df427982c32cd505aea7c82aa81db4f549eb95ef01da05aa026c7292706013426b407980f20a92125c25d0e1508d64438a9307c2301a116d6dd0a110446a7a81108293052424f41cf882237ba0cfc58306262c542d4819f039d089e1d683e7046e17fc9e1408d811a428c7ed818b227908960748cb30cd1088e17191188437337c6678c4d127a303a107caa90aa22a5a103c7b909b507664e196e5236d03f607e81e922be15cc82441d3ab2606da0e2c20f1b0106de69e88011a8103ce05c80f2836b2acc49e8adc83671ebc6e141af9a164fda0cec939116e556a0c9d3e5000505762ff93dd2b7d05569f28fdf070e3f720a5c3e7026f11940569008822f4e5c08686d68173204405c411391e6162a073c7b30fa2094c3ef80e68173205c53287390dd2205409b862923f21cd46b0811718861ecc0a58cff02aa4ad41fb82450c4a1ed408980b91b66158425a858b0a8223ca0aacc430ada31fa0a5c739102a18ac37441378e721ba440a81370c5633fa09bc7390dd2205409b86291ac104de5328ba5015a0f7439c93b3102a1ba42c18137022e052c0aa889310d6064a0aac0ad056a0a0c23080b903c61ed45e3414b815a0f740e288de826f29945d283dd0e2e1ce49d98583102a18ac3dc8cff015a04dc459890b02961cb405c8db30f5e055446d88df123e20a434f828703c631fca5283f505ca49c20aac0ad0e2e140415a873b111e247c92f414b8e7220543158cff294e189463f8235022504de056889111ba0ad4141846113ba02e208bc81716c5044e39c8deb036d03f60f485710aee413a079c289101a0df2077cc450ff6310a076cb230a11039e16b83e50ac21b9caad8561279101bea57806f253902c60c48fc6811b2ef40c2831080eb0b7c385406d85a65a32031c59108b9017e30486050865010e55980ad189d01062ff957e800b00140218041191e0b7c002875300161f7402f8317031a5a7a02fc157031a1722020c04105be096c00587dd00be58dc1cc818d1966148a02fc0050087007c062404185be0c5c12d800500160104393975724ce017c1b88e6f2dba1604021874b246a1b5202fc2df062e096cb6296dd06e1010616f831b00820e6412280e712a5010616f831b062e096c002800b00be5064939957b2dba0b24031806d2a860dc44d581132c8a010202fc0050fba0e4402f801f057a177c31c82eb2d4d017e02f82df00161f740c6405f85be0c5c12d800b0fba017c24b82972ce5017e0028041803e201a002c2df000a010402f874701de0e64000804e80bf017c0208075117249cc0b588070a9a152c0d888fd0e9901d602f816b008200140ae82df09521d0c03a8307100e15342a281b1283a0f6c02780f32a5a1b0203ac05f02d612a402082df063602340fa405f81da48fc464887c80bb1f749d580e306de0922027c6370a7a18f2020c0410fe201043dc8019009e0b6c16f87b50eea0014939880b0dfe03bc11188b90c4a18c465e9489087601ac50884e4809f010402e804f01f21fc41df404f8082013c3f89418809f017402780191a5e5a9c360405d833a0102027c0410f720b7c464870a8083) (ReplayFast.packedGroup 6 0x13405287b90f6a1ddc315821d002202bc06d80458172011206dc39b047e1bd4197926c815f01343dc801107de1ed410e877707365e9c11f862b037e18943db8767015e036c40696412d6e03748c540db81b62a82057ca3b015e554411640458512203401ad39d16222e8467d802f1b5d00463db87b925861ddc026862b043a06fc3da8011287602e4052877508420daca0c96cf006a203414480190c4a0fbc91f81cb00c232b4540403586d65064b678e6f08fe4b0ca1d9641008a48fc01a84291fbe44a48aa827d1739080e6218db3162a2e940178cfe802301343dc80a5043a1edc961822107de18943bb862b037e1ed4b2392a30406120409b880d00222a8410f8af2802320340268625043a18ac3dc81e907b200420f4cb5f185a01d46094011901a01341f78625014a006c0908011217a00641ac4137ac82011409b81e91885011658596b7008a2b4a09bc23116c230f409b8c1484630d7c17c422181720a249ce880d06be590417c8b10843f17fc00d421d809a18ac3da87770e6a0914a218625043a020c9ea965100d6591c251421d809a1894b2382450e6a1ed444a82b1043a128a06dca6f01b62a020f4cdb3162a4b045d2419f901a30ca0c0d0b3061e55448c487cb22f9013674c81810dd202943dc87b50f6e204c40c8c431b662d1c0f48d7f033e2e942c3871b19fe223402692ab0b51067e3bb819e83d320643da88131b661ee462180a50eee18c467f8aa5005e2e940cfc0312ead06063bb8181006250820c0ce990dd202943dc87b507ee2a944098819188636cc5d2802f19fe0c740cf40a58f6e07a405289bf1a99029605287b70fb206041fb81c509be087a0c0c7f10301081666d81e7181d060605287b90f6e08140c0821f8b3a2ce20c0c62b0f721edc3bb87d9047e5064a10839b06d602a40e28727030218941f7808b236603e42648d9d04a23872102c20507ba0f645ab420594f20f5c54d41bf837e4f941cd41f3984a33741738b84814b1ee43da87b7014a07140f980190a4a081410d88831ab220346ab41f38f721edc0f98205984e203461441f38f6e1ee412681f3076a02a41ec820484372e244068b86840b1ee41b583cb0fe246aa0f9caef101a2bb2052c1f30f7209341fb80a50f6e14943bb94432eae5a9c0188625012e081457782211a8d0816309880d0aca3e420f9c7772eae1edc1268323038907a63db88131032358203cc7db0e560cc411d82bf07be137c26284c727560aac03c83ff03e6009a017c1e70e3a00ba0eecc4b101a31220dec003037a035a0e7cd6b01ad072686b88ff21a9071605c8289101a375a0dfc245283506f6b0689f4836f31ec16b8c4083630ffc1b78402804f1f6c013841e82db178c0b641a7834e06c48ec857320f106c62ba857120f9069e6cf91de8277203c24186c0814343148e0818b200102763ed846b0662028203fc09d04da01fc6a440798ee201e409d41998c4a18440cc84e9033218ac0d38c6718a20cb462483ab09c22c9a0d3c7270fb20fdc59a82452606137c1ce81a715e6339c6ba8b3d13f64ffc9ed41a7914a5ca45978b43121612d42a041998c521f646a2819918c20fdc59a84df073a229459b41998c520c7c1ba862b0a5e086a07dc0fb075a0724312862b185a304c2fb93c30dc611c207dc80d0ff6311407d8b16832707840c98199127a20345dc419983c220345e0419383c220345e9410fa6c201fc42f40db81b62bcc12786251549036e06d8ad1154a18ac12740db849e2a941188b150e1e0edc3148aed0f6617fc2b08723021e1d543b080da831b133c219414f88de2a7a082c1051c81050e2ae8cac820b05d46e4409182d23972020cf9d02e23f0a01dc7dd29f2030c9f2941b0d26035c03481a7073500d694381ac8027050c01d8035002618a431383ef0c4204b413885ff032602440ca8dd90082243c436811d031e0f34313803b07de00d43108629028604b42ff8193201e004c048810508223ff2082d00f15c6104c7fa40758bfe365a02bc057223d01ce9e594cd0cd100ee0a180730cba197c01a80130c52189c1f786210b0618fc1ef818d033200ec0a7816729b213ac9cb810d020a16f4b5f807501be0ee40ee8765026a400c8e891b123a645d46d880cf0f96124c10881d080eb16f4395807502a606da082c167021a4e5c12294d907be1caca1583cb25a60ac41958ae302a6553408281bd2a86249a0a7c3ef0c4e01cc3108629006a19740c681990cbe0f7c0098e5d04e233a432891231fae447c0d883cb078e0e0c0059449037e053c88d910509fe1f2c3fd8d0083630ee488741998b72000a0c6c5ff025901ce01a80130c52189c1f78621028607142ff809129f2000c03981692546023c04183df0b1a165402a841f07961b02048c1c50bfe09c465689f52856059c0029687077a02420acc00313e900d6314824f0c4204b4313819b006a0f844008cff031a056462187ad1a76157c69e418d900233fc25a83e1023a2e940c7879b10ca1d6c48341598f7e00d440086290286093c1f0819b0c4204b400983ef0e5606341ef8b47076a1a0466482531b3a5564252832b05861704334815902a606640b383c71c9a06960e680b2831b197c2a281cb21d6456c1f98166806b18a40a1824f03361884096801307de00d462387bf031a0f341e983dd19062ea43ee82e50b7a)) (q (ReplayFast.packedGroup 6 0x13457a80dd06be5f140d98a2512122c2c2308917281a5d4a019c009079a18a45778ab70066189457a85610c56013425a806f046608dc53883ab150500ce019862b009900ce0198ac480df2bd40378ab680672a94312862915de12c455b8af50ac201d48fc8033154501d63148aef15ea158400483cd156e2a0c11b806f993a4c22030c3f5001101365f58ad2808b3a3c86f404388e21b8cbe48cf4806b0f1c17483ca805f0b742e28ad50b8a1112008c011005e076c5768d61006a2e1c315862519be01d46a24035805e076c00483cd1ac2006c1fc8c61184e0b5ca4386251a8900be4098d60802300446b1401b87ee0022008c7fb1ac1002600d8a2d002247e40798009005e152c9cb801e8013006c01a82c10c5647e45168011005e1f6426f832b008601141f78629009a197c2a2858f00124b0c0e740098c5618a4981801b0e6a47e43128a2d002208b410c814f0386083c2488009031a1c34117404d803628b4008802f0fb2137c01a832b05860fbc312801f02a6059c1e38b290349011600d8735260600741238e7080870fbc3ec94f908da023c00f8153078e2ca40594035803647e4981862b196e00d407180bf0cbe0074123967f0a1100be00d91f9260600bc31494470cba16ac51680110c4a18ac1168219029e070c10784910bfe06ca017c02f0c561f640218183191d010e00d862b29f2196c32e83ef006a4f5c195815701ad00d600d87350ea100be00d91f901724e741448629288e196c32e8a2d00220fbc312862b06fa06d46598207005e32b42fb8c5701ce3432017c0bf27aa32ac2fd807b0c99006e98186290c5602e401787b92306189400d8b1119f635745d08daf1af612d40c888d92556556a00dc01b006a00bc31287b92606591c172806f17bd00d69db801b805e1ee48c183ef0172529400d82312229006e3158629260602e401796790f72460c31283ef006a529400d87130fb2010c32f85ff18ca2bc45c58ce5009a0f9c05685170da2403c8059007099a32a2021c045008631945788b8b19ca0f9cbd140438086018453f91150163368c7eb406180c2078c0588b0715d6110c56740b187ce4452021c4c31222010c62789e518bd01163ef87e70fc60114368804d0162130c4888ab30086313c62f8a3b08ca1ebc08f866a81631f440588a7f160e2b3c57582370cda12d412988351516049c22340b19476047c0588b9b16ee2e1423284b50f5e1584109911106ee1762058c0b107ce10a4870404d98ca350c5788b8b19ca052c6b94045808a28ec08f804d0ec61d843ae80cb18ca350c5c58ce51ae632a411b84650db2044a065c5fb16e607741858c86809b01346328b8b19ca35cc654823707ce0de43368dd2809b17ec5b981dd190e32ec28f8524808b2bc42fd8ac0806b00bc3dc83ef0c561f64a7c93e5299a036c02a80d6805f4c0c314862b005e01140e2402f805e006c284862b0c524c0c3129183002200d401783ef003655441168073279606bc3a940378bfe302201ac181006900be00d865f1a15006e98186290c561f6400d81d5009a06740dd872707de1894b79939708fe533c91082b3006e086c017880d18c2309c0658d56806f25449109327026e2034b36815302ce07a42d080f519d2441c090825102f600da0ddc62900360674a679303244201343159327017211cc02c822103e5067607586290fb21ee48c1893508e6087421880591b25013600d81d5037606743dc91830099075605791832d6106ee1388a82833b4c0c314862b030306044068b0915da2ad40dd8ad083032adc5518aef16161744569403594f229f45418a7b14ea2a042ff8dce803700d431283ef0e4e59e405c801b260618a4315824d030206745ab8b5516ba2d645b08b5f1b9e4fcc2fd86b72ab22d4a0cec0b9003609341ec862b0c5200d4393967907de1894993821f045906069109327056600bc0ce823707ce07540c080ad28ba403c44687e72f6d06061f3818119b6081414287e7231506061f380e70242339c67181e70301075615981d5044e30420eac3e7046e02b4a2e900f111a1f9c8fd84d4833b24440ce8bff18022ff46018dcf0bf64fcc4c88bfa833b0fb40f391291fd60614056818118a100be0ce8911180a314c0178c62833b08dc1f3819d1852305429c8c2e833b06746ac838119c106761f38203024206040f381d5033a35da126c0350e4e59e405c801b09220934138c80d1501093601a87272cf202e400d82b3260620345848aa101962ad20ddc80d0ba22a8201ac0b90c564c9c01a939d0376093451d804c84a70e9c3c982d50a3d093605c86250036059a118c23107ba0f42118cbe7098506ee312801b02ce18a46b583ef003624d4b1c8277078a203a01ac0b900364c0c314862b063e06ec1d08625006a087e9618d6b091900d6159831f006a087c993822d82ce28ea10fc7d1063e06ec5598a7f15e22c1c5678237050a12d43f2892a81970e94142401ba60618a431580af230618941f79647126a0b2ca0c80cb00364e72065c0af260618a417294a5295e2f7a00dc935063e00d491081311aaa006c2ff80cb15e101be314841d0f724c0c037829c843b002c3b78473178a4b9c1a640db80e653341ed40b1a1ee02c486d40cb9a862e2c672802f1ae500d601a8d5c815f1fc400840a5a6c20b34065404d81720a244068b108023) (q (ReplayFast.packedGroup 6 0xf140b480330fd6068c8a480ab03ce056c00341b9810e059c2f385df02ba028c1e281690c461fac0d5956703da064c0f086688357059c2ef816900663a4410481ab04f6052c55f8199aaae42920c9c7eb01460f140438033110a03e40f697d1055a05243b4415d8146002402540a3810e059c17080b9010e05a40ae81670bce01f420081b703ce04bc47d80a300d601a4120823c831b10041ff8345022505760438167078a3a440add5e1010d053e0ba8f43030a3c5208cc0411fad02c60588032810f0f1404340bf82ea12e2043c0bf0fd600cc0a7815b1cd60fbc74c808712a6221467e8045229615a408c82fa810f02fc0a783ef010e18620adc14f07de068a0a7c0bf0fd600cc349880f03d6221413d8044822308cc0ee40fb8172067a05fc3c5035202fc00487f30fb21fac00983ef0cbe197431f96df272e037c034814d02a602cc716827b001e0fe408382a901f5041e88580b3021e0eec26583d502520c24930842a817f06a43f583ef0cbe041c06f806902a602cc05c8271017e06e2083c7eb0802052488340fba1ea1d0488540a98c72004c31e40878fb609ec01987eb008a221440783ef0346437a021c5e70c4a010a03ac80f01ae097c088406f839a021c0b1818d020d006605c80188087079c20040338086204440980331d31010e03a824e801f58fc5d780b905720afc0d9800f015e01bc0e4825b079a02a44b381370c56056c0a78bad00860d64406819f181502a615f8625026d003e15d80b9057e2ebcb1f83750326003c4b3862f015220344098bb5001205741e6819901f50afeb1f87fb17750aee0c983591839044eb818112811f023c0894087810e044a01ec03d0225016602c81128087010c08940338066044a052c0a502250ad62bd8112856714cc08941b18362044a155c455022501e603c811283330664089409d813a044a087c10f02250aa639c96b0822f1ce408b42a58e42044a150c641022507be0f78112853b11440894295896e044a002c00502250a3621e8112809f013c089405d80ba044a0bcc179022509261248112810b0214089428985fa044a143d74502250a161b481128507114c08940198032044a140c543022509f6204811284ef137c08942758a06044a138c3df022509a6341811284c7342c0894257891e044a120c241022504ae0958112818b03140894253890a044a128d361022508061008112849b0eac08942438486044a11ec46b022508de131811284672f8c0894231a61a044a117c44f022508b6224811284571ce4be7422987c6044a113c22b02250886b778112843f23f4089421d8d9a044a10cc8d10225084e3a68112841f367408942078752044a102c6b30225080ebd8811282c7058c08941f9aed6044a0f9c36f022507c63d8811283d35d9c08941e78662044a04fc09f0225078e175811283c30a5408941ddaac6044a0edd543022507569cd8112839b4dcc08941c9a306044a0e2d3530225070e9878112837749b408941b9839a044a0dbc72b022506d6394811283671c9c08941af8e4a044a0d2c2bf0225067e2a28112833b14f408941918a9a044a0c6c2c50225061e2a5811283071d4408941818ea6044a0aec6230c420ae412d862517762eb46f1819b0f35056e31480a9029e58fc5eb87c50f2607820a7c3b92c7d017e02f846682974714863842f030e16e48a7414787ea0b9444541378a661ba2093c229091502d60bd80b4807f00fc6fc407f913201fa091c0090061047e0a383fe82271f0c089400f801e0e9c16a86e30dc20dfc45b91f48227047c0098112823f1f4c6ca4113822631044c98dbd11d23654030800918f60fe43158ba116222d0467d4113932636f418f86e90c5633ec6ae939d1622044c3128d7a822700241e681210ac212d408983f703e22e82089c561024231ec0db9451114206e4144410781fe041c3be834b092a52e207ac7a10f56004206cc6932bc2001a02dc04d100e1ba48c180af0f7203d2026c415001203641e983e107ba0f6406d81c1023e2ea40898009102a01343ee8009102a137c2de83cb153a07e46db82450e5604b4a6c812306de5564175805b0d6e039c22e93f31ac9048e004812d0d0210da08fc7dd001220544068ba709be51242de8a9d0796047c09694d90246004422e805b06dd048e387800904ae057208fc04d1029044e6418ba92892311a07ac0f51032204c63f83cf188503d60ed819f101a0f3c636405980b207bc98640f3847a11dc6f440e79bb2258c68140e394764ed465640e181c2060a06ec1c909e2134c2668f4881b300cc06c40db87d2320c4008c7e80e3054c0ad807107de115c065c30903a502fe0b48e4c811f0cbc0024087abda4dcc29e805919f2007a03dc4df102900f6134803c809b048c1b74033849e00cc406807b049e00cc40683b9010e2c04383862b009a11c456f4087849e1c9c043874b0d6e00cc40686290022550c584862b009a17fc1774087811e093c019880d0c5200441dc85210a8a14f43a48ac3009a17ec22c8bd72f8a2c043c3890b010e1a32047c24f00662034393862900220ee46ce8ac3011e14f402680bf15e617ecbe2845912162c04490889b0e9a1ac458440bf8c4a093a047cd0b049d01ee3128af280eb00cc05c8b1080df02bc95a4033954a18a45778ae1162a1e942d7878d0066499c31586251546) (ReplayFast.packedGroup 6 0x40608380c100d600040198629001203d4a1592c3000a2c7c08041078182000400d832f0cbe098a01bc265006e3032060c629001203d40d987d9010e002c1f7862b0fe204cc08481670cbe008c32e863f07f603049cb82711652044c075966d16ea054c08341139652059c87f842521e9008e571802303010426043800b0266059c081865b010e002c099803301821a4c407827b07f6055c02282071651040e01981590cd206440cf83bb0396035c3498e430f960c0c039406b8c56006c0d980c3264e01ac03482828203003c1b58e9281eb189415940e1a06e445c2b99118819b0dac0078cae819309cc67540ad81c202b201cc039021a0534b3694cf2852100c0108101020609140898001073207fc3dd803480c70544005806305220d2421840c1878e09c41fd40ada75608ca04ec8070172067203fc14d2cda1ae4aaa81030a6202e411982d9051101be29085ed2719017611c839e809b200c5f7402994762494923808d027232b41b1804d005205d428592391fbe01245bf915908ea0ec4064931a809b023409c8aaf195a0d8c014892502ea11d47ef804922b20bfc06481d0809712740b4811a800300040dc823f006601bc02583ef0026003c1b58051272e071c06f80eb299e054c02e804d00fe02e400d862b053a495c06080f5013a03342c2821b002202b4b3040f59ffa3e8c0be8fc916463fda066d06b237a440c0be8b23235d0306860902102fa424459190ba813b44048dc9067164605f48d6407f809a01440dc829f0002100c05c827080f70f5401e404d83720004007836b00de014406f815300960fbc11f807b07260e7403f804d1c6101ee0dc804b00121f740288001001e0dac03780eb01be054c1f7805d006601ec05c81c7044e04740e98ffd1f4615cc7fd406f80a206e406f8069035204349cb8001047e0fbc009829f00ba01bc05c827104660a74144840306a5017605c805c80df004c1f781b900020dac0078033047e1f7405c827104a608cc14e828902c201bc21b81d3023a183c7fe406f87de00043ee862502be22ac03780b900f6060410082850d120334092406f8bce189400080b9036101460dc800106d6003c019823f0fba012c1f7801300a201cc0379145018202341c38e9302fe05f47b28af700fa141408a86250bce01a420180b90139030613d95e10af901ce0198caf04f637ca037c3ef2bc200cc3ee8def1be209ec0468af7070e05bc3644051910a4b0c6f8403da5ba22ac31e4001800200f40a380a880831db42f4400180de0fcc01e8033028e039c08e83cd00020654020871f0326188407a8598808300040dc80df0326071c019814700de00f41f9811d299a1964310815303a607ac7d58fa90c220422000c19307de01bc1f9803d0066051c08e819301720f3400080730c420a1c10c81f9018201442e48151026a01041c3809e826b050c7f280cf82de3eaa04fc033013e05c40bb8794813f3a340aa4073800201bc1f9803d0066051c08e819301720f340dc843700e6559c0fd95150c420892039c0330c4201cc0608fd70082221402881571d0e027c7504073806607ec442977f019d000603783f3007a00cc0a3811d032602e400f8073033e10dc0008fd70c1e074a067c0651f85000611f838700023644140403d847e00f405c822e807b02e401e407181da04b201ec23f0fba0ecc11685130332064c0ce81b5272e05e40a68aaf03c607541dd8153026a06ec32e81b92dbe065425f84af07de18fc27e806f079a051c019829b0f2e2f94096843703a617540ec8bd1121e30fc436818f019e4d1c108803d070e106c038403d807a43ba0ccc23f0fba064c0ce81e3036a0fbc03783cd0372075400f83bb19fa07ea0c9c147100d01be0c98279047e55141ce82e50736051c01981b9100e01bc07381bf023a06640268279100e004c0cd41eb91ae2034462419b8066039c08e82e5037e066c7ef96df272e04340e385311ff20bdc806834b2ada07dc3e590091b6a1194008419b833600ca0ccc3f107de004c80780f50f3605c4af08fa68327051c3ee819900f6064a037c1470fba01ec40380b905ca08fc1cd81b900de08bcb234199828e2ab40a387dd00f5051e01981b9047e02e40d982ab028e0fd403081a90002022c07f8141150a57bc0cc8095195906e62c083c103724e5c08681a903ba197c05c82a483bb2b8cb36815310f906e61e080b90009068e27e811c80bb1f74124805d04e1066614e87dd07664ea20c9c7fb1bb505764968b23284603e400582971bd1018e0058063052104be01994f91d0a28ea051c769014334dc0cc4087814606a4050808702ce138c04380a3090e0284b6f83c50fd6037c0ae858902ce197c31283ff025e064c1a380b904e9064e32f814d06a20a8c05c818282bb0a3c2c481670c4a02e411e8070825f00541a080890172044a050c08701461d941e287eb01be00360e3814d035218fc9cb858902ce00cc2ef865f0026188c24380a108f2052c02d8fff238646fc861842709fe1614006861319c1028e0438167078a028c09787eb02ba064caf081aa8327188c2f0415b82ee05f45f7412f810e04bc0da81b727ca057405183c500661fac0a481ab110a1da2097c15b0372021c0b3815d01460f1401987eb0346064c8a48e91015601f409780e90305056e0dc808702ce179c2ef815d0146)))) (q (q (ReplayFast.packedGroup 6 0x2e400a892527ae017401d401582c255bc0f9801501e502260b485e5008600a41e58a1d00f20fbc004810d09d60164143822b022e0b3a014c0790c4617941f7800900d601841728169008600cc2de9577005213ac19780b9023a09441c9825d163e1262014c62300d616f4172957700f2057c1f7800900c200cc00f963b023a00a404f813480d701ac03cc00924ba030a035c08700860f1c0b381e500d6188c2ef86250bca0b74594808902d200cc18b825d06ce0cf40a581ab2cda547c153865d0292109c0e940438122025c000808702ce0794021806b883a583456a404380d6025c05580010012059c2ef8087014e05a4048801f017258dc03c804300520822035c097017201aa055c807014f025c04887b92eb202260448086812f025c029c053026d025e04b8091014e08fc29340a78122025c0a48401220e0e8c06d409781725124043823b0122069410e81b7012e0ad40b583f9068e02a40b687db03cd025e05381b7012208740d29449010e08ec019809704625bc419a802f195e011420b89fe814f024410e9449014e025ca7c40a7834a1a14053409781760bec1384091826e02e4048806b0002059c07a808700f2052420081e50b1200cc0048623003e4f9499b96372ce2038c55f938d01cd01ae000816701ea021c03c840103ca2dec0d4810d272e01fc00480890f7a07f41a5923f15c60394035409181720004019803100260fbc00c809100fe197c1388401029202840518e510c46025a051c11d299a3f32050c00319d1024605c803100320fbc00980010066024405081bd02b2000c058826d04ce35ac0c6848c814300cc000801907de021c04b862300f210040a4848d21c2583409780be812f02a4096823701d9024600c87db01220414054826d039902260b481670bca111a035c25124120a9202ec1b70305016e0d4803e808f00b4594403f81720a32016c1e707f900a601983cd0d825854050815b1959009e9618d66802b19a4b4f818080132f0c32d865f07de004c0198169001200a4a1583870c4a17942f380870b120bb400596ad008e009c01f802d00b601f407492330029016e14c8c34807f18fc05c819f030e02ac22b803f0d7e05146188489030a161482880fd027900b61c380872856188c0b4805b002a0224016402786864b0a00ac38716f61624043942b004e005407b831880b70c0471b826f2d0100b60ae8aaf027e18fc01f814501a600b424480b9033e095c19d82b70f8e085c70886c308ca33fa023c00900520e1c04380471d0a0c34a1585e702d202e40f080c8808f0e440f640298cbe0fbc01480cb0d8100a605c960d00662f0c32f83ef003206440cf819d018210dc073805b2d0e011c0b980291fc9016e309805b029e3d9c7ee809703460874035405b82fe05dc78880298346087458f8005165100260198bc30cb6197c1f7802900b6002410486c11b2213b4063819e80b7197c5e180290066583405196c708360232014c03300262f0c32d865f07de18fc02d960d248e023402e87cb019e104401440cfad020004742405b80b6032e07d8d9080b70e7432f83ef00b63caa063c4ab01fa0c240bb8189019d030e1f796370cd103067428001095901460438019015201440008b1e80a3004c0ce8289010e0e1c006805111f6050406c400d8182003404380c305ca12f40d480c1001a021c06182e50eca0fbc0078001032d030e04393eb28420cba006c0c101d659b415781dd00190306075923f055e06a4060887d062e2b540b38625071d03060d483ef010e03ac157923f05ea000405c84eb255a0cbc0e2800f1c0d02ae1129514814f06dc0d2811f038501be053806f0af1019e31086231966030a02cc0b9006b009432c865d0cbe189402c939700ce074c01a843680cf504cb4282d880b3054c2ac966d046500d60708223099a15c42bb9082804b179492e86230b72197432f86590c4218943ed80ab000204349cb80cb004a039c21b81d30c1e00d458f8c78806b03bc16f805900cd00963ed86230c4a188432f865d0cb21794055810d272e032c00085e7265a14c492e85b90066030401a83cb0ece01dc22b845f004a076c0f987c12c860cbc18f82f7247e0c04063932d0c4214c492e86230b72196432f819500661894073843703a60474307856f202a3fb42688fe900ce10d424981a080ef074c0d3843701ba183c0c5807717a1032e000925d247211e423f80cb004a076c50e885d03be50c419940ab8cb2154c2f2925d0c4616e432f86590066188431287db03a6039c21b80db272e021c307847901de0f4c0334059a72e00cc18b805915c607bc1c980aa81df0a2c3bb80c10495033651589c10301032e1e58b1f01950306675838704e21002035cb4b10022d1a02ac27700020ffa029c0b90031006e0e0880101dd006631480f503661f6400c80610f7247e41f7801b00a600643ec81b301ea18a403087b907de006c106808680a7197c0298ae30511014e04382dd1bd20c5c4da81828037021c0b3801b0cd206440cf81030776073a00dc0870016196c02a80d702764c4c0c14019806600241e6862901ea06cc3ec80c1003602bc000806b07de041c08081092dba04c4066801905d2001402981fb0786040a084c101020e030405783ef0002042437288ed006a203a084c1b3041e040408380c107de01ac01980f51a9d) (q (ReplayFast.packedGroup 6 0x1f7405c8007002e0024009801d0042057c04c80a90f8206d428a8519010a096490b8204803b000c04182df01720594045862303e606fa00bc033000e005c19c802680370044000801510fa000c1998ceb00360e341ce87dd0172001c44c92652a5a12b4b408e1315ca08c426581e300d200cc9b68cad165a06b42bc804d179a2afc009840f042a00ac0aa80491bee01bc296401b800637bc93284ad00d2000c003803326da023200ac00706d6003c1e58b1f1c190046043800b000602e4003816907fe08d40b3801304123cac2f285e7078e012c23d81af0f81000e09b80030172005400c8011003606dc0d28271049a0a8403a84370fb620742fe812c8037007409b800301720054b62801907de006a00ac003003a5b1405c813700320054003801307de197c01994cf04e2101469880a10146394484a862303c600da00ec0030002021a00dc011000e34c41fe848c8007007400a801f078e3524016801d078e014c00a8d49003e004405c8007026e197c1f780230072087c2018c8d0036000c1498029006205ec8168325203500c612a8f36805300cc0088f5f016a40f2001c0b90076083c001401f802202e402080530172007c758819f100d007e403803f003a0f1c3ee80151a9202e40038013043e013c211401d802a00a4a358011003a254c0d48b29003d007600a80b9003a5a34040829d000e00a4a358b29036208d4883401d8022203c1d0801c805302e40438015072e00a40168011101e001c1d087dd043e09ac30f402d8fba02e400380e5043e0352014c01112a62c7c0d4801f87de02ca00ac6ff0dea1bf400880b9000e00a400f802d002a00040f380871a62006407a975d021600c47178619080e02ca018c0b9003200c200ac02d0dea02e409b801501d606ea00ac011002a0f2c1e38389048a13d401686f5017206ea00ac02d008600a40088015008a02ca00ac015163d01162da802c80870394a0b402d805a1bd437e80b90086116c0874043802202e4020c28d01ad00b6014801f0dfe1bf405c80070002079c6988019018900a609b80b9000e006401693190172006401486ff0dea1bf4008800707fa011c123828f05420c9a016c6ff0dfa02e40038001005900a6003838507fa08ec1e3401f8022007c01481a9041500a600f8123100d007e37a801101720fbc2468043021a06ec07582610a460f1a008c01107de016c008c01f0b8a004200fc0110172001c00f801900661b9400980290082499451d80450fba087c2018245133e013e00c807a808b001c37280330022007c0209265147602e400c83fe808302e40198019000e00041ff82351476394413d4029802600cc05c8019000e067c0c8804f1d6202dc25d80010486101200fc0b90189004605c801103d2001c3728029003e054c52d8bf12a56044200fc033003e0562014c0b900320a1c054401f81720d7407a80948023004402f8011000e1b9401981a902b1004600386e501720044001801f0de206ec0144003802602e400c8033000e056405080030cbe06041288035015209f42d18294803f004c05c80070dca00cc00f865f0cba00d401b81cb213a001c37280410f964242020c0b9000e008a00fc0110026001c372803301721a4c022803700ae007c724818703220144039830303ea08840204051800e014409087cb1816184c62140578172196c1e182330bd1014600985252f56184c6884011802602e400c80070dca00cc52d869302b209fc0228df3003604841af8010808b42340ba8f36806f001c01b81210a4a17f43098d468087441c88a817d206900f603e80870b12026c22282c6805f13ec22b84ef2e8602a2014c1051cb9007602d880e802b202c5944007826e02e400383ef002a197c014801d02a659b42e28019046609a401a81cd015100a602183cb010e037c2de82e5073202e403480a4803b001c00a865f021a0fbc021803d005200eca68968d01ca007491f802f1bd21f7403681df2d2a1a244f48180807702e400c823304d2016403840298086001c00a803d0052197c32e83ef0066000c891803b00ae43ea01ec2dd15c60cbc43b831680770fbc00a80b90032197c9cb810d0026010ca6880e5012600f491f820309ce37a2014c015002601fa00ac00707de010c019801501ae203c93283cb078e04643ee8061289200ec014811d016202742468063003d00ee00383ef00660564014c00700860fbc00a880f078e512403080d724ca04640148032802b001c1f78013008600cc6b58015078e2ca4349926500890056003803307de004c6b5815900c2512401d93c1003e019c00a403b80760184003803307de004c6b58159008602e400a899f1872067c1e1801e802b02e400a80a88077001ca24806100660fbc0098d6b02b201947e18029817204743118015845201c2003c0b900d6018400a80a907de00240b48051000e0e341d9804300260054a6c806b00c202a400483ef00a2001c1c6803b073a00a40da82292546017432e8183272e05a401980eb055e1e5c03b405d806601c40a1400785ca010c2de83932a1e094407c832f000d0146021806b00c20054054838707e6014404781cc807705a407f8162805306d4951816924ca54b447d8ac7274e078c0f88213072204ac23e8660802b01e4311806b02be179c1f780130012010c0198029079633ac044801f2c76) (ReplayFast.packedGroup 3 0x5c003800300220004275801307962c7c007c00f07de381a009c01100024e5c08681a901e202e40c0801b002e000c16f831900260964142802529b1004e00b801b00220b7c18c800b002602e40d4801901e2094400381d703b607343e080d10c79004e00981a88037001cb5f4017a4ba000a008c0b90022005c00c81a8802f000c008925d0022000c05c8007276a06a4086939702ce162432f9431007a00bc012401180a6002605c80c507de000c00880090185004600880030172001c000801500365b0425686c119d60e3400b93d5010602f40ce81272ce60af200dc0110036000c000801510fa0e3467583330016))) (q (ReplayFast.packedGroup 2 0x2e40d4801908061f7402a400d8022000c0058b1f09d606a43b2801b070e001c007400b83520044001801700360004006887d071a03c405c82df019a0c6400980eb09ea002c275801d050e00d200ec0b9036e004400087dd000e591c0ef81db256204a405682b0801b004c00183cb163e0032009c1a90036) (q (ReplayFast.packedGroup 1 0x2400c80f52bc218640008014800b001c0048011015e001c00180b9000a0e1c0e440078022000c00583870036001c006925d10f9001e008800b000e) (ReplayFast.packedGroup 0 0x172000c0088007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36823 : (runProg 6 (evenMask 217) (s36823,get4 s36823 0) p36823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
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
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h13 h14 h32 h64 h78 h79 h96 h106 h111 h118 h124 h126
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36823 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u32 Z3271 32) 64),Z6995,(R u1 Z5 1)⟩,⟨Z968,Z4592,Z968,Z968⟩,⟨(R (R Z1603 u79 79) u96 96),Z5423,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2359,Z6102,Z2359,Z2359⟩⟩,⟨⟨(R u65 Z208 65),Z3527,Z7154,(R u65 Z208 65)⟩,⟨Z1146,(R (R Z4934 u79 79) u124 124),Z1146,Z1146⟩,⟨Z1817,(R Z5585 u124 124),Z1817,Z1817⟩,⟨Z2582,Z6336,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z427 65),Z3730,(R Z7346 u13 13),(R u65 Z427 65)⟩,⟨Z1325,(R (R Z5044 u79 79) u124 124),Z1325,Z1325⟩,⟨(R Z2002 u47 47),(R Z5751 u124 124),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R u117 Z2752 117) u118 118),Z6666,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R u14 (R Z675 u13 13) 14),(R Z4106 u79 79),Z7584,(R u14 (R Z675 u13 13) 14)⟩,⟨(R Z1473 u13 13),(R (R Z5275 u106 106) u126 126),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2162,(R Z5836 u124 124),Z2162,Z2162⟩,⟨(R u121 Z2943 121),Z6829,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3327,Z7042,(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z4656,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z5472 u106 106),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u111 Z2428 111),(R Z6170 u13 13),(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨Z277,Z3574,Z7190,Z277⟩,⟨Z1172,(R (R Z4963 u79 79) u124 124),Z1172,Z1172⟩,⟨(R u68 Z1857 68),(R Z5677 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2645,Z6414,Z2645,Z2645⟩⟩,⟨⟨Z512,Z3789,(R Z7386 u13 13),Z512⟩,⟨Z1346,Z5095,Z1346,Z1346⟩,⟨Z2030,(R Z5769 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2821 53),Z6733,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R Z4245 u126 126),Z7656,(R u32 (R u14 Z772 14) 32)⟩,⟨(R u32 Z1502 32),(R Z5308 u126 126),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2228 111),(R Z5855 u126 126),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3000 57),Z6889,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3380,Z7070,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),Z4692,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1715,(R Z5504 u126 126),Z1715,Z1715⟩,⟨Z2465,(R Z6236 u13 13),Z2465,Z2465⟩⟩,⟨⟨Z330,Z3633,Z7244,Z330⟩,⟨Z1215,(R Z4998 u79 79),Z1215,Z1215⟩,⟨(R u117 Z1911 117),Z5701,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2677,Z6494,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z560 4),Z3840,Z7438,(R u4 Z560 4)⟩,⟨Z1378,(R Z5176 u126 126),Z1378,Z1378⟩,⟨Z2067,(R (R Z5788 u106 106) u126 126),Z2067,Z2067⟩,⟨(R u64 Z2879 64),Z6753,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z864,(R Z4382 u106 106),Z7735,Z864⟩,⟨Z1531,(R Z5338 u126 126),Z1531,Z1531⟩,⟨Z2275,Z5954,Z2275,Z2275⟩,⟨(R Z3050 u124 124),Z6913,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3458,Z7116,(R u68 Z164 68)⟩,⟨Z1104,(R Z4728 u124 124),Z1104,Z1104⟩,⟨Z1765,(R Z5556 u124 124),Z1765,Z1765⟩,⟨Z2491,Z6294,Z2491,Z2491⟩⟩,⟨⟨(R u68 Z366 68),Z3690,(R Z7298 u13 13),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5019 u79 79) u106 106) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1952,(R Z5723 u126 126),Z1952,Z1952⟩,⟨(R u53 Z2724 53),Z6570,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z645,Z3879,Z7464,Z645⟩,⟨(R u32 Z1407 32),(R Z5220 u126 126),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u57 Z2095 57),(R (R Z5814 u124 124) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),(R Z6777 u13 13),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z914,(R Z4546 u126 126),Z7804,Z914⟩,⟨(R u32 Z1563 32),(R Z5401 u126 126),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2328,Z6022,Z2328,Z2328⟩,⟨(R u64 Z3171 64),Z6940,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u64 Z3275 64),Z7002,(R u1 Z17 1)⟩,⟨(R u4 Z976 4),Z4608,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u32 Z1608 32),Z5446,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u14 Z2363 14),Z6122,(R u14 Z2363 14),(R u14 Z2363 14)⟩⟩,⟨⟨(R u65 Z218 65),Z3534,Z7163,(R u65 Z218 65)⟩,⟨Z1154,(R Z4945 u79 79),Z1154,Z1154⟩,⟨(R u4 Z1827 4),(R Z5660 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2602,Z6358,Z2602,Z2602⟩⟩,⟨⟨Z436,Z3737,(R Z7355 u13 13),Z436⟩,⟨Z1329,(R (R Z5048 u79 79) u124 124),Z1329,Z1329⟩,⟨Z2007,(R Z5755 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2759 53),Z6694,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z713,(R (R Z4114 u79 79) u126 126),Z7600,Z713⟩,⟨Z1478,(R Z5283 u126 126),Z1478,Z1478⟩,⟨(R Z2212 u47 47),(R Z5840 u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2947 57),Z6835,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3339,Z7049,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4666 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5479 u126 126),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u111 Z2433 111),Z6186,(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨Z289,Z3585,Z7196,Z289⟩,⟨Z1177,(R Z4968 u79 79),Z1177,Z1177⟩,⟨(R u68 Z1863 68),Z5683,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2649,Z6430,Z2649,Z2649⟩⟩,⟨⟨Z518,Z3801,Z7414,Z518⟩,⟨Z1363,(R Z5113 u126 126),Z1363,Z1363⟩,⟨Z2051,(R Z5775 u106 106),Z2051,Z2051⟩,⟨(R u117 Z2835 117),Z6738,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4252,Z7683,(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u14 Z1508 14),(R Z5312 u126 126),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2239,(R Z5861 u124 124),Z2239,Z2239⟩,⟨(R u57 Z3010 57),Z6896,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3412,Z7074,(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),(R Z4702 u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1729,(R Z5529 u124 124),Z1729,Z1729⟩,⟨Z2469,(R Z6250 u13 13),Z2469,Z2469⟩⟩,⟨⟨(R u4 Z335 4),Z3644,Z7257,(R u4 Z335 4)⟩,⟨(R Z1229 u96 96),(R (R Z5002 u79 79) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1919,(R (R Z5705 u124 124) u126 126),Z1919,Z1919⟩,⟨Z2698,Z6510,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z566 4),Z3859,Z7444,(R u4 Z566 4)⟩,⟨Z1386,(R Z5191 u124 124),Z1386,Z1386⟩,⟨Z2072,Z5798,Z2072,Z2072⟩,⟨Z2904,Z6758,Z2904,Z2904⟩⟩,⟨⟨Z882,Z4472,Z7744,Z882⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5370 u124 124),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5968 u13 13),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u64 Z3070 64),(R Z6921 u13 13),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3464,Z7122,(R u68 Z168 68)⟩,⟨Z1113,(R Z4732 u126 126),Z1113,Z1113⟩,⟨Z1788,(R Z5564 u126 126),Z1788,Z1788⟩,⟨(R Z2506 u128 128),Z6310,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),Z3712,(R Z7302 u13 13),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R Z5024 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1959,(R Z5730 u126 126),Z1959,Z1959⟩,⟨(R u53 Z2732 53),Z6594,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3883,Z7477,(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1441 u96 96),Z5231,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u121 Z2126 121),(R Z5820 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),Z6784,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z938,(R Z4558 u106 106),Z7833,Z938⟩,⟨Z1568,Z5407,Z1568,Z1568⟩,⟨Z2346,Z6042,Z2346,Z2346⟩,⟨Z3183,Z6955,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u32 Z3279 32) 64),Z7012,(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R Z4613 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5456,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u14 Z2367 14),Z6134,(R u14 Z2367 14),(R u14 Z2367 14)⟩⟩,⟨⟨(R u14 Z236 14),Z3540,(R Z7177 u13 13),(R u14 Z236 14)⟩,⟨Z1158,(R Z4951 u79 79),Z1158,Z1158⟩,⟨(R u4 Z1834 4),(R Z5665 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2609 u118 118),Z6374,(R Z2609 u118 118),(R Z2609 u118 118)⟩⟩,⟨⟨Z464,Z3756,(R Z7363 u13 13),Z464⟩,⟨Z1334,(R (R Z5052 u79 79) u126 126),Z1334,Z1334⟩,⟨Z2013,(R (R Z5759 u106 106) u126 126),Z2013,Z2013⟩,⟨(R u53 Z2763 53),Z6716,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z730 u47 47),Z4174,Z7639,(R Z730 u47 47)⟩,⟨Z1487,Z5294,Z1487,Z1487⟩,⟨Z2219,(R Z5845 u126 126),Z2219,Z2219⟩,⟨(R u57 Z2952 57),Z6852,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3353,(R Z7057 u13 13),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),Z4676,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u65 Z1692 65),(R Z5491 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2441 111),Z6202,(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨Z303,Z3593,Z7217,Z303⟩,⟨Z1181,(R Z4972 u79 79),Z1181,Z1181⟩,⟨(R u53 Z1874 53),(R Z5691 u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2661,Z6454,Z2661,Z2661⟩⟩,⟨⟨(R Z544 u79 79),Z3808,Z7425,(R Z544 u79 79)⟩,⟨Z1368,(R Z5149 u106 106),Z1368,Z1368⟩,⟨Z2055,(R Z5779 u106 106),Z2055,Z2055⟩,⟨(R u117 Z2845 117),Z6743,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z811,(R Z4308 u126 126),Z7693,Z811⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5318,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2248,Z5865,Z2248,Z2248⟩,⟨(R u57 Z3014 57),Z6904,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3422,Z7078,(R u4 Z154 4)⟩,⟨Z1082,(R Z4714 u126 126),Z1082,Z1082⟩,⟨Z1738,(R Z5539 u124 124),Z1738,Z1738⟩,⟨(R u64 Z2473 64),(R Z6260 u13 13),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u4 Z345 4),Z3671,Z7261,(R u4 Z345 4)⟩,⟨(R Z1234 u96 96),(R (R Z5009 u79 79) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1939,(R Z5709 u106 106),Z1939,Z1939⟩,⟨(R Z2714 u124 124),Z6526,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z581 68),Z3866,Z7451,(R u68 Z581 68)⟩,⟨Z1391,Z5208,Z1391,Z1391⟩,⟨Z2078,(R Z5804 u124 124),Z2078,Z2078⟩,⟨(R (R Z2909 u118 118) u128 128),(R Z6766 u13 13),(R (R Z2909 u118 118) u128 128),(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨Z890,(R Z4504 u124 124),Z7755,Z890⟩,⟨(R u32 Z1555 32),(R (R Z5379 u106 106) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2316 u47 47),Z5982,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6925 u13 13),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3489,Z7129,(R u68 Z172 68)⟩,⟨(R Z1124 u118 118),(R (R Z4919 u79 79) u126 126),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1802,(R Z5575 u126 126),Z1802,Z1802⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6318,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z384,Z3719,(R Z7323 u13 13),Z384⟩,⟨Z1300,(R Z5032 u79 79),Z1300,Z1300⟩,⟨Z1968,Z5739,Z1968,Z1968⟩,⟨(R u117 Z2743 117),Z6614,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4056 u79 79),Z7501,(R u14 Z665 14)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5251,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2147,(R Z5826 u126 126),Z2147,Z2147⟩,⟨(R u121 Z2935 121),Z6791,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z948,(R Z4564 u106 106),Z948,Z948⟩,⟨Z1573,(R Z5412 u124 124),Z1573,Z1573⟩,⟨Z2351,Z6058,Z2351,Z2351⟩,⟨(R u111 Z3256 111),Z6973,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 (R u32 Z3283 32) 64),Z7032,(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R Z4638 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u32 Z1618 32),(R Z5467 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z6150,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩⟩,⟨⟨Z251,Z3563,(R Z7181 u13 13),Z251⟩,⟨Z1164,(R (R Z4956 u79 79) u106 106),Z1164,Z1164⟩,⟨(R u68 Z1848 68),(R (R Z5669 u106 106) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,Z6394,Z2623,Z2623⟩⟩,⟨⟨(R Z490 u106 106),Z3780,(R Z7373 u13 13),(R Z490 u106 106)⟩,⟨Z1338,(R (R Z5056 u79 79) u126 126),Z1338,Z1338⟩,⟨(R u111 Z2021 111),(R Z5764 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2817 53),Z6726,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z760 14),Z4220,Z7646,(R u14 Z760 14)⟩,⟨Z1498,(R Z5301 u126 126),Z1498,Z1498⟩,⟨Z2223,(R (R Z5850 u124 124) u126 126),Z2223,Z2223⟩,⟨(R u57 Z2956 57),Z6879,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3372,(R Z7062 u13 13),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4684 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u65 Z1703 65),(R Z5497 u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 (R Z2451 u79 79) 111),Z6218,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩⟩,⟨⟨Z317,Z3613,Z7229,Z317⟩,⟨(R u32 Z1197 32),(R Z4978 u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u117 Z1903 117),Z5697,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2667,Z6466,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z551 4),Z3833,Z7432,(R u4 Z551 4)⟩,⟨Z1374,(R Z5163 u126 126),Z1374,Z1374⟩,⟨Z2060,(R (R Z5784 u106 106) u126 126),Z2060,Z2060⟩,⟨Z2859,Z6749,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z845 65),(R Z4358 u124 124),Z7714,(R u65 Z845 65)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z5325 u126 126),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2266,(R (R Z5869 u124 124) u126 126),Z2266,Z2266⟩,⟨(R u121 Z3038 121),Z6908,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3430,Z7103,(R u68 Z160 68)⟩,⟨Z1098,(R (R Z4722 u124 124) u126 126),Z1098,Z1098⟩,⟨Z1761,(R (R Z5549 u106 106) u126 126),Z1761,Z1761⟩,⟨(R u111 Z2484 111),(R Z6274 u13 13),(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u4 Z352 4),Z3682,(R Z7294 u13 13),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),(R (R Z5015 u79 79) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1948,(R (R Z5715 u106 106) u126 126),Z1948,Z1948⟩,⟨(R Z2718 u124 124),Z6549,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z589 68),Z3875,Z7456,(R u68 Z589 68)⟩,⟨(R u32 Z1395 32),Z5214,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2082,(R Z5809 u126 126),Z2082,Z2082⟩,⟨(R u57 Z2918 57),(R Z6770 u13 13),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z901,Z4536,Z7772,Z901⟩,⟨(R u32 Z1559 32),(R Z5387 u124 124),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R Z2321 u13 13) u47 47),Z6002,(R (R Z2321 u13 13) u47 47),(R (R Z2321 u13 13) u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6934,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3500,Z7137,(R u1 Z176 1)⟩,⟨Z1129,(R Z4928 u79 79),Z1129,Z1129⟩,⟨Z1813,(R Z5581 u124 124),Z1813,Z1813⟩,⟨Z2576,Z6330,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z418 65),Z3725,(R Z7337 u13 13),(R u65 Z418 65)⟩,⟨Z1311,(R (R Z5039 u79 79) u124 124),Z1311,Z1311⟩,⟨(R Z1975 u118 118),(R Z5747 u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2748 117),Z6638,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4082 u79 79) u106 106),Z7574,(R u14 Z669 14)⟩,⟨Z1469,(R Z5265 u124 124),Z1469,Z1469⟩,⟨Z2157,(R Z5832 u124 124),Z2157,Z2157⟩,⟨(R u121 Z2939 121),Z6821,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z961,(R (R Z4580 u106 106) u124 124),Z961,Z961⟩,⟨Z1597,(R Z5417 u126 126),Z1597,Z1597⟩,⟨(R u14 Z2355 14),Z6078,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u64 Z3267 64),Z6983,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3272 64),Z6997,(R u1 Z12 1)⟩,⟨Z969,Z4596,Z969,Z969⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5428 u124 124),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2360,(R Z6106 u13 13),Z2360,Z2360⟩⟩,⟨⟨(R u65 Z212 65),Z3528,Z7158,(R u65 Z212 65)⟩,⟨Z1150,(R (R Z4935 u79 79) u126 126),Z1150,Z1150⟩,⟨Z1818,(R Z5586 u126 126),Z1818,Z1818⟩,⟨Z2585,Z6342,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z428 65),Z3732,(R Z7348 u13 13),(R u65 Z428 65)⟩,⟨Z1326,(R (R Z5045 u79 79) u126 126),Z1326,Z1326⟩,⟨(R Z2003 u47 47),(R Z5752 u126 126),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2754 53),Z6673,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 (R Z676 u13 13) 14),(R Z4108 u79 79),Z7586,(R u14 (R Z676 u13 13) 14)⟩,⟨Z1474,(R Z5276 u106 106),Z1474,Z1474⟩,⟨Z2189,(R Z5837 u126 126),Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z6830,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3331,Z7043,(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),Z4660,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u32 Z1623 32),Z5473,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u111 Z2429 111),Z6174,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨(R Z279 u78 78),Z3575,Z7191,(R Z279 u78 78)⟩,⟨Z1173,(R (R Z4964 u79 79) u126 126),Z1173,Z1173⟩,⟨(R u68 Z1859 68),(R Z5678 u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2646,Z6418,Z2646,Z2646⟩⟩,⟨⟨Z514,Z3791,(R Z7388 u13 13),Z514⟩,⟨Z1347,(R Z5100 u126 126),Z1347,Z1347⟩,⟨Z2032,(R (R Z5771 u106 106) u124 124),Z2032,Z2032⟩,⟨(R u53 Z2822 53),Z6734,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R Z4246 u126 126),Z7661,(R u32 (R u14 Z774 14) 32)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z5309,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u111 Z2232 111),(R Z5857 u124 124),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3001 57),Z6890,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3382,Z7071,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),Z4696,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1720,(R (R Z5506 u124 124) u126 126),Z1720,Z1720⟩,⟨(R u64 Z2466 64),(R Z6238 u13 13),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R Z332 u79 79),Z3637,Z7248,(R Z332 u79 79)⟩,⟨Z1218,(R (R Z4999 u79 79) u124 124),Z1218,Z1218⟩,⟨(R u117 Z1913 117),(R Z5702 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2691,Z6498,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z561 4),Z3841,Z7439,(R u4 Z561 4)⟩,⟨Z1379,(R Z5184 u124 124),Z1379,Z1379⟩,⟨Z2068,Z5792,Z2068,Z2068⟩,⟨Z2891,Z6754,Z2891,Z2891⟩⟩,⟨⟨Z871,(R Z4410 u124 124),Z7736,Z871⟩,⟨(R (R Z1548 u96 96) u126 126),Z5356,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5958,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u64 Z3058 64),(R Z6917 u13 13),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3460,Z7118,(R u68 Z165 68)⟩,⟨Z1105,(R Z4729 u126 126),Z1105,Z1105⟩,⟨Z1773,(R Z5557 u126 126),Z1773,Z1773⟩,⟨Z2493,Z6298,Z2493,Z2493⟩⟩,⟨⟨(R u68 Z367 68),Z3691,(R Z7299 u13 13),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R (R Z5020 u79 79) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1954,Z5727,Z1954,Z1954⟩,⟨(R u53 Z2725 53),Z6574,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3880,Z7470,(R (R Z646 u78 78) u79 79)⟩,⟨Z1418,Z5221,Z1418,Z1418⟩,⟨(R u121 Z2121 121),(R Z5815 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),Z6781,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z917,(R Z4548 u126 126),Z7813,Z917⟩,⟨Z1564,Z5403,Z1564,Z1564⟩,⟨(R u111 Z2332 111),Z6030,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u64 Z3172 64),Z6941,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3276 64),Z7003,(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R Z4609 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u32 Z1609 32),(R Z5451 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u14 Z2364 14),Z6125,(R u14 Z2364 14),(R u14 Z2364 14)⟩⟩,⟨⟨(R u65 Z219 65),Z3536,Z7168,(R u65 Z219 65)⟩,⟨Z1155,(R Z4948 u79 79),Z1155,Z1155⟩,⟨(R u4 Z1828 4),(R Z5661 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2606,Z6362,Z2606,Z2606⟩⟩,⟨⟨Z440,Z3738,(R Z7356 u13 13),Z440⟩,⟨Z1330,(R (R Z5049 u79 79) u126 126),Z1330,Z1330⟩,⟨(R u111 Z2008 111),(R Z5756 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2760 53),Z6713,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z722,(R (R Z4116 u79 79) u126 126),Z7601,Z722⟩,⟨Z1479,Z5288,Z1479,Z1479⟩,⟨(R Z2215 u47 47),(R Z5841 u126 126),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2948 57),Z6839,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3341,(R Z7053 u13 13),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4668 u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u32 Z1627 32),Z5484,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u111 Z2435 111),Z6190,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨Z290,Z3586,Z7197,Z290⟩,⟨Z1178,(R (R Z4969 u79 79) u106 106),Z1178,Z1178⟩,⟨(R u68 Z1864 68),(R Z5684 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2658,Z6434,Z2658,Z2658⟩⟩,⟨⟨(R Z540 u79 79),Z3803,Z7419,(R Z540 u79 79)⟩,⟨Z1364,Z5114,Z1364,Z1364⟩,⟨Z2052,(R (R Z5776 u106 106) u124 124),Z2052,Z2052⟩,⟨(R u117 Z2836 117),Z6739,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4254,Z7688,(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1509,Z5313,Z1509,Z1509⟩,⟨Z2242,(R Z5862 u126 126),Z2242,Z2242⟩,⟨(R u57 Z3011 57),Z6897,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3413,Z7075,(R u4 Z151 4)⟩,⟨(R u117 Z1069 117),(R Z4704 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1734,(R Z5530 u126 126),Z1734,Z1734⟩,⟨(R u64 Z2470 64),(R Z6254 u13 13),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u4 Z339 4),Z3647,Z7258,(R u4 Z339 4)⟩,⟨(R Z1230 u96 96),(R Z5003 u79 79),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z1924,(R Z5706 u124 124),Z1924,Z1924⟩,⟨Z2699,Z6514,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z574 68),Z3860,Z7447,(R u68 Z574 68)⟩,⟨Z1388,(R Z5192 u126 126),Z1388,Z1388⟩,⟨Z2073,(R Z5799 u124 124),Z2073,Z2073⟩,⟨(R (R Z2906 u118 118) u128 128),Z6759,(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨Z885,Z4480,Z7750,Z885⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R Z5374 u106 106),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R Z2293 u124 124),Z5970,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u64 Z3071 64),(R Z6922 u13 13),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3465,Z7123,(R u68 Z169 68)⟩,⟨Z1114,(R Z4914 u79 79),Z1114,Z1114⟩,⟨Z1789,(R Z5569 u124 124),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6312,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z3713,(R Z7303 u13 13),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R Z5025 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1961,Z5734,Z1961,Z1961⟩,⟨(R u53 Z2735 53),Z6602,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z651 u79 79),Z3884,Z7479,(R Z651 u79 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5232 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u121 Z2128 121),(R Z5821 u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),Z6786,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z940,(R Z4561 u106 106),Z7838,Z940⟩,⟨Z1569,Z5408,Z1569,Z1569⟩,⟨Z2348,Z6046,Z2348,Z2348⟩,⟨Z3211,Z6962,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u32 Z3280 32) 64),Z7018,(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R Z4614 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5461 u124 124),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u14 Z2368 14),Z6138,(R u14 Z2368 14),(R u14 Z2368 14)⟩⟩,⟨⟨(R u14 Z242 14),Z3542,(R Z7178 u13 13),(R u14 Z242 14)⟩,⟨Z1160,(R Z4952 u79 79),Z1160,Z1160⟩,⟨(R u4 Z1836 4),(R Z5666 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2610,Z6378,Z2610,Z2610⟩⟩,⟨⟨Z469,Z3763,(R Z7365 u13 13),Z469⟩,⟨Z1335,(R Z5053 u79 79),Z1335,Z1335⟩,⟨(R u111 Z2014 111),(R Z5760 u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2806,Z6719,Z2806,Z2806⟩⟩,⟨⟨(R (R Z731 u13 13) u47 47),(R Z4178 u124 124),Z7643,(R (R Z731 u13 13) u47 47)⟩,⟨Z1495,(R Z5295 u124 124),Z1495,Z1495⟩,⟨(R u111 Z2220 111),(R Z5847 u124 124),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2953 57),Z6865,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3355,(R Z7058 u13 13),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),Z4679,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u65 Z1694 65),(R Z5492 u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2444 111),Z6206,(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨Z304,Z3594,Z7218,Z304⟩,⟨Z1182,(R Z4975 u79 79),Z1182,Z1182⟩,⟨(R u53 Z1879 53),Z5693,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2662,Z6456,Z2662,Z2662⟩⟩,⟨⟨(R Z545 u79 79),Z3809,Z7428,(R Z545 u79 79)⟩,⟨Z1370,(R Z5153 u106 106),Z1370,Z1370⟩,⟨Z2056,(R (R Z5780 u106 106) u124 124),Z2056,Z2056⟩,⟨(R u117 Z2846 117),Z6744,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z814 1),Z4328,Z7701,(R u1 Z814 1)⟩,⟨(R u32 Z1513 32),Z5319,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2254,(R (R Z5866 u124 124) u126 126),Z2254,Z2254⟩,⟨(R u57 Z3015 57),Z6905,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3424,Z7080,(R u4 Z155 4)⟩,⟨Z1088,(R Z4716 u126 126),Z1088,Z1088⟩,⟨Z1744,(R Z5540 u126 126),Z1744,Z1744⟩,⟨(R u64 Z2474 64),(R Z6262 u13 13),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u4 Z346 4),Z3674,Z7266,(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),(R (R Z5010 u79 79) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1942,(R Z5710 u106 106),Z1942,Z1942⟩,⟨Z2715,Z6538,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z583 68),Z3868,Z7453,(R u68 Z583 68)⟩,⟨Z1392,Z5210,Z1392,Z1392⟩,⟨Z2079,(R Z5805 u126 126),Z2079,Z2079⟩,⟨(R (R Z2911 u118 118) u128 128),(R Z6767 u13 13),(R (R Z2911 u118 118) u128 128),(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨Z895,(R Z4506 u126 126),Z7759,Z895⟩,⟨(R u32 Z1556 32),(R (R Z5380 u106 106) u126 126),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2318 u13 13) u47 47),Z5986,(R (R Z2318 u13 13) u47 47),(R (R Z2318 u13 13) u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6926 u13 13),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3491,Z7132,(R u68 Z173 68)⟩,⟨(R Z1125 u118 118),(R Z4923 u79 79),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1803,Z5577,Z1803,Z1803⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6322,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z387,Z3721,(R Z7328 u13 13),Z387⟩,⟨Z1302,(R (R Z5033 u79 79) u124 124),Z1302,Z1302⟩,⟨(R Z1971 u118 118),(R Z5740 u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u117 Z2744 117),Z6622,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4064 u79 79),Z7502,(R u14 Z666 14)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5254,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2149,Z5828,Z2149,Z2149⟩,⟨(R u121 Z2936 121),Z6814,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z954,(R Z4568 u106 106),Z954,Z954⟩,⟨Z1590,(R Z5413 u126 126),Z1590,Z1590⟩,⟨(R u14 Z2352 14),Z6066,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u111 Z3257 111),Z6976,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 (R u32 Z3284 32) 64),(R Z7037 u13 13),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z4640 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5468 u106 106),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R (R Z2398 u78 78) u126 126),Z6154,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩⟩,⟨⟨Z264,Z3566,(R Z7182 u13 13),Z264⟩,⟨Z1165,(R Z4957 u79 79),Z1165,Z1165⟩,⟨(R u68 Z1851 68),(R (R Z5670 u106 106) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2634,Z6402,Z2634,Z2634⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3782,(R Z7379 u13 13),(R (R Z491 u78 78) u106 106)⟩,⟨Z1339,Z5074,Z1339,Z1339⟩,⟨Z2022,(R (R Z5765 u106 106) u124 124),Z2022,Z2022⟩,⟨(R u53 Z2818 53),Z6727,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u32 (R u14 Z761 14) 32),Z4236,Z7647,(R u32 (R u14 Z761 14) 32)⟩,⟨Z1499,Z5303,Z1499,Z1499⟩,⟨Z2224,(R Z5851 u124 124),Z2224,Z2224⟩,⟨(R u121 Z2981 121),Z6884,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3373,(R Z7063 u13 13),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4686 u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1706,(R Z5500 u124 124),Z1706,Z1706⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6226,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩⟩,⟨⟨Z323,Z3619,Z7238,Z323⟩,⟨Z1205,(R (R Z4992 u79 79) u106 106),Z1205,Z1205⟩,⟨(R u117 Z1905 117),Z5698,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2668,Z6470,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z554 4),Z3835,Z7434,(R u4 Z554 4)⟩,⟨Z1375,Z5167,Z1375,Z1375⟩,⟨Z2062,(R Z5785 u106 106),Z2062,Z2062⟩,⟨(R u64 Z2876 64),Z6750,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4362 u126 126),Z7719,(R u65 Z849 65)⟩,⟨Z1518,Z5326,Z1518,Z1518⟩,⟨Z2267,(R Z5870 u124 124),Z2267,Z2267⟩,⟨(R u121 Z3039 121),Z6910,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3451,Z7108,(R u68 Z161 68)⟩,⟨Z1100,(R (R Z4723 u124 124) u126 126),Z1100,Z1100⟩,⟨(R Z1762 u106 106),Z5551,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u111 Z2485 111),(R Z6278 u13 13),(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u4 Z353 4),Z3683,(R Z7295 u13 13),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R (R Z5016 u79 79) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1949,Z5720,Z1949,Z1949⟩,⟨(R u53 Z2721 53),Z6550,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3876,Z7457,(R u68 Z590 68)⟩,⟨Z1396,Z5215,Z1396,Z1396⟩,⟨Z2083,(R Z5811 u124 124),Z2083,Z2083⟩,⟨(R u57 Z2921 57),(R Z6773 u13 13),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z908,Z4540,Z7778,Z908⟩,⟨(R u32 Z1560 32),Z5392,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2322 111),Z6006,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6935,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3501,Z7140,(R u65 Z202 65)⟩,⟨Z1134,(R Z4929 u79 79),Z1134,Z1134⟩,⟨Z1814,(R Z5582 u126 126),Z1814,Z1814⟩,⟨Z2579,Z6331,Z2579,Z2579⟩⟩,⟨⟨(R u65 Z421 65),Z3726,(R Z7339 u13 13),(R u65 Z421 65)⟩,⟨Z1316,(R (R Z5040 u79 79) u126 126),Z1316,Z1316⟩,⟨(R Z1976 u118 118),(R Z5748 u126 126),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u117 Z2749 117),Z6646,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4088 u79 79),Z7578,(R u14 Z670 14)⟩,⟨(R Z1470 u13 13),(R Z5266 u126 126),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2159,(R Z5833 u126 126),Z2159,Z2159⟩,⟨(R u121 Z2940 121),Z6823,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z964,(R (R Z4582 u106 106) u126 126),Z964,Z964⟩,⟨(R (R Z1600 u79 79) u96 96),Z5419,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2356,Z6082,Z2356,Z2356⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6987,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R u64 (R u32 Z3273 32) 64),Z6999,(R u1 Z13 1)⟩,⟨Z970,Z4600,Z970,Z970⟩,⟨(R Z1605 u79 79),(R Z5429 u126 126),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u14 Z2361 14),Z6110,(R u14 Z2361 14),(R u14 Z2361 14)⟩⟩,⟨⟨(R u65 Z213 65),Z3530,Z7159,(R u65 Z213 65)⟩,⟨Z1151,(R Z4936 u79 79),Z1151,Z1151⟩,⟨(R u4 Z1822 4),Z5655,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2600,Z6350,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z430 65),Z3733,(R Z7349 u13 13),(R u65 Z430 65)⟩,⟨Z1327,(R Z5046 u79 79),Z1327,Z1327⟩,⟨Z2004,(R Z5753 u106 106),Z2004,Z2004⟩,⟨(R u53 Z2755 53),Z6674,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z710,(R (R Z4110 u79 79) u124 124),Z7588,Z710⟩,⟨Z1475,Z5281,Z1475,Z1475⟩,⟨Z2198,Z5838,Z2198,Z2198⟩,⟨(R u121 Z2945 121),Z6831,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3333,Z7044,(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z4662 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5477,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u111 Z2430 111),Z6178,(R u111 Z2430 111),(R u111 Z2430 111)⟩⟩,⟨⟨(R Z280 u78 78),Z3577,Z7192,(R Z280 u78 78)⟩,⟨Z1175,(R Z4965 u79 79),Z1175,Z1175⟩,⟨(R u68 Z1860 68),Z5680,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2647,Z6422,Z2647,Z2647⟩⟩,⟨⟨Z515,Z3792,(R Z7393 u13 13),Z515⟩,⟨Z1349,Z5108,Z1349,Z1349⟩,⟨Z2033,(R (R Z5772 u106 106) u126 126),Z2033,Z2033⟩,⟨(R u117 Z2833 117),Z6736,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4247 u126 126),Z7663,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1504 32),(R (R Z5310 u124 124) u126 126),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 Z2233 111),(R Z5858 u126 126),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3002 57),Z6891,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3385,Z7072,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4698 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1724,(R Z5507 u124 124),Z1724,Z1724⟩,⟨Z2467,(R Z6242 u13 13),Z2467,Z2467⟩⟩,⟨⟨(R Z333 u79 79),Z3641,Z7251,(R Z333 u79 79)⟩,⟨Z1221,(R (R Z5000 u79 79) u126 126),Z1221,Z1221⟩,⟨(R u117 Z1914 117),(R Z5703 u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2692,Z6502,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z563 4),Z3854,Z7440,(R u4 Z563 4)⟩,⟨Z1384,(R Z5187 u124 124),Z1384,Z1384⟩,⟨Z2070,(R Z5793 u124 124),Z2070,Z2070⟩,⟨Z2892,Z6755,Z2892,Z2892⟩⟩,⟨⟨Z877,(R Z4414 u126 126),Z7737,Z877⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R Z5360 u124 124),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R Z2290 u106 106),Z5962,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3065 64),(R Z6919 u13 13),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3462,Z7119,(R u68 Z166 68)⟩,⟨Z1108,(R Z4730 u126 126),Z1108,Z1108⟩,⟨Z1782,Z5562,Z1782,Z1782⟩,⟨Z2495,Z6302,Z2495,Z2495⟩⟩,⟨⟨(R u68 Z371 68),Z3696,(R Z7300 u13 13),(R u68 Z371 68)⟩,⟨(R u121 Z1274 121),(R Z5022 u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1955,Z5728,Z1955,Z1955⟩,⟨(R u53 Z2729 53),Z6578,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3881,Z7474,(R (R Z647 u78 78) u79 79)⟩,⟨Z1422,(R Z5225 u106 106),Z1422,Z1422⟩,⟨(R u121 Z2123 121),(R Z5816 u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z6782,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z922,(R Z4554 u106 106),Z7823,Z922⟩,⟨Z1565,Z5404,Z1565,Z1565⟩,⟨(R u111 Z2334 111),Z6034,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u64 Z3173 64),Z6942,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u32 Z3277 32) 64),Z7004,(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z4610 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u64 (R u32 Z1610 32) 64),(R Z5452 u126 126),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2365,Z6126,Z2365,Z2365⟩⟩,⟨⟨Z225,Z3538,(R Z7173 u13 13),Z225⟩,⟨Z1156,(R (R Z4949 u79 79) u124 124),Z1156,Z1156⟩,⟨(R u4 Z1831 4),(R Z5663 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2607 u118 118),Z6366,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u14 Z453 14),Z3739,(R Z7357 u13 13),(R u14 Z453 14)⟩,⟨Z1331,(R Z5050 u79 79),Z1331,Z1331⟩,⟨Z2010,(R Z5757 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2761 53),Z6714,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z728 u13 13) u47 47),(R Z4118 u79 79),Z7633,(R (R Z728 u13 13) u47 47)⟩,⟨Z1481,(R Z5289 u124 124),Z1481,Z1481⟩,⟨(R u111 Z2216 111),Z5843,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2949 57),Z6844,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3351,(R Z7055 u13 13),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z4672,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u1 Z1663 1),(R Z5485 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2438 111),Z6194,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨Z301,Z3589,Z7198,Z301⟩,⟨Z1179,(R Z4970 u79 79),Z1179,Z1179⟩,⟨Z1865,(R Z5685 u126 126),Z1865,Z1865⟩,⟨Z2659,Z6442,Z2659,Z2659⟩⟩,⟨⟨(R Z541 u79 79),Z3805,Z7423,(R Z541 u79 79)⟩,⟨Z1366,Z5131,Z1366,Z1366⟩,⟨Z2053,(R (R Z5777 u106 106) u126 126),Z2053,Z2053⟩,⟨(R u117 Z2843 117),Z6740,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4302 u124 124),Z7690,(R (R Z809 u79 79) u96 96)⟩,⟨(R u14 Z1510 14),Z5316,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2243,(R Z5863 u124 124),Z2243,Z2243⟩,⟨(R u57 Z3012 57),(R Z6901 u13 13),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3417,Z7076,(R u4 Z152 4)⟩,⟨Z1076,Z4706,Z1076,Z1076⟩,⟨Z1735,Z5533,Z1735,Z1735⟩,⟨(R u64 Z2471 64),(R Z6256 u13 13),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u4 Z340 4),Z3649,Z7259,(R u4 Z340 4)⟩,⟨(R Z1232 u96 96),(R Z5006 u79 79),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z1935,(R Z5707 u126 126),Z1935,Z1935⟩,⟨Z2704,Z6517,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z577 68),Z3861,Z7448,(R u68 Z577 68)⟩,⟨Z1389,Z5193,Z1389,Z1389⟩,⟨Z2076,(R Z5800 u126 126),Z2076,Z2076⟩,⟨(R (R Z2907 u118 118) u128 128),Z6760,(R (R Z2907 u118 118) u128 128),(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨Z887,Z4496,Z7752,Z887⟩,⟨Z1553,(R Z5375 u106 106),Z1553,Z1553⟩,⟨(R (R Z2294 u106 106) u124 124),Z5974,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3072,(R Z6923 u13 13),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3467,Z7124,(R u68 Z170 68)⟩,⟨Z1116,(R Z4917 u79 79),Z1116,Z1116⟩,⟨Z1790,(R Z5570 u126 126),Z1790,Z1790⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6314,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),Z3716,(R Z7305 u13 13),(R u68 Z378 68)⟩,⟨Z1288,(R (R Z5026 u79 79) u124 124),Z1288,Z1288⟩,⟨Z1963,(R Z5735 u124 124),Z1963,Z1963⟩,⟨(R u53 Z2736 53),Z6606,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u14 Z663 14),Z3885,Z7484,(R u14 Z663 14)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5233 u126 126),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2131 u106 106),Z5823,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2933 121),Z6788,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z941,(R Z4562 u106 106),Z941,Z941⟩,⟨Z1570,(R Z5409 u124 124),Z1570,Z1570⟩,⟨Z2349,Z6050,Z2349,Z2349⟩,⟨(R Z3237 u47 47),Z6967,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3281 64),Z7023,(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z4616 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5462 u126 126),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2376,Z6142,Z2376,Z2376⟩⟩,⟨⟨(R u14 Z243 14),Z3543,(R Z7179 u13 13),(R u14 Z243 14)⟩,⟨Z1161,(R Z4954 u79 79),Z1161,Z1161⟩,⟨(R u4 Z1837 4),(R Z5667 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2611 u118 118),Z6382,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z487 u78 78),Z3775,(R Z7366 u13 13),(R Z487 u78 78)⟩,⟨Z1336,(R (R (R Z5054 u79 79) u124 124) u126 126),Z1336,Z1336⟩,⟨(R u111 Z2018 111),(R Z5761 u106 106),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2809 53),Z6721,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z758,(R Z4182 u126 126),Z7644,Z758⟩,⟨Z1496,(R Z5296 u126 126),Z1496,Z1496⟩,⟨(R u111 Z2221 111),(R Z5848 u126 126),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2954 57),Z6872,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3357,(R Z7059 u13 13),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1033 53),Z4680,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u65 Z1698 65),Z5494,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6210,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩⟩,⟨⟨Z306,Z3595,Z7223,Z306⟩,⟨(R u32 Z1184 32),(R (R Z4976 u79 79) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u53 Z1885 53),Z5694,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2665,Z6458,Z2665,Z2665⟩⟩,⟨⟨Z546,Z3823,Z7429,Z546⟩,⟨Z1372,Z5161,Z1372,Z1372⟩,⟨Z2058,(R Z5782 u106 106),Z2058,Z2058⟩,⟨(R u117 Z2847 117),Z6746,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4330 u106 106),Z7706,(R u65 Z840 65)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z5320,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2259,(R Z5867 u124 124),Z2259,Z2259⟩,⟨(R u121 Z3036 121),Z6906,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3425,Z7096,(R u4 Z157 4)⟩,⟨Z1090,Z4720,Z1090,Z1090⟩,⟨Z1750,(R Z5543 u106 106),Z1750,Z1750⟩,⟨(R u111 Z2481 111),(R Z6266 u13 13),(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R u4 Z347 4),Z3675,Z7268,(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R (R Z5012 u79 79) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1945,(R Z5713 u106 106),Z1945,Z1945⟩,⟨(R Z2716 u124 124),Z6542,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z586 68),Z3873,Z7454,(R u68 Z586 68)⟩,⟨Z1393,Z5211,Z1393,Z1393⟩,⟨Z2080,Z5807,Z2080,Z2080⟩,⟨(R u57 Z2916 57),(R Z6768 u13 13),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z897,Z4512,Z7764,Z897⟩,⟨(R u32 Z1557 32),(R Z5381 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2319 u13 13) u47 47),Z5990,(R (R Z2319 u13 13) u47 47),(R (R Z2319 u13 13) u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6927 u13 13),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3493,Z7133,(R u68 Z174 68)⟩,⟨(R Z1126 u118 118),(R Z4926 u79 79),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1805,(R Z5578 u124 124),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6326,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3722,(R Z7333 u13 13),(R u1 Z389 1)⟩,⟨Z1305,(R (R Z5034 u79 79) u126 126),Z1305,Z1305⟩,⟨(R Z1973 u118 118),(R Z5741 u126 126),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2745 117),Z6630,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4066 u79 79),Z7527,(R u14 Z667 14)⟩,⟨Z1447,(R Z5256 u126 126),Z1447,Z1447⟩,⟨Z2151,(R Z5829 u124 124),Z2151,Z2151⟩,⟨(R u121 Z2937 121),Z6818,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z956,(R Z4572 u106 106),Z956,Z956⟩,⟨Z1592,(R (R Z5415 u124 124) u126 126),Z1592,Z1592⟩,⟨Z2353,Z6070,Z2353,Z2353⟩,⟨(R Z3259 u128 128),Z6978,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3317,Z7038,(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z4642 u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u32 Z1620 32),(R (R Z5470 u106 106) u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6156,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩⟩,⟨⟨(R Z275 u78 78),Z3569,(R Z7183 u13 13),(R Z275 u78 78)⟩,⟨Z1166,(R Z4958 u79 79),Z1166,Z1166⟩,⟨(R u68 Z1853 68),(R Z5671 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2635,Z6406,Z2635,Z2635⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3786,(R Z7381 u13 13),(R (R Z492 u78 78) u106 106)⟩,⟨Z1340,Z5081,Z1340,Z1340⟩,⟨(R u111 Z2023 111),(R (R Z5766 u106 106) u126 126),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2819 53),Z6731,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z762 14),Z4238,Z7648,(R u14 Z762 14)⟩,⟨Z1500,(R Z5305 u126 126),Z1500,Z1500⟩,⟨Z2225,(R Z5852 u126 126),Z2225,Z2225⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6885 u13 13),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3375,(R Z7064 u13 13),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4688 u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1712,(R Z5501 u126 126),Z1712,Z1712⟩,⟨(R u111 (R Z2453 u79 79) 111),(R Z6233 u13 13),(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩⟩,⟨⟨(R Z328 u79 79),Z3620,Z7239,(R Z328 u79 79)⟩,⟨Z1211,(R Z4994 u79 79),Z1211,Z1211⟩,⟨(R u117 Z1907 117),(R Z5699 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2670,Z6474,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z555 4),Z3837,Z7435,(R u4 Z555 4)⟩,⟨Z1376,(R Z5169 u124 124),Z1376,Z1376⟩,⟨Z2064,(R (R (R Z5786 u106 106) u124 124) u126 126),Z2064,Z2064⟩,⟨(R u64 Z2877 64),Z6751,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4364 u126 126),Z7723,(R u65 Z851 65)⟩,⟨(R u14 Z1519 14),Z5333,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2268,(R Z5871 u126 126),Z2268,Z2268⟩,⟨(R u121 Z3040 121),Z6911,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3455,Z7112,(R u68 Z162 68)⟩,⟨Z1101,(R (R Z4724 u124 124) u126 126),Z1101,Z1101⟩,⟨(R Z1763 u106 106),Z5552,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u111 Z2487 111),(R Z6280 u13 13),(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u68 Z361 68),Z3684,(R Z7296 u13 13),(R u68 Z361 68)⟩,⟨(R u121 Z1265 121),(R (R Z5017 u79 79) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1950,Z5721,Z1950,Z1950⟩,⟨(R u53 Z2722 53),Z6554,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3877,Z7459,(R u68 Z592 68)⟩,⟨Z1398,Z5217,Z1398,Z1398⟩,⟨(R u57 Z2086 57),(R Z5812 u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2922 57),(R Z6774 u13 13),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z911,(R Z4542 u124 124),Z7783,Z911⟩,⟨(R u32 Z1561 32),(R Z5394 u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u111 Z2323 111),Z6010,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6936,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3503,Z7141,(R u65 Z206 65)⟩,⟨Z1135,(R Z4932 u79 79),Z1135,Z1135⟩,⟨Z1815,Z5583,Z1815,Z1815⟩,⟨Z2580,Z6332,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z422 65),Z3727,(R Z7341 u13 13),(R u65 Z422 65)⟩,⟨Z1319,(R Z5042 u79 79),Z1319,Z1319⟩,⟨Z1977,Z5749,Z1977,Z1977⟩,⟨(R u117 Z2750 117),Z6654,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4092 u79 79),Z7579,(R u14 Z671 14)⟩,⟨(R Z1471 u13 13),(R Z5269 u106 106),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2160,Z5834,Z2160,Z2160⟩,⟨(R u121 Z2941 121),Z6825,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z966,(R (R Z4584 u106 106) u126 126),Z966,Z966⟩,⟨(R Z1601 u96 96),Z5420,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u14 Z2357 14),Z6086,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u64 Z3269 64),Z6988,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u64 (R u32 Z3274 32) 64),Z7001,(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z4604,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 Z1607 32),Z5430,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2362,Z6114,Z2362,Z2362⟩⟩,⟨⟨(R u65 Z214 65),Z3531,Z7161,(R u65 Z214 65)⟩,⟨Z1153,(R Z4937 u79 79),Z1153,Z1153⟩,⟨(R u4 Z1825 4),Z5659,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2601,Z6354,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z431 65),Z3735,(R Z7353 u13 13),(R u65 Z431 65)⟩,⟨Z1328,(R Z5047 u79 79),Z1328,Z1328⟩,⟨(R u111 Z2005 111),(R Z5754 u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2758 53),Z6682,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z711,(R (R Z4112 u79 79) u124 124),Z7598,Z711⟩,⟨Z1476,(R Z5282 u124 124),Z1476,Z1476⟩,⟨(R Z2210 u47 47),Z5839,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2946,Z6833,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3337,Z7048,(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z4664 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5478 u124 124),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u111 Z2432 111),Z6182,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨Z281,Z3579,Z7193,Z281⟩,⟨Z1176,(R Z4967 u79 79),Z1176,Z1176⟩,⟨(R u68 Z1862 68),Z5681,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2648,Z6426,Z2648,Z2648⟩⟩,⟨⟨Z517,Z3799,Z7402,Z517⟩,⟨Z1358,(R Z5112 u124 124),Z1358,Z1358⟩,⟨Z2044,(R Z5774 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2834 117),Z6737,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4248 u126 126),Z7674,(R (R Z806 u78 78) u79 79)⟩,⟨Z1507,(R Z5311 u124 124),Z1507,Z1507⟩,⟨(R u111 Z2234 111),(R (R Z5860 u124 124) u126 126),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3003 57),Z6892,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3386,Z7073,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4700 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1726,(R Z5508 u126 126),Z1726,Z1726⟩,⟨(R u64 Z2468 64),(R Z6246 u13 13),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z334,Z3642,Z7253,Z334⟩,⟨Z1224,(R Z5001 u79 79),Z1224,Z1224⟩,⟨(R u117 Z1917 117),Z5704,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2693,Z6506,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z564 4),Z3858,Z7442,(R u4 Z564 4)⟩,⟨Z1385,(R (R Z5190 u124 124) u126 126),Z1385,Z1385⟩,⟨Z2071,(R Z5794 u126 126),Z2071,Z2071⟩,⟨Z2895,Z6756,Z2895,Z2895⟩⟩,⟨⟨Z879,(R Z4416 u126 126),Z7743,Z879⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z5369,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5966 u13 13),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u64 Z3069 64),(R Z6920 u13 13),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3463,Z7121,(R u68 Z167 68)⟩,⟨Z1110,(R Z4731 u126 126),Z1110,Z1110⟩,⟨Z1787,(R Z5563 u124 124),Z1787,Z1787⟩,⟨Z2498,Z6306,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z372 68),Z3710,(R Z7301 u13 13),(R u68 Z372 68)⟩,⟨(R u121 Z1277 121),(R Z5023 u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1957,(R Z5729 u124 124),Z1957,Z1957⟩,⟨(R u53 Z2731 53),Z6582,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3882,Z7475,(R (R Z648 u78 78) u79 79)⟩,⟨Z1423,Z5226,Z1423,Z1423⟩,⟨(R u121 Z2125 121),Z5819,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z6783,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z935,(R Z4556 u106 106),Z7828,Z935⟩,⟨Z1567,(R Z5405 u124 124),Z1567,Z1567⟩,⟨(R u111 Z2336 111),(R Z6038 u13 13),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u64 Z3174 64),Z6944,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3278 64),Z7005,(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R Z4612 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u32 Z1611 32),Z5455,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u14 Z2366 14),Z6130,(R u14 Z2366 14),(R u14 Z2366 14)⟩⟩,⟨⟨Z228,Z3539,(R Z7176 u13 13),Z228⟩,⟨Z1157,(R (R Z4950 u79 79) u126 126),Z1157,Z1157⟩,⟨(R u4 Z1833 4),(R Z5664 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2608 u118 118),Z6370,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u14 Z459 14),Z3741,(R Z7358 u13 13),(R u14 Z459 14)⟩,⟨Z1332,(R (R Z5051 u79 79) u124 124),Z1332,Z1332⟩,⟨(R u111 Z2012 111),(R (R Z5758 u106 106) u124 124),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2762 53),(R Z6715 u13 13),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),Z4122,Z7634,(R (R Z729 u13 13) u47 47)⟩,⟨Z1485,(R Z5290 u126 126),Z1485,Z1485⟩,⟨Z2217,(R Z5844 u124 124),Z2217,Z2217⟩,⟨(R u57 Z2951 57),Z6848,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3352,(R Z7056 u13 13),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z4674,Z1023,Z1023⟩,⟨(R u65 Z1689 65),(R Z5486 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2439 111),Z6198,(R u111 Z2439 111),(R u111 Z2439 111)⟩⟩,⟨⟨Z302,Z3591,Z7200,Z302⟩,⟨Z1180,(R Z4971 u79 79),Z1180,Z1180⟩,⟨Z1871,(R Z5690 u124 124),Z1871,Z1871⟩,⟨Z2660,Z6450,Z2660,Z2660⟩⟩,⟨⟨Z543,Z3806,Z7424,Z543⟩,⟨Z1367,(R Z5145 u124 124),Z1367,Z1367⟩,⟨Z2054,(R Z5778 u106 106),Z2054,Z2054⟩,⟨(R u117 Z2844 117),Z6741,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4306 u126 126),Z7692,(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1511 32),(R Z5317 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2245,(R Z5864 u126 126),Z2245,Z2245⟩,⟨(R u57 Z3013 57),Z6902,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3420,Z7077,(R u4 Z153 4)⟩,⟨Z1077,Z4708,Z1077,Z1077⟩,⟨Z1736,Z5538,Z1736,Z1736⟩,⟨Z2472,(R Z6258 u13 13),Z2472,Z2472⟩⟩,⟨⟨(R u4 Z341 4),Z3651,Z7260,(R u4 Z341 4)⟩,⟨(R Z1233 u96 96),(R Z5008 u79 79),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z1937,(R Z5708 u106 106),Z1937,Z1937⟩,⟨(R Z2713 u124 124),Z6518,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z580 68),Z3862,Z7449,(R u68 Z580 68)⟩,⟨Z1390,(R Z5205 u124 124),Z1390,Z1390⟩,⟨Z2077,Z5802,Z2077,Z2077⟩,⟨(R Z2908 u118 118),(R Z6764 u13 13),(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨Z888,(R Z4502 u124 124),Z7754,Z888⟩,⟨(R u32 Z1554 32),(R Z5376 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2295,Z5978,Z2295,Z2295⟩,⟨Z3076,(R Z6924 u13 13),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3488,Z7128,(R u68 Z171 68)⟩,⟨Z1119,(R (R Z4918 u79 79) u124 124),Z1119,Z1119⟩,⟨Z1796,(R Z5574 u124 124),Z1796,Z1796⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6316,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),Z3718,(R Z7316 u13 13),(R u68 Z379 68)⟩,⟨Z1299,(R (R Z5027 u79 79) u126 126),Z1299,Z1299⟩,⟨Z1965,(R Z5736 u126 126),Z1965,Z1965⟩,⟨(R u117 Z2742 117),Z6610,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u14 Z664 14),Z3886,Z7490,(R u14 Z664 14)⟩,⟨(R Z1444 u124 124),Z5234,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2140,(R Z5825 u124 124),Z2140,Z2140⟩,⟨(R u121 Z2934 121),Z6789,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z942,(R Z4563 u106 106),Z942,Z942⟩,⟨Z1572,Z5411,Z1572,Z1572⟩,⟨Z2350,Z6054,Z2350,Z2350⟩,⟨(R u111 Z3254 111),Z6972,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u32 Z3282 32) 64),Z7027,(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z4632,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u32 Z1617 32),(R Z5465 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6146,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩⟩,⟨⟨(R u14 Z248 14),Z3550,(R Z7180 u13 13),(R u14 Z248 14)⟩,⟨Z1163,(R Z4955 u79 79),Z1163,Z1163⟩,⟨(R u4 Z1838 4),(R Z5668 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,Z6386,Z2613,Z2613⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3778,(R Z7372 u13 13),(R (R Z488 u78 78) u106 106)⟩,⟨Z1337,(R (R Z5055 u79 79) u124 124),Z1337,Z1337⟩,⟨(R u111 Z2020 111),(R Z5762 u106 106),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2810 53),Z6722,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z759 14),Z4188,Z7645,(R u14 Z759 14)⟩,⟨Z1497,(R Z5300 u124 124),Z1497,Z1497⟩,⟨(R u111 Z2222 111),Z5849,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2955 57),Z6874,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3359,(R Z7060 u13 13),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4682 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u65 Z1700 65),(R Z5496 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 (R Z2450 u79 79) 111),Z6214,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩⟩,⟨⟨Z310,Z3596,Z7228,Z310⟩,⟨(R u32 Z1191 32),(R (R Z4977 u79 79) u126 126),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u117 Z1900 117),(R Z5695 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2666,Z6462,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z548 4),Z3830,Z7430,(R u4 Z548 4)⟩,⟨Z1373,(R Z5162 u124 124),Z1373,Z1373⟩,⟨Z2059,(R (R Z5783 u106 106) u124 124),Z2059,Z2059⟩,⟨(R u117 Z2848 117),(R Z6748 u13 13),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z843 65),Z4336,Z7708,(R u65 Z843 65)⟩,⟨(R u32 Z1515 32),(R Z5324 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2264,(R Z5868 u126 126),Z2264,Z2264⟩,⟨(R u121 Z3037 121),Z6907,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3427,Z7098,(R u4 Z158 4)⟩,⟨Z1093,(R (R Z4721 u124 124) u126 126),Z1093,Z1093⟩,⟨(R Z1760 u106 106),(R Z5547 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u111 Z2482 111),(R Z6270 u13 13),(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R u4 Z351 4),Z3677,Z7279,(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),(R (R Z5013 u79 79) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1947,(R (R Z5714 u106 106) u124 124),Z1947,Z1947⟩,⟨(R Z2717 u124 124),Z6546,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z587 68),Z3874,Z7455,(R u68 Z587 68)⟩,⟨Z1394,Z5213,Z1394,Z1394⟩,⟨Z2081,(R Z5808 u124 124),Z2081,Z2081⟩,⟨(R u57 Z2917 57),(R Z6769 u13 13),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z899,Z4524,Z7771,Z899⟩,⟨(R u32 Z1558 32),Z5386,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2320 u13 13),Z5998,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6928 u13 13),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨Z175,Z3498,Z7135,Z175⟩,⟨(R Z1127 u118 118),(R (R Z4927 u79 79) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1808,(R Z5579 u126 126),Z1808,Z1808⟩,⟨Z2560,Z6329,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z415 65),Z3724,(R Z7334 u13 13),(R u65 Z415 65)⟩,⟨Z1310,(R Z5037 u79 79),Z1310,Z1310⟩,⟨(R Z1974 u118 118),(R Z5745 u126 126),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2747 117),Z6634,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4080 u79 79),Z7568,(R u14 Z668 14)⟩,⟨Z1458,Z5264,Z1458,Z1458⟩,⟨Z2154,(R Z5830 u126 126),Z2154,Z2154⟩,⟨(R u121 Z2938 121),Z6819,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z958,(R (R Z4578 u106 106) u124 124),Z958,Z958⟩,⟨Z1594,(R Z5416 u124 124),Z1594,Z1594⟩,⟨Z2354,Z6074,Z2354,Z2354⟩,⟨(R u64 Z3265 64),Z6982,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3319,Z7040,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z4652,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R (R Z5471 u106 106) u126 126),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6162,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩⟩,⟨⟨(R Z276 u78 78),Z3570,(R Z7184 u13 13),(R Z276 u78 78)⟩,⟨Z1169,(R Z4961 u79 79),Z1169,Z1169⟩,⟨(R u68 Z1854 68),Z5675,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,Z6410,Z2639,Z2639⟩⟩,⟨⟨Z493,Z3787,(R Z7384 u13 13),Z493⟩,⟨Z1341,(R Z5086 u126 126),Z1341,Z1341⟩,⟨Z2026,(R Z5768 u106 106),Z2026,Z2026⟩,⟨(R u53 Z2820 53),(R Z6732 u13 13),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u32 Z768 32),(R Z4242 u124 124),Z7650,(R u32 Z768 32)⟩,⟨(R u32 Z1501 32),(R Z5307 u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 Z2226 111),(R Z5854 u124 124),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z2999,Z6886,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3378,(R Z7066 u13 13),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),Z4690,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1713,(R Z5503 u124 124),Z1713,Z1713⟩,⟨Z2454,(R Z6234 u13 13),Z2454,Z2454⟩⟩,⟨⟨(R Z329 u79 79),Z3632,Z7243,(R Z329 u79 79)⟩,⟨Z1212,(R Z4995 u79 79),Z1212,Z1212⟩,⟨(R u117 Z1909 117),(R Z5700 u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2671,Z6486,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z557 4),Z3839,Z7437,(R u4 Z557 4)⟩,⟨Z1377,(R Z5175 u124 124),Z1377,Z1377⟩,⟨Z2066,(R (R Z5787 u106 106) u124 124),Z2066,Z2066⟩,⟨Z2878,Z6752,Z2878,Z2878⟩⟩,⟨⟨Z859,Z4368,Z7734,Z859⟩,⟨(R u14 Z1520 14),(R Z5337 u124 124),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2273,(R (R Z5872 u124 124) u126 126),Z2273,Z2273⟩,⟨(R u121 Z3041 121),Z6912,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3456,Z7114,(R u68 Z163 68)⟩,⟨Z1103,(R Z4726 u124 124),Z1103,Z1103⟩,⟨(R Z1764 u106 106),Z5555,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u111 Z2489 111),(R Z6286 u13 13),(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u68 Z365 68),Z3688,(R Z7297 u13 13),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z5018 u79 79) u106 106) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1951,(R Z5722 u124 124),Z1951,Z1951⟩,⟨(R u53 Z2723 53),Z6562,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z644,Z3878,Z7463,Z644⟩,⟨(R u32 Z1401 32),(R Z5219 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u57 Z2089 57),Z5813,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2926 57),(R Z6775 u13 13),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z913,(R Z4544 u124 124),Z7787,Z913⟩,⟨(R u32 Z1562 32),(R Z5400 u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2325 111),Z6014,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u64 Z3170 64),Z6937,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3505,Z7148,(R u65 Z207 65)⟩,⟨Z1137,(R Z4933 u79 79),Z1137,Z1137⟩,⟨Z1816,(R (R Z5584 u124 124) u126 126),Z1816,Z1816⟩,⟨Z2581,Z6334,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z424 65),Z3729,(R Z7343 u13 13),(R u65 Z424 65)⟩,⟨Z1320,(R Z5043 u79 79),Z1320,Z1320⟩,⟨Z1984,(R (R Z5750 u124 124) u126 126),Z1984,Z1984⟩,⟨(R u117 Z2751 117),Z6658,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4104 u79 79),Z7580,(R u14 Z672 14)⟩,⟨(R Z1472 u13 13),(R (R Z5274 u106 106) u124 124),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2161,(R (R Z5835 u124 124) u126 126),Z2161,Z2161⟩,⟨(R u121 Z2942 121),Z6827,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z967,(R Z4588 u106 106),Z967,Z967⟩,⟨(R (R Z1602 u79 79) u96 96),Z5422,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u14 Z2358 14),Z6094,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R u64 Z3270 64),Z6992,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36823 ok36823)
