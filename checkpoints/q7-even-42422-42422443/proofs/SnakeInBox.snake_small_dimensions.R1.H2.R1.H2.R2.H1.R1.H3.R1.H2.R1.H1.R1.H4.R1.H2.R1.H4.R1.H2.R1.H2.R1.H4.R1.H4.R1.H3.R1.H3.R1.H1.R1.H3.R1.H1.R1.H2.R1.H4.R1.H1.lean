import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s32800 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293455) (lf 7969930269934786052116) (lf 90117)) (node (lf 95119098552483) (lf 963883579015348302) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042086981) (lf 98964100251700) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101206689) (lf 124804099981326) (lf 15101206689) (lf 15101206689))) (node (node (lf 1006739467) (lf 3260743) (lf 8560145024297365651492) (lf 1006739467)) (node (lf 33538124898317) (lf 1144040758115811430) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698504387) (lf 15301640276) (lf 14698504387) (lf 14698504387)) (node (lf 614443) (lf 936849884207251512) (lf 614443) (lf 614443))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795094032) (lf 1008923970718318620) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085556937) (lf 8855446073854818779212) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 7305631306099873546252) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 119859250970762) (lf 11677319173) (lf 119859250970762) (lf 119859250970762)) (node (lf 12416622761) (lf 9298167906335885885470) (lf 12416622761) (lf 12416622761)) (node (lf 119311374549144) (lf 139646433427540) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114783975) (lf 7674593210272011567118) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1204359) (lf 3244321) (lf 7010555464011580047382) (lf 1204359)) (node (lf 10847144907794660253702) (lf 125353251864660) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98531217785703672605851654) (lf 125356808634426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705812644005) (lf 124804502634516) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 8560181059691454447664) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 1026919677798285340) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 126458467762266) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194661) (lf 1044959921273897028) (lf 7584194661) (lf 7584194661))) (node (node (lf 810731505810817156) (lf 1089564) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170915) (lf 1080990361923141660) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 113257751412814) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 7010609501709550452748) (lf 958563) (lf 958563))) (node (node (lf 34636831121423) (lf 13691297868) (lf 34636831121423) (lf 34636831121423)) (node (lf 1548349) (lf 139649520484396) (lf 1548349) (lf 1548349)) (node (lf 8389353501) (lf 9298167939321234718810) (lf 8389353501) (lf 8389353501)) (node (lf 2089211) (lf 972855591146553358) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1613957) (lf 3457325) (lf 1044917583902130198) (lf 1613957)) (node (lf 7046766629) (lf 1080981567239487574) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 8855401027962940342330) (lf 5973286983) (lf 5973286983)) (node (lf 131407143297191) (lf 1022421579755667488) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113810124972175) (lf 3375461) (lf 936853182406590526) (lf 113810124972175)) (node (lf 34637904994343) (lf 16912449564) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 131956831289446) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676909) (lf 6789041407241773760524) (lf 15906676909) (lf 15906676909))) (node (node (lf 7895918115861830975622) (lf 10603446279) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 113260301500446) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 8486529207877977800782) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 6493920524759159963662) (lf 2023651) (lf 2023651))) (node (node (lf 10671546511) (lf 15301640197) (lf 10671546511) (lf 10671546511)) (node (lf 103916332548268) (lf 138550143057966) (lf 103916332548268) (lf 103916332548268)) (node (lf 53332690034719) (lf 1135033558257041510) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114783935) (lf 720657310548230164) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1187975) (lf 3359035) (lf 8560136014899087638560) (lf 1187975)) (node (lf 3959791659) (lf 1135026961791287386) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 13691191372) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 1022435873675477028) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957261) (lf 3441009) (lf 8560262142076933308496) (lf 5435957261)) (node (lf 131404458745999) (lf 1008919572671741980) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434569) (lf 9298086866831360507980) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114734831) (lf 7674512144379207122956) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805780629) (lf 1026907585519583262) (lf 10805780629) (lf 10805780629)) (node (lf 12819259559) (lf 8486430102297896402974) (lf 12819259559) (lf 12819259559)) (node (lf 1108004270018969750) (lf 1026940568519524436) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8389566549) (lf 7969669057857863204878) (lf 8389566549) (lf 8389566549))) (node (node (lf 1008894837821472912) (lf 17046757502) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551866527) (lf 837768492375031860) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364353055) (lf 124803965763596) (lf 69825364353055) (lf 69825364353055)) (node (lf 3383707) (lf 828743701605318676) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286727) (lf 3277077) (lf 1044916484390502420) (lf 286727)) (node (lf 125906229436579) (lf 1008919575289135182) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115943860034904068) (lf 8855464075059188760628) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 811043) (lf 1022407285298987028) (lf 811043) (lf 811043))) (node (node (lf 13624254603) (lf 3457357) (lf 8560081975002093977638) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 10603446300) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436448843) (lf 16912449620) (lf 5436448843) (lf 5436448843)) (node (lf 2056429) (lf 1022424880169648188) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 1135024762163740700) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353737) (lf 1026932873280389196) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194289) (lf 8560009903114404757516) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214830101) (lf 837768495663366196) (lf 2214830101) (lf 2214830101)) (node (lf 34638710399027) (lf 102266124582956) (lf 34638710399027) (lf 34638710399027)) (node (lf 12765696389844703002698) (lf 9298140915524447191126) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2023655) (lf 792711606051405838) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597579) (lf 3195173) (lf 7010609507207108591638) (lf 1597579)) (node (lf 11745419427) (lf 9060679764) (lf 11745419427) (lf 11745419427)) (node (lf 118211393151171) (lf 138550948364346) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 1130507970141470742) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 774698310208405636) (lf 3277145) (lf 8560145035292481929272) (lf 774698310208405636)) (node (lf 130304812884133) (lf 927843783054671900) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697804) (lf 139652607492186) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8389501029) (lf 1044959921408114758) (lf 8389501029) (lf 8389501029))) (node (node (lf 47830836371475) (lf 117653515763717) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466515) (lf 1144046255204073500) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 8265105228598277226574) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 8560136003903971360780) (lf 974931) (lf 974931))) (node (node (lf 52228882882575) (lf 13825531982) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064438813) (lf 102266258800686) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389402701) (lf 1144034160576233562) (lf 8389402701) (lf 8389402701)) (node (lf 8389566525) (lf 6789077440436839301140) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 581639) (lf 3457327) (lf 738678306127511584) (lf 581639)) (node (lf 11342766245) (lf 1135024762768031830) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 9298140900131284402234) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 1022435873407041568) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6420178585566483398790) (lf 3539301) (lf 936856480941473860) (lf 6420178585566483398790)) (node (lf 91277957943850287122169894) (lf 963882476215304220) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967695) (lf 16107110512) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 7969633027961332547596) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 927828389891653637) (lf 3825410071) (lf 3825410071)) (node (lf 6936804533563976614036) (lf 123155906297886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511405016791359471638) (lf 9371981930616901648462) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056403) (lf 7231790287708884205582) (lf 2056403) (lf 2056403))) (node (node (lf 855771900802154638) (lf 16107217008) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1135011022429913260) (lf 9298086850338686091310) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825498701903) (lf 1022398488668962828) (lf 69825498701903) (lf 69825498701903)) (node (lf 17114833121) (lf 738671709057744916) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1187973) (lf 3522875) (lf 7305793446681575456800) (lf 1187973)) (node (lf 11745468587) (lf 1144037459715145824) (lf 11745468587) (lf 11745468587)) (node (lf 6107537483) (lf 117661569302606) (lf 6107537483) (lf 6107537483)) (node (lf 8855486620552901755048) (lf 936839988602601510) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956877) (lf 3359091) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651726) (lf 113257751363612) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418129) (lf 1026932871938080844) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 5903633720499123699724) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563942553) (lf 86870345056286) (lf 14563942553) (lf 14563942553)) (node (lf 16577454231) (lf 963857187447930910) (lf 16577454231) (lf 16577454231)) (node (lf 66526426882133) (lf 1135030259721961556) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852433461) (lf 6125039686479826386958) (lf 7852433461) (lf 7852433461))) (node (node (lf 123156108083344) (lf 963882479369502796) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551768223) (lf 117659824472116) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510338129) (lf 1022399588314824718) (lf 6510338129) (lf 6510338129)) (node (lf 3260681) (lf 7969840197942238478356) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3211543) (lf 7010483406417541988374) (lf 286739)) (node (lf 6641602578041397330052) (lf 113258624122958) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 1080962874669400116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 1022420479438716948) (lf 1859747) (lf 1859747))) (node (node (lf 1400971) (lf 3211601) (lf 936839988267057190) (lf 1400971)) (node (lf 90673421238059478307602444) (lf 1134993975837704220) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5167947789) (lf 125358687682646) (lf 5167947789) (lf 5167947789)) (node (lf 1958091) (lf 1044959920737026108) (lf 1958091) (lf 1958091))) (node (node (lf 1466515) (lf 3383707) (lf 1466515) (lf 1466515)) (node (lf 1080961229026295952) (lf 119854821228572) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855378520966094717072) (lf 1080976068808933452) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177937) (lf 7010555458514021908492) (lf 16175177937) (lf 16175177937))) (node (node (lf 33537050976269) (lf 12482723845) (lf 33537050976269) (lf 33537050976269)) (node (lf 11585104750433446281258) (lf 117659287601196) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6510305357) (lf 8486529212276024311894) (lf 6510305357) (lf 6510305357)) (node (lf 13872496543863466164280) (lf 8560117990604973473806) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 7969849206241004863510) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 139647037456468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 8043699252721969889338) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 1022435872735952918) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3490139) (lf 7969876248729490063420) (lf 1171471)) (node (lf 8707709976289488486564) (lf 688156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523139655) (lf 15033368672) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389500973) (lf 118753900347480) (lf 8389500973) (lf 8389500973))) (node (node (lf 118207768879251) (lf 125353386082332) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538930286629) (lf 95668115193886) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973385285) (lf 963883578008715342) (lf 5973385285) (lf 5973385285)) (node (lf 679987) (lf 7305793435686459179020) (lf 679987) (lf 679987))) (node (node (lf 10551960982613844549646) (lf 1106004) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 68723570810925) (lf 11677630510) (lf 68723570810925) (lf 68723570810925)) (node (lf 5704884253) (lf 1144037459111116896) (lf 5704884253) (lf 5704884253)) (node (lf 1139548161054703804) (lf 6051252713483388846100) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1630343) (lf 3260721) (lf 792721501656055840) (lf 1630343)) (node (lf 11879653541) (lf 1008926172358901850) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 113263388508236) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498665) (lf 1022408385884373028) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7600842271574514024582) (lf 3457383) (lf 1044942872669569092) (lf 7600842271574514024582)) (node (lf 105015240155303) (lf 1035940071326973980) (lf 105015240155303) (lf 105015240155303)) (node (lf 936862535504150670) (lf 17046683768) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584210991) (lf 6051198665889813790732) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972893717) (lf 86870478979102) (lf 5972893717) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 10604183582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 981902372551442516) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 8559955861018387841038) (lf 1728691) (lf 1728691))) (node (node (lf 87046200935750735069642768) (lf 1106040) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216705583) (lf 1135002771931168814) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 1022408384273760268) (lf 69825364451415) (lf 69825364451415)) (node (lf 17047716080) (lf 7674638249566820237332) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 1253521) (lf 3195205) (lf 891800693458386976) (lf 1253521)) (node (lf 11745452195) (lf 125353386246244) (lf 11745452195) (lf 11745452195)) (node (lf 99739700883462732043010058) (lf 126457662455886) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 909421) (lf 1022424879364341808) (lf 909421) (lf 909421))) (node (node (lf 10805715085) (lf 3539315) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688749) (lf 119852807913500) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573325) (lf 1144026463994544204) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040714415) (lf 7231799293808627335180) (lf 16040714415) (lf 16040714415))) (node (node (lf 12550660235) (lf 1144001175697211422) (lf 12550660235) (lf 12550660235)) (node (lf 1107986675349635222) (lf 8043744273325080887326) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426865689) (lf 1135032458745249876) (lf 66526426865689) (lf 66526426865689)) (node (lf 138554908639412) (lf 7010483402019495477262) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 12013838499) (lf 1026932874287022156) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 126455917625396) (lf 13356277955) (lf 13356277955)) (node (lf 6510288977) (lf 1022413881966198798) (lf 6510288977) (lf 6510288977)) (node (lf 3195149) (lf 7969849205141493235732) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 6125057705276382412822) (lf 1204357)) (node (lf 8412526040113757855876) (lf 117656670355540) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 12482936890) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 936830092997951508) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 42333143965709) (lf 3391829) (lf 7969849220534656024624) (lf 42333143965709)) (node (lf 95119232770189) (lf 927837185984806940) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 138552827412566) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 1022425980218163268) (lf 2056395) (lf 2056395))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840803) (lf 1135030259721961500) (lf 3959840803) (lf 3959840803)) (node (lf 1728595) (lf 963883575726997582) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 6936804511016068513804) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302559) (lf 918836587625283642) (lf 1302559) (lf 1302559)) (node (lf 12685107379) (lf 126455380754476) (lf 12685107379) (lf 12685107379)) (node (lf 8389353557) (lf 9298194958719975735382) (lf 8389353557) (lf 8389353557)) (node (lf 1040507) (lf 855762000834707470) (lf 1040507) (lf 1040507)))) (node (node (node (lf 565253) (lf 3309863) (lf 8560172038198548529174) (lf 565253)) (node (lf 3825541159) (lf 1008923973335646294) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489704943750) (lf 8855364999165921312826) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 1022408385615937568) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 972880879913992252) (lf 81604190059559036492267526)) (node (lf 8707709976289488437388) (lf 15301640220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104501263) (lf 131956697071716) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177933) (lf 5460875833932270125068) (lf 16175177933) (lf 16175177933))) (node (node (lf 10671546515) (lf 810734803271188510) (lf 10671546515) (lf 10671546515)) (node (lf 33538661720085) (lf 9371756724247253647390) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974708232082422267924) (lf 981897976518230094) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007267) (lf 936825694615896076) (lf 2007267) (lf 2007267))) (node (node (lf 12819112095) (lf 14362402902) (lf 12819112095) (lf 12819112095)) (node (lf 103916399665325) (lf 125356003328046) (lf 103916399665325) (lf 103916399665325)) (node (lf 12839492374437837766684) (lf 9298240002412830916708) (lf 12839492374437837766684) (lf 12839492374437837766684)) (node (lf 14093884496544902398014) (lf 7010483405318030360596) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 335897) (lf 3178809) (lf 7010609512704666730528) (lf 335897)) (node (lf 15637815465) (lf 1080983766262743130) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 123158993305676) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738601) (lf 1022424878559035428) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288473615) (lf 3539307) (lf 972886377472131142) (lf 3288473615)) (node (lf 131403519221903) (lf 1144026463994478620) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071970524325265550) (lf 8265069198701746569292) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523735119) (lf 6936642381429482881036) (lf 8523735119) (lf 8523735119))) (node (node (lf 10268893333) (lf 981871589245796382) (lf 10268893333) (lf 10268893333)) (node (lf 12819308711) (lf 9298077834343338311710) (lf 12819308711) (lf 12819308711)) (node (lf 1108004270019068102) (lf 117655797940308) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121131109) (lf 6789077437138304417806) (lf 8121131109) (lf 8121131109))) (node (node (lf 10625756950164750401552) (lf 16912539772) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819325087) (lf 9298194936729743179822) (lf 12819325087) (lf 12819325087)) (node (lf 69825364451359) (lf 1022424876948422668) (lf 69825364451359) (lf 69825364451359)) (node (lf 16913400032) (lf 7010591491709087449108) (lf 16913400032) (lf 16913400032)))) (node (node (node (lf 1646745) (lf 3342661) (lf 8560226086891635212320) (lf 1646745)) (node (lf 12550758539) (lf 1080990363332509798) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 139651802185806) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 124806381682736) (lf 909411) (lf 909411))) (node (node (lf 14027071633) (lf 3424633) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672337) (lf 131948912214044) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595529) (lf 8265123241897275113548) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722499121) (lf 6789122472035066576908) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14698373259) (lf 963864887183458348) (lf 14698373259) (lf 14698373259)) (node (lf 66524279119913) (lf 9371909846634584522782) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709622509769) (lf 131949449314388) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147479) (lf 720654012013346830) (lf 8121147479) (lf 8121147479))) (node (node (lf 55528894341157) (lf 1144026464464650316) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 139650057355316) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738332016672) (lf 936826794463068174) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162383) (lf 882786897133862932) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 936830092662407188) (lf 155653)) (node (lf 125905424130211) (lf 981897977390645326) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926090784102505085681668) (lf 1135006070466052148) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709555343520) (lf 1044959917650018318) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 9597722763) (lf 3293511) (lf 7674728330355460833316) (lf 9597722763)) (node (lf 26941055082509) (lf 1144046255673950320) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 15435874388) (lf 14698504331) (lf 14698504331)) (node (lf 109412288176133264657432618) (lf 1022431476971077688) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914660876304) (lf 1026938369496236060) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353741) (lf 9298167931624653324364) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194345) (lf 7674566187574735667212) (lf 16175194345) (lf 16175194345))) (node (node (lf 119859250872458) (lf 11678031918) (lf 119859250872458) (lf 119859250872458)) (node (lf 12416622745) (lf 9298194927933650157598) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905540248) (lf 1144052852273938516) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783959) (lf 747675609777618958) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335431) (lf 3277089) (lf 792716004097916950) (lf 1335431)) (node (lf 11342766243) (lf 125353386082388) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821732469624815622) (lf 126456320278586) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 1044959918052671508) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000834017453136398098436) (lf 3473751) (lf 972874282844225584) (lf 81000834017453136398098436)) (node (lf 130304812916909) (lf 1035926877187244060) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062963875027697860) (lf 131956025983066) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389533805) (lf 1022431477910601798) (lf 8389533805) (lf 8389533805))) (node (node (lf 98966046916740) (lf 229383) (lf 98966046916740) (lf 98966046916740)) (node (lf 12148170899) (lf 126451891093532) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1135020364117213262) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 7674692288364302270476) (lf 958515) (lf 958515))) (node (node (lf 52229017165839) (lf 13691314252) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064504365) (lf 1135001672419541036) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510256205) (lf 8855473103149164445786) (lf 6510256205) (lf 6510256205)) (node (lf 2056411) (lf 1044913185855619086) (lf 2056411) (lf 2056411)))) (node (node (node (lf 122887) (lf 3522861) (lf 6789140497428692369440) (lf 122887)) (node (lf 3825606697) (lf 1080981567373705302) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 963872582892437562) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394310) (lf 1022424878290599968) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 96217938911371) (lf 3391845) (lf 972881979425620030) (lf 96217938911371)) (node (lf 26941189316623) (lf 17046683676) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 15436021862) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484301) (lf 6936615359831718608908) (lf 16980484301) (lf 16980484301))) (node (node (lf 1253401) (lf 10604306462) (lf 1253401) (lf 1253401)) (node (lf 134702859493557) (lf 10603888670) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232641372183) (lf 9371972923417646891086) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 6789068429939049660430) (lf 2023635) (lf 2023635))) (node (node (lf 12819095703) (lf 15301910628) (lf 12819095703) (lf 12819095703)) (node (lf 1135011022429913260) (lf 139649654702126) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690001999) (lf 1144040757646000230) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114718399) (lf 8560009907512451268628) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1253511) (lf 3391803) (lf 7969849211738563002400) (lf 1253511)) (node (lf 3959808043) (lf 1144034161046044762) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 138552156323916) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 1044959919126413348) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288604689) (lf 3457393) (lf 1044949469739335760) (lf 3288604689)) (node (lf 7010555477762724118670) (lf 1026933971449659420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192783) (lf 963882476215369804) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 7969660049559096819724) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416393365) (lf 1035914784640122910) (lf 12416393365) (lf 12416393365)) (node (lf 12819259543) (lf 927828392710619166) (lf 12819259543) (lf 12819259543)) (node (lf 1108003719927611542) (lf 1080983764853276756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566517) (lf 675618015739559950) (lf 8389566517) (lf 8389566517))) (node (node (lf 123156108132504) (lf 927853682350473292) (lf 123156108132504) (lf 123156108132504)) (node (lf 12819226783) (lf 112162266251316) (lf 12819226783) (lf 12819226783)) (node (lf 105785658228184424664186958) (lf 1044959917515800588) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3178761) (lf 7010609506107596963860) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 6493974572352735019030) (lf 155659)) (node (lf 99517413531813) (lf 1026933973664432206) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311491) (lf 1026919679140855860) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 1022408384810631188) (lf 1876195) (lf 1876195))) (node (node (lf 1171595) (lf 3440975) (lf 8560118003799113007142) (lf 1171595)) (node (lf 90673421238059478307651620) (lf 927828389891653660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436448837) (lf 17046683732) (lf 5436448837) (lf 5436448837)) (node (lf 1941707) (lf 1022431477239513148) (lf 1941707) (lf 1941707))) (node (node (lf 1237139) (lf 3473789) (lf 1237139) (lf 1237139)) (node (lf 797232803100295312) (lf 1144031961552699420) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132506252353681) (lf 8855473095452583051340) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177961) (lf 7674584201973245181964) (lf 16175177961) (lf 16175177961))) (node (node (lf 33537319477261) (lf 12080685108) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178124558541550665770) (lf 112161729380396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14698569931) (lf 9371927891819419615318) (lf 14698569931) (lf 14698569931)) (node (lf 2023639) (lf 8560081961807954444302) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335443) (lf 3227941) (lf 846759199626461206) (lf 1335443)) (node (lf 127005338427555) (lf 138546787287045) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486173379) (lf 139650460008506) (lf 127007486173379) (lf 127007486173379)) (node (lf 8707908163813707907236) (lf 1022424877619511318) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 918813498284261508) (lf 3391835) (lf 7969876246530466807864) (lf 918813498284261508)) (node (lf 130303739076749) (lf 1135009369000722460) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 125359358771296) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693645) (lf 1022435876628267088) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256524826167014998022) (lf 117656670355484) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550824099) (lf 139646433427484) (lf 12550824099) (lf 12550824099)) (node (lf 981902380672499858) (lf 8412679181188222074958) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974899) (lf 7674701295563557027852) (lf 974899) (lf 974899))) (node (node (lf 52231030431767) (lf 688133) (lf 52231030431767) (lf 52231030431767)) (node (lf 68723570860077) (lf 9297996778346138517550) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510190621) (lf 8486529217773582450784) (lf 6510190621) (lf 6510190621)) (node (lf 14020088513050675347516) (lf 6936651393026784149524) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1171591) (lf 3178801) (lf 6936768493214165762080) (lf 1171591)) (node (lf 11879653543) (lf 1144031962022789206) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 1026922977675739194) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 124805307940896) (lf 1908841) (lf 1908841))) (node (node (lf 7600770206283894702214) (lf 3359079) (lf 8560226106682844512324) (lf 7600770206283894702214)) (node (lf 91277957943850287122169870) (lf 981896874993221660) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 138554572243056) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211047) (lf 639588119208902668) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972893719) (lf 927828393583034398) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 125354929586206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 9298239990318203011150) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056371) (lf 7674512145478718750734) (lf 2056371) (lf 2056371))) (node (node (lf 1318945) (lf 16107044871) (lf 1318945) (lf 1318945)) (node (lf 138551150149804) (lf 9371873826633658515502) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332689936415) (lf 1022399588180606988) (lf 53332689936415) (lf 53332689936415)) (node (lf 17114734817) (lf 6494001592850987663380) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1253509) (lf 3244349) (lf 7674728328156437577760) (lf 1253509)) (node (lf 11611234467) (lf 1035953267547095140) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 119860592590926) (lf 6107553867) (lf 6107553867)) (node (lf 1049465172316979368) (lf 1022431475763118118) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805715087) (lf 3391859) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715618958) (lf 1135020364117164060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553310987325458780586000) (lf 1035940071327039564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 6789077436038792790028) (lf 16040911023) (lf 16040911023))) (node (node (lf 14564139161) (lf 86870479274014) (lf 14564139161) (lf 14564139161)) (node (lf 855785096216887446) (lf 981871586225848350) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66526963769431) (lf 1035953265466703956) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549861) (lf 6493974567954688507918) (lf 16980549861) (lf 16980549861))) (node (node (lf 2617548835) (lf 963882479503720524) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196232862) (lf 119858847760436) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6510338081) (lf 1022405085873045518) (lf 6510338081) (lf 6510338081)) (node (lf 3293449) (lf 846758100114833428) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548899) (lf 3227927) (lf 7969714098252183502870) (lf 548899)) (node (lf 8412490009117514285188) (lf 1135020364721520718) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 1144013269855305780) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 855765299705135124) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 3244369) (lf 8560118009296671146032) (lf 1663115)) (node (lf 103915728511147) (lf 1144001175226662940) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827885064449117683724) (lf 126458199326806) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958059) (lf 1022424880303865918) (lf 1958059) (lf 1958059))) (node (node (lf 1728659) (lf 3408255) (lf 1728659) (lf 1728659)) (node (lf 1080961228892078224) (lf 1135026961187029020) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855446076609906966672) (lf 9372026965513663807564) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177905) (lf 7231916387398939181068) (lf 16175177905) (lf 16175177905))) (node (node (lf 1946329101) (lf 12483338298) (lf 1946329101) (lf 1946329101)) (node (lf 11585104751532957909034) (lf 119858310889516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8389402715) (lf 9298185951520720978006) (lf 8389402715) (lf 8389402715)) (node (lf 13872496543863466033208) (lf 846754801579950094) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 106501) (lf 3211559) (lf 855766398881218582) (lf 106501)) (node (lf 1384489) (lf 981902375437156438) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 918836586618650682) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 124804636852246) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 25840603766799) (lf 3539291) (lf 882808887366418492) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 14362001436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784583) (lf 138553498501216) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315497005) (lf 124809066037336) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671562903) (lf 126452897726492) (lf 10671562903) (lf 10671562903)) (node (lf 33538930286613) (lf 7600842271570151194654) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973385237) (lf 9298122896727891165262) (lf 5973385237) (lf 5973385237)) (node (lf 111830139851395718072385586) (lf 7969876222341210996748) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10551960982613777367054) (lf 14362001413) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723570810909) (lf 117659421818926) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389304349) (lf 1035953266674679908) (lf 8389304349) (lf 8389304349)) (node (lf 2089087) (lf 6493974571253223391252) (lf 2089087) (lf 2089087)))) (node (node (node (lf 204817) (lf 3309873) (lf 6936804522011184791584) (lf 204817)) (node (lf 12416524453) (lf 1026940570734198874) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 13690896460) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642343) (lf 1022413883442593828) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187857) (lf 3359083) (lf 7969930297422576746566) (lf 1187857)) (node (lf 97318524477583) (lf 1080976068271767580) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 139654889193596) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735143) (lf 6124985642184786214924) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825475609) (lf 963857187447488517) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424645268) (lf 138549069316126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 1026938369496236116) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056518695862450) (lf 5903633721598635327502) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10625756950164884652056) (lf 16912449541) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 69823216705567) (lf 9298122879135705120814) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909938719) (lf 792710506875322380) (lf 52232909938719) (lf 52232909938719)) (node (lf 17047716064) (lf 7969786154746709934100) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 1384593) (lf 3227973) (lf 8560181050895361425440) (lf 1384593)) (node (lf 12550791339) (lf 1135032459483644004) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 131955220676686) (lf 13893214411) (lf 13893214411)) (node (lf 893027) (lf 1022425978875985968) (lf 893027) (lf 893027))) (node (node (lf 11879456909) (lf 3252619) (lf 11879456909) (lf 11879456909)) (node (lf 62125695688745) (lf 123151745450012) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595533) (lf 8486466156383682871372) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762097385646) (lf 7969669056758351577100) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14698143883) (lf 1144001175831429150) (lf 14698143883) (lf 14698143883)) (node (lf 1107989974287171734) (lf 8265105202209998159902) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103971162662587912732344344) (lf 1080990361923141716) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023543) (lf 7305631307199385174030) (lf 2023543) (lf 2023543))) (node (node (lf 11476983971) (lf 1035940073407561804) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 131953475846196) (lf 13624713411) (lf 13624713411)) (node (lf 6510288929) (lf 1022418280012775438) (lf 6510288929) (lf 6510288929)) (node (lf 3244301) (lf 855765299369590804) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 7010501420816051503126) (lf 1335429)) (node (lf 1368103) (lf 117656804573268) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 117660227125306) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678058756990325784612) (lf 1022431474555158548) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 42334217805837) (lf 3424597) (lf 855780692532379696) (lf 42334217805837)) (node (lf 103915460059277) (lf 1080959575597105180) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 139652339056726) (lf 130306155323589) (lf 130306155323589)) (node (lf 1663147) (lf 1022431477776384068) (lf 1663147) (lf 1663147))) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959840787) (lf 1035953265466703900) (lf 3959840787) (lf 3959840787)) (node (lf 5839167571) (lf 981897974504915022) (lf 5839167571) (lf 5839167571)) (node (lf 16174948529) (lf 7010591487311040937996) (lf 16174948529) (lf 16174948529))) (node (node (lf 18144022421519) (lf 963872583764852794) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685107371) (lf 131952938975276) (lf 12685107371) (lf 12685107371)) (node (lf 6107602973) (lf 1135024762164019286) (lf 6107602973) (lf 6107602973)) (node (lf 1007707) (lf 891790797853736974) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1155205) (lf 3375405) (lf 891795195900248086) (lf 1155205)) (node (lf 7046766631) (lf 1026938371710943318) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 9298086856935755857978) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 1022413883174158368) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81605370651179753903570950) (lf 3342687) (lf 882809986878046270) (lf 81605370651179753903570950)) (node (lf 1433647) (lf 15435874332) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 15301804132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177901) (lf 5534662810227242549260) (lf 16175177901) (lf 16175177901))) (node (node (lf 118208171532435) (lf 837756401035460638) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025196665124454420) (lf 102265185058846) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 9298140911126400680014) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 972854491634925580) (lf 2007251) (lf 2007251))) (node (node (lf 88521357582479) (lf 14630821978) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021045) (lf 126455514972206) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690034775) (lf 1135032458745413732) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544365527102) (lf 7305631310497920057364) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 598041) (lf 3227961) (lf 7674692299359418548256) (lf 598041)) (node (lf 15637881001) (lf 1080983766396960858) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 125358016593996) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642313) (lf 1022425978070679588) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5435957263) (lf 3285391) (lf 8560262136579375169606) (lf 5435957263)) (node (lf 105015105904783) (lf 113255335444508) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 8412643151291691417676) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 7010429357724455305228) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805780631) (lf 1008893186875850782) (lf 10805780631) (lf 10805780631)) (node (lf 12819308695) (lf 7896134291938117009438) (lf 12819308695) (lf 12819308695)) (node (lf 972895731106496662) (lf 1135024762163740756) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121131093) (lf 6936651389728249266190) (lf 8121131093) (lf 8121131093))) (node (node (lf 123705863954585) (lf 17046683653) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325179) (lf 1135002771931463726) (lf 17114325179) (lf 17114325179)) (node (lf 69825364418639) (lf 1022425976460066828) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293443) (lf 7231952420594004721684) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1646761) (lf 3162439) (lf 972865486751203360) (lf 1646761)) (node (lf 6862972516324592599178) (lf 1080990363466727526) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 14362001492) (lf 13893198019) (lf 13893198019)) (node (lf 909387) (lf 1044959919931719728) (lf 909387) (lf 909387))) (node (node (lf 14027202705) (lf 3449251) (lf 14027202705) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 138546787287068) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353743) (lf 8412697194487219961932) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 6936696424625011425292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 102265185779850) (lf 1026915281966759980) (lf 102265185779850) (lf 102265185779850)) (node (lf 66524279119897) (lf 8265123216608507674654) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622509721) (lf 1135039055815114836) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800679) (lf 8560009904213916385294) (lf 8523800679) (lf 8523800679))) (node (node (lf 88253503491431971867082756) (lf 1144026464598868044) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 8043699249423435006004) (lf 14161633475) (lf 14161633475)) (node (lf 15101272273) (lf 1022431474152505358) (lf 15101272273) (lf 15101272273)) (node (lf 3211535) (lf 7674737328758622568468) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 8560226080294565445652) (lf 286725)) (node (lf 99517413499043) (lf 981897977524863054) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 1144013269855010868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827491) (lf 1022399588717477908) (lf 827491) (lf 827491))) (node (node (lf 1155211) (lf 3342663) (lf 6789194543922755797030) (lf 1155211)) (node (lf 33538393350157) (lf 139646903238776) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043708269824413548682) (lf 16107044948) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958125) (lf 1022435875017654328) (lf 1958125) (lf 1958125))) (node (node (lf 1220755) (lf 3391869) (lf 1220755) (lf 1220755)) (node (lf 132503030849709) (lf 1035945568885194780) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556881) (lf 8486529206778466173004) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074449) (lf 7969714092754625363980) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143888187405) (lf 11677319175) (lf 18143888187405) (lf 18143888187405)) (node (lf 101716906541208) (lf 95669054717996) (lf 101716906541208) (lf 101716906541208)) (node (lf 123159866572952) (lf 8265123247394833252438) (lf 123159866572952) (lf 123159866572952)) (node (lf 2089207) (lf 7010555459613533536270) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1204363) (lf 3326241) (lf 7010591492808599076886) (lf 1204363)) (node (lf 11745435815) (lf 126452897726548) (lf 11745435815) (lf 11745435815)) (node (lf 118211393167559) (lf 131953878499386) (lf 118211393167559) (lf 118211393167559)) (node (lf 134705543946405) (lf 1022405086409916438) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 112711552835723) (lf 3211609) (lf 1044931877553291312) (lf 112711552835723)) (node (lf 130304007577741) (lf 1135006070465789980) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 14630715482) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194637) (lf 1022435875957178438) (lf 7584194637) (lf 7584194637))) (node (node (lf 98966248267908) (lf 1105948) (lf 98966248267908) (lf 98966248267908)) (node (lf 1532083) (lf 1135033558256893980) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 1144027563506171982) (lf 14430134419) (lf 14430134419)) (node (lf 1007735) (lf 7969840193544191967244) (lf 1007735) (lf 1007735))) (node (node (lf 52231030448159) (lf 13825064965) (lf 52231030448159) (lf 52231030448159)) (node (lf 33539064504349) (lf 98967723868206) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389402709) (lf 1035947769116541018) (lf 8389402709) (lf 8389402709)) (node (lf 2056379) (lf 5903633724897170210836) (lf 2056379) (lf 2056379)))) (node (node (node (lf 188423) (lf 3408175) (lf 6936714450018637217824) (lf 188423)) (node (lf 7046832169) (lf 117656670634070) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 9298122885732774887482) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394278) (lf 1022425977802244128) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113810124955787) (lf 3424613) (lf 7674737355146901635140) (lf 113810124955787)) (node (lf 34637904994319) (lf 927853678659469340) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 138553901154406) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484269) (lf 7010402336126691033100) (lf 16980484269) (lf 16980484269))) (node (node (lf 1677910037) (lf 918821194328277022) (lf 1677910037) (lf 1677910037)) (node (lf 101716973625493) (lf 117658348077086) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 8855473096552094679118) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023603) (lf 6936642382528994508814) (lf 2023603) (lf 2023603))) (node (node (lf 12819095695) (lf 15436128358) (lf 12819095695) (lf 12819095695)) (node (lf 138551150198964) (lf 9298077843139431333934) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825498701911) (lf 1135039055815180400) (lf 69825498701911) (lf 69825498701911)) (node (lf 1148555360443678910) (lf 6493992585651732906004) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1384583) (lf 3440955) (lf 855771896439357472) (lf 1384583)) (node (lf 3959775267) (lf 1035951068658057312) (lf 3959775267) (lf 3959775267)) (node (lf 1663051) (lf 139651667968076) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 1022413883576811558) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5436088337) (lf 3482023) (lf 1044953867785846872) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 1035941170838618140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434513) (lf 981896874993287244) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194287) (lf 666609716973174796) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563877013) (lf 1080950780913909790) (lf 14563877013) (lf 14563877013)) (node (lf 12819161239) (lf 9298086841542593069086) (lf 12819161239) (lf 12819161239)) (node (lf 1777753) (lf 1135026961187029076) (lf 1777753) (lf 1777753)) (node (lf 7852564565) (lf 8559964868217642598414) (lf 7852564565) (lf 7852564565))) (node (node (lf 123156108132496) (lf 927853682484691020) (lf 123156108132496) (lf 123156108132496)) (node (lf 17114325167) (lf 113261777895476) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 1022398488803180558) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 7231970434992514236436) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286731) (lf 3326229) (lf 6789122477532624715798) (lf 286731)) (node (lf 125905692598437) (lf 1035941172919189582) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 8855473082258443518004) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892579) (lf 1022413882368851988) (lf 1892579) (lf 1892579))) (node (node (lf 11476787339) (lf 3457359) (lf 846767995719483430) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 981871586225405980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 119861129461846) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 972880880249536572) (lf 1941675) (lf 1941675))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026328744) (lf 1008926169741606940) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8855446076609906966728) (lf 1035940072535146572) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057856721) (lf 6789194529629104635916) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214830093) (lf 963869285229969460) (lf 2214830093) (lf 2214830093)) (node (lf 11585104751533025091634) (lf 113261241024556) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 137453652033738) (lf 8855446079352376918102) (lf 137453652033738) (lf 137453652033738)) (node (lf 66527500640313) (lf 7010591488410552565774) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597587) (lf 3260709) (lf 7231979443291280621590) (lf 1597587)) (node (lf 15503515811) (lf 138546787287047) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044291) (lf 7600977394952135344186) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003056068993060733092) (lf 1022425977131155478) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 918828891447050372) (lf 3440987) (lf 972878680890736696) (lf 918828891447050372)) (node (lf 130304812884109) (lf 13690830876) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027648652) (lf 126458870415456) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7315693613) (lf 124808529166416) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517438318590189256710) (lf 117656804573212) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 1144052852273938460) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 8486466157483194499150) (lf 48933972369477) (lf 48933972369477)) (node (lf 811091) (lf 7969849200743446724620) (lf 811091) (lf 811091))) (node (node (lf 52231030431759) (lf 1089620) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860061) (lf 112161863598126) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389402653) (lf 8855464099248444571744) (lf 8389402653) (lf 8389402653)) (node (lf 16980549821) (lf 7010438369321756573716) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1237127) (lf 3211569) (lf 7010555469509138186272) (lf 1237127)) (node (lf 12416524455) (lf 1144031962157006934) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 9298194943326812946490) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 137999447474208) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7600842263877932630150) (lf 3408231) (lf 972885277960503364) (lf 7600842263877932630150)) (node (lf 91277957943849737030778894) (lf 1008918473160097820) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 139654083887216) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523751535) (lf 5534689831825006821388) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214797333) (lf 927828393717252126) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759956) (lf 126454441230366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1144027563506466894) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 7969660050658608447502) (lf 1859795) (lf 1859795))) (node (node (lf 53328528793629) (lf 16107233392) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564735) (lf 1026916379263664174) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 1022405085738827788) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980517089) (lf 6936768486617095995412) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 1384581) (lf 3350935) (lf 8560172043696106668064) (lf 1384581)) (node (lf 12550774955) (lf 1035953267681312868) (lf 12550774955) (lf 12550774955)) (node (lf 6107521091) (lf 123159127523406) (lf 6107521091) (lf 6107521091)) (node (lf 1080992019110232232) (lf 1022435873809694758) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11879456911) (lf 3424627) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959233624260750) (lf 1144027563506122780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461298454544) (lf 112158239785036) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718415) (lf 6936651388628737638412) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550660243) (lf 1134993976442454046) (lf 12550660243) (lf 12550660243)) (node (lf 1107989974287270054) (lf 1026907583170641950) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526963769429) (lf 1080989262411497556) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549813) (lf 6789122473134578204686) (lf 16980549813) (lf 16980549813))) (node (node (lf 11208532131) (lf 981896877879017548) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 123157382692916) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1022407284896333838) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326217) (lf 8560136008302017871892) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 720658410059857942) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1144027563976278094) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 112162668904506) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139018789) (lf 1022424877485293588) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155085) (lf 3342673) (lf 7969840213335401267248) (lf 1155085)) (node (lf 97318390292621) (lf 11543085084) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 131955757547606) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859787) (lf 936853182742134846) (lf 1859787) (lf 1859787))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 1144034160575987740) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906933904) (lf 1135019264605880396) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175145169) (lf 7674638245168773726220) (lf 16175145169) (lf 16175145169))) (node (node (lf 4093878293) (lf 12482723847) (lf 4093878293) (lf 4093878293)) (node (lf 105016045559987) (lf 123156845821996) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510305309) (lf 8855473100950141190230) (lf 6510305309) (lf 6510305309)) (node (lf 113643491687329514818043960) (lf 7305766415188206534670) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 172037) (lf 3227943) (lf 8560145016600784257046) (lf 172037)) (node (lf 2751782949) (lf 981902375571374166) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 9298077849736501100602) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 1044959918186889238) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 25840603750411) (lf 3244381) (lf 7969885255928744820796) (lf 25840603750411)) (node (lf 8707709976289488486540) (lf 14630469660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 139653010145376) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177957) (lf 1044959922616074328) (lf 16175177957) (lf 16175177957))) (node (node (lf 118208171548823) (lf 9060679708) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638464533) (lf 6862999530218191224862) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 9371909873022863589454) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 882782499087351820) (lf 2023669) (lf 2023669))) (node (node (lf 10805829783) (lf 14362386518) (lf 10805829783) (lf 10805829783)) (node (lf 68723570745373) (lf 119858445107246) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389238813) (lf 9298194966416557129828) (lf 8389238813) (lf 8389238813)) (node (lf 14093884496544902529118) (lf 6789122476433113088020) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 335889) (lf 3375413) (lf 7010591498306157215776) (lf 335889)) (node (lf 15637749925) (lf 1026940570868416602) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 117661435084876) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243881) (lf 1022418281489170468) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1140973581) (lf 3391851) (lf 936857580453101638) (lf 1140973581)) (node (lf 131403519221927) (lf 112158239719452) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074416656526) (lf 927853679062138956) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7449927759) (lf 6493920523659648335884) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972959257) (lf 963857190602063902) (lf 5972959257) (lf 5972959257)) (node (lf 12819308723) (lf 139648580960286) (lf 12819308723) (lf 12819308723)) (node (lf 118211661586583) (lf 1035945568885194836) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 6124994650483552600078) (lf 2007157) (lf 2007157))) (node (node (lf 10625756950164884652048) (lf 16912523388) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823216607263) (lf 981880384332185646) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825364451407) (lf 1022413881831981068) (lf 69825364451407) (lf 69825364451407)) (node (lf 139654890127584) (lf 792714904586289172) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 1646737) (lf 3260741) (lf 7969930276531855818784) (lf 1646737)) (node (lf 11745452171) (lf 1144039658604183652) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 13825409102) (lf 13758980291) (lf 13758980291)) (node (lf 893003) (lf 1022431476434206768) (lf 893003) (lf 893003))) (node (node (lf 14026940557) (lf 3375481) (lf 14026940557) (lf 14026940557)) (node (lf 62125695688721) (lf 125351037141020) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858316945) (lf 963882478497087564) (lf 114912858316945) (lf 114912858316945)) (node (lf 1974385) (lf 675616916227932172) (lf 1974385) (lf 1974385))) (node (node (lf 14698373279) (lf 810742494416699399) (lf 14698373279) (lf 14698373279)) (node (lf 1107989973884518550) (lf 8855401012569777553438) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103972048137830297584074776) (lf 126451891093588) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523817079) (lf 7674566188674247294990) (lf 8523817079) (lf 8523817079))) (node (node (lf 8338730055520019054755) (lf 1035940073541779532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 12080578612) (lf 14161584323) (lf 14161584323)) (node (lf 6510223393) (lf 1022424877082640398) (lf 6510223393) (lf 6510223393)) (node (lf 3260685) (lf 8560145015501272629268) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 6789149499130388987926) (lf 1597573)) (node (lf 10846892702916925472774) (lf 119855693643860) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630687948871) (lf 119859250413626) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076771388835266596) (lf 972858890016981012) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 8560145030894435418160) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 12080021532) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 123159932829786) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023323630321834) (lf 1022435875822960708) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 810731505810817156) (lf 98959536390151) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482931) (lf 1080989262411497500) (lf 1482931) (lf 1482931)) (node (lf 6107603027) (lf 1026933971449708622) (lf 6107603027) (lf 6107603027)) (node (lf 8892402629997261095088) (lf 7969822179145682452492) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 34636831121431) (lf 1026922978682372154) (lf 34636831121431) (lf 34636831121431)) (node (lf 12819325099) (lf 11543707692) (lf 12819325099) (lf 12819325099)) (node (lf 8389353549) (lf 1144031961552978006) (lf 8389353549) (lf 8389353549)) (node (lf 1007675) (lf 936826794127523854) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1220741) (lf 3391789) (lf 936831192174034966) (lf 1220741)) (node (lf 3288670245) (lf 1026938371845161046) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 1026922976333430842) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 1022418281220735008) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723237347941498886) (lf 3440993) (lf 7674737351848366751806) (lf 81605370723237347941498886)) (node (lf 26941189349415) (lf 16107044892) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364581849158054887438) (lf 138553766936676) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484325) (lf 5903597691702104670220) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429642899) (lf 10603446277) (lf 14429642899) (lf 14429642899)) (node (lf 103915996995749) (lf 9297996769550045495326) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775721031) (lf 9371927887421373104206) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007219) (lf 5534689832924518449166) (lf 2007219) (lf 2007219))) (node (node (lf 105014166282391) (lf 15033475168) (lf 105014166282391) (lf 105014166282391)) (node (lf 139100906021037) (lf 131953073193006) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690034767) (lf 1144039658134372452) (lf 53332690034767) (lf 53332690034767)) (node (lf 115457101795695841518534718) (lf 7674566191972782178324) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598057) (lf 3277113) (lf 7969840204539308245024) (lf 598057)) (node (lf 1400875) (lf 119855693889626) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 126457528238156) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642281) (lf 936838889090973732) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214731789) (lf 3375473) (lf 1044943972181196870) (lf 2214731789)) (node (lf 131404458746023) (lf 963883575726948380) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750412365) (lf 8855365009061525962828) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 7231790286609372577804) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416393367) (lf 1008893187010068510) (lf 12416393367) (lf 12416393367)) (node (lf 16577454265) (lf 8043708244528061857822) (lf 16577454265) (lf 16577454265)) (node (lf 1108004270019068054) (lf 1144031961552699476) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121131061) (lf 7010438366023221690382) (lf 8121131061) (lf 8121131061))) (node (node (lf 123705863954577) (lf 17046741118) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015911243935) (lf 9372080992216517935150) (lf 105015911243935) (lf 105015911243935)) (node (lf 52232641437727) (lf 1022431474018287628) (lf 52232641437727) (lf 52232641437727)) (node (lf 3416479) (lf 7674674278363839266836) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7379454317793767374980) (lf 3211591) (lf 1044923081460269088) (lf 7379454317793767374980)) (node (lf 1417261) (lf 126452897874022) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 14630469716) (lf 14698537163) (lf 14698537163)) (node (lf 909355) (lf 1022420481854636088) (lf 909355) (lf 909355))) (node (node (lf 7674638256168252850316) (lf 3473785) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 91882494582086001678942224) (lf 139646433132572) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085573265) (lf 8855419052257054507084) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992464) (lf 7010483400919983849484) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 119857371824266) (lf 1080958476085460999) (lf 119857371824266) (lf 119857371824266)) (node (lf 1405154423310975000) (lf 9298140884738121613342) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123159866687688) (lf 1144046255204073556) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523800663) (lf 738668410522861582) (lf 8523800663) (lf 8523800663))) (node (node (lf 88255274414891845003001860) (lf 113258623828046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 963869282075836468) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 1022435872199081998) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244303) (lf 891794096388620308) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155655) (lf 3227925) (lf 972858889681436692) (lf 155655)) (node (lf 125905692565667) (lf 1008919575154917454) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115941660810297348) (lf 981883682867068980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843875) (lf 1022405086275698708) (lf 843875) (lf 843875))) (node (node (lf 11476770955) (lf 3162443) (lf 792724800190939174) (lf 11476770955)) (node (lf 59927477723149) (lf 1144052852743716988) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679437) (lf 983124) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 1044959920468590648) (lf 1941731) (lf 1941731))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833321) (lf 117655797940252) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579089) (lf 8855464088253328293964) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194321) (lf 720652912501719052) (lf 16175194321) (lf 16175194321))) (node (node (lf 33537319477269) (lf 11678048302) (lf 33537319477269) (lf 33537319477269)) (node (lf 1531963) (lf 98967589650476) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 981902374564741206) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 7674638246268285353998) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335435) (lf 3178789) (lf 828744801116946454) (lf 1335435)) (node (lf 15503532199) (lf 131950455947348) (lf 15503532199) (lf 15503532199)) (node (lf 127007486189767) (lf 12483231802) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074085041039229124) (lf 1022413882503069718) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112711552868493) (lf 3227993) (lf 855785090578890808) (lf 112711552868493)) (node (lf 103915460010125) (lf 12482723868) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 138553095848026) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194605) (lf 124807858077766) (lf 7584194605) (lf 7584194605))) (node (node (lf 1237015) (lf 113258623778844) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 131949449314332) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 8043744299713359953998) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 846753702068322316) (lf 974947) (lf 974947))) (node (node (lf 34636696838159) (lf 13825515598) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570860085) (lf 8043591159733843034158) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510256157) (lf 9298194960918998990938) (lf 6510256157) (lf 6510256157)) (node (lf 2072701) (lf 6124994653782087483412) (lf 2072701) (lf 2072701)))) (node (node (node (lf 319495) (lf 3440943) (lf 7010501426313609642016) (lf 319495)) (node (lf 7046897705) (lf 1135024762163740677) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 8855419042361449857082) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 1022431475360464928) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 113811198828687) (lf 3457381) (lf 8560181070686570725444) (lf 113811198828687)) (node (lf 34637770711055) (lf 112155823800348) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 139653412798566) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906480301) (lf 7674485122781442850828) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797335) (lf 918821194462494750) (lf 2214797335) (lf 2214797335)) (node (lf 134702591025301) (lf 119857371365406) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 9298194954321929224270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056419) (lf 7010429358823966933006) (lf 2056419) (lf 2056419))) (node (node (lf 105014031999119) (lf 15436144742) (lf 105014031999119) (lf 105014031999119)) (node (lf 138551150198956) (lf 7896134300734210031662) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690001951) (lf 1022395190134030348) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114833137) (lf 7231862348601457147924) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1646727) (lf 3473723) (lf 8560145022098342395936) (lf 1646727)) (node (lf 3959775243) (lf 1144037459580928096) (lf 3959775243) (lf 3959775243)) (node (lf 5302231115) (lf 13825114190) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461608) (lf 1022424878693253158) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5436219409) (lf 3539313) (lf 5436219409) (lf 5436219409)) (node (lf 8781442908838841073806) (lf 1080977167783411740) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 1008918473160163404) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 8559955859918876213260) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416458905) (lf 1080950781048127518) (lf 12416458905) (lf 12416458905)) (node (lf 16577454247) (lf 9371873817837565493278) (lf 16577454247) (lf 16577454247)) (node (lf 53332287348821) (lf 1144034160575987796) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564533) (lf 6051252710184853962766) (lf 7852564533) (lf 7852564533))) (node (node (lf 1008894837821472912) (lf 112159246417996) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 17114325151) (lf 12080283700) (lf 17114325151) (lf 17114325151)) (node (lf 6510338137) (lf 1130484879860072462) (lf 6510338137) (lf 6510338137)) (node (lf 3227913) (lf 7674692292762348781588) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548875) (lf 3162391) (lf 6936696430122569564182) (lf 548875)) (node (lf 125906229502117) (lf 1080977169192976462) (lf 125906229502117) (lf 125906229502117)) (node (lf 918844288368394372) (lf 1035926878395613236) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 1022418280415428628) (lf 1859779) (lf 1859779))) (node (node (lf 13624270987) (lf 3178833) (lf 855775194974240806) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 86869471903772) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436448781) (lf 123159664394326) (lf 5436448781) (lf 5436448781)) (node (lf 1958115) (lf 103360737558588) (lf 1958115) (lf 1958115))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328720) (lf 1080983764853276700) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8265082710607389065360) (lf 9298194953222417596492) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507057856689) (lf 6936768482219049484300) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 4093911069) (lf 1144013270325116980) (lf 4093911069) (lf 4093911069)) (node (lf 11585104751533025091626) (lf 11543412780) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6510305365) (lf 9371954913417183887446) (lf 6510305365) (lf 6510305365)) (node (lf 13872496543863466164312) (lf 828740403070435342) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597603) (lf 3309861) (lf 7674701301061115166742) (lf 1597603)) (node (lf 15503581351) (lf 139646903238740) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 918836584202731578) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 1022431474689376278) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891648401540) (lf 3473755) (lf 855787289602146364) (lf 918828891648401540)) (node (lf 6936768500368374268044) (lf 13825064988) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 131956428636256) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 1044959922079203408) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256777027746147745798) (lf 119855693643804) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339638579237) (lf 94568603549726) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704933397) (lf 8855401038958056620110) (lf 5704933397) (lf 5704933397)) (node (lf 811059) (lf 855760901323079692) (lf 811059) (lf 811059))) (node (node (lf 10551960982613844549654) (lf 688135) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 33538661785629) (lf 113261375242286) (lf 33538661785629) (lf 33538661785629)) (node (lf 8389304397) (lf 8855473106447699329120) (lf 8389304397) (lf 8389304397)) (node (lf 16980484285) (lf 675621314274443284) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1368199) (lf 3244337) (lf 7674638256163890004000) (lf 1368199)) (node (lf 15637749927) (lf 1008926172224684122) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 9298239979323086733370) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755045) (lf 1044959918857977888) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600842271574581174406) (lf 3424615) (lf 8560262135479863541828) (lf 7600842271574581174406)) (node (lf 97318524510351) (lf 1026932871938015260) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416656582) (lf 16912449656) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584211023) (lf 5903624713299868942348) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825410069) (lf 86870344761374) (lf 3825410069) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 131951999451166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 9372081009808703979598) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 666610816484802574) (lf 1859763) (lf 1859763))) (node (node (lf 10625473221738958618640) (lf 1089656) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638576082975) (lf 1080959575597416494) (lf 34638576082975) (lf 34638576082975)) (node (lf 52232909938767) (lf 1022407284762116108) (lf 52232909938767) (lf 52232909938767)) (node (lf 139654890127584) (lf 7010555462912068419604) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 1646725) (lf 3547567) (lf 7674737335355692335136) (lf 1646725)) (node (lf 11611234443) (lf 1080989263955099748) (lf 11611234443) (lf 11611234443)) (node (lf 6107521035) (lf 125358150811726) (lf 6107521035) (lf 6107521035)) (node (lf 1080992018976014504) (lf 1044959919260631078) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14026940559) (lf 3473779) (lf 14026940559) (lf 14026940559)) (node (lf 1450033) (lf 117653516222492) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 1135019264605585484) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718383) (lf 7010438364923710062604) (lf 17114718383) (lf 17114718383))) (node (node (lf 14698143891) (lf 1134993976576671774) (lf 14698143891) (lf 14698143891)) (node (lf 1107989974287270038) (lf 1134993975838146590) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426865737) (lf 125352379449428) (lf 66526426865737) (lf 66526426865737)) (node (lf 16443547829) (lf 6936696425724523053070) (lf 16443547829) (lf 16443547829))) (node (node (lf 11476967587) (lf 1008918475643289676) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 125356405981236) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 1022408384407977998) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178765) (lf 7674701299961603538964) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3293463) (lf 8560009908611962896406) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1144027564110495822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878649892996) (lf 113262180548666) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280644) (lf 1022425976996937748) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 24740957921293) (lf 3375445) (lf 846773493277622320) (lf 24740957921293)) (node (lf 103915460059301) (lf 11677319196) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 14362280022) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 104460249186366) (lf 1859755) (lf 1859755))) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 1080987063388209180) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609772716176) (lf 9372081008709192351820) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175145137) (lf 792710506539778060) (lf 16175145137) (lf 16175145137))) (node (node (lf 4093878285) (lf 12483354682) (lf 4093878285) (lf 4093878285)) (node (lf 12819341499) (lf 125355869110316) (lf 12819341499) (lf 12819341499)) (node (lf 6107603021) (lf 1035945570093285462) (lf 6107603021) (lf 6107603021)) (node (lf 1024123) (lf 7674701296663068655630) (lf 1024123) (lf 1024123)))) (node (node (node (lf 303109) (lf 3260711) (lf 7674728322658879438870) (lf 303109)) (node (lf 3288670247) (lf 1008923973201428566) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 927843783457488954) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 1022407286104293408) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 43433863667727) (lf 3277149) (lf 7969930291925018607676) (lf 43433863667727)) (node (lf 8707709974640019669132) (lf 15033171996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784527) (lf 126459138850916) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980517101) (lf 127558583386206) (lf 16980517101) (lf 16980517101))) (node (node (lf 14429659287) (lf 139646903238684) (lf 14429659287) (lf 14429659287)) (node (lf 64325255864341) (lf 98966650126366) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704818709) (lf 8265123242996786741326) (lf 5704818709) (lf 5704818709)) (node (lf 2056437) (lf 7969930265536739541004) (lf 2056437) (lf 2056437))) (node (node (lf 10805829775) (lf 14362001415) (lf 10805829775) (lf 10805829775)) (node (lf 11658617006051033448476) (lf 123156980039726) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 12839366270349736509468) (lf 9371981942711529554020) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 14093884496544902529086) (lf 6936696429023057936404) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598033) (lf 3522869) (lf 828750298675085344) (lf 598033)) (node (lf 12416589993) (lf 1035947769988956250) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 119860458373196) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642341) (lf 1022420480512458788) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731791) (lf 3457387) (lf 8560226107782356140102) (lf 2214731791)) (node (lf 105015240155279) (lf 1135019264605519900) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416623758) (lf 8043708269816829296716) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7449927727) (lf 6789068428839538032652) (lf 7449927727) (lf 7449927727))) (node (node (lf 5973155865) (lf 963857190736281630) (lf 5973155865) (lf 5973155865)) (node (lf 12416606359) (lf 918821191039942686) (lf 12416606359) (lf 12416606359)) (node (lf 135804116066455) (lf 1080981565829988436) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389599349) (lf 6493929531958414721038) (lf 8389599349) (lf 8389599349))) (node (node (lf 10625756950164884619280) (lf 16912449543) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12819325103) (lf 9298140893534214635566) (lf 12819325103) (lf 12819325103)) (node (lf 52232909873183) (lf 1022418279878557708) (lf 52232909873183) (lf 52232909873183)) (node (lf 17047617760) (lf 6936804515414115024916) (lf 17047617760) (lf 17047617760)))) (node (node (node (lf 1384601) (lf 3293509) (lf 936836689732173856) (lf 1384601)) (node (lf 12550758563) (lf 1144039658738401380) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 138552290541646) (lf 14698520779) (lf 14698520779)) (node (lf 892971) (lf 1022435874480783408) (lf 892971) (lf 892971))) (node (node (lf 11879587985) (lf 3408249) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 126450682986524) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573321) (lf 9298122895628379537484) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 6493974566855176880140) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14698373267) (lf 11543814188) (lf 14698373267) (lf 14698373267)) (node (lf 1515577) (lf 9298122870339612098590) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297449857048) (lf 1135033558256894036) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147495) (lf 7969714093854136991758) (lf 8121147495) (lf 8121147495))) (node (node (lf 1351717) (lf 112159246712908) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 138550545711156) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 1022425976594284558) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293453) (lf 7674728321559367811092) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3211553) (lf 747680007824130070) (lf 1138823)) (node (lf 10847144904496058220550) (lf 123154362794068) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98530627489893313900199942) (lf 123157785346106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644037) (lf 1022435872601735188) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81000833945388945089052676) (lf 3408215) (lf 7674728336952530599984) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 98961684070428) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 125358956118106) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 124807723860036) (lf 1941613) (lf 1941613))) (node (node (lf 83572884127876) (lf 229381) (lf 83572884127876) (lf 83572884127876)) (node (lf 12550840499) (lf 125352379449372) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1080977167783460942) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 828739303558807564) (lf 974965) (lf 974965))) (node (node (lf 52229017165847) (lf 1080966174210916410) (lf 52229017165847) (lf 52229017165847)) (node (lf 9224227824150620029098) (lf 138550008840236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107537437) (lf 8855446081551400173658) (lf 6107537437) (lf 6107537437)) (node (lf 2072827) (lf 8560226076996030562318) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1351813) (lf 3440941) (lf 972859989193064470) (lf 1351813)) (node (lf 3825541157) (lf 1035945570965700694) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 1135009369000935482) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 1022420480244023328) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723245044590043142) (lf 3514795) (lf 891817186132803646) (lf 81605370723245044590043142)) (node (lf 26941189349391) (lf 983068) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465358) (lf 139653278580836) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 6493893502061884063756) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429708439) (lf 10604290078) (lf 14429708439) (lf 14429708439)) (node (lf 103916265447589) (lf 112160789856286) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 9371954909019137376334) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056439) (lf 5903624714399380570126) (lf 2056439) (lf 2056439))) (node (node (lf 105014166282383) (lf 15033491552) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971885) (lf 11677925422) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825498701915) (lf 9298240003512342544486) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114783983) (lf 7969714097152671875092) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 79791760605869320014184452) (lf 3309881) (lf 846764697184600096) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 119855828107354) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 131955086458956) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404901) (lf 1022431475628900388) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288473613) (lf 3408241) (lf 972891875030270032) (lf 3288473613)) (node (lf 131403384938639) (lf 981897974504865820) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434573) (lf 927853681478058060) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 7305577262904345001996) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563877015) (lf 1026907585385365534) (lf 14563877015) (lf 14563877015)) (node (lf 12416508055) (lf 8265069173412979130398) (lf 12416508055) (lf 12416508055)) (node (lf 9076770979996205891734) (lf 1008926169741606996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 7674521152677973508110) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521290481808) (lf 17046683655) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551866543) (lf 102266661453876) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364418591) (lf 1022435872064864268) (lf 69825364418591) (lf 69825364418591)) (node (lf 3514795) (lf 7969822183543728963604) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 3227975) (lf 855774095462613028) (lf 1138699)) (node (lf 26941055131685) (lf 1135033558995271782) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 15033172052) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 1022424879901212728) (lf 811051) (lf 811051))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 981902372551442460) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178595473) (lf 9298140910026889052236) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992432) (lf 7231844329804901122060) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 119859250970770) (lf 1144008872278605868) (lf 119859250970770) (lf 119859250970770)) (node (lf 11511308765289616048152) (lf 9371927861033094037534) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123159866687640) (lf 138546787582036) (lf 123159866687640) (lf 123159866687640)) (node (lf 7986798679) (lf 7305658328797149446158) (lf 7986798679) (lf 7986798679))) (node (node (lf 88255274414894044227608580) (lf 963883578881130574) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55531042054213) (lf 1026919677798547508) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101272225) (lf 78071970119694) (lf 15101272225) (lf 15101272225)) (node (lf 3260687) (lf 8560181044298291658772) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p32800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5f2921d243248b16c42cf8d64a4872bec2cb8b12a4832d4c65981cd15811f863cb87e0a47f43ac460523d84c60f4436d915d8f2e4572487c911121e466a91dc75f0d521eae3cb87aaa47309b4159484191ca210291bc03b0082140c2565235883a3a9a8eec6e309f6135a87bc26321ed0a4e149869ca2bb1eac8ae91dc911b239444652338ba21ed23f0c7e110c115362a68752a46300ec01f830504d20aca917c8c511f620fa916c84910cd48ae7b683351e7d446e88d8732a45308d47375213a426017a913c05f2426028a912c06900da0c2a911c03d0076010477386151db9233e36f86449117233c47d888aa4430c941b648c791ca231a90fc6d30c691f9e47987e700bd209644a81d110da20928f8c4ed23e2017a90ecb3107a22cea90dc15d00f948661688230a42f154c0e4480f91fe203a8fcc16723f123ae48388eb0e6547fe8ff8812914b2294402c9011009485690081d8a4271fc43f2521190420762906c5932419200642988b91001483e6af85af19f148362ce859919cd363e080812c9a7f34fc2dd85bd0b7e34d269fd20d1a7e173c6c7520d8ba217546944d859a6e176c6c25209a412482e9058d030b2e35a2905c58f0b2233ba904cda119fe168c6b25207886a1362285c50b00f94816026804f06e9480e3b388ed91f623b439948a791e6229a3fcc8ff0ff1480645391ff91e620828f6d1ff23da36228ffc5d10bb634ea8b4c77f0a8a45a431a47f192021fc28fec13f06e147ee0b491f981ee01f28fbc04d009e0dc28fac0f900f91fa602f87e9115147c68f887e6a3e7229c8f8c8f3112520ae479882a94ef29d453b807ca3df03bc03e418182d601f20bfc181004a05fa8f6c5d51a6547ae18286e505d147a60a481570a8d47861c791e10b11479e29083f9086147961ba836d021605740a051e38f461bb423e87c50e8616328f0c86910de22ca450c8fb1141477e437886891a3239446851dd921e21843dbc7990f6e1cac1c551dba222240a344c6890d0a0f9c87351d981f6145c8ebc07b062547568c3869c8c73181c31c51d38ef61b4c3da51d1845e0b9a8e7c0ed0195473620e8634a397199c8e4c2570709471e27984d2a38b11cc25151c38d6e1f5a8e0c7e900bd46fe410885b91e6216a42fc8b910bd46f631f866aa3771b343da48d791ae1a0a482c6bb08fa46723eec7dd120946e626f8700a36f0c948b947e18fc2240c3d551b584e61a728d9d1910d3946c606384d4a35f09b48b251ad8f4a09cc1ef86ef073e1d143e247bb8f321eea8d5c07500f207828d4c42f03c9469e36c87baa34b1b8c8a050f58f4a43d28b2c7a5064a45922bfc5670a8d15f62be80790afd0c3e3d283e10f890c3618780730619468e3d283db21cd46863c5813f06e9467e3c583748ac304fc2adc5610e86156a8cec6e30d3911ee23f847b0061466e3cc877b0da61eda8ccc60d0dd210bc3c3864898031d846005197849e092431448d38c1a184411848b18fc2234c34147df8fbe22c28cac9071155464e0498177090200c28c8c47908ea00c2289c5131155463e016817c87f7024c1fd8113006146361de86c50561462e3268636a31345b448a51878c1e184401851858efa176c3da488991ca22228c1c905120e237a8c0d0eb11b945fe3639140a2fb1b348bdc7990f6d45e6305876b0d7a18a28bbc0c704e60f74174517584e60ba28b9c78b027e0dba8b8d15d121d45be3a88562a28b0ef48a2516d91f6233a8b5c25f05e20b2246ac8d50d0518e620e8638a2d3234447288a2a2cf03cc18851598f7a4564164516587b20e7a886d10d0f79458e28d8544a2c314843c5813f0ac51ed63cc87b4a2bf05ac1c2515d9222240a424c8e51091456e3cc826307a20b343de91599092239448b5157820604823f4c8db0fd145561f8843286a700fc12481ed04290d261a4873d06a502a601d82a1015104264028901103d041e08481070ea5454e18f839ea2a31e2c0a0514f863a0dba0f2c78903c9453601e816300f9452e30686410d3945260f68212a28f01441fb8473086145161258249056141a68349073087a41b2834c443089241a28a1c45108a6128a8a0c7a504da1a7289fc6e9227b11cc34e4001801e000429b8402a277013c126807ca273090c1be411d820a058c08e513784d21b1c89ac4770d3944ce0b381dea263014422b807ca25f044c01d811ea25b18343d087810ea544ae1539122a253448c05586c70561449e1cb817aa24b118438a866ca24700ec054484d909a20a64808828a243059c0f3487b91fe21ea88fc50100f94476230807ca23723b447d8864a233040c09150ff8f4643fa88bc51b0ace151288ac6f109b1444e0b781730061444648888608a271f74489450d8a1a01d4289428f8d660a3a887c79907a21b6c13187bb221b43e41c750f38c0a1d9c35690f2a21704fc2ae5109863e0d42313c60b0c4d441e3c58752a20b1e641e983a904c20e3a881c3250ea544063d1852121ff11f42c650fd8ec61ac41d887aaa1f71e94192839ea1e30e3439190f0a1f3244c431c90710c50a3e04d828ea1ef0c5c1c550f5864a09cc1cf50f383f21872878c38f0cee1eaa877c45d0cd943b6341891311ab241c46a50eb9222243a0f2c60d0dd608bc32441e383c601c40f250e987ee10e2873c7850f89199e038807706251996332807b0ccd) (ReplayFast.packedGroup 6 0xc9c11852f3879e45aa978c26905d14bbe134869c87bf1bbc1ef87c4a5db100430e52eb88d61b7426052e987321d4a973c47b0d394aae37492aaa5cb1dbc31352e3810600c2970c5690a8d4b7e1078628a5bb192c32252db816e1b74165486b90d6201c08c52d98fce1ff296bc07b25ab01dc2c2457f8a3615fa969c69b05694b4623580b70dba12fa967c0f1094d4b363258628a3ab05e40bb839d23a94b2e0b4858500ea079a964c0710a2d4b1e18f834ca58b0e5c0bf52c38bf64b0c81fd03f03363e82961c6010bf641ea154c2a90d394a5e28d9296a583083c95fc6c10c5d4af635f8412a5770eec3d852b99172219295bc26d073d4ad618f8752a56709b48a952b1810e448a957c20505614ab623b858ca55710bc26752a987ea103a953d0f90f714a9632584190c8545c68b887aaa5470fc421852a18f56476c1c6529f8dce1e0422a929d88c6190a94dc6490c86093c33751518216454294cc40310f2017a94bc5690a894a5647c92938f1e4a4644e88f4a51f1afc2068626a51b23ac489528b84e60bb2944c377069549be35e926ea50f022c064528582d61612941c7590c9e1e42940c25b0cd949fe3f28839043949f642987e4a4f709cc1cf486987a621a493652798116034293bc7e510a60c0293ac64f23c31aac8f05273825e49c640787daa4df1dac313526b8116032a931c10b02f549562788473099d494618b8392a44f03bc067521f911a22ba90cc2590cd1481e3ad856d0f1d47e63f2885306054796290858ca3c3100430b51cd8ad61e3a8b5c263072545a612c866ca2b703b406744d18d2213428acc3f1086945162b4878ea253012493551278066489a885c79d23c143de3cc9158811f012c04750f18c1649526c7c01f240d24461949250920f181c8b44901a40a479247fc03b225123ee3cb90f091f31dfc8e648f38db6456a478c60724c523be3c5910a91d31e7487b48e5808a363a471c607243d236e027921891b3095c8fc48d78da245aa465c6c52289230e0429126871f1e741c746178c0a185a08cc035023118d6303863483fb00dc0fe41fb806e07ea202c0390809100e01c8402880f00e420340a18066028204ec0330139027e019809e814700cc051412f808a04ba096c045025904ae022812a8173010c05c40bd808602f205dc043017502fe02180be843f011c10f421d808e0872204c039081107fe01b81fe8443011c110411b806a046a210c0490841108e0248422883f012420f47b98f321ee231bc6070c6d20f6483883c9133241c44c48bf920e230a3f5c9110fd5227648888ca9103244444e487591b621d241bc8db106d20b646d882c8feb236c3fa485191b621423ffc8db0ffd21fe46d888090e723cc439483591e620d2409c8f31025201e479880690df23cc43f485790de215a421c86f1085206e45f881a918b239446b48bb91ca238a45cc8fb11f1226e47d889a912b23ec462486d90da22ea43cc86d10f1221e4368894910b21b444248539172214a41cc8b9107120be45c882e90e32404438447191fe11c2418c8ff10611cce47887328fdb23bc39947eb91d21cca341c8d90d0511c6443847080bf1fb402f47e58fd6017a3f1c7e500bd1f6e3f1805e802b1f6c00a510d87a21b6c3cc8263221921a6434886f12361ef28c5c6cb0c0e462a936c5d907a60e343988799071e1a04395867d0f7a244c455c907115616228d3c799234d0e2e3ce838a87271e741c9438d8f3a0e321c8c79d07211ef63cc87bc8b131e6c2c446198c0a186230dc6050c351876302861ca4bf014492f525d809649728e7c04b239d233e30688cea4a713cc92952378d7248da8f3c05123cd47ae13491eaa2a301348a840a981e602a28cbc60b232d455e01e9156a2ab01448aa518d84da46328bbc6f122ed461636c9184a2a71e948a951498492452208ec03d0239449612d91248463013c118443580a210d221cc051087110ce028843288630144218443780a210da874c05121d11f163d087c4a1cf1e848734213807e084a2c6c7a30b1902b601d80ac815700ec05541f58c2207d2091c03d0245047e01e811e819b012c06640d180960342324c60d0c91446601e9118828301340a040cf8096033a064c04b0191032e02580ca815f00ec0574121807a0482092c03d024918a630586288c5b182c31646478c1a191a322c60d0c89190e3068642842300fc1084219807e086210ac03f0429085e01f821688230104208440f8082103a20ac0410829104e0208412882f010420b439f8f4a0e7a87ec79721f918ae305862a8c5f182c31747b18f3e1ec2930c04b24c1492e01f924aa4631aec91848d3809e234a935c0e7087e47c2047c0c9011a023c34e486190c2244447a878ea4d3332c5e082f1173d499e21a860f07f21d4a932c5230a4a00c2242c02d004a1212931c6d30c6d498607784c324b9497e1fb8432a4bb023c0654b778096013c1734b6596ca176c2f08b7696cb2d942ef8d32a4b71ab40fc828aa4b30c941ec91a0a4af01442ad52558c221a5c10a82b2a40f00a423f9206a48705a40f44ad7a4862b5c677859b19fd494e371847309a94946902802b021608c41ba524f998a107464c524d831206347725049a0923f0419a9056a49701940118214a4933bf40c98fb89ffb400c7a784b51ff942fe7cc90c1096a42fa923c01f0042)) (q (ReplayFast.packedGroup 6 0x1d043a7860d0c220dbc1b883e30461519e7318e23066a3a1aa32c06900d607a2593c60b0c1a2c7e58f8b270c9a2c8aa31c60d0c1619946618abf139e32ec664864d28b9518649085a713592be6305860d15f22bdc3268af4a8bf04840818370a8bb393c0c494411c46018c092545ba882393aa2ccc590b6231faa2bc91310c60e32a2ac189031a3722a29c60b0c1e514622d8412a89f395430a8e7ea89b51346e68189264a3722a26c18d03264c947035443a886059c03481e8a4fb062408e8e1ea46b49f417d416f8c1a32b43a0868f0d2a1d342ac84cf191e05bc91a8c6ca89705ac03e82572893094c159543781ea143a5b9c23106e105bea1b8d85289205bc5b985db16bd05be0b9816f230d51262ef85e11a5150de3a0868f0d2a1d34306804d00960144532856309b228e4a1b8a08a88f094c10a4d858f6634fc6c254459c7a38dc19a8e069c673a9c75985411c65510ea1d939aa88306240c68e231bc650fe082943d810a461aa1dc07301ee03c4878543980e607a2a1bc5db246950d63b587b0a8671b343ba917aa5bf1dbc96f51bd88ae46f23f4c7e90ae544e63f2885f227150c63608626a85f057c2a9942d88aa16028dec24f237950ae1f88412a85321d4454455788fa13522aac5550aae1d4aa13c1ed042150960799122a8470c943c4836ea84308541a982550c89507e1958277073d507631782550c4d506e36382b6a78b1d649e252cf81f24b3a283c6b90a0e506607884a8a82f3de480a81a720c950560759286a82715f483d541181ee490aa07c51f0b11503637091a2a817096c0b38384a8131f7c48c9184a80f45c43da48f98c0e23e2a02c15b0281500e31a878f083215942ac5401a7c21bf294ac6cf0c0e194c94a53ff8dda439a9fec89d12054fee48588bb0df94fe62908558a7ef08149e653f5885e1e1c2ac52338efa48ca9f9c22d06e148463f39210a7e3195c3c7513f8c1a44fa881c7a522054fbe23e84cea7874f0c30c53ed863a1e2c1b753eba7861e3a9f4c78f27cf4a4431a53e5a2f619f41c553e38f224f8645c88e0a7bf22c441d53dd84aa08629edc41d230a176c48b888d09754f663d0878526f94f5e1f387c4a7ab09841c553d38f121d4a9ddc6cd0eea195c9dd917aa38b13c48e25289922e245446388b90c321e440fb9288a7834f0448b53d18b662ec29e6c31f27994f3e23b81790956128c07a9122a79b44241a58163023d4f2e45f88dea79342dc48a53c78cae18649e18790a78b195c30b53c3917e23da981c8c72605239e42188e6a78322ec37f53bf8ec60e9c3d553bda3021ed296fc6c125bd4eee8c086fc826300ac012813126814ee619a81faa76f10d4218914726350436087810d0ea54ed604180e9224602ac9b380c9276711cc3788878a7631bac17253af81d64eb60db81dea7574e943ed44ad895a1a2c252482581ca2094275480b82320df442f880a901b10f41f6811b101a100a9d4c161023d0b7e16f8878a74f1b04314513d8826103c35f913ca74b203c418812b043a066415d80c8a42b1a3434d84a88e0b0614051405d88c2145c38687050d39016602e805900aa48542b953a38ede18ba26bc8851031134626884d6a7431b9c3e242fd8fca214c17e539f81ea1452989c07726254e76095801104394e6e0b381e8a72b05a49ca939980ea07a29cbc6850d2212a243cc6c725dd203643c880ca72b05a42c1539380f601cc28a53918206047a9c7c0f124854e3622187e6a2df1e2c09f916f23414e2e3c486eb045e19123a2c68b0d360ac224fc6c50eda1ec21b9c497093e1a721b5c3730e8a0daa9c4c25b25fd4e1e0a881010a8204ba9c2c9fd0baa28729c1c111010a0e640c1538182221d4a9bfc6e90f1219129bec31d0ea54dee0f88214a6f3188410a53778c4619ba417c05b00ae01740fd882f10161fdc9bac119001602729b9c105023d4dc604280aaa6df02440be536d810202ec04f87f10ff54dae360869d053218a29b4c119263a04b2426c329006107fe02b805d03fe21341815367810603a406547b7a1d644443db53658e9e1d041b853638f3a4d844628867122e1eda9b0c7270e5e4d7e8bd935da1f20e2a9adc25104294d661298212a6af112c2fb80e523e1226644c88f6a16f22e43c845efa17242dc2f7905ca237446c47453558fd623d29a9c0d901ae413a9a8c16306820e129a7c0e501b63daa7e3c035007200dc7e3534d8f1219229a5c44b1d5d4d260f5821ea68f3a9473686331d694d162b3856b190d4d0e35887610f55304e9a18c130ed236029a1c75b0eba30129a0d2650ab94cfe3bd919b2312238a99ec7510ab945662289158a67709ac34e53399172245299bc1eb03f54cd614f8212a6671d342ae533187522a72997d32f07460e9454a532f97120ebc553532d8ed64cae20984a2a6530ecc54a53278f4a0c94883532582ca0492991c0f1015d4c8607580cea63f1ba41168648a63b2014408531b8dd21a7298cc08502f94c5e36d87bca62b0c941b752ed8d564bb2989c07106214c463ba87b8a61f044c295802902f94c361178374a617042c0a05309922208c4013817ca60f097c96d530583ee0ff431750f78db643da981c1f70c314c063748787085e190a97fc4630cdd1d9e0fc87670c314bf61ea87b8a5f30f5497c52fb874e23a297cc6db0f754bde3bb88eca5eb) (ReplayFast.packedGroup 6 0x33a458d87410e9a15646ba8dad1c9e3914725853d1b2a18cc71c824d26a2381c2998b209b2b182c3068d911b2e195c6ca4dad83fe0efc0b78e8319d236bc3e6860b0c1a06246eb8dad29021f34a314dad8f9a518c0c48dd7031a182c3068dad1d0b194c65b4dd7a8ba00f47114dad8cae398c911945c9aeb1fbc75b8ea90a7a2aca6b7c6a127752c6e305860d1c923ad493e8b1a99d307fc0b783bf0d8a180434b8daf02ce0e1412b82b30c1e01ec67486950c164cac9b84d19896614f468c4ceb82b606f40ef4ce980d250ea0ffc1ff077a1a543a6858d0e821d3c0bf81b9036a0dba608c1610249303e3268cc89817182c3068d79181335bc3268d74921f33b4675864f19d107fe0b787cd03fe38f41df890e964f19346614b218c1618346438c810c9e320a487c60b0c1a1994743890f16372c9c59089cb8ca6195c58d490f831a06246eb890f1c1d07fe0b783bf04fa07fc123933f1812054c605878d0f9a3a146d682a7054206247048e0d1c3e00dc2fd8e1b089a1bec4e5947a981705bc3e683bf28c5302699f81ff02de0efc305860d1c0e1f343f781931b9a0a9c15094451c7630246078c0b0c9a3042604c60b0c1a1e3472485fb1c8e1bec604864f18194cfe0ff816f077e4cfc3e694630f1a4c94724533f877e07fc0b787cd0fde4cfca315447820a048a99fcdad121f0494031943e8fdf3a14593433797ce2fbc2008be283ff07fc727816f077e1b143e687c9066e00f4a2e890f0fde2494a1f47efa23238d434b827d0566378c06e803d024a04140319313230e0aec03f808b013a380c3f7819b22af1fe405c490f8c1618441a9821500ee455c9b243379c9e1d043a7860b0c1a388c0c48a9d066e519c19a835315722aec5618abd0d4218641b688c1079a243a0ffc16f0c1618343e6866482df0efc34a860b0c1a1b140ff816f267e511ca278e4f28b219ac231846108ba39247238e430946122c2988ce6a8b305bca2386c5077e4cfca278e4f0e821d3c03b824f28be05bc36283bf03fe4cfca23944f1c9e51dca228beca89f51ac0f1544783fe51b4305860d25ab4b54656533f83fe183499f8caca8871164a38533f82de1b141df944328da3a0c72781ff0c164b563278caa9d07182c306825b0cd601e41c24daf8c161844a234dad839651340c68ddf0f1a375a6d5cdad1b56195c6d74dad8c9e194c6d6416f82de07fca36860b0c1a2adc4de89bf195632b4327944082df07fc305860d0d8a05bc335846108ba1a542519459156d05be306860b0cca1f1c127825b00da2ff4306860b0cca192c0ff87410e9e1c546568cb506da0f3499f841902dd2ff6306860b08c64b520ffc60b0c1a3a0c0ff845f17fa4b5696a866a9f8f18547214e858c1a2c84736c653157539861a993649ca7051c0964bff90ea20525fec3bf0c16184474181ff08be51b42c28077042a05ac0af8143264a183c2098bfd0d8a39845ff8e53289e39fc707853703122bd2730ce4f1c463a84a338e6c9ca7183c30584131f8e1a54306827d048e398425582a117fe51fca4184f30866521422494871d0a51ec70683351ca5521e02480451c5952161238e991ce20124221947b81c647e2742c60b1cda382430a8bee9cdb14dc0c48a9e97ff182c7218e071c6e511430a8bfe9cc343c434b85170e364dc41594e418b4e2f362ca8c7c87ff2ac42c78ab483ff2ff4741946d077e182c30881ff00f201ec2308459070a0854092947b290e1e34a4241ff97fa3a0ca3683bf0c161834307827d08262f342b68e491d3a00e4720866528ee19ac12d824f04b21bd4730807704663a147368e77024a054c02380e31c3e47e419a83ff03fd39062b683bf0c16184475a94831c82085438d8eb51cc2185434b860b0d8a0acc2d38537126250fc70f4e41877e01dc0928d558a6e387a5e6c60f0c16104c5fe86c5077e3a0c878946d0d1e1a5c6aa806d00ee52242b5948d290e1e346a993330be6390c71e913b04ae094c1ad8e391c7638dc72082e50c2a0b045e6548d9d06522e305860d0e2a1992a44c3bf00ee04945fe946d1c92387ca448eb528ee096c7308e85066a2f9aa44c3bf00ee049470f860b0c1a062457b864f15e93556307860b0826183430882150cd6355474e8e611d6a18546404d558ad61834305866b290e1e34a428d53070a05749994d538c1618346aa864f1aa5521e2f98e4ea90b17cc71e4bfd8d8a0efc74190f128da182c30686110c1e510c92181e900f201dc0ad8161042a19ac209933328f615ac2b68d5517fa354c3279466a8f751ec75a53338e824ccaa3dc60b1d3a39847428e1f0c2a0cd45ffc53717fd3a0ea3683bf0c16183430886c528f6510ca32943b248607a403c807702c2085433586950c16183c20984a3290a3a0c74e8e611d56387c24586150a6e33a2741c78d0be23a0aa42ceaf0be23ad2a3ec4630cd551eea3e947aa90751fc305860d290333043278cb89643182c3068b1d9642193c58e547f8c1618343298657196d030606084d4a8fb17d42f58eaca8f7391c2f48e4aa8df51e4a378e48a8f317d42f98eaaa8ef182c3088255042951d612a82b2a8e7390c29a8e48a8e3182c3078412a1e301a403980f501f643c217ec2c305f951b6658946d157d47de3a0874f23ed51be2f88e46a87f00f4a1f546d8b4e321aa35d465287607a403b815b28d3))) (q (q (ReplayFast.packedGroup 6 0x548e31f8432aa431b8c38e951f8d161352a8ec623042917b62f684b709d5546e35d871caa3303cca76551781da4a1aa8ac6930d361362a89c0f903d154463f894d8aa1f1fd445b550d8dea1442a85c6850d260ac2589c3f3081d2c36428882295e3164c5868af10b4a2c4aa84c0f92485541e07780cca23b096488e55058126024434e463b8c76131421954cf81ea533a95ac321006147fe37184730d721a728fac177006134f60ad91f4880747fc2014b678f4a4ad2392c45308650bae1758b7916ce173c5bf42eb85d634d42eb8d8a85d717742e98d3c85c70bac34982e285971b4416546838e4e1c9434155038c0e1b2c45855018e761ec2a1ac6bd286953fe8a9876d0d1a1ec27a3c3d5016e3d1aa70d4e1094553f610381f4a57b4af425444a5894a12a435f942aa9f353e40d854fb81d649aaa7cc81b123153de0b09372a9eb00a4016817aa9e71cf41b754f1874a0e32a77c0f129db021489154af9e5e064c7f94593a95e163c2ca859315f5357e5868d5f0b663682a75c77f0ad24a52a74c6a3277d539e3ab9406a9cb539457985af159953962da85b319cd538e7d090df096a4362a70c6c7224612b2a6fc41d0c9e241a914c101245152bea578b190b322bcaa57c5a10b3635a2007d4af0966003a2bad1c1115215d28a3c4d122b20fc48a386e909a9537621894a508694e060899380a9b30204a6c54db8c0207a2a1cc0772871536606a809ea9af1afc31454d585321a72a69c3730155534622a807ca99f12740555491a382208c0e8470d8e1a19ba15cc33529210abe157868d05714e1e29d812e97ff04bc26bc4d70845101e29a83ed270e2ffc20353d3805608c419493d2a99b188c3355429836e4ed28ffd4290ae5075e72991ff03ad532e22e8412a993115c21a54c7842250c410a54c581e202aa98ec0f122450fc61f88451081d04260a6819f021121be3c1949e801f224c448886f0fe2003c21f841ea453051498e9228a9871a2c26c54c1836a4c2aa5fc081297b035405d54bb821a0502a5cc45508610426080810892e7020c07480aa86ab0d741aa875292e325cc4b8807ca96f096c1c2400f801e027aa5ac08511fd523e082948ea71b01249c640198032008403e54b3802e007c03e54b1820e047aa57c43f096613aa568c7f115a152b6248809ea95701c403a8584a95336b4921529980920fb494c54a784b619aaa52c6e90c8904761a0811c810f021c044869ca94712dc0d180baa84f0924a13543b806a50ea210c3ed0c661082549c1c5250d2a360af930a95172a2c54685d515255286074912290fb00ec078807c8987130c264869c90e310f41f6841f080621c443e549f8dda1f12a4ec7790a361d6c3c988f511021522907c7570f55127e1df849ea4130fd420a4ce5a93a482490785a50b523392a4ed20d24112b5e56b84cd899a52742d985af159552762668af10b6a3392266c5a10b32167456342d98996133434e42cf859e0b6434e4291805e10ac1184289851219dc148537788ba4ddaa4dc5f3031214cc900c1d1240215caa4cc047292f1f9442fc85f06f9525602384430c661f94a49c839043d229608d88a50ae5524611f837ca91f059408f548d84b6094c314531da63a046a084c18903a2042408d511d81f644721a3c3470239522615882b701e602aaa42c5411c69520e45f88cc8e0b0374382547f8116461aa1ecb21287939f634b947e9cab012c03082ed062138461e98b369c1f384472a8e7d0672383aa40c0d71bf551fe15b9391056951ee37d8e46a8d74cac71254639c0e05447244d6b8ca635aaa2fc145245304040954d118e821d3c0df81bb06e9302e3069229181610046888d0d8c9a3432914c6570c9e342c2008d729d073a0c75084451d5d47e68fc92291cc5517619c9336a8b31c5c332544f82aa053470f543ba382202408d53bb81d2020c0645399807e00ec15b533f8d2e1d3c30586110e720ad4158943f267d4e46305861126b54dd60b28584a6a301e49cc533f869a0852995c159272149f607b816103d1488e1f487c49caf056c9b24e119cae38441988e089caf0ccc19a8e5682df1b1439c816f0f6147e6120823b1ca144a601c80371cb13a0e22684491d3539960b193729aeb182c30784149a8b03740728ddc95a320149ba4acf95a2193c5674ce98df647e2590c01f00c202aa1a2c3451b5d17de75785f71d692c6e04180cc85fb1bec17e41ff83fe39ec11b8e6e83ff091411d8e6482df1a3c34a86970c16183430786c5077e05bc2f281ff19d22c6c0b587cd0f9217ec7418d951b5a0e14032806d0466095c126944b023a2c8421984d50826020c25180aa9643488c3a686950b1a1a3c267927d006a35d40248b211c9e51747578e7b029a038c259843f23822bb456f88230bb20742590c7ef2252110c5908e470df63512590c049006a053459080e3238204040cf8543102a04b2894c1891c75351625980350c1a351471c8e65029a44a26bacd751c8949f63068e231c36383470586fb1c2e351625986331a89488e7258eb70fde062408e8e209baf385c2a08e049b5b01cc03883849b2f0b0c7014b1b83fe0ef41df86950e9a18343078b1b1b2a10d4477858d02fd365603c807b070935d675487ef0312047470b4b21823a515401d8085164201340859186964306247024b1b82de1f341df81ff1d06) (ReplayFast.packedGroup 6 0x2262b01c789045e0dc2421c657108558060dc81de91331d6c314834f0c96045444c55ff88ee12acad284a2a28b1de48a248e791ce1c02464d3810305210e35386191192225442188e1051619f437f4899913214e2afed55d222557ee26f86fcabf31b3c32b86a10802137c9a993cba7961bf296ec77f11d90b2642488bb05921bfc10d92dcabef086cafac37706d957ce32592deabe31b9c3c086449557166c55555ef8dda37121c9c79d115a22cc47691df0cfe0e4a815c45b081d3f6e8158fdaabdb41f47bd81a9202d37162398dc4abd709c411581f4894b12b422884a4855f00fc01d82aeabd31bbc1f290e6abbf4e8caef8628abcf068c7c252e18ef24b82af2c45b0c05578e2808412abc34b0496f95df88ba103aaeec4f12bb711cc25455d9a14614cc7ea55d7880256e2aeac72f1189574e0e0836aa26b1ae489a55d18f0e233aae7cdad22651ace04d86b3051954ee96d95c9232a2112855c6b31189404e12b830a9eef404c0d48f76a01f3dbc80781a920bd40ae299853721553db612683849eb73db481581a31eb53db60cf819b1f253d667ac8f6c9fb73f6c2988fde9edb415c80681a91ed93d66a9d902703463d62ae6cfa51f8206a479f55cb9e0e3af40d48ee8a5670ee495955c98a3a175cae3c46b0b1146e636791b8ab8b194c37f4dc589e213526dfc6ed234536e66e28db90c9e36fa6e0c6571b81570e2c08602ab831a4c8d144a18932128434e55bfa62656729e3c6a1278d56f604380aaa913506c0be42b7a912021415b55bb877a46baadcc6a10cae4d4cadbd3cb0dfd56d623991b0ab671a1434884a2ab631b0c8e255af8da21bfaad6c209006143d61eb90f4a31f00a48c7488780be221c275509980ea01e40ef4fcf9f9e14cc84c5249a49206240c68edaab571de42b48792ab5301442168030ab4f0934118529d8b0250b494e55a581ea53b2ad1c41d21b156068a482e505da0944ac053e7a7ce1e42ad0c89d11b9567e0af8140a1433e2c25c90a0ab3b03dc0ef53b1845e4ec2986c7892619554eaa9858c9b6f194c6db559b812602142545599809a012c0e4489991321e3aacbc0fb062556566d48d4d0b9e3672ac9c2e5239e0bb2ac8c66d0c515076a0e866d0c4d563e2c0815f02d60daaac6d57d00f611741088628ab1743ec34990e6ab131ddc36586530c6e4a443c85587895a12a40209190ab0b1e6c28e88eaab07465c877c62921de18ba8b4c6c1053a18a4317845d22d156060768312aaff1d6ca75557d8c5e5074108557b864a14840bc8527120208a401855798eea1df46ac5577a4a6133ca50942b094d46c637891b0aaeb11cc35c9253294212a2ab9c08501594c0e32b87590d424f04a1982ef122e4c0c15852af84d64abaab8c22f2a8a0dd41b6802d2adf05740a0556d845e1e249c5836d0c960ddc3c8556b8c961bfaab4c27322a5559e0818140aacb11dc35c91d4aac709c411481f4aac3120c018555f845a07d2aaec52709021632aadc47722fd28963068a25230d55663c4813f085e4aac2b1931f0a4a11eaaabc6b92aab11dc95695538e9a1a7288fc505223d554637184d4aa9f1aecaa6c26d0561552e32b93c928654f0636686a12866195c9e055498dca09a418286bb05ca0d4c1585539920619f4a9c55478a4223ba885c26d21f51ca613486bb0d3919ee2ec87bb0f7219f433d8729221555160f2938b2a87115c21851a58d7611f48d254f98db6178405b94f90f79506e29092aca6b71b1ca0d935b05695506013802b02f94f7e178825f27be0a329f1d3e30dfd54d6013826b291124361d8825f05e243f492d8843121945c68b8917a8a17142428554f1a77e476c97d53d5862e53c21d1c31707464f526b5c6571ad547563d291d48807111c20154e7847e217aa4dc1552935003e070800ea53310f494c54958476525272ac0651ca94cfe343933e9017053c40552958efe4a52996c6c326594dae305936aa6af05549ab526780a2499a2f6c44b0bd94f4e46993d2880f1104203549d8eea539a084c5eb02114f6e2b4949c826301ac09853618db24f6a33cc67926c121a62ec88689a7b013469e54a381b6528a210c449084152a62ff94a8a8bb08d4a2e543d807650f29b6c0d526d94ee611f93b8a6630e8c998532987624ca2941c7772505548e0799534a99b0954a66551d88ae548aa7fc2552a3918ee22b863aa78b0eeca7f537984aa4de29bbc25526ed0f7e3c183dea66f08d499b50f18d0e43c29a9c6a1278939f63438e7c91f31b5447c531f8f124c7a99ac25126694d3e06d9352a2af039c9a748f18ef623c2472c14511c9238e3bd88e291b7092c46d48cb84da232a180c0d90602455c425552b81d254aaa50c083294150ae228942a963703a458d553f87ce4ffa9d0c78127414b063b792c0a5471144951515588a245528a4c03f229154f637880c705d954ee0cd819f1f1d4ad61ed90fa86470c8c95a48a582a22292968c5d725a154e6888838a8cef1e149c046718ce219dc9af4681816e1b741ea85e10f7a245c424888d059a1a04260553788c616120c0c257030154d6128829f062554ce12c866e868f058c1a354d7881e535c20955318896039c3ed552f81ea02baa96c6c30f61533622e94cc868f0d1ca58552b81064d9ca94c6f10191549e03d807506215496022814b0fcd4b9610892e50425)) (q (ReplayFast.packedGroup 6 0x1e14b66949f020e31b40ba90070bba2d22a75c3bb2b161f5a9e7c3872d6632ac9e783c128694f3e42a86f50fae182c64e96b32d4e1af4b4f8529070e5acc3cf91a507ce1f0cb6e51a58f0a215437a949f274253aa7a8c3d128652266932855e90ab2264b6b8855193932b61ea917a90ab21546578ab7183e4f3cb7296b302de4694636967d07b22d24b338bb7016e49e455b955b093e1b7c5f694470e0632b408b864f1ea14f3eb5986b7156e26fc4de87750c261e7c3ad8b952dc62fb408b85b103f231640ba847716924f3cabb8c6d02f205dca238397230e46d45db92791e8d55de37184f32aed4f3e5ca86ad21ea4f3c5db83fd2d8a48fc30e56e38f665accb6cc76d0776470aa2bc6d907a61784a2b87bc90ab215465756ab8e76163242ad6b3156e1dd442a816f2d562fb41d283172dcd5aaeb59849f10ab2adc1c387b32d6621541e096ab191e5b6463695752dc95b662b4851b0db2176c8c294df122a32b4888c6df0f124a9242acb9504c22adc1d496b30eb65b645f68117062e07e419d885522220e42b6cc76d23855b5eb6b96b291335b64b59879f195e2adc64e8cab0d6e182c3b58899183e0eecb6f8bed191e045c3e38cb50ef2182cb708915230a5b146368bb708fa46d2b70c5690a361d6c44d88b92dc614e244cccaf0c165b8465a8775070e2adc1d08899065a0c5c1e096e7a6be2edc9f296e4a6bf0f4436d826326bd226655b8bed11325b962d88c5891332adc30596b30ed65b8465a8775093e2e54b538c8f254e2d2418e86b72aea31b444c9184adc758fc8a248998ad2146c3ba89bf137a245445c95ab228a0ddc32588990c4e08242059112a54f0f4c88285df254d5b863e396b2adbf148499356c58db645ec1ea96c4adbb54140bd56db87a6515c8bd56d9995650d4b5956d7995e1f1c65a56d58cae1a843ba875b122e245429688c711725b4e30c832f0f2114b632b86050eea1e643ad8917122a231c45c852d11d95b468d8869b05d15a76b4e869123c95b3e36e846711615b361ed8c1eac7711acb1d56cb8a72091c094880aad931a4c15a56c791fa4512b62c17516915b0e35d82b2ad831d6c2b8837b0f255586aae95610b195afe1149592ad7b1b642f087b4ad77193c47856b98d760ad2b0ac6072c295ade87a941f04615ad695288acad6732cc2d98ab6ab230c5cac6c263072144e61219138a54b1de42b4851b114222e42a292a522894d0e1d59342a9d71d6c6578c8f195a53ac636421184225634ac8484d864e2132b57c16f0d8a1e8c134960d0dca0c149778b7705620ad4b57954906a64d9c17356af82de1b143d1876b040e1d4c19496aead6305bcb4f56af8d361204241939900614ba629087a30f5a4ba2b56c7a30f06479434a84832c3d5aaeb53869523c956b6aef95ac867b0cf43a95567aace1f12b54c56308aa497a58cc5b116315a9e3d185210f165a82b52c03f007a0d42b51c6d908ce4d8ab50c76d26f95a7e3b693d8ad3b1e0c3e255678dc21f62810c1592acd3e16826902103363e128e1d1c30f6155261f195488cf31e6433c569ba7ca0f02b4cc6db22f55a5e3c488cead2b1b343519170ad27195c9a996918a621e3a9f2c7a30dca44da33cc6790e6623b48ef891527c919e633f8678ad1f193c941929111e15a360e4808b019946ce02787a50d721b94139822902da59448d951b58dca46d2050c08101aa0282394c6e50e515a2e2ae855b0a4610cab44c7a10dde46d2b2fc8b92cbd5a1e1cd869caaeb13ccaba56858cbe1c72b41c0b70bba3e82b40c6b909e6576a253c4f308e6129ab3dc1272cf559fe1f390e6acfb0ef4885567b86ee453a938d271025959e61dd958a868f0d2c1a383509193541446452b7864a0f6c1de92b6acef10cc2ad567582d2079a9edc12706ee4f6ab39c6e70c854bbe362816f25dd59c622d8416acdf1e0c91155df808200fc31755adab5a577ab36c3e72741488e3779222acd70f9c09f81c8a50b365494252e18a364b82b34d5930452464ab33c2730dca0c145bb92310f460f5c172817902ee08a48c391930e5159960f682b2acc7140c35c966188ee12a2b2fc64b228959762d785b315b1596e3c785310c2d596630386d508d62312b2bc78906d9595632f938aa5ef181c97b56538f1647f2b28c741064a0f640b8920502da461ab27c15d239152462b785712921578e25495e3095559362278574ac9713c430155d5abaa0e42b24c6e90c85591e1918752ac8b136c30144058c2a1012b21c5990b662c52b20c6f109a958fe32583fd0c4d56d627895b4ac7b02dc166563b8dba2312296c78f0a5a4d4ab1cc4b1118958de02780510c9158d634d82b2ac67087441bc8371029571636595c4ac634564267562f83da0dc2b16c1ed046158ae36586530eee18dab14c4f1099d589e360862a904b051c0cf8824ac4b1afc31356238ca61ddc3c856218d7e18aaac5c3db2b154ad613692b4a5bb081c209486d8c0e4b7202fc86d00bd041e0838122aac70c9cab1561fa70205eab0ec47d236156de3b286a52b6e4782b0dc3e32619574e18e95fd0452558c171833f2ba558663568616ac2f14843a956158daa22c2b09c37722e55846017840b2af945163ad9144ab571d6cad5560f8d9e57eab06c6f108fa1a72b05c40126a558260428182ac0f104c2565605845e0db244cd3a307fa) (q (ReplayFast.packedGroup 6 0x2a42bbcc76d0fa55dde3be8b06aeeb0f3c1c7577382fe4dc413682b4aee30f4c1c7576f8b662afabb6c42f2dd24aac98f813d08f52d8e2ea8b62aed71a6c26582ecac77098cb1d57698dc21f121c9c3930b115d9e13683b922c95d9648b92f8aec71cec39a8562aec313ecb0e44e985ea13a43804d9b8ace366a94dc6e90ede1cec39a93f5085e15e494d575d8d9a1eeabadc73b25595d66bae975b190e1664bac575f8c9a23e2bacc73b2eb15d763b68cceaeb71db4bad8ccea1971934865575b990e16bc2d98ad4aeb34ab4652563d84c658f2babc9091172242c46887770eaa1cf439a86372bee1e42adcc76f2b72320289ac6e522695d561eb90f52ea70d0cb02575188ae095433751d5873a475415b82052325581639e87352c0956e6adc85b30ede2ae2b3dc777252623c22a3c7550e6a228445c85472cf61e4ab49c6d90baa1ed2adcc76d0ede32f29e4c917122a231c45c96929ae71a8432b8d72a2731dd49e491ba97971b3c3688bca9af3039c89c4d738dfe56e4470853111724fc26b6cca50cae327a690cd6d1af2193c6b94c099ad6302268fcc851902195c6434d1d9a3e348432b8d1cae9f5d14ba6c76d2e975c84ba4cc891562168463e5721ae425d1e2d9859915695d1639d87350b1a1a443e24dbb8ca619346dd5743adaa46eab49c7752d255d0637684cea4c7022c931573f8d9a177c3be87b4ae7b133cb9dc45508695ce607b8312ae6f140c256573588fa5c22b68c0c72362445427b843491b31dd43da456184e25832212c13f0f161bc406383e303925b44b9a8229044a5cdc9a085610aba0244212875105d223641b7573782d201f422a845f09a15cd61f1916f234254f4214827510995b4606386f101f203dcb68573383ee45e29cec0270056060a41ad145267248ca409c813106a4e72b98c08101710a861509518ae5f116c020804b01da0602b96c6b90e3a140c3e94ef99df2064c7da572b88e613cc251543b820250ea33dc3d30cf546d63d291b4ad431e7cb50440588921012b08c6bf2c2158363d1960ca26b1e8c89a555189f655422f6c0db0bd904c60318130ad0b1ad4b4252ed8eca4bb2253c6b9094d4bbe3cf92eea3c31d948f0555f864e557a3b3c6ad0ecd50462ff9410a933118c94053ab808e4eaa944c75925112f6601b949897a701cc3374bc997a62f6420e8bc8a49b49347e081931e0d5ca6348858cae4f117c28756738f0259ca9dfc8ad116623b48ef867f8cfe0e4267bc4f3099d2b2667b85b30b5e2b2267bcb090b6233da339c673277d5c962cd85b118ad36266c4859b16115c8e2c785a715695c86653859b15815c7e3e58abcae3b1f243e58ccaae371f2c64a5719809201142a45711ae225c5e2d997158b5e2ab2b89c5a70b462ab2b88cc630b622b02b87c6bd2bbd5c3632f862aae1701c42875709818e4452b83c6a127c3195c9f893e12e0d5006365865328015c1e36784e30df95006a009206a6ab18149aa93f0ae0b32fc32b8ccca6d304049b451b98d4a46e2b74c7872dd15c0e63585bf18d95c061d68a94adff0c14a8d56a78a425a9c3d856fda28a506c55956fb8ad6356ab7cc4e30e015bde36686fc99df5bdc67751378f4618343759136ad0b1b7cb424cd599aa440467152e78dc64b9ab1fc4e50975124e37e963f092518760fd861cadef181435596f2adeb1a4425556f38f3a1b6c13188c4a7e31d649f856b18f3e5ac233dd26d21f219eab78c2690dca0c1417256ef8dca0b9ab76c65311f15bae1c383c0add310bc2b156e78bb63232b71c6db2dc55b9613482e6adc71b645e456458f1e1bf42b29644a60f0bc4983440b8d7e46442058030adaf02dc2f08f988817102c25156cd875e5b1e12f82f10d654bae05b92eaad8b1ad4ad6c76f2b595ace3389170ad631bc497756a78e6a1572b49c75b2d255a7e3ad8401279d59e636f92a4ac931a149cb84ab08b214529e6c31f06a204149e655d58b0a157aabbc4772d5654b2a75c52d2865531648a87bc83ab00ac0bd41d383a6014c0ea53eb84c65b3a9e7c65727d64d4a855c79d04c2119c85552758eb649d2982c6530c6946ee3ba91ba820f041c2cd8ab68a27144c919522f8d9a48ca8d2d505030544b61d0838e90af0ea413086a72ba921561e69432820f041c3d98cab10a9041eb59912d234a215c42a81070cae1a8465a8c1f17da323c95b8b950ece231cb6351a5996a59e460f512dad661e7442b810710aa32d4647912d07ca2edc13186d10cae1a84302914511fa231c45d88c52c164d4c37e846518b20ff426d86c3094544b642b91a49c3b43e4a19485790aa215c3d98cab8dea1f5a42bc857193a32d4b66969c90af1e7442a81070cae1a843098605193a5acc55b8cb52bd22edc13186d110ae2fb41d283172d3a0f341c58867118a11948f248978d420bc43b3922f24b5215eaf48bb70a421bd418e876d2d4e5ac48968b95061a19941788e7a8e671e24b24433b810a5312083d3cf10aa1bd465594eb0fae5acc64e849f17da0c5c55b83a5022e1e743b589bf137a05bc362879f0eb61e140839577191e15f428d85690ef2387439987eb10ae225c19d93050a7155de3c2876b02de1e7c290875306520c9cab053cfa79e53ae64e88550dea5acc55b8cab183e182c3b596df191e15f42b494eb17da045c3eb8c1f0c161dacb6f8c8f0f3e) (ReplayFast.packedGroup 6 0x159464184190c9e4a4c4714aab802631f42ec8b42945b1b6c6564a2b8e764ab4340c68118a523ce32b95fa8c37186c5b585d116d1186e2ec85df1aa1004e009861b0e764ab4467c76d2e9121a6ada8bb090bf16b4578484b90be205a30dc73b00264ab4266c76d2e41004e3b6801306875c446444013899a004c0ba97170685105e2d98aac86871334adc875518320d0c42588ce8687004cbac87750eaa1cf439d83e3082e320cab6822f11ea468487f90eb18f6461463343038ada041a059c547194d004e1a19759016656e43b6865919960d0cbac80b30eea004c18191d30f6a1b6c30d859b152e1db4baa8b248c371b643b6873b0c365d546d390ff1a8d186e36d96e321fe2f5a181c9151172245c46888c700265d6405987752b721d5439e87350606193c20b92832d761e3c1bb821b0a620dc430d932b03ee0e5c1a4430381660c0c48a876d2e4202cc2d883432eb21db439a85472cf23312181c3430605004e1a1801301661db44348c3511e62aac62448f38686004c3b68b3d2eb202cc3ba95b90e761cd487f941b1876311436c96bd0ad2146ca6f89152cf23132434c34300261db459e95b92eb202cc32c87750e761cd42cb8c4921fe30ecb5e8917122a231c93a91e10c962eaa32cd3c9237514b635487750a590d0e05983430cb216cc55d4659aeb256e435487750eaa14b632791d3122e245446388b92cb510a621484ce882f474c5158914816b1b7cae88643043602d21a1c0b32eb21dd4adc80130eda0d0c1e687b90b5e16cc9e489152e425d643b68735082e309460a86df28364a9460d4417957a248449297110dbe55921a1c0b32eb21dd42cc80132b721cf439d83431212245491d87b507421b6436d841721fe2ebc93d8c16882f3074baa8bb486871cf405997590eea1664adc86a900261db43aa88b90a5a55b41a19407074216bc2d99721082e306ca0d8c14882f0e7c34d91e515650d0e36c86db175e2ecc8808bb480275d643ba95b90eaa1cf400983430d5248ec91e949d1212240c36988b921d61ee41e683d3166255b45a643438eda5d6405980130cb222841c387750f660d0c1f5841703ca106494b88f316a6326465391a910d21b6463b48f3aeb21dd4059876d0cb222843d9838706860fac20b81e508324a5c44a95b92716192c8f0854798c6506c64c44178eda5d6405980130cb222e444a85470eea56e43dc891310c6105c3279275228a2d4c6318c9924da506c653467d8e761cd42ac44178eda33121a1c76d2eb202cc0098659112a151c3ba95b90ede19f44798a2d0a5a28ac6cc941b215e343c1a1840123c2429c85d878d082e116c8614a2daeb21dd43b68a2b170621a46d34a2b917245b4bac95b90e7a1cd4b5d95f7250523cebac87750eda19f40098659117223cc2a387bd1226218c5e08263071d23cebac87750eaa1cf4ab6467d8eda5d6400985470cfa4c444898863071d19662a38915262118760a981d9237e0df21c4c47d2aa1004e009838907565c022a3c3d316a50e263b68013173e0ea45604013aeb202ccadc876d065a1d5400983890eea2d4c4e989d719960f4c1f793c12a9635bc2b785711af114b6bac85690a36151a1c4c76d00262d4c1e9975901661dd41c44471a55a329a1c4cac10e761ce4b909711031e4f9487f8bc129f231da009c27d2eb202cc3ba95b90c0a1db439c86a90b320eb41c486f508e21ee42d78917122a231c45c8a892e422ab49f296fd152e192c32786592de6004c55d447187a62a221c4c3ad01665d64adc847107120f4c5a7852d237511c605997590eea56e43dc93c9157902cebac87752b7202cc238861d0166212c23848cf8d5248f45d8484b875a2ac2238c47118311cde36384a28c3b48ec48190eb0f720f4c5a140b388e21db45b78c3f01661db4bac83d317461dd43dc891310c6441457d40b38eda2dbc2388c3f07a65d645158a2d0eea56e41968755016635ec1f793c12a9635bc0ab844b1af102ce3b6975908e230fc5b780b31ad21dd4adc876f0d7618745e892fd122a22e439b88cf1aee193cbac87750f661d5439e87351095233e3b6876f2b725d640598d6916de11c461f86bb0c3a2f4439b877525fa245445c8735119e192c3ba87b30eaa1cf4425c3eb2bea1e4239bc77525fa245c468826307a6086cb5d88f321ee35dc05880b705de1b7c69184fb0e3a46f4269846508e633ba30ec76d2eb211c461f8b6f07a61dd4adc8737045e18746bb916d0da6531239bc2690eda5d642388c3f060a1cdc39c87290dca1aec5b783d30eea1d5439e873505ce02c4930871d2622192c48a89191172206c3c8837706e2049c0d9461d843608bcb5d8d7688e31db46448b430eda5d2423889130fba1874340c5b5156111c6bac877523a61ee497c83cd08e11876adc873d24760e84340861d18a51a061e683d524f62ec230ec73b08ee56e4bac923b07421dd439c873715620ed40c78b8f21fe09b43638c67260653e46428729176111c65d8873d24f65d4c64143ef8eea46ec99c93f086071db456040b588321a02059c5e50f665de2009c26307aa5d643ba95b9065a1d5439a86df119e190c10d841921ee23cc34080b501660c0c427884b105611c400983ef0c39313e3b68c8897571dd46118c4f0dbe4a9432286432716311410d841917564c043408c3aaef71db45a94a918b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x4966085947ea3df1ddc3ac864f252618da737c68f0d2e08941734d979b2e39ba8dbd4ab08be145244bc25f112d22662308a2a85b305c4979965124b20f648db824d0f160c9490282d9045a2264932838500264c9a44cd2f30f160c941ec9205236e496409f816b02e205b444c42d9a5e6594492c83d9236e09343c5813f0f4a5adc1cd93f707760e140b5816723de07242ad87af05b147be03c91eea98711a42358c50a3df05acb45501381ee404a85bc45f0a1616126b2c45f23dd2bc64eb8657216e242242fc85f0b262bc42d38d64a807041c65848998f1608b4ad48898a7ef05d4ba553eba7ca2ac49f4cbcd18fd4f96b918ab70b3632729e4cbb505e22e4a9b6c02f26bb08b421953398d0a547a990c3cb21e94bce0ba92ef937626b64d6859b12414bb61818792a20f213488352cd8e6a1cec93d52cb8d0a530a94dc4f109a1424686a90910c6619b48714cf788fa33da941c6ed08e613628e3c6e300a2012c23991c691b31b6446c526d8dce1e04b1b524180c6019c2c04d1388aa117c2674b75a36230d4b8445b78dd608bc46a92ee813f064c299809f2a1e16da594cb75184a2ca4666817524812ca69368b291afa506c2d88d12a4db4a0c2f0926ca52f1b041039534a50705d45a7527b809a01442b1526da20231ca920cc950bbe2d3a91ec4f1095948ee20a942b09e25774a5084d0a45b1e2c193875296eb30941ed8b749b1b461c3d180130ea6149c9fb803096eb48b4b4e923b16ea2d3c2ee971b1b192dd62e585c316e948ee9ff8c72a45b05d461251d587a64bf487c916aa39b0f54a7c49b1935a26c403e517b815602bc35d8086a2bb12dc9b6511d80a25342868c6c50f6142c66d6939a9e430e9433d446f840a11ba6d8c3ab04c20f4438fc6db0e3d3676aaf86210c8935be1b681c306e1352e0c28f2099ef1bb426c4c498a3e571a473c4732c811ace35286d105e2239c3594c3588a610d23dec77d0bbe1ef231cc77f0c712eae00987a30d2a120cb234b6b8a361df433c4b2d845a4d32555c47f018a13623f0c7e107212a46131977494571834305866a8e3f457438f872326b91c7e8bd871f22b9275e35187aa91ab192432283f72a85233e12a82128c731b5431c48bf8f5e4b3437f476f810a00c220bc3b9082d1db63d196168daf07dc97646718ce25acca9c87aa8bc70c0c6d885671b3915c604581c88a571e243749637045e0f8c063961d2c360b8c099911c89eb004c01f803d069d11c627a80c0868f004c1a3446f841211b68a486492ea2191220bc013063e5a94624405f88ee14aa009c8cf00be1664bac95b90eda11b400986571995004e02f9759119e004c20b8b2d2b721db43aa851b0ad21de43c788f5110223f446391e111ee46545a98c630ba6163c2a28107083257242c48c7708ca1bb4b14446d80be5d644678b2d0f96163c083405f80be5d3439d90ff2eb65d6446780130ad21de459695b90eda30d4b4f85af1a961f2c2d1810680bf233c23685af0e76017c9568c3480bf11b402f88ce88db5d64467846d020e11bc23845479fd214dc85844718eda105c54888ce88df2cb40099759119e041c2e184af0eda57a451580b7178111b659687cb2b725d64467876d0e76332cafc84711869105e59683e72e9d0c6e2398cf68633195c3278cc0802b16cc55e4013802a004a059c5b31565005646785af0b32005402fc5b315690056467873b255a105a009cb2d239a0f941f383db2eb2233c5d581072b7218143b6801313b230a44ea8c9916a62f0466287cb16d6332c63b86a12bf21cc40594013ab725d6432787770c622cb48e683e507ce0f6c4678bab020e004c3b7876d065a1d5439d8c2913ae32644e98b5317821f2c36b866519961a8400a8ca7255a35bc2a384012bf25a7caeb90d10ade15c417982f500be178a00ac6d704c61e744e989d70c9e1ddc302859718c61cc463b86ed09e211cc2678419155618d42b888cd11a222fcac288d511fa186418c831b08da11bc94194e700291cc63ce8730a39b5d3c5964bd7839a2ad25d5c7350eda2cb45d585e52acd2eae59683e717562f5cbbd51bf8b662aba5d5cbab17af16944674bab965a0f941f39759119e15b42f2876d175612bc2e58bc1016e49045eb4baba37e1db45d58ca6a37f163c4674d7ba3b648ea398c5d70e61313e3028d7b11ba23ca398c46b2c76219c457873125e528ae0cc853b0ad615f493c8fa08e631cc42c448cf989e28ac46751bd8ef24732479c6cf11e52cb60098b2d191542ee96d922d071d42be22b84329b4f1b5c31a4d7b8f3a4faa6bcc477189a12ac28294ec9aef1a142674d6f8ede50acb38867c9a8f07bc13d4cef8eee500a656c6b90a06313623b84a2965b004c3b68b2d189a597468b4c4d8eda004c669873b255a004cb214b2d80261db42d78b2c989347549594c458d36128a09ac73b0e6a15ec09a855c987f1de494b4b2d8b622cb261dc1b729f530d661a841718a530d63b68c6297af2f5ca5592cb019e3de25ebd07b26423e825d1d27529062e8a5d5cc77220232625d1c64f11c513362d9892080271db400984cd0e764ab4b884b838b662a225b5c73b253613ecbb64b698baa2eba59ec5990b662bfa555c64f27d113362668013802628ac627401398fa2aacbac80130eea56e43aa873b0e6a17542e88c7b027e319c2ae96e92ec6) (ReplayFast.packedGroup 6 0xb9474c84cf0ab23a74160853d09662f1a909c8111c560514080812f22633a7c894c53b0c1a183c29f85431d3a5cec74c47db8fb637d472bc0ed10630b5c54947db83523a7a0e3c1a728bd06f602380451cce0d7c71541218436048407b83770e821d3ca62412186ee395a002c00502a6055c72194111d3900161bb821b000a4d9202dc0470379001602d8831007a08e4023804d0206461c03f81c7000a390c09081bd9cb244a40f5927e8243182c30893351bb200cc90994bc800b071c10d874f0e820ddc1b6883102b203dc09081bd2262180400241c784361d3c3a0837706da20c40ac80d3038e390c0de91310c023a6c1bb874f0c16184439c87db065a001407080db1bb237d499a96470695016e11c860b0c1a10ecb2196291c56016c02b843b1d423a0cae8844301f61c6c2fd8e990a2a12bc2638e9f1bea06a405f88130ff920c61bb88371061071e06b80dd1bea37640e382d70106034c06456b38c9e3a82b14c60b0c1a10eca6f96431d41537e21d95d1088621667288e98906f1d3c39c94df069a4e42418ce15029e08e472c81eb066a0874418885906f91f6e11c93911cb207ac10e883110b21f6c72188372c523854b2ec14f06f958a688c93911cb21f6c7218837047207ac10e883110b238ac0a4837c906f0cd409081611c291f6e74d80e502a639640f591290472011c305860d043a20c43ed843b2c863a0a090c32d2722396419a8e1503d603dc0ef91190242066471580ff029258a441b812aa2635614750878d0bfe3a72002ce9b0472011c1bf885910ba20c410e800503d6470472c8e83087e00fc12891311d31596e30081e2a84b020ca12565186ee086c0939364ac8f020c054564384b21c5c33454bda9be3524744827d03160272a51c0810c1a183ca5194bd1d3612bc25c87251d3159069338e98ac5308e410e561781ae038c6f855fb93861d9c4bb4c0f8c9e303a8c1c6ff2306275aafbc07703bd57d601e86110c1e022c0828030aa6b54d466655d7abae39129a5d34b089e1134755534ba6963ad2aebce390c66393aae8c449089e3a72ac4c5ad0b4e360a72dce990c2a396aa68cdd91bbe14d46e4420b8d0e1a5c9cc868f00fa0c24a8d820b056151ce12b9596a8d351cc7034e7b9ae6393a0f3c1e71ced36f60df91209a93182c30894d0913b4e6c0f4815b03c601dca3445f79bb2123c74d456f8c16183465f8cd11b7a17dc6a495391cf6562444e856f0bee1f3465a816f0c161844668860d197e36f46a488cf17425744335807908ba07a434a8687094651e4057956caba322742b787cd196a01dc0f4946eab1322742b785f70f9a182c668860d197e36f45fe8d489cf7182c668860d197e36f42fb8d490e2a15ba6a4c60d198e1ddc3058cbf0eb222740b78ba10d5a15bc34786870e3a39ec6a495890aca1e3c47e88c70c320a0ca768de2ab7316546545589913a15bc3e695891d69516e0e68b549a93182c308807301ea084c6a445f78c1a182c65f8dbd113a15bcac295b901ee03ec72787cd28b617dc65a55b9ab0a18343058cbf1b7a56e4a2dc9dd13c22b0ca08945aab735614306860b197e36f444e856f0f9a1c6c65a85f71c9e07a49cd815b1b2d56261818c8aab0b182c306945892ff48c44bf556d9b9a38ec1418e36aacf06d41ba5565849e08c2aa8c895121243f2aa5c463145554e603a8073145553ee2d08ca8a3172b0c857cc8b1f8f166c654420b807e1a5c34382b5041603d403e4e87893a1042728c60d0c1e154c21a4dc39ca218547334dbd998e193c6684db7839a2b0a6cbc7410e9e1834308836f11b64d926b9cfc71c6d352673182831bc5350e36586cf1a9115be2b78377199a182c30686112a72350c1c086650fa233440b782131cc605bc5d0860d198e1ddc3058cbf0eb21b2c35095390d1e1a5cac493e304360bbc17882831786378ca5082e69a8733342b78d4302de22726a1cbf91b5e54e43058cbf0c1a2e840fc86651cc5079e70685351ce106f60de81e68adf15bc305860d0cc92f66305860f2995227634a874d19161634b90461d8c1a183c857456f999a365ca7d860d0c3a552c6de8e871cc63ad46a18e7b1916055c11f8dbd0d421d942988cc71742334430b877705f207e42b788c117b222748c54d4385de1834666954b198e334436587771ae6322a30ec7d70bca53ec6cb91f7199a1a3c34a860b0bfe17ec30e8dc309aa55446db8d431d5e3adc25b8e02aaa31a3c34a84d50c1a36f47578eb71c0612dc63c461d8c1a51ecaa58dbd1d0e398c7578e7b048603944ee8ba1288207e430e554b8c1632faa9cc60b0c1a36f465f553597860bc45d0551f8b7632a26e1d4f9061936f632b864d1b8536de305860d1b6e36f2a87c64d2b6d39f634a874d1cdf163456b4d978e821d3c3058d9706a60dc4085803f23ee461c042803f23ee461c308860b1b2e085c1a98215272239f43a7874106da0e5c0458d6f1cde0faaa7dc16f0fa153e63a0874f05ae0b4c1b654e78e821d342ff8558a9bf182c308829d29a309441094d97a9a21d0434a874d0e9e182c30887d102de084c8a4825106da0dc42c6817f07c6071ca6f8e7b1b2e2f0aa3dce4f28f638eaa68c7410e9e182ca6883b922920e5c1b654dfae0a3342a68c6870e721ec43e854c583be0db40de8370a8ff1a5430586870c1e1164949c4a90829)) (q (ReplayFast.packedGroup 6 0x3a241538216837f02747158101000a3a6c02d8e7f029e182c070812102320cb419a8e611cb1048608080451d36016c73f814f006a183430788031012203c8e0843b087e3a649c38434813b001474d805b1cfe053c08a80350e9e183439c804d039e06fc42e8809024209346fa80430fc620a404e8e59069e0cd408c80ff002207ec0fe82b91bb20a0c7388aa306fe5614b5942b98c22183c01d876e813b001474d8121006a073c02d8e7f029e09346fa80430fc61fc40df8809009a045434786970c161a1c308860f007e20dc73882b9065a046407f800b006202146ec809d04fa233c8a48ea10e3a399c17386fb05862a6a15cc05b022a20dc73880431cfe053c01a860b0c220d4ca3b82171cce3a8413e82fc849b01341268e59007e4962126c1bf1012093473880051d3604840e7804d00b639fc0a78035066a0464003801124b21f8c01d88291bb20a0c0fd424d80b60704a7c95168243016c73f80d301ce036c07080e51ce237d46ec8e430242020c0dd8e6705a603220dfc0051d3620b40df80e701b609347388df51cce087e12582d311a506fe01a80051d36073c02d8e7f029e47040238e67000e016c73f860b037e0d4c72c83351239073e21d844b087e216474e41bf865a202a002c0051c8603e4300889c800b016c73f814f022a001407180dd01ae39c46ec8df5106e00ec150804b24b2383c74f8e2b2252067c9b4400580b639fc0de860b0c220014196833506663964744803f2496085c1a982a704fa399c6ec81bf013a01fc8c3810b2ca238aa0dfc7f30fee214c27641bd8c161834119824704863a84738871908c219a2002c05b1cfe053c0df81cf037a3a4c0cc81d90c1a184410f87f3109e0ae41be88db1cce001415d95171bea068c74f437d80b604543a78739069e396473f814f1ce20df430e95a51bb1187601a8283013a2b444ba800d105e1f8a1bec16f153e169455242b980b604543058611106e39c415c821706a609f48788e6705f60aec16192871be90ae602d81151cfe053c01a874f0c16184439c834d06fa202c42e80ff000e002c08091c1118638aca6f8dd91d42027413e88ce843f016c10f8e7e837f016c73f8821104621440df8e5909da0cb415c44ed80b639fc08a88371ce2090c0a780350c161834308860f28ee085c1a982151d4209f4733807b271a0bec74c82c30866131c6fa42b980b639fc08a81bf1cb220dc73882431042087e42d965c841723dc3c741bf9042216c0a782b8837b069474f405b837a390c0c4860b1572183455d805b224a3a843278abe81ef03d40778dd91bea03dc040809c837b016c07c816729b50576a48857480b7016c73881bd1cce00d4023815d1052093411b81bf1c86053474d821f0c3a3a4c38282c31bea0aec10587e711260714549927900ea01c4257935709da3a742f285848e0b3a6c105821f24ed187611b80470582082c93b4235891e028a0dfc23500b639c40de8e67037e3a4c160868f0d2e0b9434a868709462a5c185c19326e2376211ac05b1ce206f473381bf1d260b04347869705ca1d043a780eb2ace37d474d868f0d2a3a7c26a81ad096e2cca0dfc1bf061603c40c98dd8837f059c02d8e7102ba20a40de8e67049a1fc411a8dd901e239c47338e9b0d1e1a5434b81df037e37d41738e9f09aa0b0c25b8a9888af03c4185423581ee02740408df5037203ac89940f78c16184413e828326b2396202dc2351c8603dc02d830b82ce580202dc2351c86016c6fa830b1bb202040ae8829037a399c12687f10d1e1a5c176901304fa064c04e423580b637d41858dd90102057441481bd1cce0934023821f1d361fc401a814d297a061472c94d9046a1f9c41087fd0c3a068422b8e928c3b02ec26e81d088af1f6c1ad8e2a86170a84308860b266a39640de8e6702ba20a474482ffa8ba09f4a8c405b82ba20a40de8e67049a201402584571cb20bfc721814d00b600ec041918701fe591c7448339030e046202dc1bd1cce0574414824d08ae087c17f8e43029a1fc46ec805b04fa17dc382405b9cb208d4076825706160aec02d44578096095c0ae860b0c2200fc6d78213266a0cfc196827d1bb23a240c88ad1028a496471542ff837a059c688959c849b3a6c305861101ce036c0708e711bea3764b239335284a3a2472c827d28b906f610f8e9b049a234c0de80e701b639c41698df4843f10ec10f41bd85fe0d7c7158101028a06f401a913124e50bfe12688d305760d64749835f1c56182c3088457102e205442987ff05fe39c41698df5034e5cc405f8dd9095e12d499a8e991cb218741208ea085ff093446982bb0c161834308823d048a396475082130cca09f437a82fe82bb20440ae845786be0d647158e9328be06ac74f425b84b62262110c43b0e821d3c3a3860d0e723a7422093332c81087e305860d294e3a0a105c60b0c1a1bd437d86651d4105767338047106600d43a0868f0c161a1c3089213009a0d6c0ae87c50ade115c75094df0476087c3198e99044208740f58e59007e36bc1298213067e05bc3e887d30416142c22a8e9b0e3a3a7499a81511bb203843f142219d260aec16382c11bea39c407681c1250d087e749860d0442087c16083d103d639c46118e5927224acc6a444579d3e3a4c3a0868f1cce1a543a686970c16183489294a728b23a6c22b84631ce2) (ReplayFast.packedGroup 6 0x2c1a2bac005037a51c403a80670c1650ac081843b013a0104a2085f7289e1d349a594790e82182c306830129da157ca43816f0fe615dc2d98d931b32291c328864f0ae91fce2fb81891bad17de0c48e1e8aef354c6ac44ef8c16183432b865314d9104622584eb23e615ca0ecc1d9161a0bea1a2c0e301ba375216bc5410fd1093624794d8837f0394a4040c99d6a5214754409d800a032404e80eb0bee4eb204ec005013a0324a7b81bf0bee07a46ba8de50d1e182c30085ff1bf637f47008dc50a6650ac6fb94e71a31090659e8d88837f182c30780750499040e5ec800481930274002860b0c1e37aca6594431c9e0d1471b8241006e012c0208e47089a0324a298e4905ae38eca3d841101ce13bc41595251c4a040c8c380832ada0d7c71c81bf266d13be073889328a639242f884ef090e123c4b98dcc85af0324723804b0082184430782d701c2373404180310206365c064804b0c1e18440208e4705ae03846e680830062040c71294531c92087c07687410e9a183412b914d08a23914aeb855f0a82324a16bc345043e032471c80471c9e391c2268e37048200dc16b87e5107238e472782410c1650acaeb934885af514c724814b28d503267278e47089a381c0648dcd01c20b5c2bb814f02a238f4b978e488aef0d1471b821f1c7207ac7278241006e010410f8e3901da012c308860f011649640188e2501fe4eaa16bce47019237340708e071c9e11341a28e370482012c020868f0d2e1a1ca3d871d2ada0acc4be92591c4a064c0a2860b0c1e449c24384148193381c06481510fe5032602580411c8e15dc0738e3b01920b5c92c87db843e1d043a783748193087c025860f0c220104041803101d21d043a78b1b01921f6c54983748fb71a3c34a860d027658c22bbc9731c9e0d1471b8241006e391c22687db238222a43f38893090e514c703844d0c16183472485f10a6613bc6b585768fb7182c02487da8fe7514c72444119c7a393c3c68410868b393c1a28e3d2886514c724878d0822048441b44118d1e1a1ca3d871d19910d16a21860b0c22094c6d7834504260cfc71f94531c92381c727868f0d2a182c34386111aea14cc0ca84a915f24cd4a8d424d88221a5434380f92831058e1268cb0813b00143068163095e4554a3884590139187675784b51d5111766ed84b91bc1058e0b1845d0c391f6ea158e448c3b0014a21860b0c1e0014a6580b10d1e1a5430e84d31d52182c30687da88bb058c05880050d1e1a54305860d083211745ec944309a63abc3edcae50fb62b8a3f1c14528751dbe305860d0e32486222ec1630d2a106434780b109b6134c002860b0d0e18343078ae315ca1dbc2548411158a11742478de30fb7193c574476f89b61a5420c868f0162134c3a0874d06021dbc2af837d15b91dbea2980048e0b018c0f4461d8c1650aa2fbc07928e113b62768ce10b42335a276c59f0b6a34ea21dc60b0c1e116474341638162001434786950c1a058c21d8085299e13548aa809d0e8210ec180874d0c1a0014347869501620214a6784d522aa158ca77816f09da1834002915528a60df2276c68f0d2a02c426a874d0b1a349c2d08d3288770014a3f947086ff17f4a84409d813a3ab425a8ea686fb38cc1be853d0a7e38b21becea50a8638c2110c15b2981058e0de80b1000a1a3c34a8e4b1c0e088426a8e47096e18348aa8e070442391c72586950e9a16340c985e91b9a058caf294708603013418041638e821d340b18a090ac60c0608582b88443182c30784590822127411042d39c0e08860c98dcc837b0014082947100f2047a0b1c7410d1e34a46c28d370ba615bc9eb8b5e813b12dc25c8ea2800b0274002948f1c29057622a8e50813b001470a81051d3a001470a932b1c560df408f933300b63a642a081631cfe06f49d48e4305a608840a58045013a179409083011bea2bbc49480d702b90df674e80051c2a4cac715814b013a179434a86871d36128c1be8e4305a603940828121060250f46fa81d11bb217dca88881e86fb0014a7b8e14861f1d043a6804d00a2157a185c04b25c50c060028e15031e06347448dd9023a47dca1f42fd858a0c02169c0051c2a066c0908df4849b182c3068daa83fb483490541fb8c16183456741cf8bea063456641bf865a446207bc5ab0b5a33fa04ec6950e9a163474f80051c2a1d043478105024202746ec943f010a0134028924724f6060c71584d9061e44a469f8a34813b001470a8121012a027434a8687095637d474f868f1d3613542fb85e9096e336204ec0051c2a04846fa80d51d3e027407c80fb1c8639c40d185eb031a528c3fd87f90fe2207407b81d102a639fa04ec0051c2a02740b2845f0d2a1a1c04a84ab024237d406a80811d3e1a3c28784af09b2394471581a901761fe440e81bf03d2390a0dfc5eb031a051c0e8409d9d3e001470a87410e9a3a7404e85e729ee4cac721855d031a2c020b0c1612a25048602595f4813b14ec29e8e9900b718343078c34800b016c002809d0312390a04ec121013a3764078805b000a1a54343860109460c2a090c09d1bb203c444e41198372078a04ec05b0326001202dc05b1cfe0454121823f1ce220dc72c4005800a3a6c02d8e7f029e02747158101037e37640e781190242039c6cb8e70839f016c73f860b0c220cb419a83331cb2))) (q (q (ReplayFast.packedGroup 6 0x1d3407f80d326e2121c02b80530e821a542048e451c9616342b1880d0a8616846a84101800a381c29b83fd0c160a840de8e3f1cf6065457a4099813a034c04c4057813a034c02b8e470133036c0738deb1c7620c43ed40578022034ca76816f013a00141fe874f0c161ce402b81051c0e14dc6b88afb032a38fc1538e7b04b60d3ca228c0280af027430682b900aa019c027805114fe37acaeb80d90ede38ea02ac03b0c22183c18540118202037c09782ff2666016c0088e731c4e037c73b854101aa37c409080df01aa37c404e8e3b01a600141fe81e715de026443881b7095e49aa008cd97025a040406a809d01a6004410f939b1bd500466cb82ff037a04bc999805b025a0274029805700aa034c00281bf0602392471c95d71c8a0fb42a0842317fe220c00894928603448412b87410e3651cc188816f24461f520dfcd97025a040406a809d01a61d043a78e25037e37a217fc12d0202037c06a80e1013a034c7238dfb1cea365c10f87410e9e06fe6de8374825f040409780e1013a391c06f94111ce904be09680d32486040406f80d5013a37ac71d8409013a06f410f95d71c9e39140258e2508be034c00283fd0e821d34305860d1c96158c2a18d91147e35cc0c08251106e05946b2412d8202037c06a80e1013a00141fe86950d0e183409681bf025e17f402d8e251bd638ec7228e4b037a087c2a184912bae12ac679412f81c2027409741bf825e1d043a685fd1bd610242b1412f8bfe391a096c7410e9a157408080df01aa0014096812f05fe0c041be81be860300143068dfd1cee06f410f837d268e124467942ff800a0ff40f5c6950d0e12aa097c12d0202037c06a80e1013a1a3c34a8e471bf639d410f8d11099e04ba0dfc4910a62338a097c0d324d504b608080d501c20014306860f00b653247178dfb1d563abc756853f0242386c29a8576820302746e681011bb604b40978ddd01b606fc6e3412f8bfa04ba0dfc1011bb604b404e8dcd0bfe00141fe8de11b961d043a6860d0c1e377c2ae853f2992378c09094d10aed04be999805a825b04b40808ddb013a37343a0874d025e15740df8dc701b250446ea41bf813a06dc6e6412f8e821a3c34a874f0e8e1834307873900b610e493384d5236201ec4698d10825b04046ed809d1b9a034c3a0874d025a59d42ae412d8e821d3c3a3860d0e7246ac93341019b9600141f681bf1b9204046f0854303d604bc6e381a9097204b2097c543000a0fb4029805701a649ac257841f110a206409741eb8a8600141f68419013a37340cc812d08ba06dc6e341bf9b960c040df8ddd01b604846e341bf8242371c06c8dd51bc206f46f18dc708321d0434786950e9a182c30684b90ac613646958d2d0c9a1c6c697409d80ae037406b809d037e35146e381bd043e378c6e884091bb618cc0f582ff1b950c062a18de085ff00142048ddb07da04846e48de1033e150c26b88e483d703740df809d1a8a06f46f180d71b8e087c6e884091bb618cc0f5804b24b107ae002860b0c1a00fc53586151b9d06fe04e80e5068a06fcb23804b043e3a2c73581eb0c22182c99a8e5f287e0bfc70d41eb81ca0d14308809d0c164cd472f81bf043e39ac0f5804b0076020c8c380ff104e10141808e2e880b014c02a80d327490d16308809d0c164cd406b8005037a0d147018ded0c2a10ec2028421009e0c046fe8df7000a37a4203943f1bc9108606b8345080a10ec6fb8005013a06f470186110c164cd46f6861501a637bc319842104ae1a3c34b871b28e60c440b782ed07ca1f42210cdfd1c06182c3068df30f1a36ca202c0d7068a10ec6fb8005013a06f470186110c164cd46f686150076034c306845f080a157c6f7863314da1082202c45f0aea001406b8345087637dc1f6809d037a380c308860b266a37b430a803b00ae034c306804d02be01f41258def0c6635043928877080a121ca1b85110f96220c700856f0bb6108a392c1eb00aa524a2bac34508761a3c34a84d88abf013c210412d80a6015c096443b813a034c02d845300a20c0401d87410e9a1574210c1811b2d0d161a28409898e07fa1a2c687013a0a8439c87b1000a012ca1f874d0d2a1634180803b0106461c07f821f037a1844305933500a61d043068563068a12bc21d84091c0a38847048e0b1c2e185431985431b2110260298057000a182c29b81890236200c404887b10ea10846b08d710b3a1022210c00507fa396c2108dc2887738d47318eb71c463a44a208ea9033e150c19c9368868b1d04180809d0e9e020c10f91cf038a0dd20ffc60d0c1e1c920dec4610edd04b60de812c83a758cc09541bd902a21fc20f409d81c60d14b0b804b03fe039473a809d03a606f20ffc189287e38320e9c19f1cf106f604e804b0076020c8c380ff1cf217ac0e9881d101e394c29d854300b639ca04ec3011c4d001600294530139040e305861103fe4cd48fc409d800a510c002860b0c1e1a1c04e86952525027604e80050e9e182c30887390876040c07280e3037e3aac73a8083266a02a472f8e8b031e048470d83510a660ce454f4103813a001421d94790c16040c9a581bd28e250ac03385750abe3ad471187f3060203223f9c533114a03fc15c455f8aea182c002942b0abd19465778af7083a2b6a2afc74d0e820c042af837d0c1618345828b030c9e) (ReplayFast.packedGroup 6 0x1014211801d07c604fc22e842123420c741c24421803a57a4117843322c210844fc859714c5108600e822f0866458421085d513da16c449744218842278a22ec78b06de0dac3a8822f087710cc2b14423825e01f410f830b083f4bcca5980192202060a202c30b025e01f410f813f07c6101406395b528ca0722202c30b043e04fc1f1812f00fa007401f8041080a1afcaef862b0e7a5d8ca8e91a0880b04bc03e821f061610141a285650f1604fc1f1801d2bd2506c337938b0866158c8b78751043645cc1bb841f084629d45418a15150a2a0436791ee884717545058a0d2d1e284220fca5314c6296452b8a5d0eca1934b3d4405868a48dc2c243458f1604fc2ae968b0ea2586a185c21f025e01f401d80412bd20c2c1a28405083e10ec253842308ba285453185c3195a299a22ec03b0082129c2e285db140632b4503443b93f217142e885db13de27b4bb089e2883f04bc03e821f06160d14202801d2bd2107c4fc85d10bb627b44f19735087610d220fc12f00fa087c1858345080a0074af4841f2a8a10c4211866908ba135c29a85db141a193450745359506193454044d7807a010426b8a15150210747ff8537218d135e01d80410bb6280c23b892709561b0c2d98a1288bb29dc2ed8a0a883f087c1f1812f00fa0074063847316ea08bc22e4405abd227a4202841f087719bc9c5441f803a107c2398b74883f00ec0208423146611dc49584ab0d8616cc5244405949600ec02084a7084627fc51985c9195a28da1a2c30b043e0f8c097807d007e0104af48301068a292c4f48a490d7e577c31593a30c9626345228405147e19b436992312eae43f44bc44058d7e577c01f804127460f8c1c29604868b04bc03e830b043e0f8c00e83450b8a17442ed8405271608bcaa2865f2a7a031c21d4405883e00fc02094030cda101431586bf13c5107e35a95df28061cec2028a03255a278a1a2c03b007e0104af489f90d7e577c315873b150a0d1433684a708464ab453143458e7a0f8c0f29605261a10649ed430b843e0f8c097807d003a52cc00c830b083e0d14063847d16ea4e2c117865f08bb54f421dc2e304d20c4a1a2c301068a16bc5244345803a10c4aa28487007a57a421d8a151502107422e851115060d1426f8ffb0a6a1604869445d86022a1c00e923112fe5b142c08a85131e15a41d88175079242d221dc5db134d108e21185d10b9e2852211c43b1495107e22e83012bd2107c543859914c5107e18085d10b5e2982202c0c7003a00fc020843516ea4774345866d0c550c2e10f83e3025e01f400e95e9061610d42028423083e1bc4063951505d20bbc22e85c50ba2293c5298a5723ba1b4ca878a5888bb165c519441f884657a4097807d043e0c2c202841f146610ee2ea89fe884757a4097807d043e0c2c2028799003a10d4b9a841f13fe28ec51f846708021aac211923112f210ecb0a88c124ea291221dc26102ea266a211ca3f147627fc24380410a2219a452084df2195107eaf4812f00fa087c18584050bb6282c2008a0d0082107c29e8581142219ac32790ce883f2e8c5084405803a10d401d804114962a0453a84010b2e298cb9a8a15083a3cc41a2897f013624da1a2ca15090e01042888a8309be4312185c3e3003a4e2c37581e5045e5514bb580c72a7a46c412dc2e304d21c64189421f825e01f4af494b30032087c18589710f32107c378847d129e096c880814112aa17143be851b12b60d144a2842312be1004202938b0876192c49c91e1063a13d4463896906ee23f42b48794880b257c4aa801d008210d44b184cf09f6259433484048877181412d8789271608bc32591e111821fac18a831706ea0f5c49d4423860216bc4b6441f9296253c20f896d02f6176c4aa85210b1a1a543c592e921e9107e2ed8955283616bc4a2430b843e04bc03e95e913620c2c211941b083e278c2f089f88847108c2f085dd1495108e50a85df13fd107e20f85e1084316c4493441fabd216c449b44078f16004c18e876c8617087c880812f00fa0c2c15c44058c9a431c2a19038868b00ec020923c8617177c4da43018ed65c3a17fc013063a5a9215cd5e913b9096e3ad8968843f04bc03e95e9137627742ec893e825f57a409789e083cf013c02687510e860dd20dec04f00961a6c34882ec825f04bc0de89a90bb626e20dfc1bf12ae176c4a641bf8bbe178450041bd80a2013c026878b0ac61d44290837507c606f42ec85e1140906f64a685d512b104be02881e5009e012c02684d10de2445423e84732a2a2ddc34582ed05de0f341f1812f0f16158c96692a9037a25642df895d09f650744b3896b278225820ded2cd00a2012c26885d90b9a294427d941d14b6297c9e08a54825f04bc2ef85d9146904be4ab85d112b104b65e1812187a62ea2080d325002652c202ac79f0f4a0f12029d40315e50046029801101a602640b794ec80a702740298e25002200141fe86950d0e180471780db1bd2128c4b9405380a6015430080d3113a014a04cc6950e9a163402bc85f0b26357a02ac01101a600141fe86950d0e128c9b840538022027400283fd0c16183430880991c8e014c15c8055009e01446f580d91c764cd40de8e7b2bae29b2029c09d0132391c008860b0c2204140298deb01b238ec99a810080a7001404e80110132391c0828e070a6e)) (q (ReplayFast.packedGroup 6 0x197e2f890768c5b4ab423b941b2546479c2298455228612b430186c729dd17f6278925509a254ac9cb4577802e09dc8fa457586c61d4a263c3c707960e641a7c013069d0f7600b884d23410ec69948a9c8197131c065438b8296179c3f4435980ea01cc33643398c6a222c25d430b86d64bd41b74301818e1bc41ee928a85ff1dd43bd8da4857f1d5c3b18c00857b176c2f08b70855f00d40198ece8203059408042898bb60fba10fc6a10ef215ac9f0412f968a2cfc10f8b4f167e1a9426f86cf16aa461448b88bb1112119c5a887d111e62d2c35e876b092650d409783bd165e026c544412f969e2cfc35284df0d9e2d548c2891711761bf4325846726c22d349c5812e843f087c3e48b530b6a2a2210fcb490b462d0a097cb311676098c3ce8b4f167e1a9423386cf16aa0fac2ed918507a2245c74b88c4812f119c36784ba80d7022c6c740698d4e097c178828a8083025c17c8288807f00a40168182807b0214a44937080770dbc46d8370803b005c026921a80374b4490f95c8802f006c10f830113ba273c00e872b0eee005c4e283cd274100761bb801b05fe0e844e7857700761d7c1858af11391005e00d82ff0742005c4c9801d1306098c2bb803b1af60e2a01dc0171326006c020803b2582270a01dc01b007e010401d93a3138500ee4bb803b0aee0eac32f85770036004c4e189cf0d6a1d5c4e487ab0da20bc4316890a807715dc00d803f00821a7c9d1812e802f0c044ee801b003a004c01e803f22120ee49128069002e1e141ed82bd130624844d689bb293e05d406689a7127e00ec05b82ae8077006c034806b002600f401f910903be0af400e83b9244a00ec03642bd87b6006c3c28013007a00fc88483b9003a260c4bb82f12ed22722157c03d00763afc0c28f4080db3bdc0c98fb2803715d44ea801b134201b44bb801d1306262c157864b0d561fcc48689c2855f17f44e4865f0036262c2ba86d113aa26843b186a300da25dc1d882f1230501b600e806900da17f418885750cd20aba037cf8b213a0b1c844401b8d52269c32f87f30aee137c352806900de17f435484870a22262c01e803f00821e5c3b1801b0f560af4248908306723fda15ec03d007600fc77083391e15006e26f86a50dba119c034806f0bfa1aa424385110e3e005c00e80cd1316006c036890b1206223445d87010dfa192c15f84bd1bf21064b679673057a08c47c042bf89be1a9401e803f058a0afc16196cf1cd23a5470c8e5d06b20cd474046a98d521c7a3f9c5fd13911aa62fe89c90aee4ffc4c5801d13061a8c1e694f107b6264a30ac1a1034e402a157c3c5055d17f64c5830113ba01b40358385003a01a400d803f008201bc2bb87631306273c30a864b0d52270c35a85fd0c5e26c411889c50e6a1cf43bb87e306da264c1e687cb25f60c0c43046a98c2a192c036806f0c2619ac35489930e2e1c2c3f989772aa257ea3f9c03b007e48e2354c7810d511856a0689930f0a18544e186a98d5200744c194f10dc20f343e24615807e010430a47e38f0a0f6c91047db8a36135a3cac6a1189d1dbe19283748e3f0c044ee428f84be07e41d7828e8d5b004c9ec425b8d5a096a38cc6e309f64fba180c9cf0eea1dbc48b88bb003a01a4036830b06221c7c180865f0db600fc4e489c30d42195c37f82f112ee1c64157918d1316264c1d087248edf197c5169699127e0f4497989928c5b22ec01f80412bbe18b434f956a8ecb123c84f430b861627543e6946113791c9618b935e8e3f0c2c4ea4719803a01a403683bf06220aba355c03f00825882334c01d00d200ec01f806d0d8e09b418882b28cbf00744c144cd87a2098c38f430b899a0c2a2fec6b50bf918ae1e892fa8bfb00fc020970c8abf1b3437f452d84e60f5c9d842b9808a1f8a00ec30b0c560ae42bb89cf0eae01ac034803b008201b4037801d0abe14b448190eb237623642fe864b271629e450684a70b5e27ca2fec2b90aee273c3ba855f121222e448588c70c561d5c2fe96912c3118ae15c806b00d201b4037801d0abe240c87591d30abe240c875865f0c5659544e2462b939e0ae4036806b00d201bc00e855f120643ac8dd862b0c96236448488b9144229ac5059145235228ea2afc5770bfa1ac44e787570f560e8487a82ff0abd197e036806b00d201bc00e82b9139e46ec4e4462b807e01049c58a7914d6185635a862a8bfb25dc91889c904d20ae42bb89cf00d601a4036806f0d9a1a8c30a9399074217f230ac30b0aee1b1c2d789a08bfb0074a4e45938d9a1a8ca03457793aa15d62ba89a125de1b0c01d804108ee12aa2bac06f0aea01ac0368069136115d62d889208abf43f43d583ab131114d61398325235208bc3c4953d120113d62e488d889af1814901445da0860ce482944238b86568a210c0c72a2a54f220fc41d22c510163bb8653240d0c2e035806900da01bc4d8421f863a13d2097c6a90d6225ea00ed5e9025e01f41858a2f080a0c2c10f812f00fa107c00e8a1d0ba2286212dc605116220ec92d401d818e0f8c00e961d2e6a10d49c5822f04b654f220fc21f080a04bc20f807c880b0c2c097807d08424e14097807d003a087c1f18423027e11748b084330c1a10149c5442388420c2c097807d13fa176c50c4421861604bc03e95e9145d101620394b68617087c097807d0616) (q (ReplayFast.packedGroup 6 0x286630586c10d392856b548920867b004c19e46b18d6236c2509c105263121ceaf487d6888b094414e83128003122c22280e109d6224c44888730fe20004a5644d38d2a1a3c2694a11968a2d542e88b46941f022c04882e8941b065c1264a0b82aa4802504c10b2add04360869404940f004c95d4a05a6c21bec4b64a0390924c1a500c02b004a09ea4ffd3d521f21ef244fc41d11d6227c8b149fda0d6124478141bb83760b8a4fcc9f91dc2037c7e849f981c2039c76a49f38ae2060a311c62327b927be026804f06d5062e0c8818b1f8127b627e84f700f927a654585d90bc22b7a4d8c5d10baa2b724cdc99b1dfa41640c88fb8933726c40c3899a93c7139c26e8ae693bb2c5c56684df15c127567938feb030a417a2ddc5bb0b9a171c2e08d8a8b7727545bf85bb16f127562e285bf16e1273e2e585c71a69272682a9047066a3ee200cd4b30032060a4e2c14f02ae401a4e1cff5066a42a216dc2db24c21a724dec6e30aad26ee1d28724936b244c2e8851f08d622aa4d8cd4b1fc526b61908212871f098c1e8838e92c312044b0464d8c9a1d9a4d3c10502f926863ad92ec86971d6444a88b90c321e440fb83770695266e7dc818b1db522c636888b08d67097c35949938ed20c5c5b545358dd609cc1eb822f0a6a564c04582ec931f01e4964498b96ea0f8c34d847b045254f24c2d63714f925fe117897e930309aca7e4617a6ee53343818648853303d414c8289810e534a13fc7750b7e1ed211ec521002d087e32b86a10eb218144c2898113161b3c10f8bc30f321dd41448bb508d65a4c2ea891707de44e446388bb118a055c30b86192dee157c223823d04fe139491a42899762087c5e1898b2bf22eb4a0d8bb30ad20a224c6d1811149087e3e4821e9317087c4c587c91785262e5d7898b176a087c32b8bb1106a2ecc4c68597175926363ba86132b6213c438683fd285620b426885652c9606ec2ad498b8eea087c8808bb1176615a4416969f07fa56c45d6421f8dea2edc4c6898b176a087c5d787d7131e264c5d9498b931a2edc37a85c10b7a262c3eb4993a8362eb42d18bb0931f171ca9f8b30931b1bd43ec898d043e2eba4c6cbb1176e195c3ac83030b4626341f78bad176a2f0c36184732836478c37688232aee2ecc1e6825d073a0e848de8ba925720e3a10fcbb7043e2ecc5d885a3131a2eb4a0d8bb4931b163c5db498b966254fc5d7405d8c1a01724c4cc5f05e22eb23fdc27307ae06f43fd48138b4e500a0e9c77b03a60b645a641d38efa1dec649400da3be215a005c23710261ff405c800b001a074a4c1c4b7017d25fe374934d0856031c1f182ed04ea09c442680310272586a4adc3d1262d1c36ad8942b0bf9198e0ab9496816702cc63d44ff849258b223fc79f0dbe1adc34e44618ae22132060c4ff0181023611386632d2d01763c486e92c6e46642179301045a093c4bf80170e92247423f92ab09b21184077808d011e017435f870c802f4c048cc824f045a10bc3c486e92c6e256c2ac96e9027a057c23d801709b125fe09f8aab123a158a4bec2f12b5d25ee042817a92f3476c4eb4977a6560d3a4bac1db03ba01f24b6c8f923124612483c6d3083a176c4834969875a2a4205dc6c70f4611dc99d89448007002c00180db25b202ea0fec1fd01ee368200bc0171ac9259600b90b692c7005c6c64961802e2eaa4afc0172239257600b91068a57005c295495b802e5db24acc01725cd102e00b840a909b005c4264957802e444a4aac0172ac1253e00b91b2929b005cad4494b802e55ea4a2c0172bf924fe00b911e9277005cae94939802e556249bc0171449142e00b850a925f005c69e4323802e0c8a495c01723e9060600b81809253005ca204927802e512a490c0172681247600b926487f7005c1fd490d802e47ea23dc01708f5240600b919291ef005c8c848f3802e44ea018c017006101f600b807c85af1e943d1817e8297052c16b476591e612443b248f39e2a122c78948e58b6a491246ac3970789234e15d8199244e20ba212c0170849233e2938521087122a637786e704612176368885c839f123c0e745b78f1216da452c6a111e520d6366883491331e6cb1d4577812215da445c7490201025e26f809682430f5409040f78b2a03da442c69111a9220e308922c88e311cc23840cb81de032a29ac3d70a6921fe3668bca90f70354b98487780264b1a43ac01316cd0d2e009834a86a3004c1a8434d80260d323b8c0130ee121c60db941490c3004c9bc485f80264a2242bc79d10ad217635393de90b71ddca0048598d225922421c759108521463c49570906f51c489e48338d9e58fa418c013279920be1ea96d6905b1d649e748298efa4a9a413c759278d208e3d1955290431e8caab481f80724a6240cc04f1ca9205e6058004902b20545aa85cb18f120562e685c916810ec61d883b507662e1a406d1032c3d2026658810718fd02a637184f30d7211dc3d191012d02128c1fe8005276a021c269915928565a140549434900b0ef4a1a410f86ea0db4087956e90070eec87a47ff8d8644fa3fdc01702f21a4423e96688fef16b449947f38f0e58da3afd1bb247e4d4a395c06300a2013403387350e76575238fc3bb28691b76778848f206d1aae2a094e2896b40ec25a903c8d5306840ce8f628cd341dc7bc84b520e1) (ReplayFast.packedGroup 6 0x393c6f18eaf12523aa42598000855b1bd4007816f0fb1003e2be85fb0f923364a47800f05360ab49b8833d05a20fc60af858113c6116c3488bc6867b1f0c3e088d500262eda168d48f001e15f465d85ff27420b448af87852bd203a448883b9039225ea168d3a119761efa007c57d248217ec37a800f0d8e2d7caee84ad08b60cf462283f119ae1e049d082d111090fc62be85fb2482003c256845b067a0a745af847508264e5c3e492df19fe4e9a19ec4ad16be11d420986c7242a1e841598625040e19dc47b400f8afa32ec3e486f5001e118c66b92ff27420e5c19e92c111a90cf69d0840f07ce53d2154d5e916e5003e37a800f2bd23112097c45b1625003e2be8cbb19b217fc2fd85e50dea33cc54682a900f2115494f833d2e8249ac1f887e70b1a1cec9d38a57001e04bc5428a55153e2a960cf8fa2801f2a04597800e8fcf05fc1dc8397070a1efeaf48aa487e315f466c8cf3055211542fd833d2e8249ac94f8079151a0fc42ff8cbb0f420a5c60587bf0f861f9c2c6875106e91f9e13e817f07720e140a287e6855315f43e4858102d60cf41548e6f0ea21d0c1a788d5078a1f141368b36855305ac19e814319e60fc42be8cbb19b217fc2fd827d0f420a5c60586ef0f861b9c376928705521f9e3f38cac867b33cc54683f10afa32ec66c87c90f421bd4345869b160234143b88b331a3211f42c5814d24d60cf452b87c115e604ba68cd54102fe0ee410a4b338f921dc434d868b151a32ec66c85ff0bf61e8456b847d0b160534935833d14ae1f045688b3299e715f492087c92cfe1a1434982b319e62b5a1f8c45b07e2057c2c04cbb80f632ea688c321069d3416348868b25be189c67fc8d50e6a1f12679c175128a08141e243f18afa17fc2fd8cd908b659c41f892a9081e2c4c2c6918f2e82163496f86c10f92235401f96892d19336603a80710b01335e231866d197701dc2c04cad957e2ac45598c4f957655fc5574c45aa4e4c4c2c043f588b60fd4a6b4bb78f421f1434e847717551f9e37a924d24922edc924823b1536039c3f34c0b83da22a2149c2a305250cf619e8a76980745044644b3b9676073460f4c018d8250725ffc0e92bdd213e0c98f028fcf0124834806d0fce213c17d82c1058a3da25ecc18d1dc12f2e1d283b318512f1e05280a729c12ede0d2812e97574e041cb91a4974724444bd4b95972a06340c78f28972b3c240cb906096ff53840554b79acfe05025b8cb71031e06247f64b778d5a36b25b8d061032a3f0a5b5c68b25a5003e83e8f0920f2003c8394b678d0a5b2258fcb67163e06540cb8ece84171d74475820a96cf063c0c4818d1db12c7e77d81931f6d278eb3f8a8c9397195c3298d0487ef1bd44e5414da53e0fda0a2c14d0289277637a89dd13c6138c56249cb93962c7a154c455086d0a5e14b82a887ef1e84af8967307ee452a5afc6c709512d360c4818d1dcd2cf618e834e966f1a141594b33a0da3c2483e8f7b1f8641e4245819322b92cbe0c98f08964f1a843ac93c327e12c5e10f8bb894cf299c5ce4b0d8d9a350a581c3db2629270e4e1908085570aaca6a4b018d1658d257dd5e907ce2a9222ed0a121490cc622e8fb11f6a0cc47db4af9a0ee3dd425c906e9393272482481ad24563d9a57bcdbb1b8236d257ac76313ad0126024804700863dfa007d017091e003a54dc035007200cc76e4a77a98e4dec54d40e794ee039a0a2c1451f4a05247da4a5794ae3a1465d4af394aa3e8c0d2819f2069150e23d84ce801f150c0074af18dea1834332947a94ef038c53b40e794ee039c06f8f0295cf00d401b80331da12b962fa85eb21c52b8e59882f1165d2b8604584d489cf138c2738c5095a33dec80b81a720cd2b3ead990e695571a346224aa58f0a0c2a551c3e70391295e32b8b2681d357a43c280832a7e4eea041c0e90106295c9b34a998dea04ba549c045152529f60718a7c95032a647de4a5f94be29f20ecc0e303b105360a68a80953f3d7c37d8f64950b2a1454181a320450e563d087c1072a1d4a52fc0e714bd2a6e308875295333ecc37d8fc287ef0fdc2184a93808e010c7aa4a87809e092c03e445d88ba0ccc19a9044950b2a0c7ab4145829e05340a2900c94ef29dc06e80e51e2929de77b80e1209d035653b8f6b01aa3bda06bc0d7150a038406d8ebc950b3c0c06a8f7481af037407280d71d8d2a0e0cd819f1f112a060a981471f5129f69a791571f0d095e1288257069d29e67b5900b0352414253bc0dd01ae3afa097c12f168129d66118c1711f2306a535c6a30eae460a4c4c9891715299e1788bbe94c71bacb1b4a6189be31b252fc0d91ee92976336926d00f9296e21f90da88a30144228807c94b3036406f8ebc94af488c066414b808a052a52ac1a303364102529c1a303363eba527c19b1de9292e30886870e9e4b941a74a49972a0bc45db4a478f0a0c741b64a458d725caa39fc74b0e7e0dba520d4110e3928fe47991a08aeb44640098574847728fc11d8245046e422a11dca3f210a08ec8494a3f8472091c121908890970514425945e94770794aa292a3005e55f2005c2c3001515d62a78574946f2cdc5f681cd153928d629b849103262b1a387c70f0d8a0c4a519c073061522c613188b0945f2ac42d28ac0945b540487f4a25802618343c4937c944323dc8bf4a1d84d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x596212cc2590e1d273e2e689ce9603175c97540c18dc603024c1c0db130525f6353897c857b175415e4ae58f0a2c0a23fc60d08fd0c6e371831a91171d0c4454a338492302a318c6312121124e352849285931b44164438b808a0e2a45fc76b117d02d63c380b492971d649aa461587ae252a19cc6d506710a0e7e482831dc904b67c286151eae06747b54121825a04841e78c2a87e30fc484d49dd810e2c021f8d5e7209905a6519811d146605a41f880eb27350fc60b48a3302d61bd43ec953718b21f5c2c292850f5e0efc3c19223253e117c22d833f149218a425683f115020fdca9f89dd15ca41e264eccb518da175464e4a49877e52820e7ceaf039e378a1f8ca4907e102fe06c80bf1003200417d4a3382d2022c0e081c519561e0ca4f9223274228cc06647e78f3e0ef43f34169995a490c03a81690b0932b637a966b0fad31663d687d8988b115421947e78fce060a601cee903263e925ffd38d0ff92f6675e81931e7d16f65ec85bd0b9232a2319d03b208218cc80f4bd9ae0631e2005c189031a3b3475c800b1da52ede2ea910e97472adc5b7d71315612d5e9f28ab096031e048914ad196ae2c046bb4aa395462d642d88b6e959b2b345688b958b66168468d4b73a7961862589d05f032a3f0257fc18916252b6e3c490ee93632b6c4d88adf0bb62bfa56dcb0b162a173c57649cb93962b6a5b0d59516c217542e88d3096c334e42ed8d8696bf45f48c0855e96af2c041598693099d2d36307860d0d2a1a3cb9e414782a6051c8134a5f94be3cd42458f3894bf123c24890c885cb1a1434682e48df741f482886fb20ed27f652f89fc966f2134b2b4b338d465272597cac3156a17445594a7d81fa29f2310cfd520121bec80144e789ce1882494c9291c9d2c4e0c68ede909f2c4c4278fbc950301b454286fb15022c4e0c48bd8950301b454286fb109e2a02380d3bd0e010aa635086a7172d0866154821891ff009c0f988fe95e707dc0344ae181de4a1a56dcd0d1a11118e231941d0cc918be103862e95a32b34691859b1a752b3656d8aeb0b322b7a542cb4d165e3f0a168c2d12bd929e60e292788cef2a1453c40d58cee0352552d24d154a068c0cf81891e792a96ae581932b992a8e2da85b316ad2a6626f8aae94fb51d403e4a6188be12b252fc48f09163bfa52cc3a9075a2e7a52accd929d9278e3298b60935b1b1c8a0817e87e301b41f847e782de4e023e2c24115dd1e06363829b0d3919de0718a588cdf1a14b7a462794fa297a310ca6118b1169629b848b158d0fc63b28acc801f003c2fd857c86171694558400f8616003c1f88621011605fc312c17b022643fa310c6ed0aae05fa30fd1a302fd1266aa0924702fa11ec57043f19b7e003a185d53f001d020e041818f032e3bda041d04b031a3c3a007d48f001e2a34041400f99b2003ca76857d1976490466c808302be01f422d8463253e003c3e485ff0bf61594185915f0d12004c31383f102ea0f1c24c43f1895a2b5a185c57d1976490466c808302be01f494f800f0f9217fc2b289e30c420fc41e584c71816291a168ca55154a3d92041ccd901060c2c04595e90199020e007857d19b253b437a8cbb0f9217fc2fd846319ae19bc51593a10dce1e040fe8b1f05a212b425086bf0c3e5984041430b8c4a0fa4a5c967306150fa6aae918e86171e14007857d19b253b43e485ff0bf6159418593970cee1f12185c625001e15f466c94ed19761f242ff856515320c2c8af831d002619dc37a87c507d20dd43428a571816560a185c7c9061619de0fe83f1963e0fc2185d5e9061518962be85ff154518860e18a8c8b03514c1a444a1895a00a423c92bc89330fc452b8b9480db01b40c681891da90fc65608abf155e2acc33b8aba87d32bcc56843498d0e1a5425142a9869a26b41a441fd872e0f1a0a6ca9505e22a5a07bc31d0699017e07b81fd0b6a168467c400f8afa18943f38bff0afa17ec65d92410fce1b1c31280a5001e1e8437a805f08c6335c97f8a2b0f021b9c9d082a9029a4e04041840b08ee09ac50c414d8c3e18843a28bc681071e849c088c907c205f202fc57d0bf61f9c31283f10bfe1b1c0078b130f82020c02f816b0b024ad4551845b189a05fa02fc6f5001e18943f38cbb0afa2c4c3e182a90f821f242fd9241029a1dc402f42a98d8e0a548b391ad07d205fc23b882280bf1b1c3d0933f2702017c3a28bc718060fd4956414d8fce1b1c2be85fb029a2c4c3e186250f421bd430582a92a460a542509626829b59cc0a692a315550aa63f3857d0f42189458987c309321cf465d800f0f8217ec1f88b33143209ac1544b338f421f0c24c873d0f821d1410382a8962715f42fd87e70c4a0fc42ff8cbb001e4e843c295e9256a03a45518ba2953f1f24ba54499a86212649b542ab84d6251202fc6c70556017c95788f680bf08549bd82ab005e00ac02f875292232f945f4957f17cd1f9e66c93710c491efe3a284d48c4b15f42fd87c90c4a1b1cb30974a8cef1d5c94a4625801e15f43e4862502ca160494f81650b02118c2ff932525be295c5ca82d08c4b15f42ff800f163e1f24168caad15620ab62d78ac0801f1bd4007860d0d0e1a54a298cd705a20ab42fd84a319b24dc219ec6f50fb10b46a47800f0c1a183cb9d80050c160ab42f285fb0bfe490452b8e231d6e) (ReplayFast.packedGroup 6 0x98c1d6877d0db60f44b4c87b71226240c43188fa846f1e24b1b862d165a251210ec7d1043a3264665966d198a31dc667957f1911087640487d1046e306cb8d83ad2cda324c3658c9318d2325c4d989b7043908de3e88237184a0f9c9d08c23182e309cabf8c1884cb450c21b42378fa23644b3683ad1b1a16cc6418c870eae5bb49fe89d6843b181c3cb86a30eae194c3bb89d714d6242c48488d1117622e4b1586350dfa588c3c782370836139425881570fca231441c826304ca087225dc5b31ab1099e20e86d50efe181c28f85cf08d6362445788ad111a234445084c1097620cc47c85450a961bdc27086552a4a226438787fd04ce02e2289c5131b11082e18b820a9b3f08b46b74d9b8b66322a6ccc6eb045619226c9c5b3183136462d98c849b1b16cc6334d898b9e31226c3c6a52d4513361d686a3099a4f426b8c51f0b9e35c4624433d874a0cf226bc8b90eba1a8432b96d309ad01060fb80409b0b5684ae244a7894e456418d4d7f87a2062a6bdd5a706e935de32b8766837b120c24081bd00610ce620e83389aeb25fc4c54d71862e1d743ce93be9ad71a8c3ab86cd13ae501c485890911a222e439948e387a238741c747338ca6238c29e878e884f109c39944cb899643a269ac31d06e90cf61e8833d11d132be1de90d089cf139c65749d5a1f234d2195c0850fce53b20c3c18713a9062eb4c90f9071d061e0c58f07030e3b9213bc277065607d2230d59908c10b1e16282c7210d1a660c98f1689ab1a6426a4d019b3e167c6804d158f461a2c34884772b7933d64f78b0289bb139c63984dd18bd15b667a856d1b350c6652b8cb90632332267ad6fb1afd168e01a80331db1159e2b385a30b52356c2b58d148acf159c671856d19e9116622c92a89ad3425c7c982c3211933b638d93128acf15ac2b38cec840308040fa4b8194a63d3a5bdcb810b422dea527cf07149e3b2a6b2cf992066066c8324d03a286451a0ecc24303b11b0632b885e8c5f1b043174b19a9ca340c58c8d688a8f151c29885331fc91f863b183170fc135866a590d09abf03d4a9792b106e534d61e8916a8bcf179c69a4d538d8659826a5c73529e528763788a1c9a9303d49b84bd380ea2f4a6a2c22f06d5110e22190d29a87004c9be4d3f909a4fca698c32706e1179e2f385eb20c50b9e11582e69a2b34542d18d7e8b771a543a6858c876b1b342898588874720241d183b502ea34c46468c9b18f6325c2df856d0b7534c60ba93450b761714a8f45bb82ea34fc69143b5876a34c42dd8d23268a34fe83d818f16ad34ce5cb840117151d562d38c8a876b34cc1da43a3876a0e8c6998755183a163c60c4755a86a164436187b10fae1d540098d3f231535062cd8ac29a7f34c469f95491a72348a69fc5c50efa350428f8d430c0a163c3ce8be717620c5c69f4d438b1e32026a0c77d0f3a327c5f58c7d176a181418b851b1a7f4a344ad4d3d995231942cb8c8a8b2334f42c885a318f934f662b858f18a534ee9a28c7b0ada325a69cd32f26622e1a69bcbe70b462f8a699d5771a651f6e62987db18b534d683285f321850e8e1d187d69a672e8c2d385ab18a50e8e1d1817e9a6332342c78c7a8bc7178c6ae856b0ace36021d1c3b523861cec00987351a620e8c9a294472aee34cc82e8fbf032a2e8a699cba3039a169c5a14d319916168cabb8c648747306c5a28c9717d20f4c2e68775062e0e8c8ea8b912d5e2eca694c7a308fa0aac6864cb38ec2501a32fc27122690ed65178cb3156e16cc63f43b187622b045cf83af17ed0eae1d58a5917120ed461443ab954e2a541d58ac08bd317a432f4d239a52348a697c0792e1534b61358030945f28bc2d685a71911197e696865f20f524163d189048bd3179c2f585e920e934b62f985f521bd34ae10283469a53179c2f5905c9a47417c2f990b89a373fcc853833520fd34667bc81a72029339e3838ce69a1b1aec8ce4089a94202b4a97808909a93426a76924c95f759fc09f86e715f5341623d80c099fb16542d58cfc99ff12a4383869c89230014248848b1bb933e62e683d307470e8c87c93108edf0c943b7836e99e705ac8e4476f82d636b46ca88f30edd339e388869c8c2f53fc0f6861689b340f40ce90c081c71b8c26c40dd81c6037478b4a6188b6298221ec005089210f47544cd7844a0daa656c04b00a21342230c46106dd316635791708ccf1e643bd928d23a50e5661283d117790cf687c895a83ab009c0ea4169872a05a437a833d02de199a59cca5f15590e5619e879f02d21bd43338b3905460ef465587830dde59bc62c83951191302e37588c8859f49741674b39a626549c2c24af195e212a259acb391c222cd221dc6450875199e33394ab23ae1612578c4752c0d2a0625b84b31ee5041e658810719cd21be16c83c08b0311ccba041cf82164c620b4ca810d2a479454086f50fb205bc3eb816903c6183430586652956302c43791b70b022bc40578a57039d302e0b492c495032a040b486f5072b14843eb8c592d5a0e54b4e4b03909a0dba540cb5719561e0c3d0816903c62c0c37a810102fe302c540953702d6057c5724c0b810a05f462c93809607117c37a8585236e263c37a87d718b21f643d086ed0f0621bc3618baa91a712bc469410f8ea2043a295c52b271508d67ad900e81c3038411a470f8f36)) (q (ReplayFast.packedGroup 6 0x228445c886307221c8c33f856925c24514ad585390cba212a33fc9d1128a558c114833f1add191e3cf85130b623184abf86af18b918be5ce957f0d5e2e62289c64718d231d43178c6f0efa15a40fb84d58cae2c9a249c79f18ce31ec8c2891711a2321cb7686af1905036606c82910926144c26a46558eea325a289c4930a262f9c2cd8bea8a27036424985130b361f346514513874a1df46338c7d1ae2321a249c0d9001a0a443e68c950686557411b84930bb61f348c28cc9122a228461f9545083a3032249c237068655743b483170a361e743e691851992245497b954519810d0e3e68c8481b3036424983431aba166c6c543439f8e30146c08d671a4a0e941a1449381b20034215cc9b18f255746458cd12afe551466340d9801a0364215849309ab31ec2cd8c8c896346ec64b44938926166c2ed8ca52afe46ec48a88b9228a19541e094351ad9124e2ed8c7d1b121f7c48c91bb190d10ae00680d9082b31ac2cd8c6681b3557426a80d9078234e4abb9435082a12c43ba86cd085631ec2498c5488571e742ed918521663a3c48b8915066e0c5c3ed90ab0b622e3a06cc85701b24ab428c9577074211dc362955d0a26173c21588388a271dd43ce9185122e244c46888630a260c5c3ae867f11d503660cc80d918f631542158493abf2324206cc7750d8a09f436682bb0f3a176c8c28917122a222444688d111765bb4289831710fe1dac44c86a508ce137c8dc8493097e5bdc12280d9100221ea44cc5b718b921fe3ed88a50b6e32da42bc4b1226e4ab428c8bf5190e325c66183170ed2176c419c6070ccd135626a83c12aee319c2d88c5089ab20cc362957708ee557426a862f10730a9caf1483398ea31a43ba8c6709aa314463785692d3d1e5694896228e1f323423585d50d9a325c5c891bb122e244c43188568def3294b768ca10d5f0794aa283f9144919562db8ca08b9f26e42e74647935218bc10489448c5f26a42e7d5631289144e5fa96ed0b6e2fc2215c9b9085513564d4842b928a081cab14395990a166c65142378f9a31ca006c00d046e0a463e68ccc846f08dc1d287cd084e004c5f942378f9a0e54664400d90fe08dc26a800d178621fc215400d852200341d083a52a5a004c5fc400d801a3342148c5130b360a441d083a52a5a004c5f5429191c60a42289d5790a260e841d2952d00262f9a289c8e316c2443226ac23709aa16c42cf8c7c89ab5c9462942e7ae4a2ec211bc2e709aa55dc3d692ad0e861d4431686f519a231e464d89e119161de44a285692afe331c11b822d0d2607d46b7864703ee0cfc3259377164e0f043178cbe89ab0b9c632838f8b62322a173c2e72aee4ab41d087510e86062c1c7447186ee367a1c7cbbf130e2ebc5d98bb1128a4614abf8915177622e4116838f2b55062e1e888e303161df464b438f86ee35ba173c2e7071e2eb42d88bb085cf0e841d282e7286a004c5f78be717c62fd4afc8be4871f11c424f838e88e30f44131847109621dd44dd8d8717c512c664385b118c111c65f28c691326319a1c7c38f10ce210423884b117225b1c62a447198a25b1c5c6442787420ea48688b9a872b0e543ba818b1779003663c8c9b1952109c2358d89093e22bc459800d174110ae5da8baf0a262eca213cc9b19522fe41a1c7791ae10b9e1d083a9286a43445c58b8d173a2e143ca8b9685232d84887421d84c60f449b140c5843a54fc06241e784e20b9a062c21d018a202414884c103ce180427242919012087406295b50ca9031610e8809018a13ec3e840c58522202410e8343018a07740ed87d10b9e0c6c5229159011a1142062c291101208741a180c50fa2109c25385ce884f180c5a68cd90d5e1b8c8bd897309a9031665687d1011a109c37485cf08e201f492980c5063610ac3c48603026605ac0e28cf48523202410e82910fa206dc1c442919012087414886028dab2bdc6dc42918daa1f4465d847d0dc60e2438c8d132e760a440e2958e8dab11f465686e90f124a742ab84cf026605ac062842b1a7e255a272c3e3018e566427281c88d5f0c6c8ac8a448cc3194c5af45cf994e167c6314343843a54fc1a1821d0b9e202232ad61d15ad173e2a5974b09f632b43718821128a09acaba454b8b6616d462944278cc2109a2a2c11710950d0e1a18d928a571dd43be8c4289831e2426044e5807e042c4c544cd8a3612ea1a1c21d10120d0c2d081e72b6a16d462b44c194c625fa0f3c3e321fe1d44294852703ce14ac4c543439b3616cc2668c84843b202410e87cb043a20241a184c119a6329c64c91ed18ee502462444c18b420d0c2d98c7c883744345d643438836334c20d8c9908360d0c63b85db07c6461448a88a11172322466792e1187e56ac093924f06ee35121a1c41b1852106c66984c1090e0d0a260cc9918ee1df42ed9185122a244c450886318c64ab43a184c117a22f6c61f967917911306956874d0e861d443d189bb071e0e8452c89d917ee34ac4a244bb8f3a0c5c3b4911a8837364c25d841b098216d462a44bb9b36106c25d84c18dca1e8c35c92ad08ee140c410874d0e5212a413892b100c2251225dc77d075a12ec36c85db09821abca4e8cb3190d13062d98c52897716d4628441b88362ecc64d83ad07a20e3c8ef891b09761dd4b4c441ba7a2106c6cd83ad0963176c887441b98f2) (ReplayFast.packedGroup 6 0x1d45e9866d2c220cf4205442b9fb2062482a44279df206240c68ed687235b9c635408981b203141ba808886034f24178830086eb0f649e240899012031404480d8865f0dd41b78d9511e508a6a238b1e844b0e5c9244089811205d43e695bb044a0f640b880ad04520c34173848908560c04213879b07222f8c62a8c5d18c20ebc28f8653065d089636184f12b62576c8ac94a12535022637481750f4a1f341ec832509821e24902967d044a11c404482e7091210ac18084270db61e241c88c5518c217449198915254a314a215c79b17f231945d08ccd2a6a0ebc215448997d632a46518b9318ae0ebc3cc93c901361acc6e9848910b911c637486c309e2371489f94a12429109e2cf8c5e87230bc43cd809b1ba63c5c21385d1075e2fa2180c59f171508a613991770de22064112c30d02da0c0411282292b2e0e42215c09b1ba6109e04d846910b9106e2d08bb4877f1b8ca50925301110e4623d91b0865f0bc436886a70eba1de49f186ff11c2237c436883d065e01a219ec22d166d099e1d98bf883cf27b42a140d9a7ee0312063c6eb05d10316006953f018e306c40480c5001a031c06c839103cd036606c82672b6a079e0f38c1884cf1f3460c830d0782309c5c48ba917be30942b483af022e0bc484a93251f99036660d823718561f34612852b183203640f3c5b11829036627895b1195a0ff43e68c1d184e099c2b4882d1841031e006953f1012031400680c70b36322c06c8809018a00342cd80c681b3202406287cd1012031400680d9018e079c19e83bf0d8656c4aee94a1253637143749158877f167c62a433d83ce1dd4063842b190a35fc43485d10a3e1dd42c391bb1226167c8ca8b8b0b120ea4232841b2362180424941e7818e31ec3ba85d103ce56d424f828d97620cf45f3425983162ef20f3c59f18a5036640480c5001a031c06c8d590efa167c6308b9d2b6a0ea46bf8bbe81b3031c24f80d92b6a35643be8bf513762efa06cc59f18c1031e3e680c701b2328a063c0c701b21f3466690ff0e761f34213847d19921dd46bf81e70a8e43fc39d87cd1992109c3ba8d7f0e861d442388bbc83cf5ac45de40c781b2031c3e68d62818f11f487f955d0e761d0c3a687cd1afa289c6ab89450efa109c6bf8bcf018e1bc4b9a961d2da2158422984fd03ce08ac12c94dc81b30364146839180261b0c23984f12b625774a968a491a064a6a146c39101b25c9437a90ff093e1d443a183bf051a11c464d8bb30caa144a146c3bf02e643fc3a187510dea11c4294955d051a16c4632428d893e1df4289828c88e3557423e84708a270f44b4c8d7f122e0e841d488c7286a2e746999353172d0efe24f955d0d8613c4ad895dd2aee48ec2068a49228d0a360c589870d7a56b20c5cb17177d03661c880d9191a11f487f873b077e151cb588c9b03162eca06cc3910a2632a428d8ca5051a0362289d0ff0e760efc23e851b0f3a151c36296b10a2633445fc8bc30ef215a418b81172b1a252c43296e1197d151ea2383c12aee50d4ab99209163e17fc2a3451383161df423e86f52d622efc2b4851309e256c465683fd04ce20b45dc45138b622eb2272ccd90c0510566bf8bb0872310541c88c7c8927130427243918dea11f487f955d093e1d443a1842b072211c6378970916ea01444ab846f2bd510ae1d48b8e882b31f487f84150e7656d41df8390882b11f487f873b288e0efc1c886f123625ac4044860107822c7a1c8c39119150efe1d090d11a710e460c58bb086872fac4dd8bb4851b2fac3bf86070f3a0c5c3ae87ed0fd6199c46888f50e65036606c877919522fac4dd8ca109822ed206ccda9180e36943be89bb09822f52006c0c510121f24062880901b20a4440480c5001a036411b828d0f9a3102146c28d18321f342ed899f188e3324aae8945004e21348c28915114222e49708c3f2b56049c20e837718461e249f9428d8f9a30e206cc00d1856003406c82378b36306206cc00d1012031411b8c1b182e30748c28915122e22ec4688841118e14ac36687990c5a0a3461396ed18464ab43a195770f5a0e8436186f5132e30644a282672dc236640c980d8851b4ab43a1875108ee557445c86c32bc60a346258c3d133a5bb4ad5894508e2308a146d57702e64ab428c88b90d42309c3ac865709ae4514b228be1077e4c72133d2ad0ea255dc3d689450c221b0c05d8207130245e431e9582846f003411b8c1b0bb6461448a88a11172099c2d88c1884cf26646188c2f186655fcad592e1128a308c1bb81270f1208b46984237986e16c461640d997122ea435382f104be0a32006c0c510121f240628809001a03641c8823705221e7c0cc8c791952326c4ed82670d5e331a11bc415046e1f3464a4237801a03641c88415046e0d0c2ed877d0f3e1f348c28cc9122a244c2b488a1232a458c624841d0d5e368a20ac39101b2003424f84150e1e1e7c2ed9185122e244c468919518921bda1c8c00d072210ac148439181b21f34006879f0722321466489cd18e632544a286af0a3615a4ab18cc1120e082418c439181b20034249800d093e1bd40098391192e26e42e78b91128a0f8c0fb81ef041256041d48c910d0a210c3d882ef12750e463cf800d093e144c19681990bb6146c31783a904c2191c3619577255a35e43a8874307fa461448a89131136))) (q (q (ReplayFast.packedGroup 6 0x39e0e18145163e0e5c0e280fd003208cc03283c104fa00fc3d780e700da213c044878b09ce024425082b314fa103c1248a8515362a4c10c41d78112180c992802d163e1c1409f878b05b215c427340478aa21532016c0890c064c9429580470c0615e42bd80f3150e54641509371052a0a9414f87d121a250d439a873b0e7a4b34a9981f5005a0e7c47b81c3178e50acbb1402d8af200b409d945108e9011e38280890c0615e404280471b5a457c3c582d929da4dc4129803f09ce0cc2023c085008e1c140448603264a179429d81990946070c0e281450c4e1e2c16c960901fe139c0eb86fe89cf1eb43f383c089470214044878b05b20e62023c6990e0a022430185790a56021427380471b5a457c16c912326e2094c01f8331a1a21d1499640478112180c9928b13286a070c0e2804721a21cd439e91fd06a60cc437b863c88eb56c4ad984a308ea10ea023c603264a2c4ca1a9573008e54b41989763285656c431e44e78d320214382879f01121eb41cb9609007e0f04010852509cd1a6604495990e0a180c2bd8579010a1c3c34c8dad05b223cc01f83dc8d331a640e48d6129411c3e04486030af615e49c1870f1b5a28fa387d38322e60222382c52b0fa11bfe0c781891f551bee5408af88d6704fc3c5846089d7566409f878b0d6508662268ce8808f086410b8073004e448a004c4eb110e224c0238045001220ac80c8fa72772407237bd50b0f7d1ace2b886468d5f1e2c2e74699827e0222148cc790522137c632467f810a191a333c2d90111197666e8cdb2782337a32ac2452c99191e9ce89210276060a31ecbe517f217545f5462f8c1a302a2dec5bd193917be5f683a5183d173e09f933d22e516460f688fe8a3f05bc28f44e782de25721cfc7b1163e1cf4042839f0305137626e84e68263112c3f44123824a048c99281308b130f140c18085163d151e9f293e88a5b33f4680452b811254fc1f3813f2cde1e0c296968d0a5617fc0ed855d0a871d44197452d87ce4e84a9f813f0f0601d4039968b22be2bea295d43921622bea28fc26d0d8a2d9c5b5869c8a271a1c34a8005113a0ff496744b180c21c12253c06500c60e144f7441f931e544a063c77f083d0226253808910121f2406380898112038a146cf0503263efa044c51f011239042894089851a144c25884a7011205d42e185e50afa4d1429587c70a1a137486f452ba68a170c759879f08ee511cabb900707821f1c2d38193190e321479d875d252a320c37387808a3f124c289428d8a260a34249c5a717cd0a362588513094e022424985a7179a34ec2f2857d0b86322c6438c190efa13d42d5875d074a0a3448b891518a6234445c86c308ee1e3c325938b04ca320c20e96ed216a3a94b4d8c848927144c2ca851302ea124a258c0890962144e06388090f92129a279d2a32ce512c62d38c66894f28bc06c447198f210746634089aa7e0222071c5a718f5022604485950112124c25880e301121794257857d1a7611c4aba84fd0b8a144a238c175078242e41c8d32f1a722f7a155d3c91945038e238816f0f3e0aac25886e30112038c23993b322fe129c1c8847302de1b8c8bf879f27661df42ca834386863072253d1c702de34a2071c0890b2212c4238816f08fa038c6944471811217943e94391992e11c45f442ab872212c40448bf92b7630ac1d284a718ca0aacadc44a78b560222155c4f3238e15bc2f28905137a15f42f182ab036e129c14d85ee88e31dd423845138b4e16ac66a44b18962022227ec5a70b5633c2258c5e50fad124e2d38c7c89132f2c5ef83ad17ed11c660d89bb17650ed63508b72873300fc4f7818302722c0a071c04b00a2038a155c6c70f460aac89f4391ab120222133c26719a50cf628f83b485cf317c8dd8c6084b7147c28e8c7a818f202406280d90112031cadd81750f9a096c19e852b072256ec87a82e6872346ec2588ca485cf245c45d852b286a0aa4366818b05ce1bfc6b6859b1a3d0b9e17884892791096e63c8bf919522e84666916521ea1b3c23583af0f360974a9a825b286a32fa063c0d910121f3406280892b7605d423880c703ba076c300839707320e6ca7781b7036a049417343019fc2064c78f42e7867a0b9c174830d2e72472c66b42e98d323f52173c52b0d9a0cf4177832f0f121dcc1c887b5122e244c468919506020ba4171939704360b9a180c52b27921224178859b17610b9e180962b1941074e1788bb0818f11c440480c501b202240ba87af0f5a1f34add8199072e0e6c295833d05ce13f4289924d29425464a7680c703a6124a289c0d910120cf43e6830d1faa062482844b1a45e12c227ec6cd072e446408e942306d6074ca1387b52b06245c15483191176157a173c08901b22024062817508e20cf43e6839b072e56ec0cc82ef05ce14b40e99447249a528424994ec872331d46528cc3192e11ac502433d89fa0e42173c4710112036440487cd018a05d4295839702e205b43d695bb27920b9c27e94470a265694a768dad067a0bbc31081890df5144e3e685130a5732546518c73136a4612289d3c9249a13f62ea85d118d1124e06382e905c60d64364821b284e45e43da8319122e231c46888f117e22e646608cc31aee32da244c59b171d0c06a6185890b3e147c62a42e786020b9a238c0c502ea42ba19ec06100e6) (ReplayFast.packedGroup 6 0x274223853102aa164206bc3ed0e821d342ac86950b1a1834305866526560df43e282411ab6035c49444038c16183436a85bd102e16bc2cc8cfa87db183430586650bca001428384eb0a5616f475a8e230b4a3adc31e8ea90c760fb429e8487080518f60028447013a016c204853b1c06068ca4d463b9d6e1a543a6858d1d6a1d042ac8ea90a7a338c6a8859d1ab51696306860b0cca14ac2de8e23125200141fe83490b4a3aba2fbc04d00a2118418785170192182c2fb848c8c5f0c3c2308051009a182c306892d126a24c4499864f019117de277881714e11236187846100a20134305860d148629bc53d8c0f0191058e0028163091a041a2e7c873061913ae27585bd1c9d12362468eae8b7b182c3068c090c1618346904591800a00e475a8e0300861fa20a5c531029514ae29580048b130d2473e457189222b1a2a8c16f2b4912362468de28a9b17cc75a452b8a62355228bc0050c1627ac50d84011479141ea27946289d700141fe946889cf0f5454444c59c8a062470b44a38bee3922057c16f015d11fe03380610a2d11e6085897a88c74b54658411f8042018c08f41919e7e064475e446180ce019451544558f0a453a21dcd471a2209ea1b3c3eb06ce5b92213c74b022246920e2c1c506e10f765718b4e873f35ec1b742d3a8aa0b4a118c36b284608c21ccc219249206840d38c02843308645ec4027804e007c012826f12b10d86384829286872bfc7dd81931e010cc6226844b14b50c1e30687a308fa4c6a177c10512f50abe3c58370854b450c219429f96f616542d68b7c852b3fcc0c29064838b164411840898d86577202fc3970781015613692b08013022402f8055027e33cc00487130e12059e3c5800b2a8e15743a4874d01f9015602f808900aa50440dc86ae80ab002402f87130e12022409f878b05b2365c0b3822900aa0f14a8287ad09ce1484aae927b12b9059e04482d90f1604fc004805f01e654649b88085060e506c0c1939d0a4a039c2b1895f0af6151a02fc00901121e2c02f85212a8e458488091e52aba49ec22a843309062514046884d045a457c6b7405f81121e2c09f81c5052a017ca5481670aba1d447b691a080bf022400481c5052a0b643c5813f0b9e27bc8b985ff0ea20c9c19493512486158c682803f0732024c04884330a0e11fc02f429583720712124c1f32cc9071604482d9027e0a540e295990ae200fc27583dd02d63db20e2c29501120b643c5813f00124e740e2829f045201541e083c509ce1aec3d6816f003e00940488dad1b2a09244ac89272d150a7e16c803f0f1604fcb04808500421494323856322be11546d6808d0866494c9b8429581120b643c5813f052a00fc230429581120b643c580090a560a5402a83c1078a1aec0b787cd0f5a0a7c091924d01fa1b8c2de429f85b20f143c5808509cd0a5611483e301120b643c5813f001214ac2a387cd024600fc9ce81c50b12021407381110a4a15e42fd91fd0ac60a54a9084330dbe546cb969572852b18fcab242898d6e1e7c14442919fb2064c78d428d9fae064c78c42898e0e03d414442798d721e9423c827919fd092630686df01f900b6021802c83e3156c2ae87870865075e3d2968681fb1e2c16c88c8805b0b1493b4009801200b2023c6951a2900260448009008e17fcaa34047801202240ba852b288e075c0f883c50f5a0f048f286950d225574880941b049215e42bd902b051a03f414e81c5257e54cc023428d801202240ba852b288e075c0f883c50f5a479424186952aba14843d1828d00962572146c1d7001202240ba852b288e07c41e091e522020f14a0d82490bf65574815857b0af21eb434a86910d361a2c02384630fe629f2023c04722c109260049547011107c68f2868b163e17fc0da96a70fa1075e004808923ca1a5434d868b283614ac59095731a2a25140398071070a1f440eb82b7252e1ec41a981f10e6a47f20ebc52b01120024a0d87d123ca1a54590955d0a42120c3d187ad12b9011e29087a30aa250bc90b804706c210ea09dca6719910026004854681cf156c028892080171cd439d855c801300240da80890bfe06e40ee81db0f16150c47740098a561f5ca23800b001217ec0448b1f0cce582401080e68017511c02a80090bf6022409d88d503861eb43d793330ab6002c262878b1755002e04480090bf604ec1cb81c30ab60144073924d0782114c01f933311aa1ebc3d681c500aa0e842f2852b0a76066421987870c8e2324317855d012618ec3208751150a2a4c1b88dad0a2219bcaf194d7291a0a7449f806d01aa050c00582af03ae195414641d7a15e1dd41a18b690eea0d0c6bf8236827700242fd80890cce13aa073c03f1a92582433f84f10a021e1c09d967681af16cc2d08c091ac50026004802d8a561f5a004c52b0112179430193250af215ec0168b1f249a213c07382ef2392109c3e887ad10de09f41de829d007e4e7457380fd079a070c0e2814501ae1e2c273801f0942103c95f9533150a113412381d7049224e446d8a93001247c42d88c088493213c3e882910cba16c468e41d7909e12bc25b82910baa075c10cc189031a3ae20ebcf6713fa3cfc19a8bfa81fb4724359808881cf0224301802d289a4c9458f857b0af21c143cf87ad0f5e075c0e2839701fa0f0400c806501ce0d7449386931191)) (q (ReplayFast.packedGroup 6 0x24122a8c0051a1915360028d428a7b0014b6e452d800a2772295c0052975145e00295bc8a2700144d64293800a0a4a285c00516ed0a5e00282968a0f00142ba44ef800a288216dc00505b50436002810c89d700148d24299800a0a6205dc0050175134e0029428899f001440644c5800a222a203c005080d04060028100898700148bd44a3800a2572248c0050ed90d1e0028346891b00144ac4463800a46d2230c0052d41117e0029504889300149d94447800a583221ec0050e51107e002955a881300148ff4403800a21d2043c005010d100600284c287eb00149c043ed800a52c21aac00506a90e2e002855486ff0014881437d800a4ed21b9c005276d0b7e00282de8693001443c433d800a1ab219bc005264d0c3e0028372811f001404742d3800a4502167c0050d390ae60028752852b1a8cb7b408d811a142a073c13d01cd09963da91d30efa2c12120c41d20e1084e002821284671b94b7f421d8bbe32320aec15d1335085e085915127f20502109c67d2dbd082eb33932082b305645a141ff9a4e177c5ae41fb8eee194c6c28da682d71e543bb816a83d7194c0ecc78b19dd06462f280d882df2e04ae640eda2b6001407682ce82d71b2c982416582ca3ddc0d1819f1ec1059681f907a82c7181c329820a82bb061c0d281ad02b905863ba977682bb06447b7415996a215a45a2414b95120f4c553410f800a5b7a084c5e10bbe2b72083c2951e5d040e1e88aa681eb177c2f08c6881e7174419e40d7874e1f82064c6db043902be8748264813b17942f1403b8e8600ea04cc743021d016e39d83f480af49ec50a4053863e258a003c53f0715000e0038002807714a430a403982a60762000c193000100461e989fe800b00ec002837f0021001600280530076004434786871481001601d8039002200141fe86950e9a1a1c39c80570f624e3c1bf9395095612442c681690a5a2b4a02bc0390131014e01c8bfd007700e4008868f0c161a1c3069351287219ac02b803b02c249f438e403b807200442898039002202649a8860b0c1a50e4335816f00a600ec71140578072004404c93510c161834a1c866b02de015c029841f26463ad475785f102c5015e008800507fa1a3c306834903d64e7c497931d29424ccc6c7403b802200149918a351bc500e601c8011000a0ff43008348807300442ff80110c16183473e816f0f9a1804991866501ae00440028de3146a53dc7114011800a0ff4305860d0c2200e40088065009e0144230803b2bae393c5328a6d1ae6084c0b787f714fd00ee008811f0022018c03380390b0a18bc29584a30be6287a008c00507fa02bc1a4803b08be00e49ba800500ae016c727844900760ff4057834908be121c01c86950d0e18343078e070b0a14dc0a1816b02be16f471e80111c4a2914123881f054a131415c405b800a0ff402d80ae80af00141fe80af069200ec22f803926ea0274325800507fa02bc1a481eb01ea00ec22f80390e821d3434b874f0e8e182c39c92d70b0a05ac0af8057069a29dc6cb94b480af00141fe80af069200e40f580f50e821ce42dd832b00ad027600283fd015e0d2401d845f00724dd404e800525ae1614aa5815f1c4638d429b81091d6d02be01c8053007600e400283fd0c1618442be94ab25ae552c72780af1d5e117cb938585220205940b58ce502de292c10b9467066d02be002848b0bea041a01dc00507fa02bc0f580390c1a182c01d846328de154401c860d0c1600ec5178462815f00e401d80538c1a182c23180530b562e8a029c1590b4e07ec56a403b807600e44948e4f0a9a014a01dc00507fa00ec02dd48b069100eea45803928de041c2488b192a7202ba01cc7410e9a00ec02d803924f6490201cc46100a201342f280050c160c3c01c850301e6145c06481030b5e10043e68a728207008400f860b126e28a43278a2280731184028804f009a00141fe87410d1e17dc24681eb020600e42de84ef0a624d1c4c24039887a004400280391d6a38d40a58ea880b700ec00283fd0692016c0ae8b2109210576305860d13ee27d432789f081e701440268461061e145c064804f0c1a27dc4fa81590ad24d1a02dc04b00a2134c00283fd069211847578e03091618744f2403b8bca182c306803b0f9a1f24332856f01e617ec18c80051252393c75a8eb7013a111c298815d00b6102429d8e030346282a0aec0051d6a111c04e8eb70d2a1d342c687410ab23aa430d853d0332282a079c03b0f9a1794079815d0b7a00141fe834903fe16c43f7415d8c1a182c332800507fa0d2434786951252393c7578241095e133c0ae8232848318343078c45000a122c306860b0cca3adc75484b318a103ce00283fd069200ec306860b0f9a199406b8eb51d5e14c42458c5281af00141fe83490b7a07fc29880f2807700ec2fd80d6846700141fe8e831d5e3adc71a848b104907fe306860b1396341c6078d0a81af00141fe85888077035c01d85031cf90566305860d121d03ce2458eaa8077035c3a0868f0e9e182c343860d0c2203cc0ac932b26e6399403c80770cd600ec38e41598a5607fa079c00507fa0d24347957326e203cc0ac41ff800a0ff41a482d30ae10566a9c951a81af179400287410d2a1d34305860d0cca0fb4301858d01ae016c0ff84090a7615742788159080627b47278eb50466) (q (ReplayFast.packedGroup 6 0x642ed84b5124a0024009801f09a205a402785e5001a008c1dd94e32a5a150404b89a2809f05a403180671012160c0c140218096014400c84d102d20084031806100ca019c4b881bf00320084028804b12d6008ca71856912a1008e0b49240803f05a40108925003e0364027401f804602ac00f892483070064028804b009a138c2fb84b48047008c2f287ce82d300840c1892512a2491ca0d85b1128d007e34180088033018c030818703d2007c011818708fe1b0c0c280190e560084acc864112ce05a43d841878d5606160108943003e0064492806300c2061c00485e5278a031200fc01f030906269fd920e803f007c00c86012b31061e0f4959881570084027c27b12dd007e011806100ce1454010892500a2012c00f953f19ee0a7a00fc0230fa9006603080230032019c28a802307861f5a00cc1850bca061c011892500c6018403280670012004c0c48019072e007c288952d0d56036200fc01f124a0184028804b253602ac02741898bca008c492806100ce05d4062941b0a4243fc288418780c60184b0041858042250a08fc0231399008608f80210332018c03081e10311047e0108187195a01440cc8061003e1854055811f0c020612010c18700a2012c0cc8021003e093c67b817c849f007c492806100a206640c384b10c2a0134127855b0c1a27ac2d88a1a8c1b014400f8199030e01842588615124a177c4fd85b1146112c60c38051009a093c2ad8023078612c42ef85c714d112c651c85cd1499061e0cc806300c2008400f817b030e077c0c4c925023e0144026824f0ab6012c0b2816f031214cc258418780a20134127855b0c1a061a258ca1b20e2150480a41878332061a127c24f0962506c92044b18332491a127c01f124a0184055819900960134127811f1549061e0df8a170bba2932011c4b10bca061c01187a7124a018c0308051009a077c2ff855b01b112c62588187803e2494010818702fa008c2d685a10dee29420c3c023124a16b42d985b50dfe31fc0c389e68dff249401185b50b6611dc4f3418780c6019c8f285032b8506164928021003e06640bd804b009a293c0b78187030a0e5ca0b46f78bca008c3d3892501b2060e49280090042007c16c840703051ace0cf8f7084f724942d98950809f047c58f402393b20084027801f02f61bdc4928009080e249400487cd0962566400f849f0dee013c3cf80630046019c2c188090bd21acc2b783e304f51bde027806300c201940338018894f1b84167404f8d6e281c25380630d6e013c0268065070a0c941b88735072e1ec236ac6cd0e011ace030806708fa11dc28746ab8bf61902338c7750ce11a0e027804d0f0a0f9c69a46319406245a306c78507b60c94902460989a226a22fbc6ab21a912f6025805109a2018c030804f00ca019c4df89a913c249b43e38a5d138e27444e6865309c618c486b84b91f3d093e031806103bd079e36f934c80bb1b3cb7c4017a602466412787870dd258dc98f801700ba14942bd81e689774c048cc824f0c8204dc4f685f68647004c19182b88787012c0288cad250611fa166c6c706e50b263e5955d0cd61e8c6678ccb17ee27646148c890f3a0c5caf48bc1059211f487f91010dda478c28c85291932003c1e687790ad212ec4a58e8d197a1acc1e142c9abd22f043c28c2918ee0b24631941b0c5a3264abf9591198a2194373965f0c850b2663b95e917821b4461482630f0a1e744e986a509be119c30686e7274259fc1e68b5311d202dc433886523be212444688bb0592231445c8683059a12f437e82f50c125b04a4a46b384de2862335c4890cd62b02356c6e110411a6636d87bc8cd712243358698897f178436c80b7097d1a7625780d1105d1a662448a9c8a0f0da428390208d2f3bbc0c98fac8d2b2b0c55a867b154d1a3e0eb853c8d171e7c35b848c80bb46a402e40f388d203ca1c5c38b233d1a1e22581570fc919fe4f48a8b162a175c576467d80122a5a335c3a7154d19462998650800b1aec00244b5896a3d8a333c25f05e20b2232fc0091539197668b8d0f16b233845e2877b23990d5e1ab855c8cab0f4456145738a6615ca323d2db08d622ac4224641809a495a25fc4bf111a5d9231fc0c718b918f63ab87752d29058e3bb81628c771a9442d462f88d603ca0b0c16116161de4595446d83ee22fa1a8c6850d7a1ebc23683508c3b065c0c795ca89371ddc6b5426f84de34b224ac49b092a0b3a30dc5d70bb2353210ec21d1421185694d952924a9184655a82bd8b322ac210ec2bd043a32a22c4c5df18f50bae1fa817a857b17642e98c9a81eb03d42c441ff85d607fc17582bd0ba217645ad42d38d760b4a214c47b085200c2307c43d24c247aa306c6a51782331463b8c2904c6194ca8188dd2c1d182e1ea8bb48bef1ba495593f5085e2cb4292847a8beb130451d45f3a2fa5a645de45e3a5fa097c87645bd955a2ad42cb8ab08b7743d45de425180e60944bb945098116541a046c52109f614243c593f90aba10cc09b808c83ff0af40ff45a582123592170d22705c20b6a2c8c7bb28662a3c2f08ae88b13326c2ee8c78804f03bc9354005800a009a213c005084d0d86002836081fb001407e41d7800a075a13cc00504f10a2600282888ac300142b04585800a197a2bac0051a5515c60028d5e8adf00146734555800a) (ReplayFast.packedGroup 6 0x2bc11b95e308b6047c01c913702420fac1e88a89152e0424469910f155100e623b8cab0b1a14a4aae86c50dea1eb43a8826f090e01ec41182372bc6116c018807f001602bc08f8027095617ec3a1849f288e18b4a0d85870bca07143799169057603541598617041a02ac0a180bf079a0b7401c80b9151204240b78a4f013e059205cc0d5249a0d0c10c806d150a2a9425c8245017225245ff403981aa049c504823b007249341a18219150a12e405e87fd134a4e3201cc6cd04fa2ac454485910212246440d81af073200e4aec43999fc23c7c04f90ac817f0ef413e8399141202fc558814b151212ec7e781090072429a05fd24d068608640368a85249212e412281ad017d0e6625e924d068608645429249073212e44f18404897b052c2d28a8888b7081c4c0955f044643ba11bc26f099902be23b858d0a525574137941b0d8a354c62686032b360a9c22d8cbb0062016caaf866c801732ac24f86c5001611dc25e858d28360ef4300959b04421d443a185291aa605ec05381b903b60cba005ccab093e121c0e2807b015e54b4a1a86010bfe08dc558800b09af26c426b400b8e7623bc00544d78d9a05843da8913232a03845888ae90a3a571a070c0e10cb22a8211bccab015e17fc300849f286a54b424381c50f3201ec004811b0eea002c0ff91bb122e24544638137046e166c640825b09ad08de2cd8be6826f08dc63e400b8e761cd40058559026e50ac0ef80a7095908de32c8c9e8237321c2cd8ca4815f0ef424f80af0742121c0e2807b023614541d08009046e166c33d8b428a2b00245f587750d9a30745a381bb862e5b6a08dc00917ea3294202811b037510165a883d3184d06eebae891310c64f54613411b8c362d8a057c3bd0742127c24381c500f602bc1e6811b2eba50cc58885d515d1046e1e68515152e0f8c28840e1ae862ae2057ccab093e121c03d85ff015e26c433f878b11de04fc0ed81dd0a8502be65585ff0c021eb41de849f0bca121c0e286cd00f61bd4070810302962a5c08d938b157610141fb8c1121ca474c48b88d10ef64e2c0cc86cd015e0fdc80488f10c6a14cc914821b083241048b78220815f4e2c9478345015d046e1de8103152e1eb4325940b0d5e16dc1328abb0cca245c8b488d111e2086c0dd836a815f1b14057811b07ee10169479179041a101208dd0dd0ca24022070c48704fa1e9c86090c301c230447f940e18a6605442dc88b5116e201c3fa811b01c203fcb048f2e899b029415380312ac6557c379447fa21e2a9a1b8c49f06a700240bf41c59586071403d837106a6462c24f941b182630ac5aa8c79198e2fe46458cd1193603d43ce83170ad213ba1a9cac30dea1b143cf83bd04da43d48d786f3083e117caa0817d0216041423f873500261dac332935b014e0d4c52b8b7086e31334615807b099a14b456186f5093e00243c483bd04da43d4aa09447100a49e49ad8ca916aa31e405380a50bae05f4085854d06a70ef487a83252266077c1b8931306a646322a6c16f0a83065411a452d98560ef4abb44cd899a127c5fc44cd9586462c89b832d00120e94296838707d6506ca238c8b022e384c6688bc319361de4266452d870e0482277c51b0c0e1dfc44f44bba0c614cc7dc407b80f612ea1e8d4f5249202940c082b90a5205ea0e2c49f001101ee03d8caa8113163c558407b88e61e7c22486c5093e022405380a500f60e841de852d0dd20f442a084ef038915060048a9702061454a19919b164514564898863154e23a454e45118d2a2a221e8c6c50f3e022423980a700f614b437480a5093e2b0c00483d109df56c488091590c290f4603d81c5877a05fa03dc4f10112127c37a86c5145a54b4a1a807b07a213bc561407b8e7a1cd405280a708e61e7c224826d22ca1ffc8c7817d265a042c03d8d952a4e07121e8d435093e1e7c22483d109df002438643d1954e2a5c54e8ab107a20c5c55f94eb157113461fa897a897b5aac86844bb8976127c5f144bb8d8a12ec1de8a2d18a62ab42cd8c56897712ec55683a5182912ee6328c61065a1b343ba8aad182a002418b96db167d12c665185d9169d0486090921d16a9128e13583272c5e0ac2246c78b0a9911fe1de952c885f04fcb0d4017885e005c25d855a802f10bc00b40df857e275a06ec0dd20a2037c783447b8896113c86b44298d261a34077808e884b15f42f443238d8614f200cc0190645105e00c868a84df0064137440b803210a2046c0190119101600c897487f70064ac343c3803213ba05dc01901750a7e00c8d7484f700642bb424f80322592029c01900a507a600c896083c3006425141bf8032105a0c3c0190849061600c848c830700642054181803221320b4c01912a9047e00c89448077006401d40ab803224fa04bc019125501f600c818080cf006443e40658032249a031c0191239018600c83fa80a30064486404f803211ea026c0191201012e00c88f6806300640184023803201f200fc39d1041003600f80090dea54fc63b80230fb2179400684071599008e0ba8b94803f59b400f40218d4e199a00fc01f0f920024a9f8c7518da57a43298baf093e2e344be88e111721014633401faa7e31c200cc019003e00843d987c909790086010816913710086010804b00a2006430440218042278408f9185122e22340258051009a))))) (q (q (q (ReplayFast.packedGroup 6 0x178452f4343acc255041fd43398ea20d5a195c00900e60e12189d2690b420aaa188c17f1876022c31241b986ca43ea03fd10b04a203c4136833b296a115c0dc94f703c6426443b860107d20c4403f94352e950c46363809725ba3132073cb6501ce152c08442f995962b64562862f15a501fe039807e85ef5c4434042f1994a1b0464f42ed999a2ca4258409782f2557404b42df87ee2c746644251a56a09b4b5c82510fa10b7630e823482df57345298f3d033e05ba16dc7a1094d05760cc868d0d260b6c1ce839b02b90b6e500825a859b05fc987837e858721ac1db41d183a24092073caa315110096012802b0f16039a158c13f27da0022157d0031faa3f84772900713f2112c1218033110d0ab61c291c904a60ac214fc6492a86191207bc01306aa03da047c0cf0dc6023a14cd08f21360b0c7cc427f8f3a22c2135c7c9059105460a88572844b089458f425b85ae14f2029c3b900a5030e1f180c2826f0c7409b42578f922022128c7a50a3d0916220847a817f09ac05f42378382498a113c3290056042c1cf422388c25aba10fc2d7099d086614c8570842b061c14f42119e5e3b140d48eee841b132416d8429080101ce03995f6807b03c401e420184ae0c4a0fcc1f90402067c0d18eef06fa3d72100cd6506fa3cba0fcd06520223bf40d4837d1ee1074e64785df1969074685381a91f1905360a68abc838b00245f38f21168506fe2f085dd1615059e55880c9055904e6b368aba81932afc0648aaf286a04e2064c0c9155e2afc3b58139957257e455840c995322abc1d080c9090e1f245d140c98f3e2b0c06485d50bb6178455a8ab31512047c290888281932afc561877508ce1a9446c86d5122e032445d96f70c96194c09c40c9829a2a5c65780c9154d058e57586391649030e375822f03ca10bc176842d0186060209cd38b157504de512938b03ca10bc26083f92a8504d63e48ac2825714a401840fd89822a5a070c3cf08d6175c398872d0e421c9c397839281bb107c0df40d595922bba05ecaaf083a2aea057c7eb11ea268203fd541042901f603e8c85156231f43e6859518fd01f603e83bd256a02bc309807d001601fc36283bd013e02e613682b72a82094410a40af80fa0ef4a1a8c8080ff127c03ecab100fa1f242a3407d991601fc63e807d19021bd455880090d7a1dac3cf8325014e028c0578c87171e2d0c5d887890eea1a9c2ec825f07aa0ae487b8b5f0a32086c3258647294a319a057c0a3190e2e3c5a18bb119061dd435383d50cc1029e19283d70a6a55041088077232e52341b5915106d901fe38f8c8100fb01f4645807f0f9231fa051c1d3171d01fe63e8595156101f663e807d00fd027e0048ab080fb01f4643407f8d4231f464387750eb2195c03f855f11c2225430c809f17ce07e45c7409f87760c7c1a5407f990e1dd435089ab135e2e3c17b82f105f2087c03f8be707760c7cab486c110a901fe32b87590eea1b340fc8767104e13541da88c102ae112c875922f0fd101f62df86a10d9a09fc32b83ef122e22ec2f886fc80f703c489940658b662a5a02bc179012d00fe1128039843206b4926400b893e121c0e2807b0d8a1e7c00580392aee50d401f806500ae002411481ff014a125c1be851302fe511c0be86932cfa046c08583cd026e4c0c2a6859b16d901966558039007e17ec282952d0e761cd4a1a9577093e1574477813d007a55049b7935a807f32ac01c952d0e7a1cec39a94352aee002c24f8487038a01ec362860300ca15e42bd8af1014e008c03f82d9027e00fc9ce856328a210cc55595b32842089c158807d055d01fe24381c51956002c01c95772a5a1cf437a8603093e0194a1a873b0e6a15e42bd86c515e2029c011918f02fe00f4a2888cb02160abc9c4847480cb50d403d86f50d8a336465d805700120d4caa090f5042a0c44aa6405789ae2ac201cc00b1956127c24381c50f321b143cf83bd007201fc051803f02fe13ac22f811300ae180c3d685650fce07843c4865f154e2ad455f825b02c62aea02bc07f0d8a1e7c05782cf077a00e4275811302fe04e4213845f273a32ac243807b0a0a140405c809f0f1603f40b38057026a019405582272ca5027e655850109b602bc24381c500f600e403f80a30d8a0ef43cf8ab10742127c36689b102c21ed448b88bb08fe2a5c2db80bd0ed6027a057c487038a01ec01c80a3077a0e8413480ae817f088c10040bd89b61bd4167849508ca507407083f715d22c1c19c8b2281730a6c18740a3877a0dc203fc039077a127c1a9807f00720ef41d08cab090e071403d85110d221e2c1de83a1014617ec2808345015f2a5c5578aa7176e2ad2051c6c509521eb4053832a80ff1a4401c83bd001632ac37a86c500fe180c25487370f5a33641538cbb007e0cac56d945080ff32ac28084db0d2600e41de83a10016127c24381c50d9a01ec37a879f007e05fc1668009136205843da8917117611fc54b85b7013e1dac600849d00fd027e1fb96f70d422ae203fc6c50d2212ac1de817f07c61bd40048199007e1a4c2f2848704fa1e7caf1876b22d2037415994cd041a02ac0a18133039227cc16f80ff157618cc0958811101e1fc440e80a303a23c1a01cc3bd0742002c655849f090e071403d86f50d8a1e7c23b858d283655743d694470ea21d0c294826f1046) (ReplayFast.packedGroup 6 0x2ec41628d1f1f2102ae0508175153d020e00e8ae50382040200ec7c9007e01b49fb83db21ce1a4c34287cb1b2a4e8494095e91b7e0c943c28dad24d60fa400e969d2e8a015c504845b01420c64168401d844e36b46ca817d2a8202141cf964f28920072036c03f2b161f241e5405b87e2016c0d681a51ed5016e7c481a120a100fe05580cd007e04b4af483db25661f2c1ee830d1512016c041834100d9016e9d095a52ae653b4301850b06b2016c567412d819a01bc572403f815600fc080d5e91b7e49e2037c31f12ed00fe06680ab063e0f6c3e587c9020225dc1ed93a12566004c3e587a114120d7caf490e72b1608e41c08407061a1a141a08603039e43bc892803f00dd04069598f592bd20404b4e955d00ae0abca0f8341154a569427294ec82034acc186828d025903361ed93a107b657a427f95c122a60cfc3f140ababd20b6418f80ab2cfe0b04ac5406f952e053416f806e81570f6c06681c90202180c0ba813301564dcc59e40ab8f920e040558ad682031f2c1ed92b30f924e840b68175063e1e842fd815f16f21e1419e958b02020b04263949900b656cc56b42c18f0a0cfc5198d6e819b562c3e587c907b64e840b8953f019a0d64284860303824acca50830d02ea1e8457287852cfe0cf416c8101067e4e5c02d800f0582095c03642c1861a05343b28ad2855f0c340a6867685230c3c6a4428d862605320cbc4ed032e2bac141c59d1589095e0a688e51311090e67986028473153c2464217a07a13640cd8e571f39077e11389f2838f155c61a8cf6832f2b2c0b38b0e83073e3c7a783351ef905660f1941282a344045da8bb10b362a5a077c1e30745023e3d2926101de118c0474131858e3e0c1608f888197022c065855a80470e041c18022824b245445c89a1156103e6369877527ce1e4420c88fd11a218dc10d91a1084202f4559403d821606d401e822081731b141de88050171034e00480a08187030c21781e504e209d4194894c8143028459f8b430b622a22050cb4301422d242d38a888143028406940e989e21604af7847301d21292050c7c916aa02845a38b430b362a22050d41b01a602845a080eb8e1a0206a0d808081a72d0c5c18b5281432d142ed877d16861b0c5a881590eb61f345a783ef23762d2c48a876b114222e4b7092e12b561e3c12385451511020623e87a30d7e4ab48e285fd09e212a4aae8085022610341b98183228e09c49dd4067ae220bdc64440358e361112019c4b709663e52016cbdd016e353a003c5d70bb231e2001c125005a00240f185ff042e077c07c80eb213201cc033832b2b3a000c0038ee11e6e3b1c0ca853306ae095c1418f2a800f00240cb81931fce3f448008f4b1fba095c12180811fde0b140d68b5116620bf43c682e3045e1bd43369004800700b400481e30bfe085c0ef80f901d6034c84c807300ce0cacace81c7096e000c0cb8193091e001c7ef828d0bda095c44782910ff206b4a5f4007896e17940038fe91fa6095c7f882c5035a2d0459888e7167d001e01984b70086055c22585ed110e22441218239047e1fc47e58fc5014209f4a134003805a0024ace832b213201cc03381df01a603ac07c8217038e078c2ff80071dae3b8c0ab8ed5048612dc02185e500120fa4001853b006a2a6c49e81ad1db6095c2d18353286a104a01ac44b110e16c40984003889612dc021930b1d9a06a429f800312a649c2003c0092b3a0cac84c807300ce077c06980eb01f2085c01681c703c617fc2f28195000e0a347868f1d04ae112c14882c5035a260c3fe88a702a214ec29f930b1dd5001e01680092b3a0cac84c807300ce077c06980eb01f2085c0e384b703c617fc1f480070b3614dc2998f33081e104c9cb86bf1b8a59846354007832a0024ace832b213201cc03381df01a603ac07c8217005a071c0f1800704863c3c12b82831e21001e00481e307d2053c0ca8035005a5674195909900e6019c0ef80d301d603e410b81c7096e010c2ff85e5055e4c2c174844b000e221c243848b081e1b72174c1e30bfe3bcc0d48b42855f010c2f2853b02623c9412b8f2d050706b45a141c78012078c2ff85e5038e3b0475c8ec91d7e00d40a785330896090c0038ebb044214ec4d78130838f00240f185ff0bca42640198193091e3d346f38f431e820fa40ab8243038e14c47a4840f082648549cb86bf106e0d0cb30802503fd071e22580071e7a088429d81310822277c2f08940805b00240f185ff042e077c07c80eb01a6426403980670656567409281c7005a3b2c0c98f4e838f400c0c98f38805b010c18082e9048627142f28009005a3b9479d8035032a14cc225953106961fa440782570a7652bc98581c71de900b6021830105d2090c00483e9138a179401981970326123c1a59007055e095c2258687095e3ff4a57885308620b1429d802d05f604c4310827d050614c43118ff886db1e2c99e836e84d347441f5425787d22354962839700be1eb43e687af1aa60fac0ea840f04d20acca63866d0dd6474210bc00903c6179412b85ff03be03e484c807300ce0cac10b42c9a34622a43f1421780120fa41b6821705920dc42a5837f82264ab21b8c00902f60b24250854a842f2b9402b8dbf0fc64d7410b436d80122b5c9cb861e86af3c8c0c98fe686a70ec4128848886973fac0c98f26868b)) (q (ReplayFast.packedGroup 6 0x47a4325865b1842525c020862881371df400e86cd0142177c3da89171176231c48a87cd0136309c06b8c188137028424f809b0efa007436685df0f6a245c45d88c7122a127c3e680d702032e744148abe81af146c45c88a100260cb4b0585692b5630fc97091452e32091c8f484190252196c06b86bd2dc216c440540d7848e1a944e08319292e079406b818a81372e3c4148ab0803b1f3455e87cd003a309400d8ccd19921dd404d80a107a604045f98317074a1d74a2b867b0cf231cc651851921fd040604d80a10f9a0074612801b199a127c5cd83a9105219ec64a84071945026e3e6801d0bca00240628407072900763e6810d003a1f3455e83950f9a026c62f86c3022259f45cd8abd070e006c17680a1021a2fcc6668cc90eea1e7ca0d817708ee57fc64a83fd02021ed497e86c90d1e16ea080c6c3122e245446390f319721dac0808c8481371f34088967d17362af41c3801b05da02846668487013655cc09683d51e5d04b600d87cd199a33241c382ed157a167c6518bbd0a6a1fec01d8cc123ca43fc8e98c9518e6245420e88a1187e3212088c3870f9a006c1768cc9199a0f3498889171082231c1eb8bbd021a2fcc1cb839d286a044462f952d190a1cec95680e8822350d465c8abd090e0a3c5cd86c5056e1b5c642410d864a0e1c00d87cd199a1e6466487750f3e004c24f83bb278a281c38f88032a5a2e6c1e683d90d0a1a7c65c82590be6317c05082ed0c0a1b6c2f1885f08d20c646518789012e11bc1a34103843a00245974101822e5b82074c7cd00360404074865f00122ad455e8ab9157e5d0cb6a9433165e175455782d9030e040c0a841018036462a074c7cd014203a42cd8ca317d6327c65297430bc231ac386972481d3006c55a8ac3153a2af455c8abf0bb25d0a06fca13020a02143a1912f288e01c402994ec819b1f4400d87d881735d7ca41864c81670f543188698814b11dc36380a52bc502ae12f82631711020e3a88327022205a203bcbeb153a006c03b801b17be19ec244859f00162f8a03bc65f0fa2002c05c405180a207c2037c01b18c901962f2800903c617a2010c78b092100760048abc803700743e487a10f0a01bc050807700ca5c746678c291912326400787790ad2146c00d8ca72aba09acaf48013063a2f041e780830bba31dc37680e901be318c30084f715c25a7c67b8165197a106493381272bc215245cf80211145020e00e87c900ca30a403780a12e3a333c03b8c990036329caf48bc1079e09ac19e8c890ad2003c86187c3010603a406f845915c24b0c86690210a6e401a041c00f193215a461480a12bd22f041e790c318ee29e4b41401b99121e1400d85d317821bbc1f2949f18ee55fcae496b519890196af480770166020c03780a1003a1f2403280cd025a02aa070cc270ad23062055c6a32e8e306463380e118f90196086808300ee01bc050801d020201940988c190156321a098c0652ede1b44aae800f014215a42d98131087202f486c41318f0a1b9c14f93a1254a086c1e68847154e58f4557406580ca2ec2080c0e902021a02086c08300de028400e810d1832321c5d880ab8eae02ac558412d81d22b5a086c06f014217748df810181d25c5a06fc60310e2155a06bc6d109d1020e3e5808281570eb44bc896880ef1f243e5801d00de01dcb8e8083802a321203bc0832bd2028403b8bc10036329c203826a80370f3c1318c890b2e318c0748c7701c254ec37c801a80ef020c05080ab2bd20334351974718fa0384633859d00ed03365da8599176102ae35195e92d3a4794203866b079a119415f80df2542240c397831704fe2e92041cc291832166460e941b0b5e305203bc0e918a501be00e85e5010603143e48ac1003a179404180c507ce1f2c9d0953f156602f455f8abb1246247c553800d0f0a488c54b80770d465bb40fd806f0eae233417a82f309c24a540b587dd29d2198a041c78524460f9c9d0801d2d3a04fc04185ff0d5e0ce49ce839e810704fc0ef40778f9654fcb3f86910d120f9c9d0801d0bca5c7c00480c5067a5a7409f85b50a4a148c62f89f3054a17fc2ad406f8eae1a8cb3f86c907ce194c37e88e111be45b445c87dd2c5629d4b1194e904360ddc523865e80db1a8c0c4405b8d46035a00ec01d06ee1f8c57287cb0f9236fc3c283db0f42016c54f81752e8a57a499593a123460434295810109fe1a1403c807700de43bc33680a100da2fd45f8891117e501b61bb89c90632270c0d281a10305016e3f18ae505b20f7cb4e813d265655049d091a32b164dbc16484ff0d0a073c12582b3098d00fe0988298801b2abc0068c72803b00fc1ed92b3003a18043e491a329de4e5c033403f807e00743e587c92bd2468cac5868500e6573cadf83cb05922b943f1803d049100fe1ed801d03b607740da803f0f0a0c94197403f803a06dc0da805b03ba05d43e587c92a7e0f6c9d0860100264acc18f820129da01b43c284552346562c1cf868905b20cfc1c09397005e43bc21c86652a7e095c18c803e80db1bbc8ba405ba9ee007201fc45d032d007601f944707b64e84041801d0f9602ac0cc8f592bd201b41368785064a1f8c8d184ff0d0a016c989824b26165a74984405b83320fa47ac810b2742016c1598085039e00c4b4e974508b60504acf866500f2535c7ed8ab10856) (q (ReplayFast.packedGroup 6 0x24c13e87af0f5a004402087cd154e029c074408180de00748dd891704fa007403786cd0056004402087cd01d22a5c0a6825f0101026e050809304fa1ebc3d6801d00de1b34015801100821f3460e8ca501d2029c3058bb5055650cc12f8081122d024e13e80412dd501be015801100dd020635383a1108222ec236828a80df006c034cd41195100ae008807d18320044020801b0055017e5fa8ca5157e0e9433d80d2805731f464581c51561004602f80690b62026c049801d01021b34034805f0056028402085892376245c42088d118f62f9c0088c1900de319c87f873b007632bc5d896cd171d01be05084df08ce5bb425f806e813701a4055805e81270204034805f0056028400e878b23ca14848808093043e1dac04d80ab8b62321a04dc7750b62319c640898d2d79020600d8069071e017a034c05f0056010400e87cd003601a46688bf918ca1b0c005941b01d657fc5d08c9b18f24a8c35383af0d9e02043b594351916045cabf96e1198e20fc47081e52a6a2f0c57988be81035c1465f889701722f0c0f28cc680d300ac050801b00d217842ef8081283603ac07a408198aa440462840698056010400e87cd00d21e2c8f2941b0a42024c5f18c6118a60b9c10f96d50ed6316a034c02b0142010400e801b00d22fa464b8c552376002c075891712262e4463488c710c635dc0798c91286a0284956803b072e05e434e8bb280d30074366802b00821df43da808101d62f8c630806918a5020600e86cd00be00ac0508041003602045fa8c6118ea00440058c27173a02cc5df803b2559020600e86cd0efa1ed448b88d100560284020801b01022f8c5f286c300165bb4aff8b8717e24a8c05981e51749020600e86cd0efa1ed40348c53003a1b343be87b5122e234401580a10082006c361800b2bfe0ff43af8c81286a0f045c78c6701665bb4037cbb10a6a320a034c75d122a22e444d805f003a006c08b96d5228a146c2b485390c960ff49378c5b0d86002caff405f803a01a4064805f155901a655f8041153a04d401580a1003a1e7c880847d21fe2acc2948ab10bbe5d0c8dd8ab9122a1af4a1a88b90d1e45143748e6c80bf04d401580a1008200743e6801b0016506cabb92ad15660f0402f803b0bbe2a5c186814d09ce426a015c041003a006c004865f02ea04d455f8aa7062e00ac0648aad00160f04abb402b823e00acaae8215152e27547a84041808201a4558404180d201bc020801b093e00743e6808101560dd43cf8abf156a2a9c0588a970caa026a058c75b063a04dc55d8653106a03e4b098ab2815701a403787cd00820dd400d849f003a1e7c203811f2aba00ac55f8aa7156602ac09b8215189d02ae54a86a70d9a2a5c0a686551ea24f0448b8ab9117650d410488be810301041f183cd00d201bc3e68375093e0074040809b952a50cc48b88bb10821a9c54b814d12fa4f043258ab922f250d40fb83a101560a2a040cabf00d301041ba85e5018a101c08d85e500820dd4062879f091a1494203806f093e1dd40348c19171e31f41d4859f1afe314c5d883e3010101a62f2804106ea03143cf848d0a4a0074203806f0d9a127c2cd8c1d172609841d4809b079a0f8c3db8bb5107623744be80690c965ccc6b6409b8bca031420380812e4901be00d806f080e462a040c13f13e60ac42ff860103b607741c0855b29da1144256406f80820dd42f280c50269010600d849f002600743e6804119a201bc1dd871f100654b4b828cbf031654d463286d12b6e322a037c01b093e01045d08cd10142004c00e87cd185609840588c9b0ef2026c6548c8b0ad201bc361952d2bfe53d41d083fd105a32fc0408c792afe331caa281212a6a42ec5e1406f80360104645806f0b622b0a04dc01b0082322c05080410036161c009809b003654b469e40b18082006c0098407191632a4058952d0b2e01ba058c0a10082006c2038ca91916026e1d0859b0d290106050801b093e0074020809b01620384489886301ae0e8407984070d2a040460c859b1839040633d9105172503ce60d8b91220a2aca06bc01d0136038424f8013286a54b415480d681c31dd48be91bb2d7a0f4c2ec8c171836440460e40d78eea0c743608c9118b6101c640859705e102c6020809b0142004c6138c97080e321c652867b0b2e0e84a968c608137007424f80130f9a0eec9e28a070e3e200ca9683cd0d0a1a7c0c5809b192e31842038c870b2e329204dc31d0eea50cc48b86c1117632445cb878b12fa199c18c4041803a1b34050831d093e004c3e6877d0bbe1ed448b8849117601041dd93c5140e1c7c401952d079a1a1434f818b01361b045cb930711ae25f4637821b0c964dfc18c409b8efa1b342ef87b5122e21245ce8c6102764c1c12f80f30daa0b2c63a8ca509b602c42ab40418142127c0208101184d010604d80a100821df400e86cd0bbe1ed448a88b91142226c00980d701c254b455640e18036127c19683a10f5e1a545588aad2bfe146c3ad85692b564b848a283fd2d95035e3be801d0d9a177c3da891310c6245445c88a1063a127c009910517162e3ca9695ab25c245141d08377024e194c5488b992c062e12020c09b0efa007436680a10bbe1ed448a88b91142245c420849f00260cb44ca899117123054361952d154e0e8460c80e10a3656ac8a283ef048e) (ReplayFast.packedGroup 6 0x27c1e680a302420eec05488090142008c93c81e302ee029c3d6810e814f008c4e787ad014d02a6005800f146d029e23b802300163de40d3901500aa050469785e881475ca4873409fabd20074050802300161e7c007806f144a101c0f194f5101210e44e780891b6e41c42388c9a8113002c0f183d30296308c60b8c1b16760902037c06f0111026e34d869109061204b5f8181037a14a415c4089801e2fe2041c15d014102062738ac280d7101c32f40238102008a02ec00b0106127c0098ab315862a9c54a814b0efa1ee4130891310c65dc41d091c28047003c005802301062a742498bec804711f42c685290e861d44880800f00161e7c02e865f023e20240b9849f00d61adc37180c10ac20b3c2be808903e617a46b784f9004501ae00587d680bb11f42c685292202003c00580a100ba01ac09083eb12f605ec0f181d51e5e026c0489065093e105c0c6830d029a426a035c6f108fa5ac42c685292202002c3cf817b01260c8c048808b0d6e4ce496591d908a6283c134806a81372a74a23924881271634294825a8113002c9d4939b0875020e00596d8810354fc6df90ff0a521d0c3a8873b0f8e4404005857d10121bb43cf81e302f6096c19185e901161b143d7898f19ee348c1f6845307220d44035407d87ea09ba037c3d317bd00ce85f80331f2e12e485e40658146321202ec1d30b8e173464d400f801651b4196800b001e002402e8809154e05d403e8ab480bb0cb4007800900162adc196875d001e017418b809f0f3a0024a9f80650f8e002455e80770b1e506c55a4065aa7e002c1818aaf1566170c277813880bb002c196800f00122adc1ff805d065a003c004806528362dba032c32d001e0024561877500ba1d7455985c500ca2a9c18b8ab10a3620cc55d806f122a13d44ad80fd155d01be00591110fad01960ba800e80bb0cb4007800901050156010959e801f002c404800f0126019402e808100aa01940448bd680ab003c02a808100ca024c03785cb01364404557409b80aa019455a406f8dea01bc55a800b2836440428684dd20ed01be00581e280ab024c37a808100ca01542c385c10016078c0bf95e9256e173c0a6905080bb506c8808076801f0194559806515620154032808101261de40058d3b00de1d743c988fd117623d4440805d0b8e003c28d8aa70f3a0c5c75880ae80bb171c37a8ab1222e1e1419283db256e527c54a8aaf017a2144353814d00b901be04d806500162acc3bc856b0126020402a8ba3014e2abc03797070ed62ae2053c79f0dda43fc29491a3064501be0058ba315622acc2e387790ad61e141bb875d155e138cb83929515722aec37392a500de219445e825d0bf2029c2bf888111ea1e3c32584f32c49029e093819d15ca4944553409b80164faa049c065157a1f1c02a408195120196050800b03c60cb42d385950b560194040800b18fa314ca23941b2aee49342be83bd2b4a17a2040c00b03c605fc629944708ee49342c6811312f501962e385ab0b2a169c63e8c53283631ea02ac05501020194005945b09fa56e43eb80a9283602744e7815881030154561406596aa0156050809300aa1734196800b03c60e441e08065152a33e45534065839a417a02ac0930142173400581e300ca01540e6809b02fe020483d4055814e02842e6800b0126052c988891310c601545538317065a0ffc2be94ab264a0e34290878b07420ccc3eb910104462abc0678a9707d63d1a053c0a10b9a024c0a59311122a2a9c18b80650eea1e64558875d065a3ac4a2388ed0a5e401a032c0550142002c2b283030f1a2ac400581e30b9a0cb40e6907d0fae1c54032409380aa02842e6832d0016029c1de81e30126073482f8333288e3f02053c0550142173400581e3012607343eb80a720f61e3483e87150bd1029e005832d03c64c94a558d0881370cb408b83031f824c9483d405581421734196800b03c6026c0e690570fae029c00587d7001636b40f19447250a493402a82890bd1029e005832d03c607342e688131832511c94283a519f249342f4905f171e0a6c144409b814217343ba800b0136052c0929310813702842e6877500162ac44d088f521d602aa049c09b014217343ba8ab1156a02ac48a88b9014e481c559864b021e1dac55c86570c9e2af40498abb016a08f455740a780161dd405085cd0156245404d8ab5014e1f5a055d2fd23a6024a053cab11142445c0058ab1222202f40548ba28137161c03ec58f00f9024e54b85351575020e0058ab6810316ac2be941b18a501de0b38aac80df1e7c361955480bf0b64081402181060082020c5df0bb23232015c12b21fd007601d87fb0b19004618e8137144a0794117838b0131002e02080110056002ca1a80e8801701bc00880410f5a02040058b9d195e017c613400b81021eb40158011001632bc5c9859b1529002e037877501021ebc3d683a1003a1b34015801100821f3400d80930016026c05085bd00ee166c0dd8c1c8137002455a85971559024e3ad8775170e2e4c5c483170a3a19ec39280a1170a024cba18833172e2e6406185f4812717442ea8b91030e2e32040c04104fa0f04020809300122afc13e87af0f5a01bc0158011003a006c16c8ab5165e03a45598081106a17d473640938056026c049859b157d024e050806f01361764015859b0102)))) (q (q (ReplayFast.packedGroup 6 0x1cbc8b5400f818204040378ab5001a2a5c553811b15861df46bf955d001a2a5c55380c102362b0c3be895b1226218c3158a9d07421ea403b800d152e2a9c060811b15861df44ad891310c618ac54e891511421e74558851b11da0c540078789157e02f461f400f8f46003c1a38067041e029203bc6c70f464ab427887432b36003c033406f857a0302006c0c10c22046c04987a302362b0c3be80c1001a2af403786f108fa2ac403b83492e2901de0608ab10ec22b0c03d96950296130405d406f957a046c56180c1154e2abc03b918512261f74a748a9d00de2a549a18ab080df461448b88d1226e2aec4b6975f02390036037800d001501be08d8abf15862abc2ed9185122a228455891110ad201ba08ed5f31571046e00d8117956e0c2c060407d8d761e8403e82da8223006c56140bb88fa4404aae8b74801b598c35c86e3001a02ec1df40cb8dea032a04bc331012e0914870410d872e0b72034c06915f904260d486b2820f041c9958d6480cf1e8c09580188017002c03340e78016039a080c00b05ed00b6005802c81fb002c0b140f98016082a079c00b0cd503c6005865c81df002c13340eb80160642074c00b0911036600580d881c7002c2b640e18016159a06dc00b145d035e00583b081ab002c0fe40d380162352067c00b2e5903360058ad68197002c06640c980160f1a063c00b18c503160058bc08187002c58440c180162b0205fc00b15d502e60058d82816b002c66240b3801631da058c00b193102be0058cd28157002c68b40a98016332a053c00b0791028e0058bf6813f002c644409d80161dc204dc00b078902662688b1e812f11342278442812b04240df8aec8127002c3e9407b80160eaa021c00b199d00de19380be800338a40cc800100f6025a000d0331c5206647d6800103f240441f481a30bd63d740498037004e13dc2788a35081e40b201bc193012a40cc7148603003600dc51a902b205900de2569397242a2984a2888370d7e598433f40019f5a06640f18001008606640f18fad000202648178697032a03c40429029226644ac01b40998332596a021c19903c640cc00d85ff008640c42998afd0bbe0db45774097a9ee002c819819920224dcca4781a30bd601c47ae8093003649ac3018ac3019613c42ef80d480f753dc03d4037a03600dc0e84001a9ee3eb41f485e51c520c444388c3b09a609cc37884af1dde18048178001205a426441b40939c52066455b81e300f707e40c69010808740cc7ae81a32022066430085ff205e40c403d8f5d2066084424785ed11221fc4506824d2052047434b40379eba40cc0d190110332078c11f80371eba036c81984b70346404402185e50bfe40c40ab844b110e121c247833b0421024618b8797122a244c47687dd0ce5023600583ca8113002c56640838e121c4c22f406b80165d2a032c00b194d0176301955d0119003623e80928017002c00693ea80470834170401180c2269c07b400f864215d2006c00b001e00343d987d6801f027c011800f18ce169c557400f801e0174035801080bb003404f85c9001e34ec02e8be917ce2fd48c28915114244440638bf080bb027c69d800d0b92004c032952d00ba2ac45598abf230a2454450911100df031c55d405d8742027c02e800d0022169c08f95790b0a1052032cd3b0b922dbc2d58c6118a6315427a89151142444431f405d80ba2a9c02e809f0b4e3062006c00b10120034561800f0022008c0058a9d155e2ac455f83032cfe0cf420386e7119e2acc2be8423157501760ba8010801b01743aa80110012127ca0d847700461f1c2c6800d0e86488c03285c301c50196005830d1a7615f485185a700c9017627e800b00461f1c28684dd00220024b3f84070dce00342be8d3b21be170c63d8c55192a325c31d8c92802301740058809002201bc0058d3b0afa078c050907b039a2dba037c00b1012004400784071a6d017600588090142003c01185c70b9631a42038be48023002c050801100461b0c23b806f03c62024041805d0afa03d404987c30bcd020e203808280bb002c404857d1a76020c005880903c601bc23b86c30142004404985e720f61f0c0e6805c8107002c40480a1001e008c5f280a90b96506c69d815880df1b0c00580a1001e00440118a0703c602a45f68be50b9655dc1cb9064802301bc008800f153900460488011079a507cabb967d2ae643ec03794470046025c35b804d08c649e400581e3010501be0508097012200441e680230d6e507c026846324f2002c0f188090f8e101c005857d139e34ec83d81a11f41004600581e3012e20243e383cd00461e7c007812129ea01bc0098011080e10e42be80a1139e022404e8db720f501be0378b34812f002c04c8091012e15f404d409f8016202204dc00b01dd025e00581e3012e008c0489577013213742868407015241dc82d8815001617bc55b40998016008c04895770a1a0f3440481e32d3a109204bc091079a507c04b4091879a008c3cf809f0e761d0c05180910d22026c87381208123002c0f183cd013e028c29080990a42002c404857d0a52008c3cf81d502f617a404887af0ade1a3c3eb93931151028e290800b101215f404c85270e76008c3cf83bb077a0e6c02b81e3284e162c2f4822d0f5e56942b781d72b06143442c866f00ea104a04fc58d0016) (ReplayFast.packedGroup 6 0xf44388c3b0122033201ec009006201cc00895cf04da550408b80a10f4a032c561813702c62a5c0648231105e05f40c2803d009d00c613680092a82045c05087a50062032c561813702c62a5c273882f0096042c0e7817d030a013e0df8adf050602fa025cd6500030404000403181b62adc004918f2a820044045817d0216032c09b808f0c061dbc3c4878b2e7600c401f81a7019900fe34881370f4a00241be8117002209b424280ed03a20acca7f80ce806309b43d281b7030649e2004c175014a09b48b283a1002200241ec82d902ea00c414e803f152e4ec45618abf15762acc0ba8ab5018209b48b283a107b2167424d8aad0312062a01fc01100120584025803f1565012e0088102807f2b0c36d805b0cea030415f94068063004400482d902c209b48b283a107b205d432f8031043600fc025811b00a62acc02f86d1009d017e0e484651586016e36d87b51226465402d405382c21b24029813d02722acc03487b5122e244c46891950fba03f415f87ab0cea016ea078ab480a71b240b0804f95861ed448987dd15ea0302025c031007e086c136816d22ca0e84008800907b20b640ba865f2ac608bc025804f00a61b240a0805b00be0994561405f922e244c46887dd15ea03f202dcc9701862ccc585405384da0f0c978897301960732027c12b05aa059c1e181dd18a9012e0b691770de2013c15181d6807f00440ba805e8063004416c8175020605c4136816d064a07d4018801100120f648b287a5019604dc0c58185023600fc15081c50252012c1f98b38807f062c0e68b1b007d011e885826d038206043d28137043205ac02382550392024c029820703da01fc301947d235e5504183878903be22142a984a280a71e9409b818104da070410c816b00222184a7f8047010e07240268061235e05f407f87a504da070450981cf06fa0cdc02981b50199014e050838704fa07fc03f816f0a9a016c05e82c30469011e0e4801104da1e946d690fb22ca0d740cb80472a8206ac1e1401184da0ee4065801103825d9c0418877010a09b41dc915300261e941aa806306ba044c02982cc810700441dc80cb04da0704bb38137255e041406f816914250046065813707721e940a88083039203748d7826d0772454c3d295410021051e1ad932b10ed0426129915e81cb4b448e68b0101ca10fc90840eb81d6003203ad159086e01d45bf4097812e247c313921081d3230c069810500260d5459e405b80b6051c82b40d98d523462036c6cb0ca601b205cd1a30041026eaae80d880b7054c0a480b9029e393480a85071f8100860fb810900b63044010817f013603a4001815b03520cec1bf897a83530d2c0d480a080a3479c0288430835307e40d48fab03263bb20fccf4503263b0a0fbc09b00420b5c02d80a101d207dc23c837d046907de04d822900b500561b2801507d506ae43083f481330b5c39d874301310696924924d007206ac0d28237180500e601c9248835b04946a4413f820206940d68f5280b700840508aa7153a0c5c09f81f701821d8c1d381f91622016c58a41f9804202845538a9d01820e9c0fb867b158507de09f80cb031a2d5a09fc0cb001a030409f818d156e16a4a0d8aac827f2a9c54e802101820e9c3b1831701422b0c55f805b87a619c2010c009154e003432f80c1004259bc54b82632cfe016c09d4021801200340358521012604fc010811f21fe4794053809c83e7101c00641e78196048200ad6ef0029017602e801480fb01f400a4083810600520f2c2330029077e0f3801483bb1bd417c41db8d5a0052047c08f0029074eb31801483a35cdc00a41cdad86005207cc0f9002907261698014803f007c00a41c78c1e0052002c005002907161b0801483835ae400a41bf84f200520dec56f002906ee2aa8014836f154400a41b5948a00520d3c31b0029068638c8014833b093c00a4197898600520c8d1dd0029033e0678014830b061400a418d8f9600520c5d6f1002906264a78014830f0e2400a4183887a00520c0d54f002905ce204801482d7546c00a4163a3d600520afc7170029057638a801482b31c4400a41578e1600520a8c70900290536383801482971c0c00a41418dca005209ec6e3002904ee370801482731b7c00a41378d76005209ac6b9002904ce35a801482631bd4379412d86120052095c305002904a638d8014824b140c00a412189f6005208ed279105d046e959867c822f006c00740a580364faa014c029014904260db831081530664054410183560422031c3b900c503ee0ba801c806b03ec01a40e7873a11dc3d282ce81530aec34e4015990a005405440d98dda071a064c10b02261cfc1b58d4b27a502f611a8f59066605ba05cc15302ae41ea055c54b01ce02ac2d880b881771e24321406784e209d403340a78d221a6c3c585630aba15e492f936d1b3902463d290f508920232012c78b09321494085802508061dba03dc5e50012101c06c40778192100c046406f814e348a031c7a5091a20c41028062801b0034559400f822e036c4098c7e801b046c55380c11586003454b800f0d622a52007caa70236003454b865504c62b0c3be80c10a76003c2e28b2f0bb62adc5578ab10ec2146cb4c89130122218c54e85af155a55748968076801f003454b8aa702362b0c3be895b1226218c32a8117001e)) (q (ReplayFast.packedGroup 6 0x6c00383d7004205ec1a6834f00ce035401a820f002a00a4a864007a616007400f80710216001ca76800312f5001e546801b0c060fac013836526160f3481080a1072e08946768147012a001c54b401fa042028400e87a30036042c546930b0c0601c4013955d003e03ec13d805721f6009401c8022804b0a44a7682a7029a557c09840238142044454b811d155d007e050800d12f6069200ec0cb0032007c017818701161e8c00e8071250e1584099809d004614840f04023830e00740389287003e15840ab8079005e068421a822b29ba1d0c87f401f830e022caae802a803b061c0d08121275e4404a168602803301ec0ba81f30041005e0ba80ea800b06340024011ab96293c0cf81a31d75002637d8668800b04ec00490e68003000400240098232557400b80111012002409d87a10bd21f040ac845f003a0f8408f80210642004c00c858b037a01f40f780d5068d00762f481590142008c0b280e301c216b400f800c802f0044404800902761e840e1810b044240841ad930b00f201c4af491a306ca4a1caae85e902ba0564af8845f0136143c0ed826f087603cc03740118276101c05c40098afa148409d8783001207a405c4009a3ca15f2003c25101ae35a2000c13f0001001606c8d648007045c0498003002e00141eb83cd022e00240508011072e29e400e8007004a17640204025804a00440048117000a0f5c00b8003072e29e41e6801d000e028401691a71232206c01880b7031e06c2018c0c5076616845d3402d8006005c04440258022002408b800507ae005c001839714f20f3400e80a11f26022405b841b0189001e0778ca90142001c7c985a1005900760508a970cfe2b0c54e8abf25f2245445c8917111a179400e8aaf0eea4be448c881b016e06cc02291cd02aa4be44899195122e223455a891f018211ac2cc80e5281e016200ec75d0eea1e4c5578ab5123e248c1bd837901c9000e00e800903c642640e58005072e0f5c0018a97019604dc00b811701421e9408885ff0c02557403f8151025a0724073851719d6162c20781f1012a058452f91cd15890076008944702ee001400b83d714f20e5c0088003153a032c08b800901420c94049802502a204a40e4804d0c06090c00e80bc804b00141eb8003152e045c04981110db605e40bb801714f20e5c0088a9d019604dc1e68009014209b415a804703021a4409c814d029613fc8f28075012a099448c881b004a00c40848602806301242f280a1047602f4093959f012e06ba012c143055a4c2c0a24003aaba00c400780cb002e00141eb800901420c940088a7902ee015c0018033288e00940b74033879a089488c810c8007045caae8057006e001400b83d7072e003c0658137001200443d281cb213217fc001860100fe01c40ad815102be014400f85170176084c207854b0156297c0784031822e003c0658137002e001400480110f4a00c484c80730bfe000caae807102b60e5c03f815100a2007c28b8213032606540558f268063557400b800507ae04541e682251636003c065800901420c941cb817700ae1504012c01d035a180a00ec36500aa260404e401784da00cc065826d0f4a05cc0664005822e024c0188025057600243d2801d0f16005c113803b02fa032c002403b806209b4019c0cb0375007601980310012007454681e70c0500760198031003a09b408b800900221e9406581bb000a04841f4817d0c0604143b787892e7606441be821d249900ce01880250576007419280090022573c039800302b60dbc118874321fe5502018c0250576007413690fb022e0024050801100620f5401d80f5007a072c60895cf044200cc1b5942317ca13fc68d403d8022002408b801d004a0aec93c80a104da43ec018803b01ea0f5408e804b020e2f9488c8a09054e346a01dc0a1057649e41d0882f01660afc2d086db07aa20bc6358c7528361dd462c8c508063045c01880ae80670aec93c80a1016e3dc40f195cf213208843009423086e00ca018c1171b360072012c01d006200949e880c4804b007413690fb0742045c00480a1002214d401e82bf0b42009401d82ff007e164c020c5e118d500ee15f8535014203e401d89d7161a242c484890311a222e487580410eea46ecb5e80f503d631c2020ccc318ea17848e94025802200f415f80090a6a09b487d83a101421e94378802502ee05e407c87fb088e275c50e829705260b9448589032ac6086c46888bb21d65cfc52b829511e2136c2058c92804b1bc400480a1003a00f42d08011057e14d413690fb07420bfc0218593008200946508ca509b601b2021c00904da550437887a50892028400e803d0b4214d400881c7036e058c0f2812b004a132c1be804115a253fc52f8c56807b00743d2803d0892010c2cf80c6808700f4065826d0376019201ec1170012004401e804301f200fa021c53500ca00ec0218b0d0142028c05980b50eba178446c8653122e24544b688d111720764058403d803a166c04f4031822e00c401e80ae807f0024aa081170f4a04dc0b181410306117c049803f02f900f608b94fb003900c608b8bc30022032c07c401d84da43ec1d08117001200c40bc803d009e007454b404f8576020406881bb1586030431e8abe807b045c56180cb02c62a5c004803104da06ec0bc80a101522aba018c0110062) (q (ReplayFast.packedGroup 3 0x2aba002c021011a06e2000c01700020074935802709c900060658007003202840008005000e1e8c0cc8009024a35240ac814d0252117c33b800d01a603541cb801306ce0baa006c011046a0b74142800d00062a52004c0070332001400e86032aba52e400d8235003e004400a82dd000602540b08111155e2a54b5e87990db2002425a828505020a1c48b8a830336085c6ff96391f35007e3d1801f0006295200fc00d00420bbc04c80f68037066400287a301aa0e5c0ea83eb002a060c153806101d100560cc81d5001a2a94262810502d1001e00b801f06c60d6c810801d02162a34985860300f201c41b480272aba) (ReplayFast.packedGroup 2 0x7806b0032000430080cb0002002c09a92ad03a6566c29494ef000605ea000c0cb000214842c68001080e0084087809d00ba15ec0ba81792836000c05680a10f16048c290801d0d360134053812f000a09dc101819d00ee2c7c0888aad068a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32800 : (runProg 6 (evenMask 217) (s32800,get4 s32800 0) p32800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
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
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h77 h78 h91 h96 h106 h111 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32800 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,Z7158,(R u1 Z4 1)⟩,⟨Z891,Z4520,Z891,Z891⟩,⟨Z1729,(R (R Z5379 u106 106) u124 124),Z1729,Z1729⟩,⟨(R u128 Z2500 128),(R Z6090 u111 111),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u1 Z176 1),Z3647,Z7537,(R u1 Z176 1)⟩,⟨Z1084,Z4706,Z1084,Z1084⟩,⟨(R u117 Z1914 117),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2735 53),Z6509,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3868,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u32 32),(R Z4869 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2067,Z5689,Z2067,Z2067⟩,⟨(R Z2883 u64 64),Z6786,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R Z4201 u32 32) u96 96),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R u91 Z1422 91),Z5040,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5787 u106 106) u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z3036 121),Z6965,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3471,Z7229,(R u65 Z25 65)⟩,⟨(R Z942 u27 27),(R Z4566 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1788,(R (R Z5515 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2601,(R Z6158 u111 111),Z2601,Z2601⟩⟩,⟨⟨Z251,Z3719,Z7671,Z251⟩,⟨Z1116,(R Z4793 u78 78),Z1116,Z1116⟩,⟨Z1969,(R (R Z5627 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u53 Z2754 53),Z6622,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1270 121),(R Z4894 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),(R (R Z5714 u106 106) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2916 57),Z6839,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z713,(R (R Z4422 u32 32) u96 96),Z713,Z713⟩,⟨Z1500,(R (R Z5126 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u46 Z2358 46),Z5821,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7028 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3531,(R Z7290 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),Z4606,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),Z5555,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2658,Z6314,Z2658,Z2658⟩⟩,⟨⟨Z316,Z3775,(R Z7784 u111 111),Z316⟩,⟨Z1134,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1134,Z1134⟩,⟨Z2003,(R (R Z5643 u32 32) u96 96),Z2003,Z2003⟩,⟨(R u117 Z2786 117),Z6720,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z541,(R (R Z4071 u32 32) u96 96),Z541,Z541⟩,⟨Z1326,(R (R Z4980 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2198,Z5738,Z2198,Z2198⟩,⟨(R u121 Z2936 121),Z6889,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u77 Z742 77),(R (R Z4445 u32 32) u96 96),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5245 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2405,(R Z5866 u124 124),Z2405,Z2405⟩,⟨(R u128 Z3244 128),(R Z7079 u111 111),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3589,Z7451,(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),Z4642,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2698,Z6382,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z347 4),Z3828,Z7835,(R u4 Z347 4)⟩,⟨Z1175,(R Z4852 u78 78),Z1175,Z1175⟩,⟨Z2036,Z5661,Z2036,Z2036⟩,⟨(R u117 Z2834 117),Z6742,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4100,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1378 91),Z5007,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2240 u111 111),(R Z5762 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z2952 57),Z6912,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4468 u32 32) u96 96),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1595,(R Z5330 u106 106),Z1595,Z1595⟩,⟨Z2421,(R Z6018 u111 111),Z2421,Z2421⟩,⟨Z3341,(R Z7125 u111 111),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3417,(R Z7170 u111 111),(R u1 Z10 1)⟩,⟨Z899,Z4528,Z899,Z899⟩,⟨Z1738,Z5404,Z1738,Z1738⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6114,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3675,Z7576,(R u65 Z208 65)⟩,⟨Z1097,(R (R (R Z4738 u32 32) u78 78) u96 96),Z1097,Z1097⟩,⟨(R u46 Z1926 46),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u117 Z2739 117),Z6538,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3876,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,(R Z4874 u78 78),Z1224,Z1224⟩,⟨Z2073,(R Z5695 u124 124),Z2073,Z2073⟩,⟨(R u128 Z2894 128),Z6791,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u46 Z665 46),Z4258,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1448,(R (R Z5102 u32 32) u96 96),Z1448,Z1448⟩,⟨(R Z2321 u13 13),Z5794,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6979 u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,Z7248,(R u65 Z30 65)⟩,⟨(R u91 Z954 91),(R (R Z4580 u106 106) u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1802,(R (R Z5519 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2608,Z6200,Z2608,Z2608⟩⟩,⟨⟨(R Z275 u78 78),Z3729,Z7703,(R Z275 u78 78)⟩,⟨Z1120,(R Z4815 u78 78),Z1120,Z1120⟩,⟨(R Z1974 u110 110),(R (R Z5631 u32 32) u96 96),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2758 53),Z6646,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z506,(R Z4013 u78 78),Z506,Z506⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4900 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2128 121),Z5718,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2921 57),Z6846,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z723,(R (R Z4428 u32 32) u96 96),Z723,Z723⟩,⟨Z1508,(R (R Z5222 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u46 Z2362 46),(R Z5836 u124 124),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u46 Z3177 46),Z7042,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3540,(R Z7408 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),Z4614,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),Z5564,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,Z6330,Z2665,Z2665⟩⟩,⟨⟨Z328,Z3783,(R Z7805 u111 111),Z328⟩,⟨Z1151,(R Z4840 u78 78),Z1151,Z1151⟩,⟨Z2013,(R (R (R Z5647 u32 32) u96 96) u124 124),Z2013,Z2013⟩,⟨Z2806,Z6726,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z554 4),Z4077,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1335,(R (R Z4984 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2213,Z5746,Z2213,Z2213⟩,⟨(R u121 Z2940 121),Z6893,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4454 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1551 u78 78),Z5266,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2409,Z5958,Z2409,Z2409⟩,⟨(R u128 Z3293 128),(R Z7092 u111 111),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3596,Z7461,(R u68 Z164 68)⟩,⟨(R u117 Z1053 117),Z4672,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),(R (R Z5599 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2715,Z6425,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z361 68),Z3833,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1179,(R (R Z4856 u78 78) u124 124),Z1179,Z1179⟩,⟨Z2046,(R Z5666 u106 106),Z2046,Z2046⟩,⟨(R u117 Z2844 117),Z6749,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4110 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1386 91),(R Z5012 u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2245,(R Z5772 u106 106),Z2245,Z2245⟩,⟨(R u57 Z2956 57),Z6933,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4478,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1599,(R (R Z5343 u32 32) u96 96),Z1599,Z1599⟩,⟨(R u46 Z2456 46),Z6034,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3355,Z7132,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,Z7193,(R u1 Z15 1)⟩,⟨Z911,(R Z4542 u124 124),Z911,Z911⟩,⟨Z1761,(R Z5412 u124 124),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6130,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3690,(R Z7620 u111 111),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1102,(R Z4749 u78 78),Z1102,Z1102⟩,⟨(R u46 Z1942 46),(R (R Z5619 u32 32) u96 96),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2744 117),Z6562,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3881,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R Z1233 u96 96),(R (R Z4880 u78 78) u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2079,(R Z5702 u124 124),Z2079,Z2079⟩,⟨(R u128 Z2899 128),Z6820,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z669,(R (R Z4369 u32 32) u96 96),Z669,Z669⟩,⟨(R Z1472 u13 13),(R (R Z5118 u32 32) u96 96),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u46 Z2350 46),Z5802,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3074 u64 64),Z6990,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,Z7260,(R u65 Z34 65)⟩,⟨Z966,(R Z4588 u106 106),Z966,Z966⟩,⟨Z1813,Z5524,Z1813,Z1813⟩,⟨Z2613,Z6214,Z2613,Z2613⟩⟩,⟨⟨Z281,Z3739,Z7743,Z281⟩,⟨Z1124,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1124,Z1124⟩,⟨Z1978,(R (R (R Z5635 u32 32) u96 96) u124 124),Z1978,Z1978⟩,⟨(R u53 Z2762 53),(R Z6677 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z523,(R Z4028 u78 78),Z523,Z523⟩,⟨Z1299,(R (R Z4924 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u46 Z2147 46),(R Z5722 u124 124),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2928 57),Z6856,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z729 u13 13),(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z729 u13 13),(R Z729 u13 13)⟩,⟨Z1518,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1518,Z1518⟩,⟨(R u46 Z2366 46),(R Z5851 u124 124),(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R Z3209 u110 110),Z7068,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3548,(R Z7431 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),Z4624,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2670,Z6350,Z2670,Z2670⟩⟩,⟨⟨Z333,Z3789,(R Z7815 u111 111),Z333⟩,⟨Z1160,(R Z4844 u78 78),Z1160,Z1160⟩,⟨(R Z2025 u111 111),(R (R (R Z5651 u32 32) u96 96) u124 124),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2810 53),Z6734,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4084 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1339,(R (R (R Z4988 u32 32) u96 96) u124 124),Z1339,Z1339⟩,⟨Z2223,(R Z5753 u106 106),Z2223,Z2223⟩,⟨(R u121 Z2944 121),Z6899,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z780,(R (R (R Z4460 u32 32) u96 96) u124 124),Z780,Z780⟩,⟨Z1568,(R Z5275 u106 106),Z1568,Z1568⟩,⟨Z2413,Z5978,Z2413,Z2413⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),Z7112,(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3633,(R Z7471 u111 111),(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),(R Z4684 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1893,(R (R Z5603 u32 32) u96 96),Z1893,Z1893⟩,⟨(R u53 Z2721 53),Z6462,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3841,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1186,(R (R Z4860 u78 78) u106 106),Z1186,Z1186⟩,⟨Z2058,(R Z5671 u106 106),Z2058,Z2058⟩,⟨(R u117 Z2848 117),Z6756,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u77 Z639 77),Z4118,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u91 Z1391 91),Z5021,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2258,(R Z5777 u106 106),Z2258,Z2258⟩,⟨(R (R Z2998 u106 106) u124 124),Z6937,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4492,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R (R Z5347 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2465 46),Z6054,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3373,Z7140,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,Z7202,(R u65 Z21 65)⟩,⟨Z916,(R Z4554 u106 106),Z916,Z916⟩,⟨Z1765,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1765,Z1765⟩,⟨Z2582,Z6145,Z2582,Z2582⟩⟩,⟨⟨Z243,Z3708,Z7655,Z243⟩,⟨Z1108,(R Z4773 u78 78),Z1108,Z1108⟩,⟨Z1957,(R (R Z5623 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u117 Z2749 117),Z6602,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z461,Z3885,Z461,Z461⟩,⟨(R u57 Z1253 57),(R Z4887 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2083,(R Z5708 u106 106),Z2083,Z2083⟩,⟨Z2904,Z6829,Z2904,Z2904⟩⟩,⟨⟨Z705,Z4376,Z705,Z705⟩,⟨(R u77 Z1479 77),(R (R Z5122 u32 32) u96 96),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u46 Z2354 46),Z5809,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7006 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3505,Z7270,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),Z4596,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1817,Z5538,Z1817,Z1817⟩,⟨Z2639,Z6298,Z2639,Z2639⟩⟩,⟨⟨Z302,Z3756,(R Z7760 u111 111),Z302⟩,⟨Z1128,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1128,Z1128⟩,⟨Z1995,(R (R Z5639 u32 32) u96 96),Z1995,Z1995⟩,⟨(R u117 Z2782 117),Z6713,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u91 Z531 91),Z4058,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1305,Z4951,Z1305,Z1305⟩,⟨Z2160,(R Z5729 u124 124),Z2160,Z2160⟩,⟨(R u121 Z2932 121),(R Z6871 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u77 Z734 77),(R (R Z4436 u32 32) u96 96),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1531,(R (R Z5241 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u46 Z2374 46),Z5858,(R u46 Z2374 46),(R u46 Z2374 46)⟩,⟨(R Z3234 u64 64),Z7073,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3581,Z7444,(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),Z4634,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),(R (R Z5591 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2681,Z6370,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z340 4),Z3809,(R Z7824 u111 111),(R u4 Z340 4)⟩,⟨Z1165,(R Z4848 u78 78),Z1165,Z1165⟩,⟨(R Z2029 u111 111),Z5656,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2820 53),Z6738,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4092,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1372 91),Z5000,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2236 u111 111),(R (R Z5758 u106 106) u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2948 57),Z6906,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4464 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u91 Z1591 91),Z5305,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2417,Z5998,Z2417,Z2417⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),Z7119,(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3641,Z7477,(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),Z4694,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),(R Z6482 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3860,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1198,(R (R Z4864 u78 78) u106 106),Z1198,Z1198⟩,⟨Z2062,Z5680,Z2062,Z2062⟩,⟨Z2875,Z6782,Z2875,Z2875⟩⟩,⟨⟨(R u77 Z645 77),Z4154,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1409,Z5028,Z1409,Z1409⟩,⟨Z2273,(R (R Z5783 u106 106) u124 124),Z2273,Z2273⟩,⟨(R u57 Z3002 57),(R Z6943 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z882,Z4510,Z882,Z882⟩,⟨(R u65 Z1700 65),(R (R Z5351 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2479 u64 64),Z6077,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3382,(R Z7149 u111 111),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R Z7160 u111 111),(R u1 Z5 1)⟩,⟨Z894,Z4522,Z894,Z894⟩,⟨Z1734,(R Z5380 u106 106),Z1734,Z1734⟩,⟨(R (R Z2502 u110 110) u111 111),Z6094,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3649,Z7540,(R u65 Z202 65)⟩,⟨Z1088,Z4718,Z1088,Z1088⟩,⟨(R u117 Z1917 117),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2736 53),Z6510,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3873,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1208 u32 32),(R Z4870 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2070,Z5691,Z2070,Z2070⟩,⟨(R u128 Z2890 128),Z6787,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R Z4202 u32 32) u96 96),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R u91 Z1423 91),Z5049,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2293 u124 124),(R Z5788 u106 106),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z3037 121),(R Z6968 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3472,(R Z7235 u111 111),(R u65 Z26 65)⟩,⟨(R u91 Z945 91),(R Z4568 u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1789,(R (R Z5516 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2602,Z6162,Z2602,Z2602⟩⟩,⟨⟨Z254,Z3721,(R Z7679 u111 111),Z254⟩,⟨Z1117,(R Z4794 u78 78),Z1117,Z1117⟩,⟨(R Z1971 u110 110),(R (R Z5628 u32 32) u96 96),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2755 53),Z6630,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1271 121),(R (R Z4895 u78 78) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R Z5715 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),Z6842,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z714,(R (R Z4424 u32 32) u96 96),Z714,Z714⟩,⟨Z1505,(R Z5155 u106 106),Z1505,Z1505⟩,⟨(R u46 Z2359 46),Z5828,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7034 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3534,Z7400,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),Z4608,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),(R Z5556 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2660,Z6318,Z2660,Z2660⟩⟩,⟨⟨Z321,Z3776,(R Z7788 u111 111),Z321⟩,⟨Z1135,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1135,Z1135⟩,⟨Z2007,(R (R (R Z5644 u32 32) u96 96) u124 124),Z2007,Z2007⟩,⟨(R u117 Z2787 117),Z6721,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z546,(R (R Z4072 u32 32) u96 96),Z546,Z546⟩,⟨Z1327,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1327,Z1327⟩,⟨Z2207,Z5742,Z2207,Z2207⟩,⟨(R u121 Z2937 121),Z6890,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u77 Z743 77),(R (R Z4446 u32 32) u96 96),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R Z1548 u96 96),(R (R Z5246 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2406,(R Z5867 u124 124),Z2406,Z2406⟩,⟨(R u128 Z3246 128),Z7080,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3591,Z7456,(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),Z4646,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),(R (R Z5596 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2699,Z6394,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z351 4),Z3829,(R Z7840 u111 111),(R u4 Z351 4)⟩,⟨Z1176,(R Z4853 u78 78),Z1176,Z1176⟩,⟨Z2038,(R Z5663 u106 106),Z2038,Z2038⟩,⟨(R u117 Z2835 117),Z6743,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4102,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1379 91),(R Z5009 u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2241 u111 111),(R Z5764 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z2953 57),(R Z6914 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4470,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u91 Z1596 91),(R (R Z5340 u32 32) u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2422,Z6022,Z2422,Z2422⟩,⟨Z3351,Z7128,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,Z7190,(R u1 Z12 1)⟩,⟨Z901,Z4530,Z901,Z901⟩,⟨Z1744,(R Z5405 u124 124),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6118,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3683,Z7586,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1098,(R Z4740 u78 78),Z1098,Z1098⟩,⟨(R u46 Z1935 46),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2740 117),Z6546,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3877,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1229 u96 96),(R Z4875 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2076,Z5698,Z2076,Z2076⟩,⟨(R u128 Z2896 128),Z6800,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z666,(R (R Z4262 u32 32) u96 96),Z666,Z666⟩,⟨Z1469,(R (R Z5115 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u77 Z2339 77),Z5795,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6980,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R Z7254 u111 111),(R u65 Z31 65)⟩,⟨Z956,(R Z4581 u106 106),Z956,Z956⟩,⟨Z1803,(R (R Z5520 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2609,Z6202,Z2609,Z2609⟩⟩,⟨⟨(R Z276 u78 78),Z3735,Z7707,(R Z276 u78 78)⟩,⟨Z1121,(R Z4824 u78 78),Z1121,Z1121⟩,⟨(R Z1975 u110 110),(R (R Z5632 u32 32) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2759 53),Z6654,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4014 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 Z1279 121),(R (R Z4902 u78 78) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u106 106),Z5719,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2922 57),Z6850,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z724,(R (R (R Z4429 u32 32) u96 96) u106 106),Z724,Z724⟩,⟨Z1509,Z5233,Z1509,Z1509⟩,⟨(R u46 Z2363 46),Z5838,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R Z3180 u64 64),Z7043,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3545,Z7424,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),Z4618,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),(R Z5574 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,(R Z6338 u111 111),Z2666,Z2666⟩⟩,⟨⟨Z329,Z3784,Z7806,Z329⟩,⟨Z1153,(R Z4841 u78 78),Z1153,Z1153⟩,⟨Z2016,(R (R Z5648 u32 32) u96 96),Z2016,Z2016⟩,⟨(R u53 Z2807 53),(R Z6728 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4078,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1336,(R (R Z4985 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2215,Z5748,Z2215,Z2215⟩,⟨(R u121 Z2941 121),Z6895,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z758,(R (R Z4455 u32 32) u96 96),Z758,Z758⟩,⟨(R (R Z1552 u78 78) u96 96),Z5267,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2410,Z5962,Z2410,Z2410⟩,⟨(R u128 Z3298 128),Z7095,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3601,Z7462,(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),Z4674,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),(R (R Z5600 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2716 u124 124),Z6426,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3835,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1180,(R Z4857 u78 78),Z1180,Z1180⟩,⟨Z2052,(R Z5667 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2845 117),Z6753,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4112 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1388 91),(R Z5013 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2248,(R Z5774 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2977 121),Z6934,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4480,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1603 u96 96),(R (R Z5344 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u46 Z2458 46),Z6042,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3357,(R Z7134 u111 111),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3425,Z7197,(R u1 Z17 1)⟩,⟨Z913,Z4546,Z913,Z913⟩,⟨(R Z1762 u106 106),(R Z5416 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,Z6133,Z2560,Z2560⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3691,Z7641,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1104,(R Z4750 u78 78),Z1104,Z1104⟩,⟨Z1947,(R (R Z5620 u32 32) u96 96),Z1947,Z1947⟩,⟨(R u117 Z2745 117),Z6570,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z3882,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R Z1234 u96 96),(R Z4881 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2080,Z5704,Z2080,Z2080⟩,⟨(R u128 Z2900 128),Z6821,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4370 u32 32) u96 96),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1473 u13 13),(R (R Z5119 u32 32) u96 96),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u46 Z2351 46),Z5805,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3075 u64 64),(R Z6998 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3500,(R Z7262 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,Z4590,Z970,Z970⟩,⟨Z1814,(R Z5529 u124 124),Z1814,Z1814⟩,⟨Z2623,(R Z6222 u111 111),Z2623,Z2623⟩⟩,⟨⟨Z289,Z3741,(R Z7745 u111 111),Z289⟩,⟨Z1125,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1125,Z1125⟩,⟨Z1982,(R (R Z5636 u32 32) u96 96),Z1982,Z1982⟩,⟨(R u53 Z2763 53),(R Z6678 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4032 u78 78),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1300,Z4926,Z1300,Z1300⟩,⟨(R u46 Z2149 46),Z5723,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2929 57),Z6858,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z731 u13 13),(R (R Z4433 u32 32) u96 96),(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1519,(R (R Z5238 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u46 Z2367 46),(R Z5854 u124 124),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3211,Z7070,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3550,Z7434,(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),Z4626,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2671,Z6354,Z2671,Z2671⟩⟩,⟨⟨Z334,Z3801,Z7818,Z334⟩,⟨Z1161,(R Z4845 u78 78),Z1161,Z1161⟩,⟨Z2026,(R (R Z5652 u32 32) u96 96),Z2026,Z2026⟩,⟨(R u53 Z2817 53),Z6735,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4085,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1340,(R (R Z4989 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2224,(R Z5755 u106 106),Z2224,Z2224⟩,⟨(R u121 Z2945 121),Z6902,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z781 u32 32),(R (R Z4461 u32 32) u96 96),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1569,Z5283,Z1569,Z1569⟩,⟨Z2414,Z5981,Z2414,Z2414⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),Z7113,(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3635,Z7472,(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),Z4688,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),(R (R Z5604 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2722 53),Z6466,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3854,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1189,(R (R Z4861 u78 78) u106 106),Z1189,Z1189⟩,⟨Z2059,Z5675,Z2059,Z2059⟩,⟨Z2857,Z6759,Z2857,Z2857⟩⟩,⟨⟨(R u77 Z640 77),Z4120,(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R u91 Z1392 91),Z5022,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2264,(R Z5779 u106 106),Z2264,Z2264⟩,⟨Z2999,Z6939,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z849 65),Z4494,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R (R Z5348 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2467 46),Z6058,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3375,(R Z7142 u111 111),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,Z7206,(R u65 Z22 65)⟩,⟨Z917,(R Z4556 u106 106),Z917,Z917⟩,⟨Z1771,(R (R Z5512 u32 32) u96 96),Z1771,Z1771⟩,⟨Z2584,Z6146,Z2584,Z2584⟩⟩,⟨⟨Z248,Z3710,(R Z7657 u111 111),Z248⟩,⟨Z1110,(R Z4780 u78 78),Z1110,Z1110⟩,⟨Z1962,(R (R Z5624 u32 32) u96 96),Z1962,Z1962⟩,⟨(R u117 Z2751 117),Z6606,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z462,Z3886,Z462,Z462⟩,⟨(R u57 Z1254 57),(R Z4889 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2086 57),(R Z5709 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2905 128),Z6830,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z710,Z4386,Z710,Z710⟩,⟨(R u77 Z1481 77),(R (R Z5123 u32 32) u96 96),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u46 Z2355 46),(R Z5814 u124 124),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7019 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3527,(R Z7275 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),Z4598,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨Z2645,Z6302,Z2645,Z2645⟩⟩,⟨⟨Z303,Z3757,(R Z7773 u111 111),Z303⟩,⟨Z1129,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1129,Z1129⟩,⟨Z1998,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1998,Z1998⟩,⟨(R u117 Z2783 117),Z6714,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z532,Z4066,Z532,Z532⟩,⟨Z1313,(R (R Z4966 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2189,Z5730,Z2189,Z2189⟩,⟨(R u121 Z2933 121),(R Z6875 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z736,(R (R Z4438 u32 32) u96 96),Z736,Z736⟩,⟨Z1533,(R (R Z5242 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2402,(R Z5860 u124 124),Z2402,Z2402⟩,⟨(R Z3235 u64 64),Z7075,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3583,Z7447,(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),Z4636,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),(R (R Z5592 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2683,Z6374,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z341 4),Z3823,Z7825,(R u4 Z341 4)⟩,⟨Z1169,(R (R Z4849 u78 78) u106 106),Z1169,Z1169⟩,⟨Z2030,Z5657,Z2030,Z2030⟩,⟨(R u53 Z2821 53),Z6739,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4094,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1373 91),Z5003,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2237 u111 111),(R Z5759 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2949 57),Z6907,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z791,(R (R Z4465 u32 32) u96 96),Z791,Z791⟩,⟨(R u91 Z1592 91),(R Z5310 u124 124),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2418,Z6002,Z2418,Z2418⟩,⟨Z3325,Z7120,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3642,(R Z7480 u111 111),(R u68 Z173 68)⟩,⟨Z1070,Z4696,Z1070,Z1070⟩,⟨(R u117 Z1909 117),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2728 53),Z6486,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3861,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1203 u32 32),(R (R Z4866 u78 78) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2064,Z5681,Z2064,Z2064⟩,⟨Z2878,Z6783,Z2878,Z2878⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z4166,(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1410,Z5029,Z1410,Z1410⟩,⟨Z2275,(R Z5784 u106 106),Z2275,Z2275⟩,⟨(R u57 Z3010 57),Z6944,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z885,Z4512,Z885,Z885⟩,⟨(R u65 Z1703 65),Z5355,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u128 Z2497 128),Z6078,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3384,Z7152,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,Z7161,(R u1 Z6 1)⟩,⟨Z895,Z4524,Z895,Z895⟩,⟨Z1735,(R Z5381 u106 106),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6102,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3651,Z7567,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1090,(R Z4726 u124 124),Z1090,Z1090⟩,⟨Z1919,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1919,Z1919⟩,⟨(R u117 Z2737 117),Z6514,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3874,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1212,(R Z4871 u78 78),Z1212,Z1212⟩,⟨Z2071,Z5693,Z2071,Z2071⟩,⟨Z2891,Z6788,Z2891,Z2891⟩⟩,⟨⟨Z663,(R (R Z4203 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5060 u32 32) u96 96),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5789,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6973,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3475,Z7239,(R u65 Z28 65)⟩,⟨(R u91 Z948 91),(R Z4572 u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1796,(R (R Z5517 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2606,Z6174,Z2606,Z2606⟩⟩,⟨⟨Z264,Z3726,(R Z7685 u111 111),Z264⟩,⟨Z1118,(R Z4797 u78 78),Z1118,Z1118⟩,⟨(R Z1972 u110 110),(R (R (R Z5629 u32 32) u96 96) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2756 53),Z6634,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4896 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2125 121),(R Z5716 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2919 57),Z6843,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z715,(R (R Z4425 u32 32) u96 96),Z715,Z715⟩,⟨Z1506,(R (R Z5195 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u46 Z2360 46),(R Z5829 u124 124),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7038,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3538,Z7401,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R Z4610 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z5557,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2661,Z6322,Z2661,Z2661⟩⟩,⟨⟨Z322,Z3778,Z7797,Z322⟩,⟨Z1137,(R Z4838 u78 78),Z1137,Z1137⟩,⟨Z2009,(R (R Z5645 u32 32) u96 96),Z2009,Z2009⟩,⟨(R u117 Z2788 117),Z6722,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4074,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1328,(R (R Z4982 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2210,Z5743,Z2210,Z2210⟩,⟨(R u121 Z2938 121),Z6891,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u77 Z745 77),(R (R Z4450 u32 32) u96 96),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5256,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2407,(R Z5869 u124 124),Z2407,Z2407⟩,⟨(R Z3263 u111 111),Z7083,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3593,(R Z7458 u111 111),(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),Z4656,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1871,(R (R Z5597 u32 32) u96 96),Z1871,Z1871⟩,⟨(R Z2713 u124 124),Z6402,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3830,(R Z7846 u111 111),(R u4 Z352 4)⟩,⟨Z1177,(R Z4854 u78 78),Z1177,Z1177⟩,⟨Z2040,(R Z5664 u106 106),Z2040,Z2040⟩,⟨(R u117 Z2836 117),(R Z6745 u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4106,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1384 91),Z5010,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2242,(R Z5766 u106 106),Z2242,Z2242⟩,⟨(R u57 Z2954 57),Z6915,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4472,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u91 Z1597 91),(R (R Z5341 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2454,Z6030,Z2454,Z2454⟩,⟨Z3352,Z7129,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3420,Z7191,(R u1 Z13 1)⟩,⟨Z903,Z4534,Z903,Z903⟩,⟨Z1750,Z5408,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6122,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3684,(R Z7594 u111 111),(R u65 Z213 65)⟩,⟨Z1100,(R Z4743 u78 78),Z1100,Z1100⟩,⟨Z1937,(R (R Z5617 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u117 Z2741 117),Z6549,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3879,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1230 u96 96),(R Z4876 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2077,(R Z5699 u124 124),Z2077,Z2077⟩,⟨Z2897,Z6818,Z2897,Z2897⟩⟩,⟨⟨(R u46 Z667 46),Z4278,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1470 u13 13),(R (R Z5116 u32 32) u96 96),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R (R Z2342 u110 110) u111 111),Z5798,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3072,Z6983,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,Z7257,(R u65 Z32 65)⟩,⟨(R u91 Z958 91),(R Z4583 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1805,Z5521,Z1805,Z1805⟩,⟨Z2610,Z6206,Z2610,Z2610⟩⟩,⟨⟨(R Z279 u78 78),Z3737,(R Z7724 u111 111),(R Z279 u78 78)⟩,⟨Z1122,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1122,Z1122⟩,⟨(R Z1976 u110 110),(R (R Z5633 u32 32) u96 96),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2760 53),(R Z6662 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z515,(R Z4016 u78 78),Z515,Z515⟩,⟨Z1288,(R Z4903 u78 78),Z1288,Z1288⟩,⟨Z2138,Z5720,Z2138,Z2138⟩,⟨(R u57 Z2926 57),Z6851,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z725,(R (R (R Z4430 u32 32) u96 96) u106 106),Z725,Z725⟩,⟨Z1510,(R (R Z5235 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u46 Z2364 46),Z5839,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u128 Z3197 128),Z7044,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3546,Z7425,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),Z4620,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),Z5579,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,(R Z6340 u111 111),Z2667,Z2667⟩⟩,⟨⟨Z330,Z3786,(R Z7809 u111 111),Z330⟩,⟨Z1155,(R Z4842 u78 78),Z1155,Z1155⟩,⟨Z2022,(R (R Z5649 u32 32) u96 96),Z2022,Z2022⟩,⟨(R u53 Z2808 53),Z6731,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4080,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1337,(R (R Z4986 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2217,(R Z5751 u124 124),Z2217,Z2217⟩,⟨(R u121 Z2942 121),Z6896,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z762,(R (R Z4456 u32 32) u96 96),Z762,Z762⟩,⟨Z1553,(R Z5271 u106 106),Z1553,Z1553⟩,⟨Z2411,Z5970,Z2411,Z2411⟩,⟨(R u128 Z3304 128),Z7108,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3613,Z7466,(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),Z4676,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1888 53),(R (R Z5601 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2717 u124 124),Z6430,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3837,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1181,(R Z4858 u78 78),Z1181,Z1181⟩,⟨Z2055,(R (R Z5669 u106 106) u124 124),Z2055,Z2055⟩,⟨(R u117 Z2846 117),Z6754,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u77 Z637 77),Z4114,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u91 Z1389 91),(R Z5015 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2254,(R Z5775 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2979 121),Z6935,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4482,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R (R Z5345 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z6046,Z2459,Z2459⟩,⟨Z3359,Z7135,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R Z7199 u111 111),(R u1 Z18 1)⟩,⟨Z914,Z4550,Z914,Z914⟩,⟨(R Z1763 u106 106),(R (R Z5509 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2576,Z6138,Z2576,Z2576⟩⟩,⟨⟨Z228,Z3696,Z7647,Z228⟩,⟨Z1105,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1105,Z1105⟩,⟨Z1951,(R (R Z5621 u32 32) u96 96),Z1951,Z1951⟩,⟨(R u117 Z2747 117),Z6577,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z440,Z3883,Z440,Z440⟩,⟨Z1235,(R Z4882 u78 78),Z1235,Z1235⟩,⟨Z2081,(R Z5705 u124 124),Z2081,Z2081⟩,⟨(R u128 Z2902 128),Z6823,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u46 Z671 46),(R (R Z4371 u32 32) u96 96),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1474,(R (R Z5120 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u46 Z2352 46),Z5807,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3076,Z7002,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3501,Z7263,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),Z4592,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,Z5530,Z1815,Z1815⟩,⟨Z2634,Z6226,Z2634,Z2634⟩⟩,⟨⟨Z295,Z3745,Z7749,Z295⟩,⟨Z1126,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1126,Z1126⟩,⟨Z1984,(R (R Z5637 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u117 Z2780 117),Z6682,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z526,(R (R Z4040 u78 78) u124 124),Z526,Z526⟩,⟨Z1302,Z4938,Z1302,Z1302⟩,⟨Z2151,Z5724,Z2151,Z2151⟩,⟨(R u121 Z2930 121),(R Z6860 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z4434 u32 32) u96 96),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1520,(R (R Z5239 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u46 Z2368 46),Z5855,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R Z3232 u64 64),Z7071,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3563,Z7435,(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),Z4628,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2673,Z6358,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z335 4),Z3803,(R Z7820 u111 111),(R u4 Z335 4)⟩,⟨Z1162,(R (R Z4846 u78 78) u124 124),Z1162,Z1162⟩,⟨(R Z2027 u111 111),(R Z5653 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2818 53),Z6736,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4086,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1368 91),(R (R Z4990 u32 32) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2230,(R Z5756 u106 106),Z2230,Z2230⟩,⟨Z2946,Z6904,Z2946,Z2946⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4462 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1573,(R Z5289 u124 124),Z1573,Z1573⟩,⟨Z2415,Z5982,Z2415,Z2415⟩,⟨(R u128 (R Z3314 u96 96) 128),(R Z7115 u111 111),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3637,Z7474,(R u68 Z170 68)⟩,⟨(R u117 Z1065 117),Z4690,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),(R (R (R Z5605 u32 32) u96 96) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2724 53),Z6470,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3858,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1192,(R (R Z4862 u78 78) u106 106),Z1192,Z1192⟩,⟨Z2060,(R Z5677 u124 124),Z2060,Z2060⟩,⟨Z2859,(R Z6761 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u77 Z641 77),Z4127,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u91 Z1393 91),Z5025,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2267,(R (R Z5780 u106 106) u124 124),Z2267,Z2267⟩,⟨(R u57 Z3000 57),Z6940,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z859,Z4496,Z859,Z859⟩,⟨(R u65 Z1694 65),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u46 Z2469 46),Z6070,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3376,Z7143,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,Z7216,(R u65 Z23 65)⟩,⟨(R Z938 u27 27),(R Z4558 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1782,(R (R Z5513 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2585,Z6149,Z2585,Z2585⟩⟩,⟨⟨Z249,Z3716,Z7658,Z249⟩,⟨Z1113,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨Z1963,(R (R Z5625 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u117 Z2752 117),Z6610,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3987 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4890 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2089 57),(R Z5711 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2908,Z6834,Z2908,Z2908⟩⟩,⟨⟨Z711,Z4400,Z711,Z711⟩,⟨(R u77 Z1487 77),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u46 Z2356 46),(R Z5815 u124 124),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7024 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3528,(R Z7280 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),Z4600,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R Z5545 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2646,Z6306,Z2646,Z2646⟩⟩,⟨⟨Z304,Z3760,Z7776,Z304⟩,⟨Z1130,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1130,Z1130⟩,⟨Z2000,(R (R Z5641 u32 32) u96 96),Z2000,Z2000⟩,⟨(R u117 Z2784 117),Z6716,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4069 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1319,Z4977,Z1319,Z1319⟩,⟨Z2194,Z5731,Z2194,Z2194⟩,⟨(R u121 Z2934 121),Z6884,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z737,(R (R Z4442 u32 32) u96 96),Z737,Z737⟩,⟨Z1535,(R (R Z5243 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2403,(R Z5861 u124 124),Z2403,Z2403⟩,⟨Z3237,Z7076,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3585,Z7448,(R u4 Z157 4)⟩,⟨Z1023,(R Z4638 u124 124),Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R (R Z5593 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2684,Z6377,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z345 4),Z3826,(R Z7830 u111 111),(R u4 Z345 4)⟩,⟨Z1173,(R Z4850 u78 78),Z1173,Z1173⟩,⟨Z2032,Z5659,Z2032,Z2032⟩,⟨(R u53 Z2822 53),Z6740,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4096,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1374 91),Z5004,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2238 u111 111),(R Z5760 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2950 57),Z6908,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z793,(R (R Z4466 u32 32) u96 96),Z793,Z793⟩,⟨Z1593,Z5312,Z1593,Z1593⟩,⟨Z2419,Z6006,Z2419,Z2419⟩,⟨Z3331,Z7122,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3644,(R Z7486 u111 111),(R u68 Z174 68)⟩,⟨Z1076,(R Z4700 u124 124),Z1076,Z1076⟩,⟨(R u117 Z1911 117),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2729 53),Z6494,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z384,Z3862,Z384,Z384⟩,⟨Z1205,(R (R Z4867 u78 78) u106 106),Z1205,Z1205⟩,⟨Z2065,Z5683,Z2065,Z2065⟩,⟨(R Z2880 u64 64),Z6784,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),Z4175,(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5034,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5785 u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3011 57),(R Z6956 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z888,(R Z4514 u106 106),Z888,Z888⟩,⟨Z1712,(R Z5373 u106 106),Z1712,Z1712⟩,⟨Z2498,Z6082,Z2498,Z2498⟩,⟨Z3385,(R Z7155 u111 111),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R Z7164 u111 111),(R u1 Z9 1)⟩,⟨Z897,Z4526,Z897,Z897⟩,⟨Z1736,(R Z5394 u124 124),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6110,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3661,(R Z7575 u111 111),(R u65 Z207 65)⟩,⟨Z1096,Z4730,Z1096,Z1096⟩,⟨Z1924,(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),Z1924,Z1924⟩,⟨(R u117 Z2738 117),Z6526,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3875,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1221,(R (R Z4873 u78 78) u124 124),Z1221,Z1221⟩,⟨Z2072,Z5694,Z2072,Z2072⟩,⟨(R u128 Z2893 128),(R Z6790 u111 111),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z664,(R (R Z4204 u32 32) u96 96),Z664,Z664⟩,⟨Z1447,(R (R Z5075 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2295,(R Z5793 u124 124),Z2295,Z2295⟩,⟨(R u121 Z3039 121),Z6976,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R Z7245 u111 111),(R u65 Z29 65)⟩,⟨(R u91 Z952 91),(R Z4576 u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1797,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1797,Z1797⟩,⟨Z2607,Z6186,Z2607,Z2607⟩⟩,⟨⟨Z270,Z3727,(R Z7702 u111 111),Z270⟩,⟨Z1119,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1119,Z1119⟩,⟨Z1973,(R (R Z5630 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u53 Z2757 53),(R Z6642 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z493,(R Z4006 u78 78),Z493,Z493⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4898 u78 78) u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2126 121),Z5717,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),(R Z6845 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z722,(R (R Z4426 u32 32) u96 96),Z722,Z722⟩,⟨Z1507,Z5200,Z1507,Z1507⟩,⟨(R u46 Z2361 46),Z5830,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3158,Z7040,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3539,Z7402,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),Z4613,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),Z5562,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2663,Z6326,Z2663,Z2663⟩⟩,⟨⟨Z327,Z3780,Z7801,Z327⟩,⟨Z1146,(R (R Z4839 u78 78) u106 106),Z1146,Z1146⟩,⟨Z2010,(R (R Z5646 u32 32) u96 96),Z2010,Z2010⟩,⟨(R u117 Z2789 117),Z6725,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4076,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1330,(R (R Z4983 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2212,Z5745,Z2212,Z2212⟩,⟨(R u121 Z2939 121),Z6892,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z748,(R (R Z4452 u32 32) u96 96),Z748,Z748⟩,⟨(R (R Z1550 u78 78) u96 96),Z5259,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2408,Z5954,Z2408,Z2408⟩,⟨(R u128 Z3292 128),Z7087,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3594,Z7459,(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),Z4670,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1874 53),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2714 u124 124),Z6418,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3832,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1178,(R Z4855 u78 78),Z1178,Z1178⟩,⟨Z2044,(R Z5665 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2843 117),Z6746,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4108,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1385 91),Z5011,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2243,(R Z5767 u106 106),Z2243,Z2243⟩,⟨(R u57 Z2955 57),Z6932,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z809 u96 96),(R Z4476 u106 106),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u91 Z1598 91),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u46 Z2455 46),Z6032,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3353,Z7131,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,Z7192,(R u1 Z14 1)⟩,⟨Z908,Z4538,Z908,Z908⟩,⟨(R Z1760 u106 106),(R Z5409 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6126,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3689,(R Z7602 u111 111),(R u65 Z214 65)⟩,⟨Z1101,(R (R Z4748 u78 78) u124 124),Z1101,Z1101⟩,⟨(R u46 Z1939 46),(R (R Z5618 u32 32) u96 96),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2742 117),(R Z6557 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3880,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u96 96),(R Z4879 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2078,Z5700,Z2078,Z2078⟩,⟨Z2898,Z6819,Z2898,Z2898⟩⟩,⟨⟨(R u46 Z668 46),Z4310,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R Z1471 u13 13),(R (R (R Z5117 u32 32) u96 96) u106 106),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u46 Z2349 46),Z5801,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3073 u64 64),(R Z6989 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,Z7259,(R u65 Z33 65)⟩,⟨(R u91 Z961 91),(R Z4586 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1808,(R Z5522 u106 106),Z1808,Z1808⟩,⟨Z2611,Z6210,Z2611,Z2611⟩⟩,⟨⟨(R Z280 u78 78),Z3738,(R Z7738 u111 111),(R Z280 u78 78)⟩,⟨Z1123,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1123,Z1123⟩,⟨Z1977,(R (R Z5634 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u53 Z2761 53),Z6666,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4018 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1290,(R (R Z4908 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u46 Z2143 46),Z5721,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z2927 57),(R Z6853 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z728 u13 13),(R (R (R Z4431 u32 32) u96 96) u106 106),(R Z728 u13 13),(R Z728 u13 13)⟩,⟨Z1517,(R (R Z5236 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u46 Z2365 46),Z5843,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u128 Z3199 128),(R Z7050 u111 111),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3547,Z7428,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),Z4622,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z5582,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2668,Z6342,Z2668,Z2668⟩⟩,⟨⟨Z332,Z3787,Z7810,Z332⟩,⟨Z1158,(R Z4843 u78 78),Z1158,Z1158⟩,⟨(R Z2024 u111 111),(R (R (R Z5650 u32 32) u96 96) u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2809 53),Z6733,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4082 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1338,(R (R Z4987 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2219,Z5752,Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R Z6898 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4458 u32 32) u96 96) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1567,(R Z5273 u106 106),Z1567,Z1567⟩,⟨Z2412,Z5974,Z2412,Z2412⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7109,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3620,Z7468,(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),Z4680,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1891 53),(R (R Z5602 u32 32) u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2718 u124 124),Z6442,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3839,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1182,(R (R Z4859 u78 78) u106 106),Z1182,Z1182⟩,⟨Z2056,(R Z5670 u106 106),Z2056,Z2056⟩,⟨(R u117 Z2847 117),Z6755,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u77 Z638 77),Z4116,(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R u91 Z1390 91),(R Z5019 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2256,(R (R Z5776 u106 106) u124 124),Z2256,Z2256⟩,⟨(R u121 Z2981 121),Z6936,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4486,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),(R (R Z5346 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z6050,Z2463,Z2463⟩,⟨Z3372,Z7139,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3428,Z7200,(R u65 Z20 65)⟩,⟨Z915,Z4552,Z915,Z915⟩,⟨(R Z1764 u106 106),(R (R Z5510 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2581,Z6142,Z2581,Z2581⟩⟩,⟨⟨Z242,Z3707,(R Z7649 u111 111),Z242⟩,⟨Z1107,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1107,Z1107⟩,⟨Z1954,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1954,Z1954⟩,⟨(R u117 Z2748 117),(R Z6589 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,⟨(R u57 Z1242 57),(R Z4885 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2082,Z5707,Z2082,Z2082⟩,⟨(R u128 Z2903 128),(R Z6826 u111 111),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u46 Z672 46),(R (R Z4372 u32 32) u96 96),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u77 Z1476 77),(R (R Z5121 u32 32) u96 96),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u46 Z2353 46),(R Z5808 u124 124),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7003,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3503,Z7266,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),Z4594,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1816,(R Z5532 u106 106),Z1816,Z1816⟩,⟨Z2635,Z6294,Z2635,Z2635⟩⟩,⟨⟨Z301,Z3746,Z7754,Z301⟩,⟨Z1127,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1127,Z1127⟩,⟨Z1986,(R (R Z5638 u32 32) u96 96),Z1986,Z1986⟩,⟨(R u117 Z2781 117),(R Z6702 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4046 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1304,(R (R Z4939 u32 32) u96 96),Z1304,Z1304⟩,⟨(R u46 Z2154 46),Z5725,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2931 121),Z6869,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u77 Z733 77),(R (R Z4435 u32 32) u96 96),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R Z1521 u32 32),(R (R Z5240 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u46 Z2370 46),Z5856,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨(R Z3233 u64 64),Z7072,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3570,(R Z7441 u111 111),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),Z4630,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2677,Z6362,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z339 4),Z3806,Z7821,(R u4 Z339 4)⟩,⟨Z1163,(R Z4847 u78 78),Z1163,Z1163⟩,⟨(R Z2028 u111 111),Z5655,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2819 53),Z6737,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4088,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1370 91),(R Z4992 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2235,(R Z5757 u106 106),Z2235,Z2235⟩,⟨(R u57 Z2947 57),Z6905,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4463 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u91 Z1590 91),Z5290,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2416,Z5986,Z2416,Z2416⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),Z7118,(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3639,(R Z7476 u111 111),(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),Z4692,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),(R (R Z5606 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2725 53),Z6474,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3859,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1195,(R (R Z4863 u78 78) u106 106),Z1195,Z1195⟩,⟨Z2061,Z5678,Z2061,Z2061⟩,⟨Z2871,Z6781,Z2871,Z2871⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4138 u32 32) u96 96),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1394,Z5027,Z1394,Z1394⟩,⟨Z2268,(R Z5781 u106 106),Z2268,Z2268⟩,⟨(R u57 Z3001 57),Z6941,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z864,(R Z4504 u124 124),Z864,Z864⟩,⟨(R u65 Z1698 65),(R (R Z5350 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z6074,Z2472,Z2472⟩,⟨Z3378,Z7146,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3470,(R Z7224 u111 111),(R u65 Z24 65)⟩,⟨(R Z941 u27 27),(R Z4564 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1787,(R (R Z5514 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2600,Z6150,Z2600,Z2600⟩⟩,⟨⟨Z250,Z3718,Z7661,Z250⟩,⟨Z1114,(R (R Z4789 u78 78) u106 106),Z1114,Z1114⟩,⟨Z1966,(R (R Z5626 u32 32) u96 96),Z1966,Z1966⟩,⟨Z2753,(R Z6618 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1268 121),(R (R Z4891 u78 78) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R Z5713 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),(R Z6836 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z712,Z4408,Z712,Z712⟩,⟨Z1495,(R (R Z5125 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u46 Z2357 46),Z5819,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7025,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3530,(R Z7284 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),Z4602,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),(R Z5549 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,Z6310,Z2649,Z2649⟩⟩,⟨⟨Z306,Z3763,(R Z7779 u111 111),Z306⟩,⟨Z1132,(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124),Z1132,Z1132⟩,⟨Z2001,(R (R Z5642 u32 32) u96 96),Z2001,Z2001⟩,⟨(R u117 Z2785 117),Z6719,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4070 u32 32) u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1325,(R (R Z4979 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2196,Z5737,Z2196,Z2196⟩,⟨(R u121 Z2935 121),Z6886,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z739,(R (R Z4444 u32 32) u96 96),Z739,Z739⟩,⟨Z1544,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1544,Z1544⟩,⟨Z2404,Z5864,Z2404,Z2404⟩,⟨(R u128 Z3242 128),Z7077,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3586,(R Z7450 u111 111),(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),(R Z4640 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),(R (R Z5594 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2693,Z6378,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z346 4),Z3827,(R Z7834 u111 111),(R u4 Z346 4)⟩,⟨Z1174,(R Z4851 u78 78),Z1174,Z1174⟩,⟨Z2033,(R Z5660 u124 124),Z2033,Z2033⟩,⟨(R u117 Z2833 117),Z6741,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4098,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1375 91),Z5005,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2239,(R Z5761 u106 106),Z2239,Z2239⟩,⟨(R u57 Z2951 57),Z6911,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4467 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1594,(R (R Z5327 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2420,Z6010,Z2420,Z2420⟩,⟨Z3337,Z7123,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z175,Z3645,(R Z7536 u111 111),Z175⟩,⟨Z1077,Z4704,Z1077,Z1077⟩,⟨(R u117 Z1913 117),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),Z6502,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,⟨(R Z1206 u32 32),(R Z4868 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2066,Z5685,Z2066,Z2066⟩,⟨(R Z2881 u64 64),Z6785,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),Z4186,(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R Z1418 u27 27),Z5035,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z5786 u106 106) u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3013 57),Z6964,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z890,Z4518,Z890,Z890⟩,⟨Z1726,(R Z5376 u106 106),Z1726,Z1726⟩,⟨(R u128 Z2499 128),(R Z6089 u111 111),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3386,Z7156,Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32800 ok32800)
