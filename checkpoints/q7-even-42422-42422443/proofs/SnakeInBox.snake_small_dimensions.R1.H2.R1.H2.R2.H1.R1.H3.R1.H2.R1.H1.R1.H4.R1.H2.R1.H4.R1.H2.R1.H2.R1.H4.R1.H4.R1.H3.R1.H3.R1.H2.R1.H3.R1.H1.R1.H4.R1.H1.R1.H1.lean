import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s38337 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 91269531746326) (lf 90117)) (node (lf 819747502366670982) (lf 1080962875541815348) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 98530627489893313900199942) (lf 1035947767908483118) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 1022439170599796748) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1646745) (lf 3211569) (lf 8560036937906308562980) (lf 1646745)) (node (lf 26941189349415) (lf 125353251864654) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724033677) (lf 9297996782744185028662) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941675) (lf 124805710315558) (lf 1941675) (lf 1941675))) (node (node (lf 10403111059) (lf 3473761) (lf 120958627840056) (lf 10403111059)) (node (lf 828761849185206420) (lf 1117019160351539302) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110882003) (lf 9298140900131284402234) (lf 122610110882003) (lf 122610110882003)) (node (lf 8892402629997261095088) (lf 15235514460) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14832328845) (lf 810742499852582956) (lf 14832328845) (lf 14832328845)) (node (lf 94905178115550791936065562) (lf 125355869110316) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980353243) (lf 125358956118106) (lf 16980353243) (lf 16980353243)) (node (lf 16577781943) (lf 9529720846) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204359) (lf 3211535) (lf 127553416003606) (lf 1204359)) (node (lf 11342766245) (lf 981884783385329718) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 8855256909476329340980) (lf 7047028807) (lf 7047028807)) (node (lf 66527500754985) (lf 1022435872601735188) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476787339) (lf 3359035) (lf 7674728330355460833316) (lf 11476787339)) (node (lf 26941189365777) (lf 14630838362) (lf 26941189365777) (lf 26941189365777)) (node (lf 43435743043599) (lf 119858981978166) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501029) (lf 11811971120) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256777027746147745798) (lf 3359083) (lf 1044957166320730172) (lf 10256777027746147745798)) (node (lf 101717107957927) (lf 837764092583591980) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 117661435084876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023669) (lf 738667307118886924) (lf 2023669) (lf 2023669))) (node (node (lf 14966841487) (lf 1035922481355735084) (lf 14966841487) (lf 14966841487)) (node (lf 69823216705583) (lf 9298239971626505338924) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587355) (lf 138554572243056) (lf 17114587355) (lf 17114587355)) (node (lf 136905641107641) (lf 8117459183229922230286) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1220741) (lf 3326231) (lf 11006148640) (lf 1220741)) (node (lf 11611234467) (lf 12483354682) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 119858847760436) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915977) (lf 1044959918455324698) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961448974183116652550) (lf 3260741) (lf 11140562982) (lf 9961448974183116652550)) (node (lf 1080961228892078224) (lf 16912523388) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553901283135817486237712) (lf 9298194941127789690934) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 127558583386172) (lf 1957999) (lf 1957999))) (node (node (lf 5972893717) (lf 3252619) (lf 127556503011396) (lf 5972893717)) (node (lf 9076653869361651826838) (lf 9371756731943835041836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117012018962432152) (lf 15435874382) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2007157) (lf 96766418878476) (lf 2007157) (lf 2007157))) (node (node (lf 12013854883) (lf 1089582) (lf 12013854883) (lf 12013854883)) (node (lf 1507504) (lf 918836583665713198) (lf 1507504) (lf 1507504)) (node (lf 1585318751787155488) (lf 9372081014206750490710) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 2056379) (lf 9932374036) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598041) (lf 3260709) (lf 999906875724562464) (lf 598041)) (node (lf 59927477723173) (lf 13691297868) (lf 59927477723173) (lf 59927477723173)) (node (lf 42336231399437) (lf 9150611980239078457396) (lf 42336231399437) (lf 42336231399437)) (node (lf 893027) (lf 127558583386144) (lf 893027) (lf 893027))) (node (node (lf 14026940559) (lf 3244369) (lf 104465416306736) (lf 14026940559)) (node (lf 33538930286629) (lf 1117012563415990362) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 1135009369000886330) (lf 14698569923) (lf 14698569923)) (node (lf 62129722695729) (lf 1022435876628267088) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269907) (lf 3359103) (lf 8560280160873489334360) (lf 1269907)) (node (lf 12416639145) (lf 9371783753541599313964) (lf 12416639145) (lf 12416639145)) (node (lf 122610379350227) (lf 1135032458745249870) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121147479) (lf 8559955861018387841038) (lf 8121147479) (lf 8121147479))) (node (node (lf 125905692598437) (lf 837768495663366196) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 138546787237934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 9372081023002843512934) (lf 134705812644005) (lf 134705812644005)) (node (lf 14093884496544902529086) (lf 108861583835156) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 101165136543766) (lf 155659)) (node (lf 1035927981061849222) (lf 1135006071070359604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118210990497987) (lf 1135032458745249838) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805189808295) (lf 16845471756) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1006739467) (lf 3375413) (lf 8560081973902582349860) (lf 1006739467)) (node (lf 34637904994319) (lf 136347495546887) (lf 34637904994319) (lf 34637904994319)) (node (lf 130305886822541) (lf 8412634131997808754742) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 936839988602601510) (lf 1958059) (lf 1958059))) (node (node (lf 14161240211) (lf 3391845) (lf 936853181466918972) (lf 14161240211)) (node (lf 1098977826827436180) (lf 1144040758115811430) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653084887) (lf 9298239979323086733370) (lf 135804653084887) (lf 135804653084887)) (node (lf 974965) (lf 15571116136) (lf 974965) (lf 974965))) (node (node (lf 14765211796) (lf 918828890909671468) (lf 14765211796) (lf 14765211796)) (node (lf 1126004372998013082) (lf 138550008840236) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376087639) (lf 138553095848026) (lf 6376087639) (lf 6376087639)) (node (lf 66528306077753) (lf 90169483231246) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1335435) (lf 3326223) (lf 91269800181786) (lf 1335435)) (node (lf 11879653541) (lf 1035927978913873974) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 7896044232040197341236) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738633) (lf 16845537300) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42334217674763) (lf 3506491) (lf 114360215797796) (lf 42334217674763)) (node (lf 62125695672361) (lf 15301927012) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364644900102929465358) (lf 138550679928886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389500973) (lf 124806918275128) (lf 8389500973) (lf 8389500973))) (node (node (lf 14429659287) (lf 3539307) (lf 108864402407486) (lf 14429659287)) (node (lf 101717107859607) (lf 1135001672419229740) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 131955086458956) (lf 5973401673) (lf 5973401673)) (node (lf 2007219) (lf 9395503116) (lf 2007219) (lf 2007219))) (node (node (lf 122058542629006) (lf 1135001673023848492) (lf 122058542629006) (lf 122058542629006)) (node (lf 17114325179) (lf 837768490630152238) (lf 17114325179) (lf 17114325179)) (node (lf 6376104017) (lf 139654889193596) (lf 6376104017) (lf 6376104017)) (node (lf 1121531563521802424) (lf 118756785979406) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 122887) (lf 3277083) (lf 11140382752) (lf 122887)) (node (lf 12550758539) (lf 1026922978682372154) (lf 12550758539) (lf 12550758539)) (node (lf 5167996939) (lf 136351522422836) (lf 5167996939) (lf 5167996939)) (node (lf 132506789388457) (lf 124805710135328) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1140973581) (lf 3227975) (lf 107763280150566) (lf 1140973581)) (node (lf 3959873587) (lf 17046741118) (lf 3959873587) (lf 3959873587)) (node (lf 114912656949392) (lf 9372062982216054931510) (lf 114912656949392) (lf 114912656949392)) (node (lf 7584210991) (lf 936853182742134846) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268893333) (lf 3449251) (lf 8191345269503022563398) (lf 10268893333)) (node (lf 66524279136309) (lf 100067101294636) (lf 66524279136309) (lf 66524279136309)) (node (lf 52233044189267) (lf 17046683726) (lf 52233044189267) (lf 52233044189267)) (node (lf 8389566565) (lf 855760899175579660) (lf 8389566565) (lf 8389566565))) (node (node (lf 29140078370853) (lf 125353251864622) (lf 29140078370853) (lf 29140078370853)) (node (lf 5570650179) (lf 1135009369000722478) (lf 5570650179) (lf 5570650179)) (node (lf 811043) (lf 9371972930014716657754) (lf 811043) (lf 811043)) (node (lf 14020088513050675347548) (lf 7010510426915794632724) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1187975) (lf 3260711) (lf 13959299104) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 1026932871938015239) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 9150620987438333214772) (lf 59928820162573) (lf 59928820162573)) (node (lf 909411) (lf 1022408385884373028) (lf 909411) (lf 909411))) (node (node (lf 1204243) (lf 3473751) (lf 114361021104176) (lf 1204243)) (node (lf 64324987297813) (lf 1035953267547095140) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232775721031) (lf 126456320278586) (lf 52232775721031) (lf 52232775721031)) (node (lf 111225344864161882050265136) (lf 1044959922079203408) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12550627475) (lf 3473791) (lf 122060555403356) (lf 12550627475)) (node (lf 12416622761) (lf 8486421102795223040044) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675210) (lf 1135039055815114830) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523800631) (lf 7674521152677973508110) (lf 8523800631) (lf 8523800631))) (node (node (lf 8412526037914533249156) (lf 12080021509) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311491) (lf 15301640238) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 1022399588180606988) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 1148555360443678942) (lf 8560289130689348747284) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 548883) (lf 3326217) (lf 8117450180428713984022) (lf 548883)) (node (lf 3825541159) (lf 837769595309211702) (lf 3825541159) (lf 3825541159)) (node (lf 1035937878814244998) (lf 1135043453861691438) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076843046387410583718) (lf 15234875406) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812062219) (lf 3424567) (lf 101166076067876) (lf 1812062219)) (node (lf 61027123585063) (lf 139646903238734) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707800064226900869260) (lf 9298077847537477845046) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056363) (lf 11141079078) (lf 2056363) (lf 2056363))) (node (node (lf 10182836929063844724740) (lf 3359079) (lf 1044942872669356092) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 1144046255808168048) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631447) (lf 9372080998813587701818) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007735) (lf 8190993956846249820172) (lf 1007735) (lf 1007735))) (node (node (lf 12819062935) (lf 11543085061) (lf 12819062935) (lf 12819062935)) (node (lf 68723570860085) (lf 9371909854331165917228) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523604055) (lf 136354743648356) (lf 8523604055) (lf 8523604055)) (node (lf 13872496543863466164280) (lf 7674638246268285353998) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597603) (lf 3277077) (lf 104463939911706) (lf 1597603)) (node (lf 15637815465) (lf 1116992772206690358) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 9371783757939645825076) (lf 14027399367) (lf 14027399367)) (node (lf 108807456308923179341512744) (lf 1022435872735952918) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11610988683) (lf 3309885) (lf 120957285662756) (lf 11610988683)) (node (lf 11216124826914660876304) (lf 16107044869) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5436465229) (lf 8855401025763917086774) (lf 5436465229) (lf 5436465229)) (node (lf 16175177933) (lf 12348842040) (lf 16175177933) (lf 16175177933))) (node (node (lf 7896026202252887867526) (lf 3441009) (lf 120959030493246) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 7527082324569524437036) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 8855401037858544992332) (lf 8120901705) (lf 8120901705)) (node (lf 2023603) (lf 90169349013516) (lf 2023603) (lf 2023603))) (node (node (lf 1335331) (lf 98965106622510) (lf 1335331) (lf 1335331)) (node (lf 12819325111) (lf 1080962874132037678) (lf 12819325111) (lf 12819325111)) (node (lf 6376005665) (lf 9298140915524447191126) (lf 6376005665) (lf 6376005665)) (node (lf 2056315) (lf 127552879132686) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1171591) (lf 3277089) (lf 12348489760) (lf 1171591)) (node (lf 26941055131661) (lf 1080966174210916410) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 8486466143189543338036) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803241) (lf 124807723647008) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214731789) (lf 3457357) (lf 120957419880486) (lf 2214731789)) (node (lf 12148170899) (lf 1035945571099918422) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823225868432) (lf 8412634134196832010298) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523735119) (lf 15235317828) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877013) (lf 3219847) (lf 8191327260602071187536) (lf 14563877013)) (node (lf 11511308765289750364200) (lf 7527109346167288709164) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 51133398212635) (lf 1080981565829988430) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114405) (lf 108861046964236) (lf 16712114405) (lf 16712114405))) (node (node (lf 88255274378863047984037892) (lf 131950455947310) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 1080976068271767598) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 9298194966416557129828) (lf 1859747) (lf 1859747)) (node (lf 114852565098911132447113276) (lf 8191183112428646236180) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1187973) (lf 3457325) (lf 14764703776) (lf 1187973)) (node (lf 130304007577765) (lf 1117004866834595916) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 9372026952319524274228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811083) (lf 936838889090973732) (lf 811083) (lf 811083))) (node (node (lf 5570207763) (lf 3391835) (lf 122057602613296) (lf 5570207763)) (node (lf 93091568025196665124454420) (lf 1117018060839911524) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65427317907527) (lf 139650460008506) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507192074417) (lf 1022438076188426328) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14698373275) (lf 100064618266629) (lf 14698373275) (lf 14698373275)) (node (lf 16711622825) (lf 963864884029276204) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956382669815962) (lf 1144052852273938510) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114800375) (lf 738668406630514702) (lf 17114800375) (lf 17114800375))) (node (node (lf 30239724199971) (lf 963869285229969460) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026930679425286276) (lf 16912449582) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 1022408384273760268) (lf 1892455) (lf 1892455)) (node (lf 9408965512754617893054) (lf 828744798566613014) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 118757322850326) (lf 1204357)) (node (lf 7046766629) (lf 12214919222) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 819754093462863924) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 1022407285298987028) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 3211577) (lf 999889283538452516) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 14362402902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523139599) (lf 1080963973643878454) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194661) (lf 936845486160740400) (lf 7584194661) (lf 7584194661))) (node (node (lf 810731505810817156) (lf 3539303) (lf 990910671452045372) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 1144052852743716988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1026932871938031692) (lf 135804116066455) (lf 135804116066455)) (node (lf 811091) (lf 8191020978444014092300) (lf 811091) (lf 811091))) (node (node (lf 14966841499) (lf 981879285692973100) (lf 14966841499) (lf 14966841499)) (node (lf 1423205656064065580) (lf 9371927868729675431980) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 69825364451407) (lf 136354877866086) (lf 69825364451407) (lf 69825364451407)) (node (lf 136905775456441) (lf 1044913185855340558) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 172037) (lf 3211543) (lf 120956614574106) (lf 172037)) (node (lf 3959791659) (lf 1144014369836744758) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 981883680853704756) (lf 14564270277) (lf 14564270277)) (node (lf 136904835916005) (lf 124804904779802) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13758734477) (lf 3391811) (lf 101166210285606) (lf 13758734477)) (node (lf 16174686381) (lf 16644087928) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434513) (lf 8855419040162426601526) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676909) (lf 124807723647036) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410071) (lf 3359091) (lf 114362363281476) (lf 3825410071)) (node (lf 7010591510958326464662) (lf 8043591158634331406380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043033) (lf 9372026965513663807564) (lf 136903762043033) (lf 136903762043033)) (node (lf 1859795) (lf 91268860657676) (lf 1859795) (lf 1859795))) (node (node (lf 11208532131) (lf 102263641554990) (lf 11208532131) (lf 11208532131)) (node (lf 12752191664) (lf 12214255662) (lf 12752191664) (lf 12752191664)) (node (lf 5973352481) (lf 9298239994716249522262) (lf 5973352481) (lf 5973352481)) (node (lf 1007675) (lf 82473304375316) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598023) (lf 3522851) (lf 12751192096) (lf 598023)) (node (lf 26941055082509) (lf 1135009369739460666) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 9298140896832749518900) (lf 14698504331) (lf 14698504331)) (node (lf 9150634525732254580904) (lf 124809334456352) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5436088337) (lf 3457359) (lf 7231952435987167510576) (lf 5436088337)) (node (lf 12550824099) (lf 1026940570734198874) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 981886979388588090) (lf 6107586579) (lf 6107586579)) (node (lf 17114734831) (lf 1044959921408114758) (lf 17114734831) (lf 17114734831))) (node (node (lf 50031738707987) (lf 3441021) (lf 120960238452816) (lf 50031738707987)) (node (lf 11511308765289616048152) (lf 8043618180232095678508) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825608357357961242) (lf 1080983764853276750) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443547829) (lf 8191345237617185357836) (lf 16443547829) (lf 16443547829))) (node (node (lf 99517413499043) (lf 138547525812270) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 125351037091886) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 9372081021903331885156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 139105000063196) (lf 104463537258516) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1253521) (lf 3440943) (lf 747687702123823140) (lf 1253521)) (node (lf 8707655931444491223180) (lf 1089614) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 837769591484006454) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 1044959919126413348) (lf 1958125) (lf 1958125))) (node (node (lf 10134659219) (lf 3539291) (lf 107764488110136) (lf 10134659219)) (node (lf 101716973625493) (lf 1144039658604183652) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 9298122885732774887482) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057660081) (lf 15235481688) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698111115) (lf 136348502523909) (lf 14698111115) (lf 14698111115)) (node (lf 34638710399003) (lf 1116987273641574444) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725718605901) (lf 131955757547606) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114783975) (lf 882783596853854222) (lf 17114783975) (lf 17114783975))) (node (node (lf 88859811084653856798556166) (lf 1026919677798285319) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 1035945568885194798) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273252903) (lf 1022421578413490188) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260675) (lf 7674584207470803320854) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 96767089967126) (lf 155653)) (node (lf 1035920284480454790) (lf 1080962875676033076) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217785703672605851654) (lf 1080983764853276718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 1130525561656688652) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1646761) (lf 3244337) (lf 91270471270436) (lf 1646761)) (node (lf 26941189349391) (lf 126452897726542) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301325) (lf 9371783759039157452854) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958115) (lf 1130507971215212582) (lf 1958115) (lf 1958115))) (node (node (lf 12013723795) (lf 3490145) (lf 122058139484216) (lf 12013723795)) (node (lf 1098979476296319140) (lf 1117019160485757030) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441748167) (lf 9371927876426256826426) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919390896) (lf 16846127196) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14832279693) (lf 819749699107340332) (lf 14832279693) (lf 14832279693)) (node (lf 94905178124557991190806554) (lf 126455380754476) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353229) (lf 126458467762266) (lf 16980353229) (lf 16980353229)) (node (lf 16577650871) (lf 6125057700878335901710) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335431) (lf 3244303) (lf 999883785980084250) (lf 1335431)) (node (lf 11879653543) (lf 1026920779524898870) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 9297978767246163886132) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642341) (lf 1130525562193559572) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624270987) (lf 3391803) (lf 8117450188125295378468) (lf 13624270987)) (node (lf 62125695688749) (lf 15301640197) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232104501263) (lf 125356540198966) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693645) (lf 15235153968) (lf 7315693645) (lf 7315693645))) (node (node (lf 84023517546404981246148614) (lf 3391851) (lf 14898937916) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 918828887084220460) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 119860458373196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056437) (lf 792710503452639244) (lf 2056437) (lf 2056437))) (node (node (lf 104463940632718) (lf 1080958477495304236) (lf 104463940632718) (lf 104463940632718)) (node (lf 69823216672815) (lf 9372026947921477763116) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587351) (lf 139654083887216) (lf 17114587351) (lf 17114587351)) (node (lf 136904835801273) (lf 108861181181966) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1351813) (lf 3162395) (lf 936839987327189024) (lf 1351813)) (node (lf 12550774955) (lf 963872583899070522) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 125356405981236) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 15234973722) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593089371192508422) (lf 3342661) (lf 7231979452087373643814) (lf 9961593089371192508422)) (node (lf 1466419) (lf 16912449543) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 9371981917422762115126) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211047) (lf 811068) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825475609) (lf 3375481) (lf 8117504250012521594950) (lf 3825475609)) (node (lf 9076653868811560468630) (lf 6863008545114027376684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117012018962432152) (lf 16107044942) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389599349) (lf 7231952416195958210572) (lf 8389599349) (lf 8389599349))) (node (node (lf 8338730055520019054755) (lf 117656670355502) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 12482723886) (lf 1597507) (lf 1597507)) (node (lf 827491) (lf 8486529214475047567450) (lf 827491) (lf 827491)) (node (lf 2072701) (lf 7231862348601457147924) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598057) (lf 3309861) (lf 13153894432) (lf 598057)) (node (lf 90673421238059478307651620) (lf 13690830855) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132458688525) (lf 9298185932829023305780) (lf 51132458688525) (lf 51132458688525)) (node (lf 1007725) (lf 811040) (lf 1007725) (lf 1007725))) (node (node (lf 11879456909) (lf 3260753) (lf 7674728336952530599984) (lf 11879456909)) (node (lf 33538930286613) (lf 1135026961791287386) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 117660227125306) (lf 14698569875) (lf 14698569875)) (node (lf 62129454063665) (lf 1022438075651555408) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269899) (lf 3383707) (lf 120960775323736) (lf 1269899)) (node (lf 12416639129) (lf 112161729380396) (lf 12416639129) (lf 12416639129)) (node (lf 122610379350219) (lf 1144039658134208590) (lf 122610379350219) (lf 122610379350219)) (node (lf 8121147447) (lf 81373390077966) (lf 8121147447) (lf 8121147447))) (node (node (lf 125906229502117) (lf 918833289090400308) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940559313576148996) (lf 139646433083438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474179749) (lf 9372081028500401651824) (lf 128108474179749) (lf 128108474179749)) (node (lf 14093884496544902398014) (lf 114359142055956) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 286731) (lf 3227913) (lf 10066821142) (lf 286731)) (node (lf 1384489) (lf 1135006071204577332) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 1080990361923141678) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394310) (lf 124804099473422) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812045835) (lf 3424565) (lf 96768029491236) (lf 1812045835)) (node (lf 25841409253391) (lf 136348502523982) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629901) (lf 8486421108292781178934) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859787) (lf 972868785621631014) (lf 1859787) (lf 1859787))) (node (node (lf 7748434236364146507923) (lf 3424613) (lf 12751192124) (lf 7748434236364146507923)) (node (lf 1098979476296204436) (lf 1144040758250029158) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610110881943) (lf 9372026955618059157562) (lf 122610110881943) (lf 122610110881943)) (node (lf 958563) (lf 16846225512) (lf 958563) (lf 958563))) (node (node (lf 14765211788) (lf 918828887084204039) (lf 14765211788) (lf 14765211788)) (node (lf 1126002723126591642) (lf 139649520484396) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6376087631) (lf 139652607492186) (lf 6376087631) (lf 6376087631)) (node (lf 66528305946681) (lf 7305658328797149446158) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1597579) (lf 3178773) (lf 96767358402586) (lf 1597579)) (node (lf 12416524453) (lf 1080963975053443126) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 8043618184630142189620) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738601) (lf 124804636344342) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9887652990688889487364) (lf 3522875) (lf 8117540260117842952228) (lf 9887652990688889487364)) (node (lf 62125695672337) (lf 15435874309) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364644899552838074382) (lf 139650191573046) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 936849884207251512) (lf 7315497005) (lf 7315497005))) (node (node (lf 12282159251) (lf 3285391) (lf 114361960628286) (lf 12282159251)) (node (lf 135802102669463) (lf 1144008871808188460) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901719) (lf 136353133035596) (lf 8120901719) (lf 8120901719)) (node (lf 2056439) (lf 6789140486433576091660) (lf 2056439) (lf 2056439))) (node (node (lf 122058542596238) (lf 1135001673158066220) (lf 122058542596238) (lf 122058542596238)) (node (lf 1564855) (lf 98961281417262) (lf 1564855) (lf 1564855)) (node (lf 6376103969) (lf 8486484176279750525014) (lf 6376103969) (lf 6376103969)) (node (lf 9187586568371679461560) (lf 8191345238716696985614) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 188423) (lf 3178785) (lf 936845484885409824) (lf 188423)) (node (lf 837764100167843978) (lf 1035930177802911802) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107553867) (lf 138550545711156) (lf 6107553867) (lf 6107553867)) (node (lf 136904835899593) (lf 124806381305888) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214731791) (lf 3260743) (lf 108862791794726) (lf 2214731791)) (node (lf 12282405043) (lf 17046683655) (lf 12282405043) (lf 12282405043)) (node (lf 1080978823225868432) (lf 9372080996614564446262) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523735143) (lf 16845881406) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 3473785) (lf 120959567364166) (lf 12416393367)) (node (lf 66524279136297) (lf 9150404810258172526636) (lf 66524279136297) (lf 66524279136297)) (node (lf 52233044189259) (lf 981902372551442510) (lf 52233044189259) (lf 52233044189259)) (node (lf 8389566517) (lf 9395732492) (lf 8389566517) (lf 8389566517))) (node (node (lf 55528894308389) (lf 126452763508782) (lf 55528894308389) (lf 55528894308389)) (node (lf 97322144410151951708749891) (lf 112155421147182) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876195) (lf 9372026973210245202010) (lf 1876195) (lf 1876195)) (node (lf 14020088513050675347516) (lf 91269397528596) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1253511) (lf 3309863) (lf 14496235552) (lf 1253511)) (node (lf 97318390292645) (lf 1035940073407561804) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458639373) (lf 9298194940028278063156) (lf 51132458639373) (lf 51132458639373)) (node (lf 1007727) (lf 1022418281489170468) (lf 1007727) (lf 1007727))) (node (node (lf 1543675923) (lf 3490135) (lf 118759067680816) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 1035953267681312868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775720983) (lf 131953878499386) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510795824) (lf 13959454800) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698111123) (lf 3506559) (lf 127558113624156) (lf 14698111123)) (node (lf 12416622745) (lf 8855355984270085161004) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 1144046255204073550) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986798679) (lf 82472901722126) (lf 7986798679) (lf 7986798679))) (node (node (lf 8412526040113556504708) (lf 12080685108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 15435874350) (lf 125907840344261) (lf 125907840344261)) (node (lf 8707908163813707907236) (lf 1022401787203895308) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 1148555360443678910) (lf 122055723565076) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 548899) (lf 3178765) (lf 107762206408726) (lf 548899)) (node (lf 7046766631) (lf 918834388467810358) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 1144050653250650158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 16845488142) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2885804043) (lf 3473719) (lf 855774093315112996) (lf 2885804043)) (node (lf 91276186993368266130636814) (lf 139647037456462) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 12214452278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1663147) (lf 16845684774) (lf 1663147) (lf 1663147))) (node (node (lf 1243022086067363844) (lf 3408231) (lf 13153894460) (lf 1243022086067363844)) (node (lf 34638441930775) (lf 1135043454465704056) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 13690847308) (lf 118211661586583) (lf 118211661586583)) (node (lf 974947) (lf 78074720927756) (lf 974947) (lf 974947))) (node (node (lf 14966546583) (lf 11543814188) (lf 14966546583) (lf 14966546583)) (node (lf 68723570860077) (lf 8486484153190006341676) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523604047) (lf 138553766936676) (lf 8523604047) (lf 8523604047)) (node (lf 13872496543863466033208) (lf 96766553096206) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 108861986488346) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 1135007170581987382) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 918833285265195060) (lf 14564270279) (lf 14564270279)) (node (lf 108807751456828358694338600) (lf 1022438071759241238) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13758472331) (lf 3350935) (lf 122056797306916) (lf 13758472331)) (node (lf 11879686313) (lf 16107217008) (lf 11879686313) (lf 11879686313)) (node (lf 62127843434573) (lf 9298122883533751631926) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177901) (lf 15235219512) (lf 16175177901) (lf 16175177901))) (node (node (lf 1253401) (lf 3457393) (lf 122058542137406) (lf 1253401)) (node (lf 135802505322663) (lf 810742496161595436) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 8855464088253328293964) (lf 8120901657) (lf 8120901657)) (node (lf 2056419) (lf 747674507984289804) (lf 2056419) (lf 2056419))) (node (node (lf 2617548835) (lf 100064484048942) (lf 2617548835) (lf 2617548835)) (node (lf 17114325179) (lf 1135006070465789998) (lf 17114325179) (lf 17114325179)) (node (lf 6241853521) (lf 9371927891819419615318) (lf 6241853521) (lf 6241853521)) (node (lf 1024123) (lf 675621310113693716) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1237127) (lf 3359011) (lf 114354578489376) (lf 1237127)) (node (lf 33538124898341) (lf 1116994971095728186) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698520779) (lf 8855401024664405458996) (lf 14698520779) (lf 14698520779)) (node (lf 9150666052579048063176) (lf 124807857881120) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3288473613) (lf 3490125) (lf 122056931524646) (lf 3288473613)) (node (lf 12550856883) (lf 1080981567373705302) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 8855355991966666555450) (lf 1728595) (lf 1728595)) (node (lf 8523735087) (lf 16845930564) (lf 8523735087) (lf 8523735087))) (node (node (lf 14564139161) (lf 3375485) (lf 118761215164496) (lf 14564139161)) (node (lf 11511308765289750364184) (lf 837764093925867564) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 52232909905947) (lf 1117010363385823310) (lf 52232909905947) (lf 52232909905947)) (node (lf 16712114357) (lf 114358605185036) (lf 16712114357) (lf 16712114357))) (node (node (lf 88255274414891845003001860) (lf 136348368306222) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 1135019264605519918) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 9371981942711529554020) (lf 1876069) (lf 1876069)) (node (lf 1139548161054703836) (lf 101165002326036) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1253509) (lf 3522861) (lf 1044957166320730144) (lf 1253509)) (node (lf 130304007577741) (lf 1135019265209892940) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 9298276004821570879540) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811051) (lf 1022431475628900388) (lf 811051) (lf 811051))) (node (node (lf 1812127763) (lf 3440987) (lf 127555160834096) (lf 1812127763)) (node (lf 101716973740197) (lf 1117018060974129252) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641372183) (lf 8043744288718243676218) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507191877809) (lf 1022439175700070488) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12550627475) (lf 100064484048903) (lf 12550627475) (lf 12550627475)) (node (lf 16711622809) (lf 981879282807193644) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 119861129461846) (lf 1810525) (lf 1810525)) (node (lf 16712130791) (lf 792711602964267022) (lf 16712130791) (lf 16712130791))) (node (node (lf 56628540137507) (lf 981883683739484212) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026932878448541828) (lf 17046683694) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 65428391796839) (lf 1022413881831981068) (lf 65428391796839) (lf 65428391796839)) (node (lf 3162371) (lf 936831191234117654) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 8560280124589605617686) (lf 1335429)) (node (lf 3825606697) (lf 963870384741597238) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 100067638165556) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 1022418280415428628) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476770955) (lf 3227961) (lf 11006345252) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 14630469637) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232238784583) (lf 1116992771199713334) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389533805) (lf 936845487771353136) (lf 8389533805) (lf 8389533805))) (node (node (lf 1237015) (lf 3211625) (lf 999917870841004092) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1144052852877934716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 1080976068271784012) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811059) (lf 81373255860236) (lf 811059) (lf 811059))) (node (node (lf 12819030159) (lf 1026915281966759980) (lf 12819030159) (lf 12819030159)) (node (lf 1564735) (lf 9298185928430976794668) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 138553901154406) (lf 69825364418639) (lf 69825364418639)) (node (lf 136905775325369) (lf 9529950222) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 303109) (lf 3227927) (lf 127553684439066) (lf 303109)) (node (lf 3959808043) (lf 1144014369970962486) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 1135006070466002996) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803303) (lf 124804905009178) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7527046280383705464964) (lf 3178821) (lf 855775192826740774) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 16643981319) (lf 132503030833297) (lf 132503030833297)) (node (lf 7583965261) (lf 9150566945342316298294) (lf 7583965261) (lf 7583965261)) (node (lf 16980484301) (lf 124808529051708) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893719) (lf 3391859) (lf 8117540277710028996676) (lf 5972893719)) (node (lf 9076653869361651925158) (lf 8412526040109193527340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006221000) (lf 14362001486) (lf 136354006221000) (lf 136354006221000)) (node (lf 1859763) (lf 6789194529629104635916) (lf 1859763) (lf 1859763))) (node (node (lf 11476967587) (lf 112159112134702) (lf 11476967587) (lf 11476967587)) (node (lf 1556664) (lf 1035927976698888238) (lf 1556664) (lf 1556664)) (node (lf 1585318752055656528) (lf 9372026971011221946454) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 2072827) (lf 84672327663636) (lf 2072827) (lf 2072827)))) (node (node (node (lf 204817) (lf 3178789) (lf 891820483057057824) (lf 204817)) (node (lf 33538393350157) (lf 1144016568860000314) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 9371927873127721943092) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 124809468690464) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5436219409) (lf 3490127) (lf 101166881374256) (lf 5436219409)) (node (lf 12550824083) (lf 1026940570868416602) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 1026922976333381690) (lf 14698602707) (lf 14698602707)) (node (lf 17114718439) (lf 13288366150) (lf 17114718439) (lf 17114718439))) (node (node (lf 50031738707979) (lf 3473789) (lf 122059750096976) (lf 50031738707979)) (node (lf 12416639157) (lf 8412553061706957799468) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608357357895706) (lf 1117012562409111630) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023543) (lf 122055186694156) (lf 2023543) (lf 2023543))) (node (node (lf 125905692565667) (lf 139646903238702) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505150531) (lf 126450682937390) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076773038304280612) (lf 9372026979807314968678) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1139548161054703836) (lf 7674728321559367811092) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1384593) (lf 3457327) (lf 7010510435711887654948) (lf 1384593)) (node (lf 1062946280693907596) (lf 1105998) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 112713566560397) (lf 102266795671606) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941731) (lf 15235055652) (lf 1941731) (lf 1941731))) (node (node (lf 10403094675) (lf 3318163) (lf 108863999754296) (lf 10403094675)) (node (lf 134702591025317) (lf 1144039658738401380) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511405016791359471638) (lf 9371909862027747311674) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132506789224625) (lf 16846094424) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14698373275) (lf 138547525812229) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 1135001672419491884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369933) (lf 136353804124246) (lf 8389369933) (lf 8389369933)) (node (lf 17114783959) (lf 891790796242812942) (lf 17114783959) (lf 17114783959))) (node (node (lf 88859811120682653817520134) (lf 1026919680147488820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630151028807) (lf 1080981565829988398) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798918) (lf 1022425976460066828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293443) (lf 8117306065240637866006) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 7969822184643240591382) (lf 548869)) (node (lf 8486322021408760414342) (lf 1116991672560844852) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821732469624815622) (lf 1135026961187029038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 1044959917515800588) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7379454317793767374980) (lf 3260721) (lf 6789194542823244169252) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 131950321729614) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323533) (lf 918834384776822838) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056431) (lf 1022424878693253158) (lf 2056431) (lf 2056431))) (node (node (lf 14161207443) (lf 3514795) (lf 127555697705016) (lf 14161207443)) (node (lf 1098979476296319124) (lf 1135033558861054054) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441748119) (lf 9298185936127558189114) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367650955440) (lf 15235530846) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10335977612) (lf 837764097616855084) (lf 10335977612) (lf 10335977612)) (node (lf 1126004372998078634) (lf 131952938975276) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 138553297944780) (lf 131956025983066) (lf 138553297944780) (lf 138553297944780)) (node (lf 2039929) (lf 7674584203072756809742) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597575) (lf 3260687) (lf 10335027226) (lf 1597575)) (node (lf 12416524455) (lf 1026920779659116598) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 9371765743541136310324) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227529) (lf 1044959918052671508) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7453250302387237781643) (lf 3440955) (lf 107763145932836) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 15301910628) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929465414) (lf 131953610063926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693613) (lf 11812167728) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777044238889312262) (lf 3457387) (lf 15570108476) (lf 10256777044238889312262)) (node (lf 105015777091751) (lf 11543101484) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 125358016593996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007267) (lf 936825693675978764) (lf 2007267) (lf 2007267))) (node (node (lf 122056126677134) (lf 1116987274514333740) (lf 122056126677134) (lf 122056126677134)) (node (lf 12819325111) (lf 9298276000423524368428) (lf 12819325111) (lf 12819325111)) (node (lf 139652943790294) (lf 138555109113976) (lf 139652943790294) (lf 139652943790294)) (node (lf 1121531563521933528) (lf 8117504219226196017166) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1613957) (lf 3195163) (lf 972868784883023904) (lf 1613957)) (node (lf 11611234443) (lf 981886982408585274) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 126455917625396) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803301) (lf 16845586458) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 79174434898054) (lf 3162439) (lf 7969849215037097885734) (lf 79174434898054)) (node (lf 3691421747) (lf 16912539772) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579089) (lf 9298239977124063477814) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523751535) (lf 1859644) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972959257) (lf 3408249) (lf 114362497499206) (lf 5972959257)) (node (lf 1515577) (lf 7527091331768779194412) (lf 1515577) (lf 1515577)) (node (lf 136354006106264) (lf 16643981390) (lf 136354006106264) (lf 136354006106264)) (node (lf 8121131109) (lf 7674674273965792755724) (lf 8121131109) (lf 8121131109))) (node (node (lf 1351717) (lf 117656804573230) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 1026922976333217838) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 8855464095949909688410) (lf 843875) (lf 843875)) (node (lf 68727329366109) (lf 8560027921910960783380) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 79791760605869320014184452) (lf 3162407) (lf 999907975236206624) (lf 79791760605869320014184452)) (node (lf 90673421184014633310388236) (lf 13691314252) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51132727140421) (lf 9371972909123995729972) (lf 51132727140421) (lf 51132727140421)) (node (lf 893003) (lf 1859616) (lf 893003) (lf 893003))) (node (node (lf 14026940557) (lf 3408215) (lf 107763951239216) (lf 14026940557)) (node (lf 31339638464533) (lf 1135026961925505114) (lf 31339638464533) (lf 31339638464533)) (node (lf 981902380672499858) (lf 119859250413626) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312605488510992464) (lf 999913473130086480) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1532059) (lf 3408255) (lf 122060286967896) (lf 1532059)) (node (lf 16711622839) (lf 8043699245025388494892) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350171) (lf 1117019159478976590) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800679) (lf 6124994650483552600078) (lf 8523800679) (lf 8523800679))) (node (node (lf 6641602578041397330052) (lf 98964972617780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940561512800755716) (lf 14362001454) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 134705543946405) (lf 1022395190134030348) (lf 134705543946405) (lf 134705543946405)) (node (lf 14093884496544365527102) (lf 8117540251321749930004) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 548875) (lf 3260681) (lf 7674701301061115166742) (lf 548875)) (node (lf 2751782949) (lf 1144013270325116980) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 1135033558256893998) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 1022413881966198798) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2885787659) (lf 3473717) (lf 828752495416639524) (lf 2885787659)) (node (lf 34637770743823) (lf 138547391594574) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898132676) (lf 8855355989767643299894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859755) (lf 1044959919260631078) (lf 1859755) (lf 1859755))) (node (node (lf 1220629) (lf 3457381) (lf 936856480001851452) (lf 1220629)) (node (lf 1499191) (lf 1135039056419192944) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 9298276008120105762874) (lf 119311441649815) (lf 119311441649815)) (node (lf 958547) (lf 639588115048153100) (lf 958547) (lf 958547))) (node (node (lf 14765162636) (lf 94566926106668) (lf 14765162636) (lf 14765162636)) (node (lf 9224227823600260169882) (lf 8043744281021662281772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523604059) (lf 126459138850916) (lf 8523604059) (lf 8523604059)) (node (lf 66527500640313) (lf 7674593210272011567118) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1335443) (lf 3195157) (lf 101165404979226) (lf 1335443)) (node (lf 15637749925) (lf 1080963975187660854) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 8412553066105004310580) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 1022418280549646358) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797105876965343236) (lf 3178813) (lf 118758262374436) (lf 9887797105876965343236)) (node (lf 11215841098488869093392) (lf 15436128358) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 8043744286519220420662) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 1022435875017654328) (lf 16175177957) (lf 16175177957))) (node (node (lf 14429642899) (lf 3375473) (lf 8191327250706466537534) (lf 14429642899)) (node (lf 105015642841255) (lf 6715425585324827770924) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401625) (lf 138552156323916) (lf 5973401625) (lf 5973401625)) (node (lf 2023651) (lf 7231862344203410636812) (lf 2023651) (lf 2023651))) (node (node (lf 999903581216882830) (lf 1144008872278605868) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 17114325175) (lf 12080021550) (lf 17114325175) (lf 17114325175)) (node (lf 6376071249) (lf 8855419057754612645974) (lf 6376071249) (lf 6376071249)) (node (lf 1121531562716496056) (lf 120955809267726) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 319495) (lf 3211553) (lf 11811553312) (lf 319495)) (node (lf 1417261) (lf 1035930177937129530) (lf 1417261) (lf 1417261)) (node (lf 6107521091) (lf 139650057355316) (lf 6107521091) (lf 6107521091)) (node (lf 136904835899561) (lf 124806918242336) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3288473615) (lf 3342663) (lf 114360350015526) (lf 3288473615)) (node (lf 12550840499) (lf 17046757502) (lf 12550840499) (lf 12550840499)) (node (lf 131955422757008) (lf 918836583800078394) (lf 131955422757008) (lf 131955422757008)) (node (lf 7449927759) (lf 1022431477776384068) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877015) (lf 3506553) (lf 122059079008326) (lf 14563877015)) (node (lf 66524279136281) (lf 9297978762848117375020) (lf 66524279136281) (lf 66524279136281)) (node (lf 52233044189211) (lf 1026938369496236110) (lf 52233044189211) (lf 52233044189211)) (node (lf 7852564533) (lf 7674701295563557027852) (lf 7852564533) (lf 7852564533))) (node (node (lf 55528894341157) (lf 126452897726510) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 13690830894) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 9372063002007264231514) (lf 1892579) (lf 1892579)) (node (lf 14020088513050675216444) (lf 7674638249566820237332) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1384583) (lf 3375405) (lf 999920069864292384) (lf 1384583)) (node (lf 97318390292621) (lf 1035940073541779532) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 9150666023434607001652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909387) (lf 124805576097828) (lf 909387) (lf 909387))) (node (node (lf 1812111379) (lf 3211609) (lf 8560280138883256778800) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 1080989263820882020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 136351925076026) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312604388730732592) (lf 15235416144) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627467) (lf 3539327) (lf 127558247841886) (lf 12550627467)) (node (lf 16711622837) (lf 9298077842039919706156) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029609626) (lf 1135043453861691470) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986798647) (lf 693632410088325134) (lf 7986798647) (lf 7986798647))) (node (node (lf 8412526040113757855876) (lf 12080021511) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 918844288368394372) (lf 16107044910) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003056068993060733092) (lf 124803965255692) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 1148555360443547838) (lf 127553281785876) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 108861718052886) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 100064618463286) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575462789254) (lf 1144052852273938478) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1908841) (lf 1022399588717477908) (lf 1908841) (lf 1908841))) (node (node (lf 5033385995) (lf 3522871) (lf 882795691481989156) (lf 5033385995)) (node (lf 91277957943850287122169894) (lf 14362386518) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 981884780365332534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023323630321834) (lf 124806381404208) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12147925139) (lf 3424615) (lf 13288128572) (lf 12147925139)) (node (lf 31339772698647) (lf 1135043454599921784) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 963882476215320652) (lf 122609976533143) (lf 122609976533143)) (node (lf 974931) (lf 6493920523659648335884) (lf 974931) (lf 974931))) (node (node (lf 12819062927) (lf 11543830572) (lf 12819062927) (lf 12819062927)) (node (lf 68723570810925) (lf 8855419034664868462636) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938767) (lf 139653278580836) (lf 52232909938767) (lf 52232909938767)) (node (lf 13872496543862660726840) (lf 101164599672846) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1089541) (lf 3326229) (lf 114359544709146) (lf 1089541)) (node (lf 1400875) (lf 1135007169977434119) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 112162266251316) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205353373736) (lf 15234940950) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11611021453) (lf 3547567) (lf 127554355527716) (lf 11611021453)) (node (lf 132503030833321) (lf 16107044871) (lf 132503030833321) (lf 132503030833321)) (node (lf 7583965263) (lf 8412697182392592056374) (lf 7583965263) (lf 7583965263)) (node (lf 16980484325) (lf 12349038648) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677910037) (lf 3482023) (lf 127556100358206) (lf 1677910037)) (node (lf 135802505322647) (lf 98967589650476) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900403601495359512) (lf 9298185946023162839116) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056403) (lf 7010510422517748121612) (lf 2056403) (lf 2056403))) (node (node (lf 2885984291) (lf 100064618266670) (lf 2885984291) (lf 2885984291)) (node (lf 17114325175) (lf 1144013269854748718) (lf 17114325175) (lf 17114325175)) (node (lf 6241853473) (lf 8855473100950141190230) (lf 6241853473) (lf 6241853473)) (node (lf 1040507) (lf 7674521155976508391444) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1368199) (lf 3391779) (lf 122052099407904) (lf 1368199)) (node (lf 33538124898317) (lf 1116994971229945914) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758980235) (lf 9298122882434240004148) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063144) (lf 124808529051680) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5435957261) (lf 3408207) (lf 127554489745446) (lf 5435957261)) (node (lf 12282388643) (lf 1117010364392734806) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 9371864826031473524794) (lf 6107619411) (lf 6107619411)) (node (lf 7449731119) (lf 1022435875957178438) (lf 7449731119) (lf 7449731119))) (node (node (lf 972878684850667668) (lf 3391869) (lf 8191345275000580702288) (lf 972878684850667668)) (node (lf 94300641405253634983526424) (lf 102266124582956) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 50033349713947) (lf 1135024762163740750) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980549861) (lf 8117540246923703418892) (lf 16980549861) (lf 16980549861))) (node (node (lf 88255274414894044227608580) (lf 136348502523950) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161633475) (lf 639022) (lf 14161633475) (lf 14161633475)) (node (lf 59930430971941) (lf 9372026978707803340900) (lf 59930430971941) (lf 59930430971941)) (node (lf 139105000128748) (lf 1044916484390223892) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1384581) (lf 3359023) (lf 14898937888) (lf 1384581)) (node (lf 792728653582860428) (lf 1144026464464650316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114897932) (lf 9372080995515052818484) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 614443) (lf 936838890701586468) (lf 614443) (lf 614443))) (node (node (lf 3422740499) (lf 3473755) (lf 12348522552) (lf 3422740499)) (node (lf 101716973740181) (lf 1135032459349426276) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 8412679170193105797178) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057856721) (lf 1044959922616074328) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14698111123) (lf 125353386082309) (lf 14698111123) (lf 14698111123)) (node (lf 9150418326558640242840) (lf 1026915279751987244) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6241869901) (lf 125358687682646) (lf 6241869901) (lf 6241869901)) (node (lf 16712130775) (lf 828740400520101902) (lf 16712130775) (lf 16712130775))) (node (node (lf 56628540203047) (lf 981883683873701940) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878649892996) (lf 981902372551442478) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 61029942616103) (lf 1022418279878557708) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195139) (lf 972859988789952534) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 120956346138646) (lf 1597573)) (node (lf 7046832169) (lf 963870384875814966) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 7896026217641687826484) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243913) (lf 124804502355988) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624254603) (lf 3277113) (lf 7674701308757696561188) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 14630821978) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 1135007169977630774) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 1130525564072607792) (lf 7584194637) (lf 7584194637))) (node (node (lf 47832446984211) (lf 3228009) (lf 14496235580) (lf 47832446984211)) (node (lf 93696104703966975552176150) (lf 810742494416715820) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 1135019264605536332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 679987) (lf 82472767504396) (lf 679987) (lf 679987))) (node (node (lf 14966513807) (lf 1026915282100977708) (lf 14966513807) (lf 14966513807)) (node (lf 34638576148527) (lf 9150620983040286703660) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202699612375) (lf 139653412798566) (lf 140202699612375) (lf 140202699612375)) (node (lf 136905641238745) (lf 104463134605326) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 565253) (lf 3277079) (lf 936838887815544864) (lf 565253)) (node (lf 3959775267) (lf 102263641718842) (lf 3959775267) (lf 3959775267)) (node (lf 14564335817) (lf 1144013269854961716) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404873) (lf 1022431474957811738) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3195205) (lf 882796790993616934) (lf 1171471)) (node (lf 16174686377) (lf 16644104312) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 9298140897932261146678) (lf 7583965257) (lf 7583965257)) (node (lf 16980484269) (lf 124809065988156) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214797333) (lf 3424627) (lf 118760409858116) (lf 2214797333)) (node (lf 9076653869361651925142) (lf 8855247897879028072492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311374549144) (lf 14630469710) (lf 119311374549144) (lf 119311374549144)) (node (lf 1728691) (lf 7674638245168773726220) (lf 1728691) (lf 1728691))) (node (node (lf 12013838499) (lf 8926117934) (lf 12013838499) (lf 12013838499)) (node (lf 1556656) (lf 1116992771199516718) (lf 1556656) (lf 1556656)) (node (lf 1585318752055656480) (lf 9298276023513268551766) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 2089211) (lf 936830091722489876) (lf 2089211) (lf 2089211)))) (node (node (node (lf 335889) (lf 3195173) (lf 972885277557686304) (lf 335889)) (node (lf 59927477755949) (lf 112159112151116) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535388921869) (lf 8486529193584326639668) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052578913616040) (lf 138003608223776) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9731956877) (lf 3178833) (lf 1044931877553012784) (lf 9731956877)) (node (lf 6863008549520194945170) (lf 1035947770123173978) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134467) (lf 1080966172667134010) (lf 14430134467) (lf 14430134467)) (node (lf 139654084813030) (lf 15235334214) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1270046982567772170) (lf 3506557) (lf 127557308317776) (lf 1270046982567772170)) (node (lf 101717107974297) (lf 9150422824656682041388) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584816600607743361050) (lf 1135026961187029070) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523817079) (lf 127552744914956) (lf 8523817079) (lf 8523817079))) (node (node (lf 125906229436579) (lf 139647037456430) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 131948912164910) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076771388835266596) (lf 9298276032309361573990) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 2089087) (lf 8191237155624174780436) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646737) (lf 3522863) (lf 7305658340891777351716) (lf 1646737)) (node (lf 1062944631225090188) (lf 117656804573262) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793849485) (lf 8043618185729653817398) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056429) (lf 16845668388) (lf 2056429) (lf 2056429))) (node (node (lf 12013707411) (lf 3375457) (lf 114361557975096) (lf 12013707411)) (node (lf 134702591025301) (lf 1080990363332509798) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215052822) (lf 8412697184591615311930) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1085498367919587536) (lf 1022439175968505948) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403094669) (lf 94566925844524) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550665754) (lf 117659287601196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766861) (lf 138552827412566) (lf 139103053766861) (lf 139103053766861)) (node (lf 17114783927) (lf 936826793187606542) (lf 17114783927) (lf 17114783927))) (node (node (lf 88859811120685952419553286) (lf 1035926879268028468) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687899719) (lf 1135024762163740718) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 1022431474018287628) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3416479) (lf 90170020102166) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548871) (lf 3178761) (lf 8191183113528157863958) (lf 548871)) (node (lf 1035927981128999046) (lf 1135006070465789957) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 98531217821735768226848774) (lf 1080989262411497518) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 15234859020) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1138699) (lf 3309873) (lf 7674638258362913259556) (lf 1138699)) (node (lf 26941189316623) (lf 131950455947342) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 112162400469046) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 1022425978204897318) (lf 1958091) (lf 1958091))) (node (node (lf 12013756563) (lf 3375461) (lf 882809985133166652) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 1135033558995271782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 9371972912422530613306) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085497268139327664) (lf 16846143582) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 120956615032972) (lf 918828887084204037) (lf 120956615032972) (lf 120956615032972)) (node (lf 1126004372998078618) (lf 136350985551916) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 136354072559706) (lf 1826911) (lf 1826911)) (node (lf 66528306077785) (lf 8560027918612425900046) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1204363) (lf 3293455) (lf 90170288537626) (lf 1204363)) (node (lf 15637749927) (lf 1035927978779656246) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 102266661453876) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227497) (lf 15234924564) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1155085) (lf 3473723) (lf 108862657576996) (lf 1155085)) (node (lf 62125695688721) (lf 15301640199) (lf 62125695688721) (lf 62125695688721)) (node (lf 100949364581849158054887438) (lf 136351656640566) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389501005) (lf 16845766704) (lf 8389501005) (lf 8389501005))) (node (node (lf 12282175639) (lf 3506539) (lf 107764890763326) (lf 12282175639)) (node (lf 105015777091735) (lf 1116987273641312300) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 126457528238156) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 999876089398689804) (lf 2007251) (lf 2007251))) (node (node (lf 122058542629014) (lf 1116987274648551468) (lf 122058542629014) (lf 122058542629014)) (node (lf 1564859) (lf 9372080991117006307372) (lf 1564859) (lf 1564859)) (node (lf 6376104025) (lf 139654620758136) (lf 6376104025) (lf 6376104025)) (node (lf 1121531563521933496) (lf 114358739402766) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1105927) (lf 3244315) (lf 999890383049900064) (lf 1105927)) (node (lf 12550758563) (lf 1026922978548154426) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 131953475846196) (lf 6107537483) (lf 6107537483)) (node (lf 132506789388489) (lf 124805575901216) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187857) (lf 3211591) (lf 104464745218086) (lf 1187857)) (node (lf 3959857203) (lf 17046683653) (lf 3959857203) (lf 3959857203)) (node (lf 131955422757064) (lf 9298276005921082507318) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584211023) (lf 2056252) (lf 7584211023) (lf 7584211023))) (node (node (lf 5973155865) (lf 3424633) (lf 118760544075846) (lf 5973155865)) (node (lf 31339772813353) (lf 819749695416352812) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 16912449614) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 101164465455116) (lf 8121131061) (lf 8121131061))) (node (node (lf 55528894275619) (lf 119855827861550) (lf 55528894275619) (lf 55528894275619)) (node (lf 5570601027) (lf 1116994970222805038) (lf 5570601027) (lf 5570601027)) (node (lf 811075) (lf 9298185953719744233562) (lf 811075) (lf 811075)) (node (lf 68726792364093) (lf 90169885884436) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1106053) (lf 3227943) (lf 13288128544) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 1026932874152804428) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 8855473082258443518004) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 2056224) (lf 892971) (lf 892971))) (node (node (lf 14027202705) (lf 3424599) (lf 108863462883376) (lf 14027202705)) (node (lf 33538661720085) (lf 1144034161180262490) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 125356808634426) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992432) (lf 1022439175163199568) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1794203) (lf 3441023) (lf 127557845188696) (lf 1794203)) (node (lf 136901614297241) (lf 8412634126500250615852) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245066907) (lf 1144040757645852750) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800663) (lf 7305586271203111387150) (lf 8523800663) (lf 8523800663))) (node (node (lf 8412490009117514285188) (lf 98965106835508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713432342723) (lf 14630469678) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074085041039229124) (lf 1022398488668962828) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 115457101795695841518534718) (lf 118757188632596) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 286739) (lf 3293449) (lf 104463671476246) (lf 286739)) (node (lf 3288670247) (lf 837769595174993974) (lf 3288670247) (lf 3288670247)) (node (lf 963880284776317062) (lf 1135039055815114798) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8781695141208057757862) (lf 936826794463068174) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5033271307) (lf 3408183) (lf 7231952429390097743908) (lf 5033271307)) (node (lf 34637770711055) (lf 138547525812302) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 9150503894947532996662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056395) (lf 15235072038) (lf 2056395) (lf 2056395))) (node (node (lf 1243006692703223812) (lf 3539301) (lf 999906875724562492) (lf 1243006692703223812)) (node (lf 31339772796951) (lf 1144046255673950320) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415255) (lf 9372062984415078187066) (lf 135804250415255) (lf 135804250415255)) (node (lf 958515) (lf 7674485122781442850828) (lf 958515) (lf 958515))) (node (node (lf 10403111055) (lf 94567060324396) (lf 10403111055) (lf 10403111055)) (node (lf 33539064504365) (lf 9298122878036193493036) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376054863) (lf 131956697071716) (lf 6376054863) (lf 6376054863)) (node (lf 13872496543863466164312) (lf 91268994875406) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597587) (lf 3227925) (lf 10335256602) (lf 1597587)) (node (lf 12416589993) (lf 1116992772072472630) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 9297996781644673400884) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 1022425977131155478) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887797121270329483268) (lf 3244349) (lf 8560280132286187012132) (lf 9887797121270329483268)) (node (lf 11216124826914795094032) (lf 15436144742) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 44535523156041) (lf 8486466144289054965814) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980517101) (lf 1044959920468590648) (lf 16980517101) (lf 16980517101))) (node (node (lf 14429905047) (lf 3408241) (lf 118760007204926) (lf 14429905047)) (node (lf 100617327796375) (lf 6862999537914772619308) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 139651667968076) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023635) (lf 7674584201973245181964) (lf 2023635) (lf 2023635))) (node (node (lf 158331889188880) (lf 98964972404782) (lf 158331889188880) (lf 158331889188880)) (node (lf 2089151) (lf 1026919677798285358) (lf 2089151) (lf 2089151)) (node (lf 6376071201) (lf 9150566962934502342742) (lf 6376071201) (lf 6376071201)) (node (lf 1121530463204868280) (lf 122055320911886) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 581639) (lf 3244321) (lf 972878680487821344) (lf 581639)) (node (lf 26941055131685) (lf 1080966174076698682) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107521035) (lf 8043744285419708792884) (lf 6107521035) (lf 6107521035)) (node (lf 136905372803273) (lf 15234203680) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435957263) (lf 3375437) (lf 118758396592166) (lf 5435957263)) (node (lf 12148170915) (lf 981902375571374166) (lf 12148170915) (lf 12148170915)) (node (lf 131955422724240) (lf 112162668904506) (lf 131955422724240) (lf 131955422724240)) (node (lf 7449927727) (lf 1044959921273897028) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393365) (lf 3187075) (lf 127556637229126) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 9371765739143089799212) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 51133398278171) (lf 1035945568885194830) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980582645) (lf 104463000387596) (lf 16980582645) (lf 16980582645))) (node (node (lf 88253503491431971867082756) (lf 131950321729582) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 1026932871938015278) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 9372081016405773746266) (lf 1859779) (lf 1859779)) (node (lf 14020088513050138345532) (lf 96766955749396) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1646727) (lf 3440941) (lf 1044956066809085984) (lf 1646727)) (node (lf 97318390243469) (lf 1080976069815566412) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 9298239976024551850036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909355) (lf 137999715631140) (lf 909355) (lf 909355))) (node (node (lf 3422724115) (lf 3359067) (lf 120958090969136) (lf 3422724115)) (node (lf 93091568007182266614972436) (lf 1080989263955099748) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 47834326425623) (lf 138550948364346) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192074449) (lf 16846028880) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698111115) (lf 94567060045829) (lf 14698111115) (lf 14698111115)) (node (lf 136901614280857) (lf 11543363628) (lf 136901614280857) (lf 136901614280857)) (node (lf 9224362949183415074970) (lf 1144050653250650190) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7986667575) (lf 84671925010446) (lf 7986667575) (lf 7986667575))) (node (node (lf 1368103) (lf 12080701492) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 16643981358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 1022407284762116108) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1148555359906676926) (lf 84672461881366) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 114359276273686) (lf 1138821)) (node (lf 3825541157) (lf 12214902838) (lf 3825541157) (lf 3825541157)) (node (lf 1035945575395639430) (lf 6863008549512073887796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454243941) (lf 124804502126612) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 3178809) (lf 990882084149493796) (lf 9597722763)) (node (lf 91277957880799342247591950) (lf 14362001415) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898083468) (lf 1026920777310126134) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 138000520937520) (lf 1941613) (lf 1941613))) (node (node (lf 12147957909) (lf 3457383) (lf 13959299132) (lf 12147957909)) (node (lf 34638307581975) (lf 1144050653720461432) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 981896874993238092) (lf 135804653068439) (lf 135804653068439)) (node (lf 974899) (lf 7674512144379207122956) (lf 974899) (lf 974899))) (node (node (lf 14966546575) (lf 963864887183458348) (lf 14966546575) (lf 14966546575)) (node (lf 1423171021246464044) (lf 9298140892434703007788) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 69825364451415) (lf 131956831289446) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905775456473) (lf 936826793187835918) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 106501) (lf 3162391) (lf 118757591285786) (lf 106501)) (node (lf 3154485291) (lf 1135007170716205110) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 12080234548) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404901) (lf 16845553686) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13758505101) (lf 3359043) (lf 96768163708966) (lf 13758505101)) (node (lf 11879686289) (lf 16107233392) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 8486484158687564480566) (lf 5436465169) (lf 5436465169)) (node (lf 15906676941) (lf 16845832248) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797335) (lf 3539313) (lf 108864805060676) (lf 2214797335)) (node (lf 135801968320663) (lf 7896017206044386557996) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043081) (lf 9298239989218691383372) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056371) (lf 7674593209172499939340) (lf 2056371) (lf 2056371))) (node (node (lf 87650737709102135901454371) (lf 102263507337262) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819308721) (lf 918834384642424878) (lf 12819308721) (lf 12819308721)) (node (lf 6241787937) (lf 9298194958719975735382) (lf 6241787937) (lf 6241787937)) (node (lf 1007707) (lf 7969669061156398088212) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1630343) (lf 3457315) (lf 491552) (lf 1630343)) (node (lf 33538393350181) (lf 1135009369605242938) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504387) (lf 9371909858729212428340) (lf 14698504387) (lf 14698504387)) (node (lf 8855486620552901755048) (lf 124809065988128) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288604689) (lf 3440975) (lf 828759092486406192) (lf 3288604689)) (node (lf 12282388627) (lf 1135024762902249558) (lf 12282388627) (lf 12282388627)) (node (lf 6107586627) (lf 12482887738) (lf 6107586627) (lf 6107586627)) (node (lf 16175194343) (lf 1022438074980466758) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 3416479) (lf 8560280156475442823248) (lf 1269787)) (node (lf 11511308765289750265880) (lf 7896044227642150830124) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825608357357961290) (lf 1144031961552699470) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980549813) (lf 118756651761676) (lf 16980549813) (lf 16980549813))) (node (node (lf 99517145063587) (lf 138547391594542) (lf 99517145063587) (lf 99517145063587)) (node (lf 8338874188302428700867) (lf 119852807864366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 9372063007504822370404) (lf 57731139018789) (lf 57731139018789)) (node (lf 139105000128732) (lf 9932603412) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1646725) (lf 3408175) (lf 15570108448) (lf 1646725)) (node (lf 1062946280693907620) (lf 638981) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510062301387) (lf 7527109351664846848054) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176133264657432618) (lf 1022435873675477028) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5570256915) (lf 3490139) (lf 104465953177656) (lf 5570256915)) (node (lf 99517816152213) (lf 1135032459483644004) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 8855401027962940342330) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507057856689) (lf 14496325720) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12550627467) (lf 131950455947269) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 1035922479140945964) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 126458199326806) (lf 8389369947) (lf 8389369947)) (node (lf 16712130743) (lf 78069352366094) (lf 16712130743) (lf 16712130743))) (node (node (lf 88858040197222780681601030) (lf 1026919680013271092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 1026938369496236078) (lf 1630279) (lf 1630279)) (node (lf 65427989127239) (lf 124803965485068) (lf 65427989127239) (lf 65427989127239)) (node (lf 3227907) (lf 10066591766) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 122055857782806) (lf 1138823)) (node (lf 7046897705) (lf 981884783251111990) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 8486322028001467220020) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755017) (lf 936830092997951508) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403045515) (lf 3309881) (lf 104464611000356) (lf 10403045515)) (node (lf 1450033) (lf 14630469639) (lf 1450033) (lf 1450033)) (node (lf 52232238784527) (lf 117659958689846) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584194605) (lf 1044959919931719728) (lf 7584194605) (lf 7584194605))) (node (node (lf 10256632912558071889926) (lf 3309929) (lf 14764703804) (lf 10256632912558071889926)) (node (lf 93696104730988573316399126) (lf 819749693805674540) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 1144026463994495052) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 111830139851395718072385586) (lf 84671790792716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14966841495) (lf 1035922481221517356) (lf 14966841495) (lf 14966841495)) (node (lf 69823216705591) (lf 9298194935630231552044) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070935) (lf 136355548954736) (lf 14967070935) (lf 14967070935)) (node (lf 136905641238713) (lf 107761669537806) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1155205) (lf 3293463) (lf 990882084149297184) (lf 1155205)) (node (lf 3959775243) (lf 12483338298) (lf 3959775243) (lf 3959775243)) (node (lf 15638077641) (lf 117659824472116) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404841) (lf 1022435873004388378) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43433863553039) (lf 3227973) (lf 972868784883204134) (lf 43433863553039)) (node (lf 16174686353) (lf 16912449541) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 9150620988537844842550) (lf 7583965201) (lf 7583965201)) (node (lf 15906480301) (lf 124809334456380) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410069) (lf 3473779) (lf 120959433146436) (lf 3825410069)) (node (lf 9076626847213796245654) (lf 9297969755648862617644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354006220952) (lf 15301640270) (lf 136354006220952) (lf 136354006220952)) (node (lf 9224480056518695862450) (lf 8560081960708442816524) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11476983971) (lf 9060335662) (lf 11476983971) (lf 11476983971)) (node (lf 12752191664) (lf 1135007169977434158) (lf 12752191664) (lf 12752191664)) (node (lf 1585318752055590944) (lf 9372062999808240975958) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 2056411) (lf 972858889278324756) (lf 2056411) (lf 2056411)))) (node (node (node (lf 598033) (lf 3227941) (lf 990899676335603744) (lf 598033)) (node (lf 33538124849165) (lf 13690830853) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458688581) (lf 8855464075059188760628) (lf 51132458688581) (lf 51132458688581)) (node (lf 909421) (lf 127550328954912) (lf 909421) (lf 909421))) (node (node (lf 11879456911) (lf 3211601) (lf 11811651632) (lf 11879456911)) (node (lf 1482805) (lf 1080983766396960858) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1116994970222968890) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 16845946950) (lf 1974385) (lf 1974385))) (node (node (lf 1270064574753816586) (lf 3539325) (lf 8191345279398627213400) (lf 1270064574753816586)) (node (lf 136901614297269) (lf 9297996777246626889772) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825607806998102042) (lf 1144034160575987790) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147495) (lf 7674512145478718750734) (lf 8121147495) (lf 8121147495))) (node (node (lf 99517413531813) (lf 819754097153851444) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953832472922519257092) (lf 136347495546926) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307766132901) (lf 9372063008604333998182) (lf 130307766132901) (lf 130307766132901)) (node (lf 14093884496544902529118) (lf 107762072190996) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1384601) (lf 3178801) (lf 7674593222366639472676) (lf 1384601)) (node (lf 1062946280693858444) (lf 119855827861582) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301381) (lf 9150422830154240180278) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 1022418281623388198) (lf 1941707) (lf 1941707))) (node (node (lf 14161191059) (lf 3408225) (lf 118759604551736) (lf 14161191059)) (node (lf 134702322458773) (lf 1080990363466727526) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 8855419042361449857082) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085498367919587504) (lf 1044959922884509788) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14832328853) (lf 94567060062252) (lf 14832328853) (lf 14832328853)) (node (lf 94905178124558541550600218) (lf 119858310889516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853197) (lf 139652339056726) (lf 14832853197) (lf 14832853197)) (node (lf 16577781975) (lf 999877188910317582) (lf 16577781975) (lf 16577781975))) (node (node (lf 127005875298467) (lf 1035926879402246196) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687948871) (lf 1026940568519524398) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 1022435872064864268) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3482023) (lf 7674593214670058078230) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p38337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xafc15e8084a57b136c1e9840ea5571efc2b6856b0d0e4aaa95dd2a30ade1a5427184e1048a4ae61208032a36305948d852b785b60b6492652918f7a1de436d87eaa4ef1ee41cf9276a4674a443f548e79292239a266c4cd11e1248633b86e52466248294cc6c7096619dc94c84a4a56b241446d52b38d8a165c3b39262a563039c04252af916a22aa909c893122f24d448b520b8cee484c45349618f720e7c90547e192c222843da87e10e2e0dea956d1b712a54aae39787f0a55313542c48556a54f1f043ea8729070923fe4ab88fea43b171490e52a58eca1b2c3ef52a38d161ce42b752a187fe17ea920c9032481498635787d4924710ec04248f191e2248c930529f8b9a1b5c34a51778f820e9c1c451758f8245d41c5917705b20b6c92851ad8f821f5c3ec87292359210e4a78842a53b21448f8d1f100c945d63e08693048e09248ba529b909e226e4a0889aa4230b4c90852999246255c46a489f91f6227a94bc4d509f14a563028658a5271ac437e52918e620e12947c6c50fbd4a364928676a5171b643f452898ef61fa2927c7c10e7a0b6416d924f0ae11ff63fe8954a50f12cc37552318f6e111c3539230900b20144a987caa4ff1edc481927f24814a160b2853ea5031afc940528384864a0605c827aa4ff23bc3ef88050e12254c3e4527d92c623ba920c7b70ab6156433692408fcb1ed43f2527b8da21f923edc7c10fb549e636c87eea4ef1da43f149038f6625844b288050ffa254c47892769003200448152778ab61564332870d0f9149d636287690fbd14fe3e082d307620e1a29dc53b010214fa939c7c107661fc2938c7c102f648f2937c783025e0d0a291c92d0dd51476291872f0a3949b636987b50ed20e8c3f0526b8f6a1f2491292698f6a1d9436587e08bff17142ff5267844e08842f452658b9a17441015263a3021f7a930c5570e3219da901c4712406233c38c925f900a248433b525d8cee0a54491895710ed496e3e892598cee254c4b1892091ef200447b52578b321ed492a87c912a620144778961233949562cc844b0da21ed4384870d0fbe492c2ab525392ae23c2928c459249f115c019524d88aa1144019524b899a23c2924c4b50dd5491e35e8276a48b12d43725243a446259a920c7150fbd48fe2e785d1006548f626d859f0ae148ee3b3859b0fbd234649a88d0a4731b9c91bc95512ae24ba91ad17b125921d634f921f0dce21d4919c9631259475e35f91d6a46325943fe88f112c220144a985790f921c342ab522f8d8a48b63da87e0a4571adc34a522985461baa913c783025e0cf2912d1fd12c121f62e2867712461ff443b891312ca0a742ff84a30fcd1ffe2e288a3114e1ff43ff88771226249414e85ff094219da401c80310f921e643c922392922452910c23b0529487e11b82a3052945fe8bf8676a43b0ffc2ff521b895a1baa90cc7e7242f47e414a52158cee23d4909c935124948463448685074a0e12907c2b904ed483605c827ca4170b241bd52098cce19d437582830951481e11d82c90705481626d87830b3e04bc29247df8f6a1f7a901c55708e223bc4b188cea40310e42a251ff91de47f64b1895290f724d443d51fb8f6a08ec1d0829d0fce47e643d893512d147de07c8118a3eb1ddc1b287aaa3e70d5c032889d23e324ac40642d785ae1cfc082833c8c07015430182028617010c11081b903d10c061808729061547be02a8223040147b641691eb92a221328f4c4db0ad5479e06881ae81fb03fc07e873ea3cb0b341c251e385960cf28f0c4310995142628085090e7d477e020814f01094746302843523a147760dc81e6a3b3015c8ec437d87260df28edc0550482080a8ecc3d1081d45c68b88415085e10c424651d78f82090c34a51d180aa47428eac055044a02128e9c21b069d00060058001042e073a8e8c2050062104a8e7c431099d473602b84350109472e83b86e320d121764a8885ca39301541118206918b253c46251c78f761ad43aa87d4a38b0dc41b98084a38710fc04251c18cc2199c38f837b127a252445251bf82f646f61d391b2a37701e429e41798eea14dc28d417582ea05e401951b989b61efc2b88457082146de4b188a0a36b1ed416487690706464c3f05173a32a16ea266c7fd12c9131e263807d09994426258844508e1441e8b985709e93441c7a48467221146ce3e091b184860e228d7c6bd04f5462e2e1874d0d4a462a8d6c681070946ae1668308a353172c2f347db870e0e2439486810fb5469e41d8941104546961dc81c523470a7c13151a18f7e114c2b7519f825e069a8cec7b50da2112c3ef87150aad466e3dd86bb08a61f6c393856ea3330db4182519788721e928cad17b11f9463e1f4803286ff1d2c35483950f950df63da918f100a254c1be88a30ffa25943f187e50e12197c3e5437d86fa1c3c1bf519392ca46464ab88a2a31f1ed4450896106fa1c5c3f1518d858e0dea8c5c1cd0bb90dfe1bf86670f9546263da88ef11e220143fe895312ca1f2432f87dea30f0d243c951858f6a1f8c4b287fd11e2111c35591830e32155a8c1c7b50da608dc3f091818cee25948bfc957124545f61e6842f0ea20fc28bdc96312c145e6400896aa2ef15bc39e838aa2eb15bc8b9c4e109c600ca8b8c3d1082d45be3be87f08cab163c22283ff0949194e32980830ca9) (ReplayFast.packedGroup 6 0x1f9c2cc8a8c9ae31b2c2fd480b9282202c03248e191c201925adc0652596073a59dc90b12922562413c14b010913364ce8733099a209c6b886850e062cec3df87bd0e561c8c15f92bf238a2d6c3d44837929e20da6d8c91711e935c6350805100ae35c43d18db11c0636ca49dc95712761c7a701ceef1dbe12747094db38e6a014c02b872b0a4229f477d84ed1dbd36c60298e369ae3015402987bf0f7a1cdc395833f1ae238dc6d883151d6d36c602a8e929ae3288450a8a3b197b15dc92b4a4d9c6e0c547494827933a1ccc59d8a4d0e561c8c41387a90df632f48e2480d901a01926afcd71107532f677d8ea70e6a1cac029805100aa015c71b8e131d263b7c290828709da2712416c9511059293659d899d0e66209c2628a4c99232d04616c39116c1293677d8a4d1ccd2e7e5cd8808949b1efc2c292c6904f1bec31d86510ba61efc36f87850f4630b403480c701ca03842628a4d07ea16144138f07173e399a413c8270a0e3b7a413c04f1d6e3a9c7698e671c12384c10d803d0836050c044882723e60a1c18682071d2529363df87bd1499209e15780c1110e23ec4134c2d8f461bec3288c2d00a20154029872b0e6e0cfc75b8ea71c6e384c7498315050e26d2635c0eb024130b63df87bd010a2d6e29c8a4d8b4a3c1c3de8a4d163716242c5858d1aad29363df87bd1147228c505cdb30b1e357a451c5910b26352a266c7330c76194430a899d16761a145268703099a228a4d0cd890aea34b2451c72b0e461ea439b87b10f7a1efc4518a0b17e226840708085026614e40a88b5b16352e7e2d58f02963703843df87bd018a13242d28087012e116c74e8e5d1c46380c06b8039015a2b6e0d78815a3d620524d0c72b13421cdc3d887bd0f7e228c5058adb1d26384c1438ea695b70eac1034a0b8b86014c02a8ae516362c1c19f86cb0eca276451b81f50b1a36c42fe49a19d96228e1cd83be899b13341b287bd0f82228c4d08d1113570e8c5e449a1873e0e7460a48a38f7a1f04447cc811342332a266c7330f461a1452687030c76194430a899d0ba62cec348836d06e60d94266888f238a008c0f48276911f1a14381869101ca09ea266c5d303da13343e08a591356228c50544cd8ba607b42e187bd0f621cd43958085098a2b6c20a8c91099a046c5cf888f18ea30b46354b9f973e30b45d34c918f7e1ef4648888f172e2e9c2cc8b7a911f228c4474c918f7e1ef463a8c590b3230ea56dc7350e562b6c08d84cd0b0e146c5ad44cd868a1ef43d887c11d2e1a9444788a318ea31ac3b284cc91470e3c0e68e6e911f1f0461781cd1cf9133678582390f7a1ec4266831b111e22544ab88b5114625b41bd838f18ea1b2c3f344cd8f7e1ef43d88cbd1996324436587e70aea111c2664f0b858e0b246114e9796be2e7c5a68ba70ed20b2436587e706363a0e4b388919292224256dc7bf0f7a1cd43958ada9c531d346e7c949127b24f438f4adb8a422d6c56d4dc79096207e4a7881e9ae325044274b5b8f7e1ef4585cb0b1b9e35c42ca8dc0949b1ccc59d872b0e4629343d4837316b530b63b286cb0a4230b428f4db1a4861f9a616c58707ee1f9c92185fa96b718ec39587230f5230b43e08365076e4afc8e48a59160e276451b83a116b534d648b88a6985b1ef458d8373257d29363998651149a2cec3de8b1b185a1efc15f80850a721692631c39d199530b63de87bf1b9e3c1c2c58d709737254440a4b0b9616165c9604b0b9b62166c6ae4a4d8f7e2c2c5728a4d0b263572585c58d158a293659d8f070f7e1ef42d28539257d27fe1cf89a187422efa399c99d16761ccc39586850e461bfc37e87a725aa08bc07389a113fe02148ea80570c1a2e6c58349a1934227fe02180451e1639f42eb8ed293f70e4c1c889809343039c391872b0f4e08bc96a87bd0e661a143e0808523aa008c02b860d06da0d9415c83b713f62e6c5268b0b13fe28a44d081cd07220e7c8494b9b9e163a4c2fc8ede96b707d4741499d96761ccc39586850e4638a44ce86450dfe1bf42f387a70bd208bc0738045010a008c4fdc22f06da0ae40f2499d96761a144ce89fb045e194437f4b3b8e561a14391864f0dfa292621e87a493f726747148a49259e1f0476382bf13f529264ce8e290d221a143e087030dfe18ec5cd8ec713f6039413d836d14922d6c6164a4987222cea4fdc36d13f64714523839113ed27ee524839113f52e6e25687bf0f7a1ec434887c11bb2371c6828af515ee3744042836d0d9603942628c6304f6358469a8b9b03da163422585750d5608e41c78e6f2406096474b499d9c521cac39187a70ca2193c4ce52cf95ea2bdc95f499d9d8e4b3c4ce838f07224b5c5cd52cf8f824b3c1e0499d8e6e1a443918b3b060a01044ce8af725b126761c9804125ae267496cd2bf07814b5e15c83c0967727ec63189f70726021495f8b3b016a09ea714c7370e561f0439192d50c8a3b1c1b987a91d6e05441828e2905c6318c61683c107260ae459d52d58e561c8c3d292d382a61e9a5adc39516b54b4640a895110712b6e2d28f0695b32b6c56c8084a59f292452392bea59b01940e892cb90ba2022964d191111d4b1e2da8f02901b2034087892b10612386405894111c10aee15d808490bf250442f4afb95f22bec04252c581c20212961c15301094b062cc8d54a57f)) (q (ReplayFast.packedGroup 6 0x1a3412482470e7e137e26e84df0065417e82b91170b72447281fc68d0d16029491f4fc9831a062404c80ba9f071b2c2fe48db8f6a1b4425487e722f2236a79ac3d108213bee392872d0f493b7e3a886450f49374635281cd04c535762e185c51ba12b8e22284b109512a063b287671b6d29767ce8287218d296e2c985911aa9179e3a891970bcd292e3ba851f0e4e1ea24fed05f0bae40fa3d7c5930b1a35723d6c7ad0e421eba4b9c43308720f5a4aac5390a4123fe036802303d10d9e3bb8367024e0cf2402c7b3100922868bd8906806b0104021907d006922264c1897d073a261243cc5c50d9e1db483d47cb933e260c4be89850b8a1b3c3b681f504763bea01ac4cd158221e40228733111200d497287cb135e27dc4f08a0d0d4221f63a4887184761f823ffc77715c51f2e266803525ca2b0443c8889008a1ccc3a587ff0d521f2c4e48a4715f208dc3f0c3a10fc11f2e56084cd10f2222401a87ff25ca07343e58871136e276c1cf92f290e321f445047cb899a2b0443c8889006a1ffc0e68871136626dc1b282390f9521c656084cd25ca2224450887107422b22438c237039a283c1b287cb8d521d2c3d987cb12b624d443891a3077d228602181cd213d1ffe02287330ffe3b7c4cd47ff8e964b9443c803f00ce006c02180750d421ffc186820125b622844be89b713b6272c15c8279073e1b2c11a82a0914321e479a887d873a0e8c52d47ff807e010c3ff90c290db23fc4aa47ffa5ca21e479a8973074228e44d682b914e500d656084cd10f222243d980450e66019c00d8075073600d4186820125b621b44d789f713c227f4350823b05920dec0fa876d0d9e1ffc4f2486d80ce01d400d84cd158221e44448035061a080496d839b0f6601143998fc90d5221b44e48a4715d208dc8c681f50eda1b3c3ff8a8090db27042668ac110f2222401a8fc9039a170c00d80170d521d2c0338075061a080496d839b0f6601c401f801d0086011403b8237149646344508963120e21b44a992e30bba09a43e886870db215cc23580c5082212545358a5d10fa29d2525c1cd25b6010c7c18a4aa1874b044be507b83ea17f24b9c03f00864b044c24889807e010c96089fb13c20e544c24035873621e4022873320f61aa401a89af13ee277c4f082370e920eb450687e18da60a863d987e0806b1aa41cd87b3008a1ccc01a87850e960eac5078a2312e626cc11d82c7231a170c0e688a112c6241c43688890bb6177413182eb05e2087421382a1217704fc8f9507b807e010c7e492c113013f261cd8f3590f200fc02192c10e961ecc022873312fa26144cd918d0d42201243cd2df00ce01d400d8077003a4b9c10092db008600fc97480450e660e9c97292f510f23f241ca89af141a27f41d181f520f6097c79a4fc98082010c4be89ad1302267c1d181f520f60b9c7e4487980ce01d400d8201007e010c02292f725f21da485d89af13ee27f436982370746170c0fa90c320f63cd42eb82590bfa21e414a50bb80ce01d400d820125f6272485d8ae8a5f7073497983a313814be602189db141a2be458492ef839a4bba97bc97d135a267c85dc3a303ea42ea97ac043007e4ba451189df1366260c35081cd046e0e5497a82631366019c03a801b0402010c979828521054bd63d98873116a257c1bf52f38086427a978c5c3120e22242ed82eb0c2a0d143d352ef83ea41e2976c7490d424bae3d987caa5b7173496d52e98572090c13c52e78eee0d9416983a51cde0cf493282030c761b5c3d6860b0a1a103a972c7711c454b8e2e1890710da176c1318615053e1bfa970c93510e14b7e02080430ea646aa96ec84302b91f363d987cca31b08ec8c652db8c761dcc49252d98c764b5636b86fea3fb13542cb85588fc31f2c8fe87e091b324d446c52cf8b2e1f7a402c8051141380e02080431c054b2e16e873e9b671d4c6d952c78f7208ec1ce837aa5830ae413f52038082010c83e51eb8082010c8d5509385d624364868935111941f61b683009f0707d48414f03921625244374edf85723b7a77dc5fd1a6a0dea76fc043007e09fa769c6890e053ade43d88a6927b2524269893c9b67010402182cb1b653a762eb8f089d2f08347464b9f973e019273ec065173e02ba737c365074a0cea711c6d90fd52b8e1b283ab067529ce1b2899d87560efa43ec2370d4a073443e49258dae183248ac5a3251523be477896311fa16ea43ec7650da21ed41d181f51f0641f4250887c91e30d943bb87a68e67172c39947b1922a252446b47338ea219142f344cd899a00fc02180450e6618ec30a899d0f7e1ef43d886910d1e1f0449284ad0df609e453984950ae623c45718e231359380e1b6830695c71a843df8e23131a495c4cc48f18b862b8c58c8a57160a26a454682390eca1b2c352858d089623c44ab88d51226259425485fd0fce0a3c4eb4a738c761efc3de87b10f8229cc56086a30b861efc3de87b10f82380a711c03f0086388a72ec9351219388e7538e7d04b23822539c5c314e61a84701c7491c052496266803f008a1ccc31d899d0b861efc3de87b10d1e1a143e087030922249435087490572380e51f899314c22b245568a9d072608e436584470af2496a6d9c365060d24962e18ae31632295c5828a730eca1b2c15c86a3088e26a44eb8239074219dc492893512d2) (q (ReplayFast.packedGroup 6 0x4d7e1668304a6bb20b4403535b83c64d6635c85eea6af01e42a2535588a64d0a9a9c17126994d4635e87d2a69f090c1c2534d88a615fc2b748e191c213029a5c9650ffa1f229a4c6a10e921f229a3c1d904ed4cd63b99334a68b0f3c1f647e98ef21b6c3f453438d7e02e42495341a312155c332866d0f9248943ef533f86da1e9a99ed17b0aae19b43ef533b8c2a1e9299cc615266f0fdc30553358c724cce30586110cf24cae923932b04014cc691292eaa65f06f40f2532d82e245d2995c1b90bd14ca61e6840ea57715ec97384b125762572993d06920ce12747c05325844e0802991c95d0f914c869298556a63f0f7c4598064a63b1ad43aa87d2a6371d142ec53199ae21e3c98bc90512854c56835906709da3fda2f3c64b0bcd0fae35b83eb23514c4e1a28302a5ef1ad497b53118e9e4a3422087a8a61f1ff44a2530d82a61512985c74f25654c261198656a60f1d1430c8790a60b090c1c5530389ea239c47952fba5f6156a980c1cd11114bfe83b906b0f1a4142443c809110e0aba97ed00f09da44ba97dd1ff0fa14be610f821112914bde3aa91a8a5eb1dc43f452f38aea111c49352f18aea4aa2974c2c707054b9e2bd92e58d4e1f2232ac4b10ca94b8e46c88f4a583160c35d87d8a57720042dd52b38d76160c3e952a9888e155a950c8d915c54a6611481eca51b1d3c3d352338462195a90fc44b0aad486615b82b301094836404888705614826353857b24d5481e26d8568a3fb1a843e851fb8a561e3a8e0c23b0705235e46b88e709e946e611b890aa36b0f3420948898e9a4bc23e5c8890f9539f601b8e7ca33b1efc95d518d8f6a4aca8b8c4452531441e36a92089f071ed490c4875854621d2737c7bf220d198e33191c08bcf172c2f34d718ed64a82635c7bd2465258e36991fa92af015c8b8495580ae46e24a8c5992339253e1cf91b48cab1b3432a49498b8a3e0a4a3c7b9231925060258c6a927f17146b849158f7a245249cc6b3258124d635992e892670b4c737492b8f6a47f2494c77512a9249e3db92a8923f1b2490f491d8d7e4832488c39d240d17662e185d88bf717142fd41d1807607420e9c03b03a5073e01d81ce87c300f41f043df807a0f7a1f1c03d07c502ae01b80aa815b00dc05640af806e02ba091c04b024504860258120824b012c092411f8096047a088c0390221030602480c08187012406141f9809a07e20fdc04d03f507de02681f6822700e408943e5807a0f920eac03b03a907f602681fc821f00e40874403809e100a202c04f080910060278400880f013c20347e38f6a1f8a2fec5c50bf90f2e4ab83ca836f255c0db490992ae242242cc96310b121564b18854901f258c407490592c6244200ac92b0029230649588c090d324ac43448619256218240cc92b103122164958884904b24ac41248e39256238a465c92b11951fde4a087f69193250448e48bf928222fa433c94110cd20ee4a0883a905f250441748b592822322408c8b51021225645a889490e722d443948eb920a23aa469c90511a5242e49a928c90a724d442948fb926a24ca466c949128d222e4a4888a9187252448548b39166230a45ec8b3119922e647d891e916323ec458488791f6221a435c8fb10d5218e47d88628feb25443fa48b792a222f2422c95110891fce4a787f290cb253c432471f927e1c7a42cc9390e3d19de494867690af249c33b43cb91720f2a42ac8b7079506de42a81b690a7215c0db481190b206da407c853036d019640880649013203c0324807901201923fcc80700c900563fc80148ff71fec00a47f78fee00523fac7f500294b7e0e285dc915722ac45a92bd92da1f9a93dc7b524f50dee3dc837a87071ee41c143818f720e023e4c7b30f911f463d987d08f9f1ecc3e747e78f6a1f9a2adc7b70ab5157e3db855e8aaf1edc2ab45598f6e15622aec7b70ab9176e2e185da8bbb170c2ee4f3580ae3cd24b9c5cf12e54a8e3de92e49c471ef47114e038ea6380a492c5cd12494a0e35f9282899b1eec266528b80ae4af28d8c7c1236149e63de9278a4c31eec93052898f7a4a2a933c7bd2511180e1118602a48f172c93351f7808247da91ec243248d48ee368923aa3d31efc91e51e58f7e47a28eec7c123c9474611091dca337089c8e8420180aa0802101c0550405081602a820484130154104441380ae104a20bc057082d104602b8410881f015c207441580ae10523f6c7bd0fd91fae3de87ea8fdf1ef43f747e98f7a1fa23f8c7bd0fe145be3de916e840f015410341e78086079a2b6c7bf0ad915ae3df856a871b1f041c645718f7e15c22b4c7bf0ad115be3df856e8afb15f48cd47d78f761f5a0e1c5d103850f5e2e783d6818b014406246138b9a184a098c053026102ee01f80ba8233010408c45e98b9617a22f6c5cb0bd918462e686108c1f1734307460d8b9a1832305c5cd0c15079602181e483db010c0f641e9808607a20f5c04303d50fbe02283ee87db01141f643f3808a0fca1f8c04507e10fd602283f4870b1f041c243878f820e1a1c4c7c107110e2e3e0838a86ff1ecc1bf45eb8b9617aa2f7c5cb0bdd1f663dd87d88fab1eec3ea47d38f761f4a47fc04311fd1cce3568732a4cb1efc95151a380aa49928bec04522f9465e12d82571e611fce3f98014a2f3028c34a50c38826173c1e9873ea0f7) (ReplayFast.packedGroup 6 0x1ac426183e7092145d60b8857f22e9540637c86f30d2953fe029805103590e360bd924f02f653fc1c6524f8e7a493aa7fc693048e092473754fd85721bfaa7dc76924595266a4c8942a9f300b40f454f78dae18ec37e54f58d42186498954f38ece135438354f1a6621f7a383c57726811c1638386790e0935c62e28d70a9df1d3c93054ed8aee47fe3e491ff243d53ae1d487eaa9d31d842bb852b29cf1f24987878e8c3b086430e54e58b3a1fc298cc6c70b8a186c98c54e3920a254aa70c95b11f61b92927c57108b2493aa6fc4db0a354b3e3b392cea9bb11142525271a4e205ec349838ca9b7188c3c754d982f60e1a9e3c7c1278d535e957896d245953563ac81e30605529ea5385da9103034c15680ab1736220298bc78f262e17eaa69d22d0cde0deaa68c791299f233449854cd8c6e1b5c37e471f92161c7aa65d3f7245953269a283ed079a146aa63c22d03d9531631c87aaa98715dc90f88f712ba1f3aa60c7bd0efa52fe165873ea97b1b14a5dc69d09761b92a5cc23906f552de14f86e6a96b06e4100548f8d8a1d74311948f245952ce1ec8494a62725a44b38e5d119a176c3c881c5262552c63988302a937526c4b454af83c61ae413b4909921224baa06d40d12cd52b621f84cea957188c2ed94a70f2152a631185d8a94f24244a254a58dca16cc3c754a3a2f648b2a50c873126d527e16881150609527608b9218a93723ec3735499a2f61f7aa4bc74b07224baaa4ad2350fbd4b7e1ec92dea92717e48b5549189b64d329c1c6b92705523e91a86e4912b21e40fa8919112a0c7aa46c3b50261522e5bf857717115226328803501091e5e3ce87970e7d521e14781f6a90b032c0d7548385ca073aa40c13128ff0414081873e80230044004849d018651f62008829917a20a2a3dd46d0ff14e460758110892f19e43438490891f195c9c8865c8917125c33f848e88fb122c23e8694a8f30b64123838aa8ef04441a79475913e20caa39c41b078a043c41a83dea8e31ae42f4546f829608941948374a8db20dc08f546b81a200dc02580eb10191bd6340869309251bbe37a86ef0d2951a617c8118a8cf1d642f74841917a2102a32c6db0fe118962dc91648c3b013401d81b30c3a07e4432885b0ff218940e8546387be5186459881ca8bf039c268545d80f2150aa2dc48309a1516607284cea8af047c00781f6a8ab059c2b554538afe4d52a28c4350829513e33c8687092551365c3852b16f920d64598834a59b1b8c8b6461d8076187430b92cca897020c03d84cea4731a6c91c54498842202aa23c2cb2825511633f869304ed510e1b483b8a8831d5c3e9543f88f2121434a4341842e00ec025813923e10ce61a0873106710d5611984410f46197202dc1b300b60174435889f10c607ec1aa861903a5503e06e940ea87b178c1f84107820e1cfaa1dc0eb021d50e60de81e8a86f08b401680fd05fe50d62f081e8a8671434994432b89ce14f2191c32b06461cfaa18c0ed021d50be28a840ea85b20b4087542b81d6043c4158837128150a6432885aa84f218c4195425862a06cc0fd541d81125072a11cb9b1041508603c84c8a7c304449f08120a83f0f341f6541d81865074410484781e6057c090883b108d50765cd80aca837022c055815f1086204a19fc73b0e5a0cfaa0cd22d282f464c1bd5415845207a291cd2390f91504e3bb833aa6f315dc2c69378a82304dc7e180f3104620ec0904923808a248aa07c097017550364668790a8171d343a28c48a81313546c454078ec214ac2c484f4a80b197c91654038ec61d84659540181e6047a9ffc0cd0196412a7e1c09101853dce06c80cf1ee522e601c803d00763f0a31ac809117218d29fec4df0a3d4fee3b29269248624fa9fcc23b053146d621791b4a7ef23344b353f58366073a9f9c26f03cd4fc671282e71cf14fbe8d483eb23694fb63a4926aa7d7011401f8490a7d31da49ce53e7a32a16fa9f2c24327821ca41c553e382224f864168838a7bf1b4c3f342ed91160bb29eec21923e14f6e1d4838707121cc434487eaa7b3206441853d78eba1f8a9eacd790a56367a9d5c77727554f4e35387cea7a31c543368556a79f0b1418d53cd92d625749e5c7e50fc6197c38487c8a79333742588cd2a78f0b4c39f53c58a4e4cea9d5c75327554f0e3ae939ca7831af43ea4f838da63e0a9dfc2d3074a0e129dec1cd0e9a176a9ddc3a527654ee638b87e6a76f0e444a353b58da61f929d9c365077531ae1d4936318d61f529d8c3650e9e1ea29d7c7570fa94eb616a8202a7570d7c3d453a985960d7c18153a781a202ba9d2c1cd05d54e8e0f18308a743112c36a84aaa73f492c2ad539d8f9248943f1539b8efe1cfa9ccc75923514cd63a893348ce319c42ab537d8e961aa49be53978c2a21e29cac7710fd94e4e35487c8a7231dcc309538f8da6302a9c6c773270d4e2e3ba9386a7131dc49c3c75306da1ea29c2d18924814e0e0f185e8a703490c43c537f8eda07d443c9213a4260c629bec3950fa14dee1668386a6f3240c3f151b98daa46e29bbc24907114dd630a860ca6e722bc4178110a6e3036494ed29d035d4dbe041807f0a894db63a192e6a6d7112c2238d1aa3331d4c8cc53698d2609ea9b3c4d51af14d96112820698d719e43408c6aa6c71c8439487eb0d120e129b0c07909a1)))) (q (q (ReplayFast.packedGroup 6 0xd9419e55db8d36525aaecc74329e1575e11d894ea40f167c90355d58b421fb2ae9c135287557465cd95a4ab9f1ab42f4559f890202ea084d59f023d041e0848106ab9b022406480acab971adc2f455c9878a568aae3c1b303ed571601e842323e1504604880cb026e50442c58846ab8710cc0425579812255e2ae0c03701b2562609b9588ab7f1e6c3d080fcab7b109c94e55bb8dbe131aadcc02f2b7120ce22d83ec84ff20cc44f835884eb09d4340827eab731434207542d90821012476c7810cb114d629a942d11d956de0a987a306e956d63028435082156ce0f2860703d156c60a987a308821502ad7c435081d51b6a3681ae8223565408855ad879a10bc1f655ab89021322ad4c4390a79569e06a84670159569604580acab47107420055a1846602121abc11f06ae567e44f883eab3b0324233849f2839566e04480c90185566632286ad0dfd4a6e0d7929b06ad565e0879595905a21340d7559381964a72ac8c433081d563e11691ccab1b1df43f65449809e5122ac5c1bd05b951d600b801f01090bee17d82f30e7d474e09f82e323a651d4089558980964a72489c93b122617faac3c2330cb1561608c82f505fa1cfaac1c13d2861027604d809d0d2956062f183eeaaff127c061543d887650f2abec28f0181544e1109512aaf7213c0d75579893a030aabbc33123dd55d603d8083017600ac1f6480d80722032201c3c50bf2100aab9c43d09a1231e20d83c508020f7c45b88c6aae31d0c97549a1aae226842bd8d22aae315dc4d0556f89da048223cc0e508f2027405d556d81da0b94088556b901255a644f834ea7bb00ec09d804b085a4f72ab3c415082e01f401580c4a37701f48dd5565841a06cc0e95563846608ac2f4542b826a50aaab0c4cf09921ac424a40a181420312994c42f2651470e07391c2aabf080c01480c4aabb10dc23f83ecaab702440604dfd9bfa16e46ff4e3f813e48fa71ece3f0b7238f2aacc05300aa0cfa754c053020239ae0b1923e9c3338647358ea905ce386a70bce170282395aa9cc6bd0e4a1f52767cecf2a72363caabc61b1b19555623380d5015d5516171813f02213ba609a80eb023d3b3e2e695390c4618646cb4c618b96173462ecc5d18c2186c62f4ecd9d9a3b3c2118ee89d2f551474b8e78aaa70b9c9fa4e21828a04f471055519062043aaa7c043007e09f2aa6d1f10f1a22741ac554b81a2552604580aa9c3b172c2e8941498db05442a24c6998da31a270cd5491c3a0b8470c554985c60b9473655479d7616e475e55458432084c7344ecd8856109c766554383662d6aa9fd53f100d550606880d91bf954fe4168112aa4b0be4a994ee7812e0312770c4332a4939567708e571cb616b472a4ee1aa7e3b842d78ee6aa7f16e42d88ef2aa7b054c2198544aa7720f40905523aa462132a47c699291d54e62e585cd1b3e54de6c886171b3131b630b8c6caa6b207c060546da8da212aa99c5cb0ba2466a728c5d71ca154c609b81209c5f013c0258e2eaa5f1cb439c85cd0b9e1044290551d9dc63964a8e8e569dc73b8c2dc85b71de13b8e77185b51dc154b62e585d1045a07a2a95c5892a5313542ac55278b96173c1f855258b9a173c2838412aa472e6c05555219df23bb42dc8e64aa3f11fc21b83ee856b0ad411986feaa3b16cc72a551b8c2e543e73c8e2505ca3abaa3fc43701ca1204268545b81ca516aa37c0e5099150be32786fc94931cb4392843f14914e0e21987a4a52b21943fc519b845607a28bec74d0bae0baa861c223040533ce21f86fb1577039c2674a978d8a1d74916479d8eb24e0a304c59119e50cbe025832f1ed5181e35c91a88bc305342868130865f01347c7804f1f460cbc30383291f2a17843a986091f521e7421a8aba8f3b1d643a9804d1f1e013c7d18a97157518260a6850d086615022f0c04d1f1e181c1948f95065e013c7d191f71ec617847d4814d0a1a10cc2a0917d0ea21e747cf830b0c123ec22f0d1f71ec601347c7860706523e54197804d1f1e27b41728f89061617843a88abba1863ec2303c04f1f46181c2868fa90a2a3ebc2d78f80952f089c94a49f9879a0fc2303c32f009a3e3c0278fa323363ec44fc8fa9285e02040418131005a08143038abb0a562a5aa17c9f91f52013c7d1804d1f1e466c7d8942f0262052c7ca87ad218550be197804f1f4600bc01684130c0e50bc3ac83f11f3e2aec553878d0bae3e5417d8f88a85f01347c7946f1f2a430e3c68aba8bcb17941f84607809e3e8c0268f8f0c0e1c843a9917d0ea2543c7cf8f890bae2a9a4fcc04f1f4601347c7919b1f620cbc0a684330262150407c875322fa1e843a88f631f3e3e5418586099f120b942eb89f8865f01347c7804f1f46384c708942f029a14342198541065e04c4017947f0c12104a197c053066e0cbc19487a70c0a430aa17d42f1f01546628985190e7d50bea178fa8aa2f0f4c20b5515844a0812a17c04d1f1e013c7d18e131c2216e42d78fa71f5e10c4a178515082a00bc01883d30c121cfc197813100fe08028fbc14923ed544e0dc81e4aa23088c1188610a80f1354a034baf8e961d245d7550f83d20c2c116860c85b30b641238384a64b184c992860aaa1b17bc11691a8aa171adc1f485eeaa131afc13e54a98e8a52a2a75c77129d5541e07383bcaa0b038c0738490aa07) (q (ReplayFast.packedGroup 6 0x5bc61f8848aabff1aecaff56ef8d32188c37256ed89661b92b75d4a91213242437256e9914e5b9e43d88fb052a1b9c0f79374adcb07bc1a2833a8ff7218c3fd56e38c2a1e72b70c6db0ef21832b6fc0fb02315b76058818aadb719fc349827cadb3010c01f8274adaf07bc30656d588ba1baab68d4672da217a2b69d35b0f3a5b4621d83eca7471d649d156cf84ea05f418056cd8efe2492b65c0e301755b260be827ca50f1aac485518f8d8e4a1a244c759231d11ee23d84890d2952ae34c94aaad8f19e4343848cad8b1b2437356c38ee61832b60c18d01c63f228c7c6b72352463c2f456bf83ba00cab5ec7510c724cd42f485ed085e0f3435b83ecad77054408c56b980ae103401956b7844a080ab5ac6870ae15ace256848a920b24144964dd38c36374ab58c05300a206aa1eac3d509c936fe6e68d6f0b2a36fab57c65b0bd15ab6a86808308765ab2923d24704055ab60f285e8ad5705941c456a982ca0e1ab53c69f04cd463e0ee918eaa1b17bca8681e4ad4b1d743b38d7aa6434b3c26a859726422592b51c2b90d661c0ab50c23b0592224e0fa8319052a21ec449569fa13e097c7a754b18e4252c29a3c241268d5a7672e88fb0bb6095c373569b8c2a1b9ab4cc0b903155a5e0e29250ad2b19bc91656938eba1da465352518d421d242ed42d18e7a0b449288570ad235a440ba856b0ada138c22c8032ad23138422b8568ad1f114c05c86bf09295a3622991d6ad171734557923ead130594b43c2cd26095a0eb41873d0ad15a16180944504ea05f42b756838ada15a439384e1060607640ba4095859208ec4b2809523220e0ab40c6b3048609dab3fc6232cfb503454b567b8d5e388c39087d4acf308cc32e549b8d8a1a6454b8623293559de35786bd1709484e0fa92132ceb186443c56738e9a188cb2a54158d7e5424a0a827aa5f7111c2bc92faace31b243698da2acdf19e439087eaacdb1a8c34c8d28acd71ed4369823b0742242c45388f52cd30e0c38e855ca9a35344373566782ce15c2b32c6232cc1598e6208447186959861d1965527ee2a5ab2fc395046e0a8c1bf8dd12cbb21cc4af5331a66248b2b2dc76d03ea484ca5c5659a92e4ab49db54b98c2e21e2424c2c7071e52e204ac96912ce242c4488dcf012a0c6407b8555079207c400a884902bd595e15c8becaaaf188caab565586921d8c3c849138b8a244aa44c64f291158263da9608a6971a6c9a5519d8d36467229ac1410a6956160a79584a987162ca615477827e51da98cc76b263141ee3e0907aa2e31a748b854d78ed2535aaecc75d2bb118262c686088023033c008546b826e51aab28c143290922563b68894a7df1adc9f7541f886e507a43ac6c910e958fe1649650a9f71b14a7d5633829a58caa30c23128c1586609f9618ac1b10dcb0655f786b657daab6c13f2ad955e60679578aaff033cabf4403884e100aab7c13b2add554e1069552aabf037caaf42b58d660ad2b1ac13d021d5076064941ca907085ca4153078ebe4c1a42ac5c710a906de2e481b690a71724429480f8b92203a408c5c910210f2e2e383caac3b1de4b1f55b7829a58d2ac0c22d2c3950d61169434aa6b08ccadb5503887656029fac20d27e953362289502a9531a64a545469829e51a2a23c35f288d35c63668d70a7ff1ab4a6653f384524fca97cc0cf27fd3dce06d8f7292931d9497c49418eca252249fc135128124ce3b2893e92231ddc499487f8f722442157c0cd055e54d443f54b5844252d2050c0df01410cbe024832e93f310bc4fc40dd81ba3b9ab29c4392a4d51963bc9464a6b71d649ad44cd8cfa13328e8c04323a1535e1cf94d712c1594611c839f06f558262e2918124d14d2e9a594faa5730b44b0452b7a49a4adc0b4838aa33b4cc4a7d416b8172172c229919d092a1a540b5816f07d24ae2944c7712511593e32383eaaa171d640f1891d2a160914120803305a20454184564d8b024c72b25c4530afe15b2b24d5ad0c15591e2c1931c922b1dec48a56458ab6492c3f356438cbe199ca0c54d585960d6ca6a56418f02184ab1fc5a328c958f62208544a58708bc961563b84520792b1cc43f0df658de118865cac6b143c098563386521414098563187da572c1f8562f916e246ab16c431082958ae041807d04de4fcc01480baac531dfc308562781060204100802d02615896025813b10154e660f2939903cd588e10985d72c4306cc0e8561f8ea217a28bcc0df018a02848bc54618dee09c4160406380c60174057946107c158762f181e8917f1acc3804007807a22fc405800707bd586e40a91e6ac330b94089561797365732b0ac2872ab5584e22d84c8ac2300941f8560f8cf21a2413b560d808a03942408085004a0fba442c88510a114963ba8524ab3f0394acf51c38462470ab05c0e704621bec1605609859e00cab03c03103cd581607084c8ac071a9c223857908d94b26164831f25920deab00c77b1c4557fe2c19440abfb05b40b4923eabf7111423655f9a46e1baaafbc2cb060557d6393872f0f5157ce2188410abe3207c41b80c32bdf002408f545d80fa5172af6c6c905311c4638987110ced57ae8ee87570d021f4aaf4c96d0fc9579e31d87aca69f0b4c1d2934eabbb0b4c1d295dcabcb136c2ce8568abc70d6c8f155e18e520cf2aefc6b104621bec491848cabbb) (ReplayFast.packedGroup 6 0x59161c1866f0cea5912c28c7192f9521fe164838310fe08e4594584f8e8a1a8c2ed584d8d7a4eba0e8c1b303a1612e29585bab09310b440558478cda157ac22c7630e86590ac21c58d25e10746435886303f24c1c0e858418f0a2e04a2693072d9a2e0ac1fc4bb291d60f60ab856ab077164c25a85bab07308e4c1c58338da216643f358158da2166c3f358138da660cab21c2c9073e590c9759813302960e636294d6b06f19fc34386feb06b01ec03c837484e309ac1388694b0671b445f0583184b63d3ab4ad695070560be8f783c0b05b03ecb5d582b8dae183a0aac129022e0dac0aa58298c7a1dfc36b840b0c15609e1a283c0b00f601c0c55825a45a1b446ac582381ba0692aebc6d32bad608605981630315122635b875923520fa42f481dd0912137c95c811502c204b4085581f8166115424958198d6e4934c0c8032b03b059c0c4581b829204c2c0cc3e909195d764ad92391cba0a7cbae9250a79f0d249e758178d5a5afe3ac96beb02b590c998581392a619bc8db8960b02308ecc04539b8b9a4e6ac07c77f2665603636b877f0c6e182abfbc0212fed5f0e15c92810d125f0ac05c6b30dfd560635882b92f86560437f580986f64ab43e857a78dae5e9abe1c6b305721bfcb51843f2fde0f02ba6c1e32e99528ebe186610cd2528c3e4580782ae21fab42d74d2d095bae31196eaadaf1b6c3bc96d6ad3b188cb4e5581857215fc05c92812d1e24e41209580b00b222c17558038d624faac00c57f2d315ffeb5c8612affb1604996527387121a24939544f8cf2513abfdc69b0f91513ea2797f9892a10dc26757f780d604629edc16527b55fd611791deafe701e416057f185724a0a1f3c4c307ce1232bf7c36b06d24afc04284c50e055fb631b8488afd7014c02881a285db0bb44ac57e98a8a1482bf3c3a32ee94cce8d495ad26655ea6bd48a96a737136c9cd57c9873e0b242b4856f0b0e055cbe487e2afcb1604bd957e38472535a15ac22b2c1e0ad2bf0c239071e535abefc44526731b9499c84a48ce325644a98dcf24fa19c269ac61b10fe34d443c57dd872a4cc2bedc14b02615e9e35697a6afb310fc264534b8d8a4d2abebc5a124f15f562bf91e4afa708ecbd257d18d0e599ab8cc59d2e315f3e3bd9768af9b49dcbbb89670cd2373abe5c7b904724a1e2229286af93464c1c157c78cde0e0abe2c227040d49c60fa971aa49f05ec2cf924f24e15f0e3d9893b1b9e25944ac9404af831b443ef57bf8eba4a3ab7bc7550bde5bdca86492b9256492e92592ce90af1a9442b57778f6e1f7c4b3977712c95ef62e686531e113c0e7818dd0921b07349de890d05e150661d086d304765062bddc2a329355ee60ab818aa44f0eac91357b787560ef22bec1670af95ed66e788f30aad5ece35787d8af63474419c57afa36e241abd6c2cb06b60cea955c5a125555eae1ad83baaf5325948c88848af4f18dc37f57a58daa111492f57a386c60efab94c44b2e515e8615c83bc9abf357c092579f81b25e7610f929caf371a2413d57998d5a46a2a02d4050f915e5e1f483d6928318644a057958b3e059c8cf57938d6609eab7dc5c52df55e460b582b90d124a023f0c39304721aa43f052dfa5be24e2bc7c3a12ee905c60b8853eaf1b15cc22995e4af1747dc0c257898afe5a3aaafc1a92abe0ee2b57c69912155ab60f296ad2d5d557e111955eaf0f088c160577f8f06136c097859f0a3d460611d9180a9cb5dfca7251e582ce4792bbfc1672efd499eaf2868724cd5e16349845708b2553c01957838eaa17a2bbfc6872efd47962cf91e4ad7f5b44b5f573fa3225cfc8bf57818b0e4e72bbfc4db0b3a15c2bbec04300820c22a72c77b29c95dee3699330ac931b5c31b964923515de60fa85feaeef373c9298670aeeb1b4c91657738da6528ea518952aee3492c90f429d817a0a72bb7c1ab034e027c062576d8b8a112cb7d516f8b4245babb5c77d076a5752bb4c5a30fd9499e2ce9266aecf1df41da8e22a4e71dec2d19272aecb1684ab0c1672c954fae03b8045007e01c4ab093eaa2df0ed48b7570f81d604d4b875763ad724c92bb0d6db09295d7e14f975d838a09d21aec2cb022e0d74182575b8db6182abacc43907e95d5eb808120aeab0a7c37657538a1214eab68c045008617bab5fd6bf2da15d461d99744ae9f0ecc8d8574d84ea060c180574b829e0462ba4c5c50d9a112c4855747835247dca078184ae8b05949bd57438d161cfa168c2cf05a15d0695c873eae7f19cc38d837a90271fcc409435f8eee1d4c1af87aaae7b1adc248573b8bae0f82b9cc03f0082061ab9bc7512a195cd6166838aae6710ac405573182f60e22b97c7730c155cb639487310f555cae222890aae531b5448552ab82ce4aaab93c85f102e5522b92c05500ae184ab91c69304f15c86b8b89c890d307dc434883cae3f07d448f571d8372080ab8dc6c30c361d7c2fe57198ef6537ab8bc6b90bd55c563368470ae2700f401b8474ae231adc8d4570fa7c6047ab86c61b0ebe1e42b85c6b70bd54b2e017803125955c2625995faae0f116422b92b90066076418153a98ea64ea2b27c7592c9d5c1648b8d70ae0704541805701802a20f2b7fc5c50d9a242ab7ec4db0e7d5bee366925eadf300c41f4950cadef544c16a926eadeb1e0430856f38d8e5bb2a59c4432965))) (q (ReplayFast.packedGroup 6 0x24f423a49618b26344a45fd22d02ae5f1a409c76303be1d0c0b5870717991a463a186a10ff6268434847078e0e114c9aa968f086e0fc41e797c9046a08ecb2b92808e0f1afc05c839f0d421fec2e187072fce25a472e89ed0886125496f8d848e0f1fec5f34691a73a164c68b41df8e860e7c3b181df0d4e15ec973939d12a6164c8bd97e717b1077e0ef86911a4a15fc6c0469183be1d8c40941df93de05ac3a1839f0ec61e14164937912c21634a7987fb02ae34943838d8f15522a946ba86970172134c15c893904f606140ef81d90d221a243468245022a045c17b82ff00661cfca66877f010a196426288be92c749dc4b4891710f60e7c3b181f510f2187c4b18295017e48324f7d84507221d0c1cf8763291e1a844f78573273a164c61b49ef873e1fec16489ef0af64b9ca51939d12a6134c2c3859322f646dc916866f187260f41c149ef873e57b461a80b908a64d54b47843707e200c41e789ef282957b63fd8c40a91f61141c88c4293df08d4be447fb8b1a15dc9ce416bb08a0e443a1839f0ec61b1454b869b269625a44b385730aee15ec47d88cd0ff6529430a86c502d61e74409cbe91a4a360411d845326aa5a3cbe4843709c20fc20b5c9eb188230d462189ef0f7e4d5435f84ad02d61bac344829f25011fee54b8967119a523c2d994da84cb0a8c48f95ed0ff6099401b88132b991fee01d87fb2ac959d6026804b063d2a8e16487b92fce575c4b48aa312cd2f5e91697e70da22f5aa4ec6a72e552ad62e186a313d90ab61cf82c90f720ab4bf34aa7873e604c9164aa39b9e15544f649618d4e220e2bc939d25ca528c2a9895322f646dcb4a457d9b3659d45f84475847627b422197c8855b460caeb89670aaa373a04ac3933089001e1cf8095152e25ac4008967119a22442be82c90b1a001c3aa86b5263a11d4959857314c6297c3ca852b1a420ab45b1888324aa344a441ca652da21d8c1868a9b186a0d24b2a970d0c2a603c69342ad85921d8c1cf8a9712ca4644b2289690d8a6174bb88d12800f15f42c6839f012a2a5c4b2919112ce23343b182c915462584553948f29b612f42d996450e8a0e7ca47949b01b62a5c4b48e5d29521a642e189670ec60b243dc967f1b9e0d341a58007110615544f682ac954f34945c085830172601c5f44961873e5ea44b08c432bfe3492551c58d152e25ac400896911f62344362869d097615d4a4786e50dd65c4c2dd85bf154e18bc31680d730c525863a2839f152e25948c889690d8a1a7cb4e40958afa0e7c3b182c9012a1d5435a931d2da2498495985730b1a49dc55b8ab5156234a44b38965088e22444669253124e155c2ad870d09b2135c0ad8961170a2a6c62383492eae2fb254dc79d03c64d6c30a843b0f220d14180949d2e992586c288d42812b15f41cf876305921ee42c6927712ce2244466809512c2170c3a28dcf09b2135c26a8a9b1a521aec95985832bfe1c8462383491036595418c9307170a18540f78d970172184430689f90d0e125254dc57d0b1a49dc4b2919112ce2334448839f0ec60b2435797b325824ebc2b98a6314be30d4b22834902b65d5c5e64961a582349204ac57d0b1a49dc4b2919124a6259c466889112d20e7c3b182c9088e15d497992f12c8a1c3438c84d909ae056c4b086a3153659dc04a8bed13db1ee4369823b121502562be858d24ee259c4668891073e1d8c16487b924c24ebc39089ed06925954c208319260e185415c804d03de1bfc49286c1155602545f549ed919a224459a89e913da0ae41e08bad068a5d5a54dc57d0aea0e7c3b1881b30a2350c35793af186d25865518aa71b1e1abc9d78c4306925d5c5f448b18eae1f5a40dc74505920d240e68849071e6014452457d8afa619454d87552566348c23ad31d0ae61ad43aa839f152e25948c889671122222c4b488fb11a21b143e1876305921a7425d86e50dd61854bc191a9038a0f6423684750cea034c1c1896104b6552440b881b105e22c41cc83490e8e0bbc18d813528612a6e1cf98671b022a6c54f9186b0cf12eca478d80b0cb15f4c32875524c23612c32d86530ce1d142be839f0ec60b246c2967724c24ebc3908c41069261a44b38891119a0c64b2a930703de18544928d82b0d30e7cc34922cb0cf15f4c3392c11a45619ec32857d30ce61a63698be6b0cf08e42e1857d073e1d8c3dc922d2fc225a49438d850d5e4ebc61c58658afa3602c31c533253961863a39654aeaf1d8c18c831b0f2607c409d9756b04b0e7cc1247958ec616f42dd84bf097a617c18c831b0f2a084cac4585f869a0d2c94e585d8e321554be5c7b904721a7c4855187873e2a5c4b48e5d12ce1d8c16487b90b861d14a4d967f291e52a46e780db069a0d2c25e83c7263d15f62be97e52c9a16041cf816723ca461cbe5983f8cfe15bc39387d6af972a5c4b388cd0ec651043e9983f0e820d24b3987930a5635d2b4ed69d2c7d461e2c087632f9651043e987270e8215ac2c3927712ce23346bc8c470a56461abe5c67f0ada161c93b89691a52363c6a185c30da25f2cb3b54db8e8a536ac1fcc35307e310ac2dc4b509763462c2cc4bb1865615e2c9927ab0ab035c94e58538e8a5a72c20c349073e1d8c164896712ca2244466919106321e4cb2a884903de1854c2058518da260ccbb8985112d15dc6c1985992ee1) (q (ReplayFast.packedGroup 6 0x204a0eac16b012a001c3b18967119a07540ef879d26b61d6430a843b008a1e441a28bf1158a0744a4f823b15364d14b8397c883bf02540038c4a83ab259c466889112d2236404a8007073e1d8c16483492caa0c643c9861503de14ac5f88d7d0da6575c0fa84db02ae366c9a696291a5a351c1fb8593036d05ae04a800702d61d0438687450e8e36242c6927712ca494c9788d930d725b446258d2d03a32b14a85416b812a001c0b58d88836f12c4a6e416b8ec6001c04a81df12ca46444b388cd1122222c34885d30ad605ac126839f05921ee42c696452f9a056c0ac84d309ae13540e881b70f3a078c9ad8615087601143c787910a4e0d1418094b1022e2b146be95ad24325324290819f077106de1648763073e59d404a80071766281c11d94192eae0e641a588af10be1fdc0ea81b69027303cb668c0c836f07c40db41d18ec659d41a4965506360c643c9813b0242084c41f8839105a043c177803b2eae0742348c56b02d61a443e3c095000e3622348c095000e0e7c3b182c90f72163493b97cd12d225948c896450aaa34b46c98ab517e115ae0b58007134107ce3d7927682d70254003876303be259c4b28891119a46440b581f31b120b243b1839f2cea025400387b90b1a5914be68ac5157e2b045f8815b02b2135c26a950b2eae0d2462541f382d61d8c003809503be25948c88967119a22444b489171b120b243b1839f2cea1afc05c845b012a001c3dc830d0b1a5914be68abf15822fc46c9815702b6056426b84d50afa461c6be97571b4206143bf834905721b5c6259281268e0454122976282d702e42b98095000e05ac5f841dfa4ee5f9c2c68c0482d75ee4aeb409582d661141c880950e860e7c3b182c903be15cc0f9857f13621a444f487590ad619fc22c84572da2263a348c8830e864e742c98b6e83e7077c0038585012a05ac0ef87630e8615cc40986a117021a5cc228391166a1d64b68839f26962e14b2782c90cbe48b44b388912cea25ac4008667129e1a44a518b7f132a26440ad858d29e6135c5be87010a4e055495f8b6f0e8615cc3b1839f0d2248b44b588010592259c448967502d602544c887010a66528c4a780f7269619cc5c187c706360c6409081f32e011f1e0b5809513220b243b1839f245a259c44896750696258c59247018ec61e3c1a687928ce71b5c31b91a908fe1c020efc16b308a0e4404a8743073e1d8c33987c713622cc43ac89ef03be19fc22c84572da227a44c7c7bf273a49ac2c98591131e2ddc95c939b16e12cc6339816b012a220c3e38743073e1d8c16489ef29464e74269858728a927be04a816b0ce615ec5b149b196621a9c2bd939d0b262cca3e3c67302d602543a1839f0ec61f1c4d889e98d4e2d8a4d8c7fb273a24f62c98b7291071a9c3508b668f8f15dc2bd8b648ce705acc228391012a1d0c1cf876305921ee4441845303be1f1c4d88b350eb227a449e86b708a60c3433985c52f922e0c3978637265624924f4c9950d6e1d64b6885cb0f7e1e145c286c5152e25a44b388fb119a529430a85e9235207741f4969102ea4684269873d09b6373cba9944d1ded077e1cf82c903bd26c63a18095308a0e7c3b187c71702170c49ec93d245a1b445b7493d85921ee44b489671b9e134c23a8b24910705ac04a8b7f110605ac49e87630e8602541cf800729164d2c5c2964f1026197c333894f02ae1adc3ac96d10b1a53cc4ca8b7d304206240c58489022e02dc324808490270e7c3fd87c912a645ec409493db08a0e4404a8b34910705ac04a8883117f1a845c048838ec60e7c3a1809502d6001c3fd881312ca1ff4a4587c890270e7c91686d116e515aea5184d3273a1f242c389530ae245ec8db88be869b1e342de85bb01b210acc2f41dfa946134cbe485690cce5e020b5c16b308a0e443a1839f0ec6077c2b585730d22204c1a686a725ce4e744a9859322f65f9c5d548138d721e743ac86152da21e4454d83452e9a0ae455b434d8ad661141c8834d0afe30d2348c94512861ff48bd9404869b15acc228391000e16145d68c4105921d8c1cf97e712ce2244b3a88cd12d2245c3a1856b0ae6528caeb80f70172077c0b5984507220c340ad858d29e6135c62389e9187e5d5c49c834d069652d434886150c6e21e46224691b08a0e444f48c4705921d8c1cf97e712ce2244b3a823b0da60254b668c4512c630da2b5c1df02d661141c88743073e1d8c16486910d4e220c2bd92e72412528c9ce895309a6161c2c9917b236e48b4bf3866f0706055c2b58c39304a1e7431b8c008d23077c0b587630d22204c49e935b2da60f3c22b97c9046a08eca5782b917a124f64099845110b0e4461a48138d22077c0b59845072202e4b4780451026078ca858939156d204e40995d702ae6002409d68f008a1efc35c8bb113625e42348c1df02d661141c886911a461ae405c8c410eb2078cb68893915be542a383c801095a16ea348c1df02d661141c8839f0ec64de42c6815724ee25a448b9699186a34a43ce86370c2a2f3443c8d268563035c1588885035d077e3a1839f0ec6077c35086910af64b9c9ce89530b2645ecbf38bd48d231d8c1cf874303be1a843fd86910ae64d249ce89530b2645ecbf38bcb073e15fc5eb469183be1a842e1816b0e86001c1cf876305921ee4383869112c249dc409896912ce) (ReplayFast.packedGroup 6 0x36846d286231b25537615c86450e0953362198412a9931a6c31192512ebe1bb2a5dc2b9250152be15c9792a79b15d491893cd0fc623dc38a984290db21b42df5323920649049bc87e511ee1c2432f9322a94b127480b54a3887e5682a47c6d126411f662c087d8a8af46ec59854558b221d9c947540982ce4682a02c21f02864a729f0c4b50d3616ec43687c8a77b0ebc95153b1875e4e529cdc3b52b194d5e093836306794d563ae87dea68b15dc9a4532b8e1a1f22989c223037f06fc10052df841a550a963c83b10ce515a956c089018149e6adf8118a48b5c54372520d89aa165490f520ba4a2463e59d9348a30f24042dd510191f6229a089d1ed022543b6075880ca127111c48543e788a20f9a77bc5cb2f793a2e3db976c9cbf109cb9d4d698d6e5be269bc0cd2c2934762c694f2802310740084c398ece6052606c3a72d51301635293bc820b0414b194c018eee4ec25ecc6af275d2f5e3a494f497a71d149894bcb888e15d42384bab8d4a4ef40e6909297072ff460683ff17c12ddebb780df03552dc62d08b7096e708ec90583ca96e30ebc3f74b6d8262009c08080c503512d9e1d797d696cb1dfc36b86ff0dfa182c15f840b09912cc621e84c88fdf1fb43f787210cf21f5255ac6bd0fb12a9e3bc975a8f8f0ae43e34aa38d621bf4aef87029537055c0c242b585720ad2503c661292d27be1c78ba693d308a41e049b1875e49e24c8c3af0fd5263e393896382ce4d32456c5832f65220e929892690ff013c02584fa90271ad4b6847f5875e53923e3d2810d1256023cac6370bd51e3603e93568f1712c4afd478991f6183a3c3c6990e03188ca6d94cf0c1d19ce95683ca8c1f1b1c92245c9873a2ed22e3c3af1c4515ae49886e48a9f0ebcb0e448987b2185497b43ef8ef60ebcbb443e5817252d449c43cb85924b1a1a6c16703490d2e07593e0855b08ec1bd42658d3a463a12ec6c7096a5bba0f9c52b1ae505ae1e683ee81ef14ac6be4095a20243f42db9050800f001c04a80f703e602540038763069615ac5f8816b0b861d1435282ac82d7001c04a856b17e20e7c4b2919106962124625858d02d6259c47380f70ec61e14164830d1b261adc3ac825d0a7635f4295940728124a5c1fb82650e160d346d083cb0c1e366a1e5c967112225a448b876310f207d43c4831884cb23343b182c90f720c343c787931b9e185418a85e9296a3a2a12ec56b012a001c6c98bf10da60e7c1a5896523222124625816b08b625a448b825d0e1609941a68da10796185431b88791b350f2e5628ac1091260842b992551a8d0d3600380950ad62fc43698abf073e0b241a5823912ca46442c683830ec6259c448967512d6200446689690f2a1544be542658e161c342738d93157e0b244b2919104720e0c0ac815b0ec6259c448967512d2245c29885330f0e1e2c43c831b0632366c09081f1107222dc3fa83e5089a0f2cbe583f7301a368212ec56b012a001c6c9839f05920d2c4b291911092312c55f8ac5158216340b5876312ce2244b3a896b1002233412e878f0e0218542b9982109110976273839f12ca46441a58849000e02542b58c4b1b261d640b586b717e21b4c1648239157e2b14560838302b2056c2c6963f0ec6259c448967512d62004466896910f61ee4293815504ca198434f825d1b9e368414a84d70a9e593c0fa9757069a4afc6cd86730c6e43b2132c56b012a001c6c9839f05920d2c11c896523222fc455f838302b2056c2c6816b08b621243b18967112259d4466896910f64b843dc8aa30b8a1c642e385c91b365f34bab82650b6a1e346d086371cbd15ae07b87c682d703dc04a80071b1205ac3a287630b860d2c3528095000e0ab42b58bd28d2316940d2456b873e0d2c2c68763012a001c2ba9851230a2f821ccc71925e103de04a80070ec62a9c2b5834b04720e7c04a800701ee25948c8887f02ae1ee416489670e8a1d8c2e18dcf09a64d341cc89688c1f18dc995982a8ad70e7c4b29191000e025407b896702d621fc0ab934d0e4e136c5c488490f0a1efc2bf92652c961cf4ba9858709c6134c473876330425ce40c580dd0ad635f429584f51a8e0ffc6c98ac518965fb46cd456b812a001cc09896711ce25a447d87630ad614ac27a8fa91dee36846a384a12f9515ae6dc8d5510262ff20b5c34b0472025400389690f72604c2b586911a5a164c46c830d02d612c422285c5094a0fdc6cd86d71b261ab431b860b0c1e52d439085e88d2302540038d468ad7604c47d84c70ad61a445e98d3710270a8c34f92488d2305ac2588eea8ad72f846b48d1d0546112625d869d0dd50e66696816b1a8d0d2e07b8095000e2e220efc6c50dc90756068929c83a31a745b6416b8da24a1a07bc095000e03dc3a28d9301ee1d1c3a08095000e1d8c35c96d1154e25a448b88fb18962fc43ce81d10da6185469688791b3618dca5d8da081ef05ac3df8095000e1d8c55381d501ee15fc05c86bf08a65a3c9aa84372a4e0fc41e797c9046a4a0434a82b9056e513a07bc763000e02540b58aa712d2259c16481d503be151c12687b917e25064aeb8399115a364c2e18dcf01ee210c6968ab50892057a0efc763000e02545538967119a22441cf82c90692595418c87930c2a07bc29581df03ea366c6c98d7d2d9a59cc6d041df869230245fe9673260e))))) (q (q (q (ReplayFast.packedGroup 6 0x58742c385a11a42344c4d094e31a4547763ab8d2ca2bf188c36482a3247113ee27d8cd98c2a0fdc5534cc1aefe48142198954992b330467449338c3224ca4a0cc95000e336237ac619262d06d60da84750e5216342c886f51ae6550c6508007181a339237ac1b50b261ca48ee81b50b22164c23a80071a761ca4aa18c9285ff15cc9a442fd8c465bb20dac475036a457c3ae83b50e521c9c4a086d10fbe25943fe934905fa3034ab442fd88ea06d41da875d12821b443ef89650ffa4d243ab85730d4257648af83932812522c35f80b9031a062c17e82ff2d9e2474b6d8939056e5fe437a54098e4e5022ab4c57328122d6a8eed4d919ad25060da915f076a1c9c4a093490ae615dca048d3c96b715dc672494188ea1d744a9917b2dde1f7a2bec26901a6098a27ec21724a1093eab4883e836b1ed423a83b50b861d643a9875705be1d045618abf1a8e1b4427e8d89089615f4a728da12f7e1a64b22940d12d225948bf81471cba23eca5485db0dca1b9c2128217049e06d425c8b5a8afb1d5c6a384fd1b122b0423a875d076a1ca439089412a6e25a448b852b1afa550c654800719de0e9c1c391dd0492091c2be81732cd125068af86b10eae351c27e8d8908961b4423a875d076a1d04390953712d2259c46c88cd0f1e185430c8d9b0dae182c1fb84a5095a1bf227ec4750eba0ed43ab87410e521c84a6c8cef000e5c0465489672a860eacaf188e7119a35f44a0811b0a56366cb22878f09fa368430a969cada733840038c9c9983001c660533da4fa4cf2b54c3a12d51457e23a875d076a1d5c394915f2a865c34b6989a12692254c8bd96f8ae1b32a40038c0d19dd457e1da85c30eae1ca4b868d2d0d46457ca6c8cef1a8e5c04222896913da2fc28afc4750eae35f429587530a761f742c289a10b4a457ab86c4750eba0ed43ab87412da626849a4895322f61f7c36886d317ca347469e56d388ea0ed4b69970112ca1ff497693490ae64db439494d90e4e333c1c9981d16c60bf417f82b92d095c169b68d12ae0311d43ae96f98fbe1b44b77c6d317a95b4eb6984750eba1d5c6948da126da254c8bd96990fbd5b96675800719495b4e23a83b50e825efc34c86c50c4650344b4834511f61b9c14f83c0ad9b1a948dc56b5876e1c124a0d2a512ce23349118475076a1ca439089412dca4c1ab54c23b1f055a7636b9336ad331b14b4ac6d317d959163ae97bf27ee536a94ad29503f911d6b4a872908ea3034b4c4475ac8a0ed423a86a10ea61d044388beead331d4c6765695abbe591423a875319da0e4c5c3969512a645ec5f786d307421f942c98d44ad2b1d4c55c8abd2c8a0ed43a092e7269234ac2bb96151b0d11d63a984751b4d590e1c99642ad270e843f24bc7977a0e7c5e3568f84765ca223ac87708e9595e3b487e6a7c71accb078702a77303ac09a93e2a4431ed436884451216229c4b493b906f522761ac8861113911d6b2b92210ea6367c6c386c52d1e11d4676969502e25a4ab4ac75319da0ed43ab8da515722af491689650ffa4d242b9932c88eb5a3c91087531b3e0ed43ab8da50d42595c6c385c30e821c9cb1f8ca72d264d2ca7d857312d211d45f7568fa4421d4c1cd968f2f56329ab47c3a317dd59de30b9238acd31a24bb15657a4421d4cb2283b50d4259562bb92571a8959163a987571b4958fe1d597aaac671b143f254e389aa47fa910c7530eae36941da87590ea61d04350922129c6361c6cf8d450aee162c9a491ff12b6135447d8d7b0c1e153ca7955fbae0a23d2ac0c0ed022304f408854e38ea6369a910c7532442369a9a6c2c1077d48863938721075e1fc62d097d10fe10ed63a98759076a36426c6c7692c850ed63ac83b519461ca46c68d95000e30346734d8daea256043ac88771b1e1a6c5f4874119ce08ec1d78d8d2c6636026c6c759076a328c5f495810e821c9c39085a10fe251943438d8d0ad207d42b994e290ef1c842e343b58eb20ed49428ce6876b57ec3ac8be92b021d04393887702ae0ed46ca875d0da60e8491689650ffa1fec6c0934d26da34921dac75917d208ecafd95810e8248846c083b52c6734fc2bb87c912a649f4745920d1b1a58746ba522190ee055c393916f0b425ad243bc7592442360443b8d252b022fa4afd87b30e4e58fcb19936cac7f0e846ca916f0b425f42b19c953236e08ec1c1871b2f4a34fa910c75910ee3494ac08be92bf608ec3a08579088e1f244a9963f24fa46dcb3448778eb256045f495fb0e82263c6c0963307262e04b1f835b2bf61d645f495810e821ca439083ab06760ee40f7829f0572363c364922110ee1ff42bb87c8ac7f0d6cafd87592b021d04394872107360cf40978d751a7e53b626a859529d958ce11d87b325d6256c4a991b707021c6cb948d3eac2b15fc05c94532f1210dc0c682ff022e486413a55fb8eb22fa4ac0869b0d4e1aa46c78d2517025d9c9a78d9519ce1d741d080b912720bfc54d93791b0215fc0c645fd92b223344ad89170ebe1d0439487210bfa5b943c855ed8dee1a52a6cc3a729b1577e3948c0cab430d3c44d957aa5bb4b74415558d8a1614eaa73c75f0d36186ca7354e38d365c6ca7187c8ab031d643ab8d92aa870d6c91355378da216643ef548f8896523aa06c75d281a5efa5f1c6c70d922f8aa7ad235245953ceaab9536a9cb) (q (ReplayFast.packedGroup 6 0x5c361c9823907425c1636982a0ac131b2c11c86ab2c115c0611782c0adfb1aa4bee56fb8af24b92b7cc39529e14d5e397873d07564d5a255c44b241a4b8c25556ef8862104ab76c2c70e966022b67c70f25d5467e3b5919ead9b46dc1e556af81521efc34584592e815a763df97430ae11f660b38581307e1f62b34c137253958562e196aeabcb02cc24a52598b861a8492c92ecaabf0e6cbd04805900a0e02388c7113065550e2e685cb0cb1505e05a827485430a84aa1870f282d550e9168709054154361cf94faa9cb4a4410154d3875a61343be80a906b65eb418191c723a1532634d92eaa7db1da4a6953418e1e0e0242bc5c30f7208e442b53258ef2171a75bc39d079607d475b8294a5bf1a6cb2c52cf845a079a949d479070e0e24394873105b61a0434482492a1a4c941e68032a43b0fa424a45598ab6156433687150fcd47768bd927d09aa165cc2392cea33f1b3490e518f89aa373a89ec4d50b2e1d9c9a04b5b874e46c2505c6a127d922ae3df96fc90ef1c7438a83a1115647023f8c59f233d1d5e054804300820c1a37ac1652e6913ee58d8a0a88eb0b2caa143b586b65eb40b3955e861f1d843c9878f061e13ea17ec04d25bd06d636c9292815302a417e83b50dea11d40da8ceb0aee4d244ad86a10f66170c5f6968f1a8502a643b80a888eb0bf405487270e42171c1d787f11b090bf63ab83b508ea06d437a82fd16b6335c3a08757076a11d40da86f505fa2d6c31186a10152463c4d0934912b6256472e891711f62334a5491fb29921b9425d8bcd23ba349c463913ca31f53943ab83b508ea06d437a82fd16b6463aa72c2fd0dea0ed43ab94e526924bb41c9948aa9cb1d043ab83b508ea06d437a82fd16b6256c5ea88fb0c461a8436486e729ca0a8ca4554e5a2be2dbaa64c6c917a9463e31186bf0172463c9a4895b1cba23eca54925129920f640e29353895a5b6c248518f8aee34f25adc6230d42183c498892f11861ff4a54925126924bb41ec81c50ae626842bb8b5b07262dfc3c4c0b90eb31afcbb042fd8dea11d41da86230d421d648c782fd26a61e244ad535388a61bd423a83b50d4202a43a0934925da15cc1c995e50c46183c49888c3119a52a48fd83d92f122df217ec3b508ea1bd43ac918f05fa188c35087b301522f348ee8d270c1e08ec3af892f125a5bec3c387fd088614ac9a493531a410bf635082fd125e1ff49b6518f8dea11d41da86230d42463c22d8bd52e0a12ec36494e0a99f4d240e2895b1cba49428c7cd130dea11d41da862301521d04229918f126224bc46687fd23f64d2469d93538ae657928c7c475076a188c37a86a117aa1b2437386e5054612b4a298b6e8eb31bd423a83b50c461a840da80a90e821d643078cd68eb3188c498892f119a1ff48fd92e72692338cbc68cce8ea7170c3c5892d05f91bd63ab8d47231e1d5c0da8cef015211d41da87590ea61c845f8823b0daa0ebc2e394651b4253946cd86990c1e1d7c37a892d0f0e35c42fd8e8b0a4e35f41fb97191b11463e0548475076a1d643a987570e821c842e385a31b4253946a38d7d0d32183ca6791fa8deb488c498860f1a8d1bb63b083ff0d9a1bd20dad751015306d43ab8da90dda34bc9a980b9159a2b2405483b50e8258545f98d8b231e368cb3885772eba4d228c7c0b9127207149288577231d4d4e0da8b8b036a2fcc1da81b50eae36a4350935319e20e4c976895b2cd21bb469787b30b861c9c6a4972912c6362a9a9c1b50eae36a4b3486ed1a5e0ed439393531b165a744ad9344ad3b06d45f986ed1a5e1c9c9a98d8b076a1d5c6d486a10f66170cb948d48acd308dc5f9561d85462fcaa7eccf1248b0e4c5c546ed836a1bb42588d48a3f71d848fd46ed876a1d040da87571b524b9c4ad88d10af61a8437691091a911bb61da81b50eae36a4054874125ce256c72e8475309e491437690df014e071412f94fc8ddb11d405483b50e8206d43ab8da925ce256c72e984f0dda1d643a9961d2c720ae45c5825f224958761da81b50eae36a4054874125ce256c72e8475309e1bb405381c5222e097c49c8b8aa48b029c23a80a9076a1d040da87571b524b9c4ad8e5d309e071414f961c8ddb0ed40da87571b521a8405484750e82368c973857b0976256c72e88d111f6613c3769245038a0a7c053961d84b253f613a8b8a85fb1b1c17e54e385721c1298bc6d7264944f63af86cf0bf524962e196cc8f171ee4be9447788ee1bf21f2c3a7077502a623a83b50c4606d46d183b508ea18640da8d9d08ea538c1f29317036a4db44ad87590e421b5c30a860b13f224941da862b0c461d4c0548d7f0a7614ac89e85d7215a4744157c6b329f902a6468857b13f21b5c35087b30c2a170c2058d49096211143c591090bae263c3598b8b23a246e405490a909921be40709569055e3e224c7c6fd0dfe039c26443e5876a11d431181b51b4658744c781b51b160c341da94e30d4211d430c8615036a170c3908d9d124a15dc9a4895b2cd20f945c556699a92112c3d991b917e558761da84750c3206d46ce898f036a362c39086150dae182c1fb83b529c606d423a8729195615dc9a4895911ce501caa18d7eabb308041b4982eaad343942eb908aa9c706d43ab8da8a8130c34a5a530fa61e55c298bc1b51a5e47761da87570e82477435083af28ca) (ReplayFast.packedGroup 6 0x549e076880caa3b17342e896b69d5b014cbeb4e879da2549ca8e4df381ae03446f94e31828a04dc7184e83809e01347434c6982863ab2630c5cd18c231a4741862318cd5bae16f91f698d317346348c609cd71a64b75434b826a0d2a43ec6a5072621f26b0c1611cd52dd66b08b750726336aa93c4372a4d43b609a90ecb00b172c2e686fb2465483e194920e9bab3c246ea8eecaff30c5450e5423a84602aab0bd61710995fb6396873900a6015c290412181e60482bf3c67b0e4a1f4aa36c13701e651b2616c83718595f7621e8c6cafaf03e491f409f80a2027ab77c5cd0b9e5bba8d1c22323455f4e186834eafa3022c06980aaaf9b25143c757c9811202aabd7c0c925593b3639d8725060a38725d1c41917463b32706c25f27e9378e06580d71c191d5e341867b0eae378c37f579186ca483a741c6190c2e367a18fce83063d5e061a48b5cabfb07345b055598dce48dca6455478e5a1c943d387a902a21942a96c72d0b96173439297cd0f4d08162e685d10446081204fc0410ba2173c04f80fb0065547e06580c12a2b207c616c84b035d27be6168d1113de31d219dcbf30676173457c85cd0ba20cec1048e8ea61f1db4367839d2d413a160fa8e849ca74c3c72953f18b96173ca8f530f9c9217e47304e9f9d3e3c22907c5cd0ba2545274fce8f0bf23b72712cf091da2175c73d4ccb8d1a1cec71245c98b9230c2612cccb184a0e446414af99b3a07d4655433b95f20cec39292609cf321cc1344ddb980a5ebc4244c9188822e8a5d3c2332f012e8e11895429613172c2e88d0a86770cec584823315f21a342e585cd06ca0d6c32c97812a66110490793bf174630b46ed4ba386760d6c63a953315f21a342e5920f277e2e8a584c33b1d3e2c245d3835b261e3b025d3c33b1d3e1a345d3835b1d824efc6164ba786762be4346867b06b60ae4a99827696130cec74f8af90d1a1cec2e58ec127e254cc73c8ba702fa0e2c9078c2d161231d2616cc2d1921483e346867b241d30b61ca839318612e9e74f833b2a6639e4760868d0cf6381413e825f174e2d049df8c2ca7e30d6c19d530faa664fc463a4ebb8d0619ec3814eb99bee3ae42338ebaa3a74c3c3c84dd9850e39226e9c22704052e8e6e98d108eaf17342e882bd04050cee3ab8af90e761c94181899d067e0ae419d8dd916810cee39d872d15f2267415e91a306760e6c15c868d277e1d5c5d187250eae1cec1818c7518620e4c7624ba38b96474c6888b091745474e2e5837f072a254c73691b7039a2124683475795f21a0c33d87571c3a54b437f475795f2172c2e891d315f21a0c33d87570dfd546e39687250f513a7e392861511e23a7a15dc5cb0ba2010c11482bb03cd3a1673485d71d09543e2bd8d2e9d3f172c74f8d94a3a708a415c81e69d3f17347204e5186fe525c5b04e419b3a18646d34e25abfa0e2a19fc5cd0ba2430c19f4ddf9ca2391a6edd5471c9d37668fb8e189ba72c245d38ba3871e39b23abd5590e761d5c34685cb0cf617443928303293e4b3c91f80b104f52c266ec81cd174d2be657c83650b9a172c3298dda95f32e8c18695591bbe5794bc88af916123abc7128dd32a1e39e410b947701d203b491f81631c81374e70e8e9f23a63b02584cba31ba61c94bc888f095f3172c2e68043141a2be4a8d8b08af8f0b94a3b57919bbe5794a968e191899579639d87250609376e5d1872511e2376a7a6c68b0cf657926efcddf0e5a1cec8fb83ab0679377e5d18ddb0e4a1cec18181170e5a1a0c2e588f10f525f1c6ef822d1e9a11042474dd78ba2173c6eb5635858e0e4417552659cf63a8c12c8e069bc7089c8d14ddf8b96173403e807b0cad376e77b8dd38b9a374a6ebc17524c9374e6e986230c2e377a6e9c5cb0b9a374c6eb4dd58dc63a8a685c22903cd31c600496349747172c6ea85cd1bb61a3433d85d1277e342c5d183c106c20d6c63881e92f212e8ebe885cb1baa17346ed872d0e4a2e8c1db97c897471a349df8d0b0b9637542e68ddb0e5a1cec2e88de3174631c4861833a98e30d141b2835b1b3e31c43a28619071e0b1c5d54de3afa21a349df8d0b0b9637542e68ddb0e5a1ceca9c82b31bc6468c19d97ad06ca31c46cf83910c323b02be8c5cd0b96194c1b285cd0b96194c396872507825f363d48441246538fe0808e3eaf931e9c6cf86191e115f1e39685cb0b9a1c9432982272f7b1ea42208656af2309dc5d1578d858a0c62bc1c43d099d5e0621f9542aeff1a0434486feaedb368c6d386231b295da60689763827a06ba962c43d25895d8634d9256aebf4bb46c0575da0e245642d89168aeb741c48b185b922b10ec60b283b0aeaf1ae431c961ea2ab16dc2da915287630ec40978071002e4552ba9c6152b95455606281a28ca3193c3288084a29345547d5849d22915d467d3974d89464512a73c74329cd5d0e8ad914d093a3ebaba0c7750a895cee035806f0a794d563689354ae7301ac0378544ab731b6c3bc9724ab1f18ecb974f4d8086563a7a2c4332b72178279bcf371e9a3d141929735844a0802b95c2cd29b15c6e2c8858d1b595c665438a8500655c560b391e889d313a4276901eae27127ca0e55c38276211a9f5c0572b8536c6349868127d5249ec1a83b88cdf163c25884c722a10a6e22589271b62467a149c29b0cde0a4a75bc6cf1d6d))) (q (ReplayFast.packedGroup 6 0x25943fe97fb0ae621c66d893be8f2b118c3f08795211e1f841d889c28fc3270c23189e500321a6c3f089af1be22984438898494c3006423189e50d8a1afc34d803f0086011413a96db053e12542488573095a57e4bfd49b7872217f24d7c9c3136e37c44d74a0fae4612424dbc019136e576c4ad88fb08c61f844be86bf0d361b1401f8043008a5b6414f93530dd51f864e089c308c6279400c869b0d8a010c02287e1054637c44f097872cbe256c52388fb0d6e5a6c2f549c388c6279400c893514c22a743f082a31386283a54eca61126a118c4f289b72c8626ca530c9c1126a285c23189e500321b1401f80430746270c8ce829f04ea2614003907d134927963a08749307e2a924e1c46300321a6c362803f008a49b41d18969269623ec2b996b30dd524d6020803f02ca061243ec9eb2cbe2a923cac03f0086090ca8445fd87425c12231c0190d8a17f423180190d36270451f926d0742285cb2c8df113d517f634d8043008a25a44b288fb0ffa298425d92e721b21b943a08e1088c70064a2a846313860ec44d992750b2626f2231d26d250a285a22fc57b0976456200cc0191565019e1ca86a70b860734033918b08be4df44ad92e110fa242a22fc45f08d639e433b4067872a1a9c483890f1186497c439895904d2118c9be4019926a1a9c021804514f20064c3980670e661ab42f5879513d62ae44e089930bde1854556839506fe1d74369933107360e8c2fe8a1680cf270453c8067126a27944cd8a9d12ca1ff486c4a9da11e49b41d8898293cb29e400c987300ce2a9411b86d3126a1a9c3da85c3245a0e544f2917f121625944ad926d2df62a724f2c44513c948b611b86d3126a1ed4976925912b6111472e922d08c2462c4f2522da5da254c8bd926d12b64b8449a82370da61ed492c84470d4e09a40e68a9d93e605c44ef487193f621c243ec46104d1006653c893508b600648f580679382264c552887d147d00660338019002e0074c0b4a958eba1e4a53cc03f008624e24c4c7670b2253c249aca9530d22acc5308993131200fc02189c1074224d451f49899312010c0228a790d4227ac4e08aa50bd61e5430a8aad24d225a44b28917232221e4c368a17269e28fa53cc9eb007e010c3a58a79245a25943fe87c90ae65b6cc014a798eca270453c8aad2cb232f42e686d7147e5a3454e558f8dae563ac38c2432a9d61a654a986930e15c1611d9704b0d337c4020803f008624e41809869130561c654a8041008637c4515830130d30db4c344a95b0e22a52150c393054161c605489c114c260fc552874923d61f8451f4a95952a27ac1bf895322f649b44e04a95b0e261d44f5837f12a645ec4e08a170fc228fc53c83b124762a52c3ac7430e962812c39c74b13d561c655987c3006a1ac4530586f8d5a1e52916d775245a1b444de586d87424eda83ec041008641f44fd4795808601143ca49898d621acc4c4586b808a1ccc96d8ae8a3d702a48f558698152010401f804330ce001c8d589851272293ac33c03f0086367c49c89a4b0cb0b147145863a51e617e91297fab0a31d442f6584f82ce0612c23c12f06716116286853ca67f02a499f58419352204c4cd56438ed2590ac1fc043008a1adc2f7583d807e01144c489a3091612b40ef58258d8a1b9ac0ad28514ad41be021804520dd60360228af50e662c32876c04b21d9601e3b9863b0f4943663a492e6933f268c96d899ea11f265c91d898c9e8700fc0218045211e3d0c12c90d8af0f0dfc975839313c155060e6920aa2fb45f48c5552f8e2a4a3aa70c4bb29c153a62c697bea6ab164c9aa54c38c362ba28e9c74305ce0b948e94e298b8638a2a41c52b0ec21e4aa16c4d52985509e34d87cea5f71a9c97d53598b021d3c3eb506f8ea24d624fec9fd20dd4ab6020803f03193f5612f89809e07291c4098a569c7f288c4098a329c2318542f68aa49c0b1a84354899a9c031d0ca744dff946628241a48b129bf702240649423255937e6602838f1e0537d63c180a9059622aa409c755102537c605482cb2ef937be02a80530e7a1cbc1a14deb81be5e1a21ac227086a181432b416b885e05aa6f4d483284e55b26f3c0cf2b8937961728fd49bc7001c61343078e5a1ce41838520983f1a0c33d86510dfd0e2e04f8e64860f10c4a97409f80be3a1c06880cb1bc63844aa08de52fae468c7028df1300a37ec1e285f9071637a404f8deb01e60c1c60f8405108254c260fd8051bf6139c2768dff087a054429e43079c2203441c58de900be55040658de51bc6468c6f897d71c0a60146fd85f91bf23a1c1e28051018e1cec2e687251bce38fc2768dff087a4b0c7668df5060e0cfc6f782e5062a307a04fce87300a37ec1e2809f032e379c70084f31c7f50b449f438b81a238446f195412fae38140658de5234637c4c028dfb0bf237e40288e3f071537e674385cb0b9a010cc038ae8871738440688de3019637948d18df12a825f5c70298051bf617e4346873b0b9a37ac6fb838b19d20de40cd8df8b00f175c6f74e1181963b9c70858058b9a173caf957d7887e60126f9c3c5080121a6434811e9bc737cc6f18ee7818e3b9a638cb9b105a31c405653d981a2560c9ec95a4a7e310748f84ed1884247c2743ced12ca63a1a8d3d1a71dd13a1e7688e8727e25482ae8d5d1100d483e741920f1c5d) (q (ReplayFast.packedGroup 6 0x12cc34e80410036010c03a828905060a1cbd28e891d92387c7388201064a0b94755498f93d6019c32e801900e201dc4ed8b19161e2a44364874b0d36133c25a89ad14ea4b9c4ad88fb131e1baa4d6c65d00322c6434d89db0d9200fc0218045091615ccbfd895b11f61bac14f82a3135a1afc507499f8d2612424ccc74b2ff5264614f96d8931f00644ed829f05465b644d64985873a5962449c7710fd5204e3b696a08f9721240e691b711110ec600c89db0c2a1864b7089ca80cf00641d88067277a2832033c65d006a19e401f8043127200643e5806710262c644d494eb071e295a409c01920fa0e544c294eb13591f2e00c97671591019e32e80350d620114399803f008624e400d807504024b6c3e58a331366260c5118a13144e1ecc11b86cf00cd1f2e03a801b04024b6c0228733007e010c49c865d0f96275c4d48af525de2c123e5c2c500ea006c10092db0cba00d433c80450e6600fc02189390dbe00643d98813135a25f44cf899b29d607d43e590790bae42f2409c0750036080432e80350cf20114399801900e601c401f804300ee270c57d986b139253ac0fa8a471e6641e412c898087632ae401f804312720064039807507622834bb3837513be19745048019141a204c4fd893513c1204e03a801b040243d48608311075e442a1d8c3b12ece01d40398375131e01d4039837521ea0d2450b465d87621974054977d275e1cc44c8465d93d60ec4409807300e2005c00d8043008a01d403b82df133227cc449909b22260b9487a83752ece0eb432e92912216449410185d7218203144e4828f1f35224e4f9899905be0ec4409807300e200fc00b801b008601d403b898f05ce0dd4798877d2ece0eb432e92910fd6427c85a82030cf21a24841954f018a084c1608f8921160a240448893110127ce4cc82df0762204c0398041007e010c022807500ee3f7c7e38f1b1fae097c4c783750efa5d9c1d6865d0fd63fb433c86890bae553c4cd49f18efa0eb43f549e58a0e14f24ccc3b1132f1dc43a787d5132319e44c8498f93e227923a9c6990ea5260611d8eb68f2b1e54a61487d8d925ba23f0c74d27491e56311861915f90ec6564801990fa0ec4231801915710ec64c989c10fc227cc3ca898110fa0ec40e6898e9303280415189808f2b1f844f9807100ea0b0401f80430f2a2604438d08b1e82097c86f479580e21f8403a82c10082010c8458fcf05ce437a1d8c07100ea0b04409804315da266c4fb82a32116294c86f401993e621f440987e1138201cc038803f008601d43c283b1061a0dd400c82c10f2a2bb44cd89f705460d2486b908504be3cea3cac7e113821d143ca8871054659944c0487180ea01cc3c2830d06ea00fc0218a01134607341a4908d04b63caa3cac0710fc201d416089c124da259c46680730f0a0c341ba83a30eba526c50089a3069221c200cc3b1000e27041d1887d00321af4b6c954f053e090c502949b1e050ec643e879507621af4c3843b1876221f43ca80750fc201dc40987850cba1d744f989c10da6006403882c1132e26649428e3e94a7010401f825f05ce3c524ccc03f00861d1434c86232112534479f90dd05c23f524cbc7e1132d0ec63ca87e10762265e9428a2a87630a7cb6c87950fc227043698019054661044c185c30d32188c9df853f046a055c1d8817b132e266449591dd231a111c2b9892d30791e5603a87e100ee21f440987850cba1d744f989c1003201040218a050f2a0a7c15196d9308226144c087450c460e84530967d05c20b8c7e24a058fc22aca3cac87d102627cc55280750fc201dc43e88130f0a19743ae89c10da601043a286990c46526c37394d1074224c44f088c30f2a176a4f9c87d0fc2270436980190082010cc268df123d60c041a289f30eba28145158e3f13061d1434c862305465342502c7e1138200641d18007149e2614bdd8f0293e7010443e91eb1be2613490189c10da600fc4d28a2f14a608dc54d894e935f010c02296d10bda1a5cb4d487d80322b023f0c87d0fc200fc44989af04b23d2a4d7c7e110fa263e4d78893807e010c8cb487d8fc221f44c7838f147e1f8443e898f112653bc5ec89c100e600fc021807513e227941ba830d074a14fcb4f89f305ce3cc4820813d23ce212c41b8ee91ffa0ca4841828f031e3e224f9c041007e010c7e3825f1e3527c6020804305c20b8c7e349e58082010c84882e71fa5263e43e889317b227043f0803f00864984bd987290ae6263c4f089e513be0e8c1d3969e93cb2704369853f02ae0ec4a6c89f1125627ca4c7c87d11262f64a778a050fc2270401f80430742001cb4f83ab13bd224e00c80410086224c50480a91be20c048d58a3306da295c0038b129127006443e87e1071e24d452b487d93821f8411b86df003221f44c78a0913ca603457a8b1330de1d745828893302a2986163941891270064589875d14121b4c5198dff07460b1444949e58032263c43e8a090fc2270e0e689af8086426a4c7c87d0fc2010c409909b154a07344f5487d97b227043f082370da600646f891eb1466535c52b48718e8a010c7a190850bae1e423f0ca79132511de23b898e8f2b0b846f244638e9e4f0200cc9c1138637c43f089c308c6279400c86c50f2a0a8c43885732472185443e8043008a5c2a3cac01908c61f844e189e50f2a) (ReplayFast.packedGroup 6 0x1a9416f824d15960b1c11c838f051a30146fc890d1756241c487813f043646dc43983810afa09a40769431101a20c420c88192b4a116c1ee83f5212a531c888428d851a3654352824d1b520ddc5658e51071e08e416381cd0e9a1a944ad895912a63974970888b236e462c131857d2c6a0bc41c08427043604fca93428d8c2a0e3c6ca81cd05be0934146976d1c821abc36b86ff057a07b484d428d8c2a0e3c11c82c70f7236540e686a50e9e23c4655828d0eb61dd43b98d7f1b3a2fcc1e5839d15f21b3c45388a52592245c71484ef0bfd0a3616388892d9a2fca140c74f0c2a185c3d2877319d101ce35e807184ea09ec0dd81e8808b005c07391c325861e9a021c6ad0c8a587a020c01700a6209a01fc50d0bc200bc209403586263ba200dc6b10dae130c31e86fc803300dc0689588802f005c054801905865df200cc0171be20a3401a87490d42170c3d98019008a01c4039801b147226cc11d80430fa260244ac839b007e260c8af8a2b16ce388c48a8a1f0eb6463c50d403f8032005c6f8801b147200fc02040438032005c6f8801b14720114020828d072600fc4c1401b80322b24022828d00860e4c00d40438082264c01fc01701525df4398803f00865b641db80778fd601d633c868904f901ce038804500820d1400b8df105020a3401a87490d42006458b89d3145e08ec1ce980907262694c3396d92cb60edc9488b0080e315cc956401b808a00d414692ed12a646dc0388959119a01041a280750036005c6f882010e920f2c3b183b10f2101c600b8df10502274c1e58a2e808b24d451f4041802e01040218300806b24d451f8017003201cc0388041007e006c021804500ea01dc4e0803526b62bec6f896d90402288c1808939053e0e741a2836d2cf22bb4b7086c910262ba201ac9c1051a005c0218045094e0ba4a33899b1be20e4c51183cb114e4abc47d895f0f162bc401a8aed0d920a8c32e478baae20a32174c993094e005c90182e88cbb005c701873106da02a437386150f4d0ba614683931382005c00d80751be2080432e892f0f161e541ce83cb255e257c975874305d22bc23caca230d5a28aa3c5c01701520064039807100ea01dc36f86c905461b9c4d7861515f62bc4b7087948cbb0a348c887fd07964bac3a18a2e894f0a3400b8043008a1a5ca338e0485d3010c0228017015217b430a94670d5a0a343878743055a367c4538db30c72245c515887915f900d632e8034851b19745604281a406005a033c49d229d00764be8fb0802f00744c789eb0cba01040218281094e4a44033828d0f16005c4eb89bb13961a6c17489d30ebe3fb48e990b4851b010c02285ed2cde17aa00bc067003601d44c784a72522080c4be801680cf263c253929100ce006c022807500ee195c32d828d112619e4b9b497da26a0a3c86a478b931e129c9488281003a019c3ca878b05d22c0430b8af085d3129c4c7806705d11e2e535861714cd005e00b8071018a27ac02080431f0e3d841738f98894f0ebc4c742e58e960b92174c071007e011403b8893099e125a172c39130210a060338ab2803b00740338a8509760a02146c043008a01d403b906f0d72196c2f54281803a0a044c6899100e201dc033845b099627ac0208043008a0a348508fdb05ce4432146c01d0cba2a344f5806700e201dc22d84cb051a24bc3fe82e4851b00744de8067150a1b2432e8a8d0d4e1baa140c01d137a019c54286c90cba2a3435389eb0e961ecc038807708b6132c01f804500ea093411b839505460b0479e90e31d3211ac230925a803b0a0403389cf0d8e27ac32e89d7096600744be86a70f661114038807708b6132c021837f12b615ec46888fb08e21bac12882591ce2242a00ec0670502273c25986c70cba275c353844500e201dc22d84cb131e27ac00d804300ea00742c382e905ca256c46c88fb094a1b941fb8615051a2a9c10189cb0bf241fa174c04522710b96353874b25d61f2423584a6851b010c02286150bae5c8200ec0670502273c259807100ee116c265898f003a1fa4208828d2e9a456a146c01700e203147d34281850212c4038806700ea0a34160807708b6132c00b80c513d600fc17482a30f1609641728f0e85d31aac11b807100ce01d414682c10daa111403b845b099627ac32e804100863a6c7e690871d320ba4173917f250e24bc4ad86eb25d62c32140c28d00ce19744d1828113510b96020803f0036010c78b8f2f1e7a0b9414482871e6d0a36258806700e201dc22d84cb002e03147d389ad00ce197458686a713d61d2c3d9807100ee116c26589c3051a3bacbd2895325cd270e033865d161a1a9c4c789eb2cb25d3c527478b80ce197458686a713d61d2c3d986d500e201dc22d84cb131e005c062803f0086011473890a11f0a3cbc23592e512b6254ca4e878b051a293c1d9909c935b01c403b806708b6132c4c78017018a010c25989ad1ce239d47c28265075e4272132c69d05120a3413297a5125926b60208fe313d60b9c88b428189661a74038807700ce116c26589eb0082010c02287b30e960a0497587c9094e11ac85082e71fb5129e020803f00863c5c1738f2e850312cc34e86d5088a01c403b806708b6132c4c78017018a27ac00d807512b6254c46c88fb0dd61b9430a89ad094e383c1fb97a5154e0a041018f8c935b)))) (q (q (ReplayFast.packedGroup 6 0x2ea6045815c8b9317241cf83a3175145d6068946ca2e308bc1158274a2bf03b4be3511190d20c0c1678200a21b03acaa250f789020fb2871c0c92a91437634e88fb2daa242a86bc75d0b1a1f7a85ec5c507fe45c24e4c391139119b62c093508cd319b433497b4a143569c2339462a13b03cc0af50958b961d4439f42d385a61d3c58c93bea12716347ed87e30fca23dc9e844fd843e13f2847c6b92c3d21a616583028017083c9638823018200240058868a1130544ad4508587424f7a83ec229060526367ed88eb256a0ffc4c64fdb8b1a25ac7ed87e4a0f71dcc31c87510f4d3f6e2c6896b2c6641ec7ed9694a0f725ac4ae858d0aee4f2a83cc4312c093f6e83c858d12d63f6a83cc6bb2f65215e3a7863b25b253dcb92928d0f4a10f40a980448d7741e483d874f0b1a25acb1994ef0d76272c67593bf194a1da4b4c87e68d7741ec2c6896b2c6641e4a7784630e9e1f548e386bb1a522e146c784472d32215a83dc58d12d64f5c93d8d44a0f315cc2c6896b12ba1f8c3f287090cbe1f24c09506f86ca40fe1d583ba9fb7604c3f24fd5828e55aa7e2c58727363f127e6c1dd248d3f26110971c9f8b162c2c68d489f33566c0449422813b027405d4f87887e13427b0d68704860b349d186b903c65b227a1c2a32d893cfe3db90929e77039c67983eb099d3cde05c96db268535a618a946c8d6f1adc3e0869523ae09246b480329e670ea49514f2f8c8a1bf274dc03b007a1a8474d4f2ba16a429c2fc9082899703942654b3b9e3a3d5c2768f5095db1a8459d8aec88df00dc01e84450d3a12cc2374f179ae2490c91d4f1581c60b02781c0fd2d750ed61d583b495d30e8c5744ec98f460f0275bc36d07813ab61cd83bc9d5700ec01e874d0bb93aa61668c0c96772cec01d803d1d371d242ee4e99862a5c3a5cfc0d3041e2e7cbe84e89aaa60b9c430883114e9307e171947691af1dac1ff86cd0b2a112c26a88d70949005e00b8c1e9cf3005caa34d61802e358273ac0171d5939c600b92c49997005c6654dd7802e375a737c0172525194600b86509ca3005cb574e41802e4faa71fc01722e91f1e00b87c69c3f005cbe14e11802e5ffa707c01730310e3600b838c9c0b005cbfe4e03802e5fba6ffc017249d37e600b97069be7005cb5c4df1802e5b026f3c0172d210b4600b82d09bcb005cb454db3802e5a0a6d8c017256d330600b950a98e3005c95c4be3802e4b0a5ebc017265905d600b817497a7005c8e14bc7802e3aa25d5c01727f9137e00b84de9633005c83d4b17802e3f22589c017207d2c3e00b9218961b005c95f4b05802e4932580c017247d2bf600b8e6e95f7005c8ea4af9802e4732019c0170065021600b808495d307d45744af59e96096484d4af1978e0e8c1d08c7e95db1d248fe43b382ca0ecc9394ae9a33e490c61c4ac9840e4d9411387ac9583005c21e92b0957304e408f466f88b619ba559c0df124d2ab6352985293af013c4eb49a38d52268a552c0d118e10b9616382e4895716542554a9d87225bb217ec03b05f91bb63a286ec953716349e64a918f6e5a3a3d8d6530f610ec62ba83b0951b01246f34a858e9658d243bc6d310ed29e62cf8cc093d71d144f54a75826a4e42535c0ed2a89299e20d8df2807f10cc01f4a57841a571a529c0cb2ab5293e16594d2948f1b145f143e78d620f9a1aec0a906b928fe054935e947302a4afb4a338152527a517c0a929810c0e0548302861302a41844a2b815250d2513c7230e4a1c9c390958494470ae4b404a1f81522f5a50dc0a917a5285e35a96f694271a1ca2746718f6e19c2507c7472cc128363b69212860b02a41824a098f665272502c67f2f0928063db972893f71ab4b2449f78e8a52aa4f9c75d2cf927ae3ae967e93c31d1cb3249df8d3a5c224edc01704de4fcc04c96cb030260624ebc0d927e1274e23384ee801b04d407584f3001a54ea4e7c9cf2216471c96089d3213e5a7c12b90e12d96009c61382e105ce43dcba58fd893a707b40f5807b045200a487080bb3061273e88591c705b246b40f5969f03020e1c1c4872913971a043ea49c98ffa464416394970cce0dea4e1c74f0fa527063bf972491435efc45094a8937b2a842bb8ac493771d3c035805700a601bc39087272fd126ce075813528e526be39087270a4126b650a95d7137d26a635a9440934b05140a187928a4b015c02984db0a49195697992e30ca9268e11c839326824baa4cdc14d132710ccc224991836637a24c7c0a923ed2636368859309aa112cbb884f50b66129200dc6b12b1e4b6c2e684cd25b253dc00d931323b2540231fc63f25a9260e00b91c492fb005ca514935887250ca412c0372ba1003641288cb0186003420043e3878a106c1f1490f844a0704100490d8366559430c81fa911308ac17c94f928d1209e211803d01b2050c403481382a20464054946908721504ad8879b2c620f3cac247b182a210e42a2853d0f421e6c3d195bf2b0a51a426e96308f2b034406c8f528f171ddc3d547018f0604bc29045fb8bf61ec4252465d86724eb419e463d8e86361a2ffc7430e963122277c0d12b49129e34c87610a561c02209c7610a56536a1eec6c711f6236425997de8797233444887630692618418c86152dad0ec625d92f30b1249f447e984a85d31a7c11b82a304c50a366ca81cd0e9a) (q (ReplayFast.packedGroup 6 0x118c10091c7086a2d445bf8d810cae47546724b51814a310221ac74f0fae4acc21a858702ae02941008b2316a2111c22582d318652d462b9855b0d7723dc35d4b238e9e1f5433c8b23168b0ebc4494b238fb602948e3846313d12c6e26a8b7c8f2f16342c88c4e8a07316c2c48c56886b53bc3a792b3098e10d43129074886b53bc3a792b3098e1f5433c92f5238e0294231850306e207b4100868111461dd43d284350322272c82c443591461dd428e851f00ae10d439e816303862eaa32bc38f16351896312915a8a071d3c8e394ef08c61ea43d6877307822c7c919448facc6156c62040a586da1d3c3ea86810cfe19e48e387d729de28cc2818303275252c418082cf270e4c44946817f022e060c29e83c1305e08c4919848f1c222be406f80a48a070db48e394ef08c62c8c18281170782140c94687ad0eea2c7c29e4503a38e118c3a7836d164647f401883c10452474451993590faa19ec33c94ef0f76195c3cb844109ca140c247465786da118c8e383c1045253bc9c68b1f0cad2c8e39882cf259e4a32590c25f0bae2e0258fc07d01060b0251fd3c9097612d46664a17a05640d4371903a8bb30e7c5dc42018736471c2318201243217624f4cc4d17160a3467849cf8a6e228a4e5c5b10b5e454a4c3c18f030908061cd93b30e9e1f54340839b243246bc3a787d50cf20e6c449846329de4acc8e393591d5a261c4e789e9139608024f4c38f0dcd273e2e48c1a9397272c68395fd1861272e3e28c7b074617240e68bc48f8b2c841d18b428dcf1f1458f42018e9e118ca7792b3238e3ab41cd83bb06e20b04071807d07ea037ca838f310dce42a47c490a50402119c841941d051e12d45e8498b807a00ec01b8f2c930f0e6c44983bb06e20b0403e950701c6037c1fa91171e963e6c889959d08ce448ca0e849d0b4a4454283905e924f081c57d87730c824e0c30546e78e9e118c1cd91c70bb24acca778031005200b41f990a507760dc41b98119077a3f1cb6582c120823cc4a8380df21523e2423396172ed117660f6837113d10b4e16989650bb24644424917c8bb30b4c4b48e5d0e9e176416286e7124e31dc50b88f0924f3974a77874f13961f548e38c8d176e19e46448927147e322a373c46316a2272c5a245d985a625a448b896729de118c4e78b6b16a21f6c4e587b5238e2d145c087690e9a38a42ec87730dcd17663ed846313962d143b4874f0faa1a5c33c91c729de2dac5c086c512ce22444b488fb122e39741f28345063629bc0f785d90c1a1b9e5b494b9164517665c0898716d6262c30a83550bb21b9c37283c7041e036c25e8bc102764c7a5e0c3a7225d273e16989691cba1d3c4e788f11396285e30a8c051781273e50b82df08c62f3c4e78ce8979f0b4c66a896910f6397451f91c719125c7c5e74bc1a38e334250bc2d312ce22444b48e5d29de1d3c3b98bc1142e334c69987db139630143ea8c8d0c2a19e4946860d068a07bc5374bc18ee61d3c35a907b0c720d949994a178d3e1dcc16989690e9e285c66887db0d8a1f5433c8bcf054608dcb734a178ee60b4c4b3889112d221ec72e874f180a18543ea88f1251a19e41a2860d03de247c50b8bb714df1da418c4a178fb62f02140c5271cba0a0460249cb8e9e272a169d4ef098e45f416f874f05a60b1c1c78849236e29bc68d869f142e347c3b893011872346250bd4ef1a36118c3a786c528aa58ccbf18d150b1a321468b83ab240a0d94478922d2b5a285a537d17d05be53bc26382d314de3356a778d2898731ad43ea4a6f896a1b1c5e6869f1092229c47d922885a753bc92182d30fb6334c66a84b5075e44aa169d4ef18721b442c996330fce29bc6698d310eb61da41698c8ca487118c66689cf874e273a8bec46316c52c6e1638ddb1092185445388a50f5a3974445834522f9228e58d88a2a47f106cac44c7d818a0692615c08300fe14f25a7c5d7084e18d2595cc2b058a31f258fcb4f073a2caa3e2c3a1073e2c7a386c6650e1a1f142ab523d89764f9a6c6c74b07223632916d205025e10d419c521986da0eea909c2cf03cd394622b8e50947f185c60243a5874a14fc1ad8a3f2bd547f60f3836913d131aeaef92608fb73aa43ed8c6b189905ce16d8173070d47ae3679778947f05fc51f48c38e8a230c46685db0f2207141a28302a3af0d243b187928fb7471c3ed49f793ee08023edc7db23ab1d3c3ea8681235f0e9cb5549278ee6397443d8c0526ea249c4fbc225044e1e9a493c1ef0402247c1cd82d88fb731ac6ca87db18d6369a3edc7db269e31ac49392c1195634bc6d186a30ec60d24311967313ee12ec4a581c511f65d5491e492784865ecc15c93e5030246ba3edc7db18d647546c547db98d636548eb8c6b17e608dc8f58da7069207343a685c3058a1f6c2b982df23fa223447a894b05de04342c189272ce6368c35783a7254d249e6978447061a0924901855b02ae0e9c0c296cb124e02ea901c58b1a9147f63528a011a9147ae63591dda50a32aa8ecc5830fb5475e6358b8a8fb705941d387da9397272c9df51d598d62b3470251d38ee2388c94897bd0f4d47360409360a38b035c296852925390b961ce82e496732ce41c98c2aa387617ca2a51adae4a2c0a8d5c137035d467ea058d90a33b1b2c362938ea31f10ec8c6c3cf07e103fe2b780ff0231) (ReplayFast.packedGroup 6 0x35c6464ccd807a56f20a0c141026a3fd2061d515018532d609b81451f6d32360668f80991751d4acf4113827a044cbb44adb809e3b42080c101026126a6216954c904f20b4413499b8d72264e3a891a88f2f04f456d45038f2e140a4a0c8370a7a139c49f4821807a4c7a200c4ed15a10cc64a08d5a80271a3c33e87bb09221612008c0f91916004c4c98191033641948118f7f083a127404895791046208445a88450662139c20095c900220f0c830843907e20fb4b5d899b0306116ca0e8f26933741b40af85771352351a198c99320ca03e40a4813121120cc48309047080614f42209072932705244c944fb886614f2009c5a9095a5d740c18f291cce322c00984fb191a119c4cd819b2e263dea646c99b20b513ee6458e67002613ec233906289f7126c07c8c8b2d76060c0bf898f066a05240298c8d03362c4c27d82d11156523468a85911a3d32362bf819b09f52ffe33d868b092113ee24d8c8b1cce004c06a817f17fe02b440b88b509f65724a0e8f7889f703e40a484e70b22523427d401381aa03e4b5d82df02fe263c19a80532ca642243d884e70a0a143439f82f705a2066c5ff8c8d08b65c4c7bd841d0936004a646c5852eb21ad49d74013815a507440b8f771eea3dc445a885f042e097c2008013039d0cd619a95b690531274abc882914cd322e83a85ad20d5322605482f70e7d321613796ca98ef06e48f74c65864e5f6a41ac83507c5316e10f9732989f064c28d4c45906e55ba619d377006530065ad83a70eaa498435a80a505b2059429f8c0118665ab261cc77f0a4130ceab183b92c7608c42f4417782ee00ca618c58d273e435a600c3870712300439886892e4930068d98e6e80170a1c005400d894600325ffc08b01123db25e8cf851d123e5a5e7c3d718e12f167c9849d21cd2f06ba1849f09363e8a57acf63093a3f82438c871232e2bd25dbc5a3273523be2c5852b11de48325d5c9310c1d2e664d2929c812f0144a078097160a0f5c0194b9589aa4c0c9064b9381c65c02372c39304721aa4b67837a89131a7447d88d108da12243724b91815217343c094be90af1dcc42b4b8d8e964822150c23905412dae8db917b05920e7c9f64b698d525c325a8c2390726535a5a2d38124d90e663db84bb088e1bac4979253073245fa595c0511ce12c8e0dd81e49637178cb039502939f039421b95aa903b22f440e4227a96a089c8884997b07646549aa493d80fe5fca373c565034509a601482688a131b9c28447cb9efa410c143904a8f8b1f142c6859117191f165cc858917211ba63b487650ece32ba35dc5a5034d17662dc90348a131f145b044618546260221accfb0b12340a1aac5b91fc50b7606f808485a7414487f85b921f90a562f194c6851b014c02a833885030e842ec4269804e0b72100c12f0cb902969ac94ef0502471c1348dc505a612ec14a80a504021d3c3ea86970cf2475467e8849114e21ec47d828d1b921dc444983ad17fe32d436482a3123e5c7c37481ef26ea370a146c0a5238e0a0413491d529de118c8378b6884d30a5414080a505a608043a787d50d2e1a048e38269235e3392134c1cd071e08e442487cb114e1dc43b98e5d25c2462c1348461051a58246c14295852a118c8e38b8129de0a045ca82d304021d3c3ea86970cf21f5c2b984bb06aa2d145cc4355ac6610d44b4852711f6077c30a86170f4a1dcc5c942958502118c3a787d50cf2161c97a893d17310a061aa874f0faa1a048bb8b23052a0b4c05282010e9e1f5c2b994ef0a121aec1408cea8d770a5428491c719cd0a062c684bb2c6610d414089688a13080405282d30e9e1f5434b91c729de2124957896d115223dc163858d308658cc9b38d8f0eea142214ac2d304021d3c3eb857329de118c14a858d0d763004293899717091aee10082d3052a163423194ef088e1d3c3ea86970fae15cc5a487690d76155c5c28b1b251e12ec3ba8969086a23ec293933b03bd265e25d8434852b118c4cb8b8a814b0a54052846316690a560528c4106aa1d3c3ea868122ee0294a778c47014a309c16984470f6e029410091c704720a54362858d188658cc33bd61512d10a56052874f0faa19e48e38295168a319214ac74f05a612ec22387b7014a08043ea8697175a170c11c82a30d9219dc92f8803125a0a5437481ef0c2a185c62696e11889123e0f694c706e21eb2169c74f2566029410082d318690d564e7835502ae0294100874f0fae15cc9598b230b1a3f6c47b848e939f0d545a84435a2e658ca1aac0a5238e118c21a8355139e0dc40f641eb837a07aa4e7c435014a471c231835525320f0221acb230fba10d4a778463139e2cac3ba879b237614f41e0807f05812cae3a787d51646163410091c7014a1a5c34094ef08c646bc8378b2b16d233942848b7e96d32e0467e8cb51b8a0e3cc1c4b2b858e2caa3e5c2c70a130e3c3e543558a12448c3a787d70a1210d40bf91c725665d64231818129de42cc17082e71fa23c647ee835516423fa2284d1d5086a14243cd865783320eea284c74f16461f7421a87d50cf61eec08386570a12169232bc74f0fae4acc591820105a6471c21a975908c606040ab80a50faa1a5c2b9906f0332562c16e83bb077a008c1b8837315823d2432b8b810b862da45bf8b25088e59aa5b4c46316a9195e100969e886b))) (q (ReplayFast.packedGroup 6 0x496692c849288ab11540624d1f897612d468f525b8d3617f292cc4512de1493e065946c8b535d742d490690b56456a2d4c5a90b6e41d23f6c77b0fd9493634d95f9284d297652e828505123e3a921c67d0d1e1242919d1e908b20312202c3c508361012414cf8120d24094831882920cd48be2d890e8a45b04dc7b9c0f31ee548a60799530a4335f9c909cf011bae2682409d6531025423e9b2908ea3fb1edcba448578d5e215a7a1c69f1e8547b634d860ea3ab0834a124123826a048a65ac13d19692c6e1168b1aa1ef10dc87b51d3841a58827ffc4512f2d19363268ffe8e3b1b24b73430f8e3a0c3a022c43d0089380e3588e02943f1d7c50f490d842624322fdc6cd0bf5209606888249bf302a46fc4db18d2636c28d9cce90c2e34128d7cbf10aee2f9a024c04f00923e828bec1a30a1606a28abc4a321cd450600195308dc7450437190e4a13b024484e5143a2b64b3487850bb885618ca484c9090bb52bc657890bb1a1e0e7466450bb95e2304a6dfcdbf217616642cb8d52a177356c2cd8daea15f48bc91a9824a00f050c09b90069e43095c12d8f20a11f52d410482cf060540361148f709fff07848474ff9807242ea7d2d4950dd53df634c869f17013dc682381ec99a7334c8a14f67872626025e0c02f07e12db620c929c917303b47f7449797825d44ba1400b9172002a0b7c49702de4e6ca2e83af2ede05345b64f5f842e0844841461d8c3a432a705c13d02863f4a669c4a31f49125e9d8816f9c16125c0be816f1c16125c0bf8151211214f44fec43d091505be29d8e0b092e05f47058199092e382c07d815102321dc494887eb1fba19e4343868313fa125c70580fb02a2046405487710f7a1b7c844973b185646ec29e84c702de0b042208ff893fb1dc43f586890cf202a47f4827d04520be40f191d29173405c866831521f9125e29d84970dbe46ecbc1465781960344789461d862a405224bc4970f46195c70544978ee2382c36f81990fd618747b3849708725cec8dd8983077518767058fff030202947058fff0132064c0cb819925223f7466987710fd619e42d0973b185646ec8d98ff913423dec8398f5f190a081c1dd91af049a22e41b6841913fa3dc430e915693fb12fcc2d8f251efa27f409b929d0c4e072c8574fff8b4202942c2818c9ff345f43a787d489cb41447fb831520910f3e1e784e49ecf02e41de8b930775019e033915c8dc71b8c89c4e0b8dbe46ecbc1853b0ee23d9c3de86df1c1603741d787eb0d063fe40a987a106ca52040d14ff9875e46ec61580b9269934ce69990f29c1714ec3b88f67075e1fac24b9089030937666ec8e0a9f6b1afc13d4f8d826e050c8044f69a042400c37190169a6742dc2fc90e69a0f34cc683400ba1d2433487e90171f4e033409c800a9ecf475429d4f5f84de5c5a5e8c36d060518767b3861d026e4a740658f5f17a23e3230ed00d1ffe3ed47b48ff9051e04f4065861ca3ab02943de85a1075e161444983bb03121a0c0a9836d24f13dee1b283ad1ef5472e3d380fd2b0946ce21c83f50a7a1d44969517d8b0a45f28d7c3bd0776038c5f151a984564cba8cbcf411eba1b8c7a94fed9f9e3fb43718fe2a32b086c94e517d934245de8ac90ef0dc645aa850d56921e541fe05285848c87190c042507ba3964132839c0990175267e340899ea0cb15942c25061a0a6060c5ff505b8872125a829c67b0d161232825c67b0d161252823d047060930ce16c81731865411e909830082171cec39c810a995f31c41824bcf81f2606a2b3c7610ec61d7c657416f82de159c5e7873e99a7012c6695043af06124281ec15306e940ee11882dca04708a416e501b805207a2808c67b0d1a09f27fdc26d04e61a527f9c67f26d13fa633c979a9fc31d1c49d97cc9fbb10cc20a4fd18d321d14a5394da96bb2e941c88b5c9f7b00e46fdc13d25390a0e12882831bf53edebb191ed2b053e5e58783b883a31a6c34f81d09f2304f4a934f8b8e9653227c2c14325353db6027804d00923e2a708d5b328723db206dce1101b5334e0278cd29e4b12d4c2c4e1181ae384206dce1101b6034c7924f7f8a0e184a7bed0112036175c7fd4313862651b27bdc77d0cb93de604880c28217042c5804f778b9e4b2a7bac43d28b13d960258f649a67035c6994d079a0e34ca7b9cc2d2a61357e09b8d5f035d341e06d8d069ee33fcc7de9053207a3a248214dc7a3ce371cacd4f6d8ba21cfa7b2c04d00923d924e5c05504460212312c9cb0c49313e62785209ecf0864109907e9e9303540648fa69e7b00e4a9f49a9843e26a2796c0d501b23ca2793c0892afd371606c8dc49e47108c8504f199ea65f247d34f0faaaa02ac0448f9e85bb014416e4f0da0563d044e990e49da351d405d4e719ce2457421091449ce310ac20e914e9cdf08a41178300896720ac418881f1032566c25995cc9c23384406880d91e79384679180d5209537266e48e1101aa033c7864e119e4a03247be4dc981a203640658f0e9b8b032c7d34dc3a26216dc8954d33a5f23dcc7c84d319a62422a645c437191534c6ab290b69a3716dc8744d198d361d0caac4d178d8a077c37494f4991703946454141827a050268ac4bb2c05341e0668f7c885f015c217808499fb04f4aca4cd582960ca40984cd380923d9a668c0270175048e0758122991b) (q (ReplayFast.packedGroup 6 0x1aa45c053778c3634629bac7730ea25312946d3410919464e1d3937a928f0e849468946927342148c9893893ef4abc4af9426838307044fb535da6f614fc1ba5357806256429a0c67f0d0e1bf2939c0a9060a3fee39887a69fd31c9c39787a69f7f5cd4c174f87996a05047df4f5380724d745354f3b8cae03247c04bff9d0e0f645ff40f781ee3692788cd450a5634ea665cccb1a413bf604093569de733b42958ce29de349cc6d04649999e15ec67746258c4a19222ecc5d9204938ce79485b91ea518963128e328c93189483546478c92191c04241bb8376342a771c08b01223c4a76bca6515893afe7f4959903d139d6165830494cb15ec5324e5b81ce1bec7c34e33a0ea16b48344dd7990a09bc014963a999714ac6954c458de63cea21ac0e31ff60272074c0d101963c42043c0871996375c74383d90e4a19ec3e98ebf1ac206240c580e9188a3d345808115086a169472d4c45a81e16949b440e9a68202c472c8ef1160239d404f8ee3028a06bc0748e332dde212c6228ed69cb73bf472d85b51de5375e6eb8086a6d306a40d283ab179d4d9e3a286230d8a5efca068969068a23eca5b83b8a6cb0eac9a983b8a6c30d6c0ec8868a6bf0d6cbd88868a6b31ddcaee525b8722496a402c74b058e20129abc079099d4c5e1708b34a5df09bc806528b819603ac8d0c2e302213fc609d8ff0a2d3087ca244ff1828e3fc2802c143026e401289fc0cb05c656027fad163203a13b48a5472b81b251b219ec72b0e6e0cf279dc6f905724bd2785d523035d2c2eb0d93a6810f169c04385a4886b2c2c7858503072210d249cc3a1238107a615c86b3127209ec8b8824103d13c2e3048b0b0722140a68fc453098d345e79d84c6810f021c8aa4a818dd21f7a4f5cd1f1a7117be3a58c4c811b023c046890a837f02a4a5f408797ae021c3df8f0b02ce60048d0964b0312062c393872f09c6161ca3f80b7090a473c7fa8345029e51a408c897d0bde0db41b4835b172645a425683bd07364a2c68b81ef037e50fc36087e512d221ec47d913f1efa1bac4f58257123e2a0485649eb970227ac5c3513fadca367a68bc6111a2e44fa945d2d3171642b412b90eaa27f365c89f8d329a2f3df4a798d16a27f365c5c282571e553fd68d084e3031602cc2708033016e0624c0083c1163e24f408c82cf022e0c0c11480849e17021c26340c38196030a6ded50f1b5126a60a389a89abb04e47fa4a8197de14ac5f24a1f8e921d2c621408797ae021a372c6e92739075e1c88a60810f021c8aa409b9a8e4d845f84087810e1314261935f010e059cc0091a12c9606240c580dd0e7a138c270858701661204019809b022e4c0c1b481d70605026e26191a125161cbc269872708a65ecc8fb80ff03464d5c0a7839b26b65c441e086f30c16026c8b486e526b227ba372c5ff12ce259446691910ffa287c1bf86e5184d287ea268b49170e475c59a409b9b5236f46ae8a810f6a259c04d919f1a1a3c2c6e7409b9aba026a1afc393072a309a043c1670312062c043915501ca0d7c2649301139e10fc39987ad111203741b681a301fe0edca228478810f021c8aa48bf8d5222fa2b6c30329621cf4728856e81374adc6e78f0b19dd021e0b3818b03125ecc36f87bf0a8e039498089cf28de10c421f936526ce02eca0784790052009c043809b0ade15b407f94692a021c9c39e872f0b0e58fcaec95cf262e2f3c89f8a1f25de4d663749358a5df4b4ca879162a27f3d948b4936925de458c81c901d227e14acae152efa5de095c5c453699e56366a9b3c18b28de10fc98081890d660ae437f98372c1e0be407f536582ce062c07287bf25ae02ec23c809b2a020f029b0cd7d19522ba46cd535f93064d6c3d64a1f92ca1ff450f936d21b2364250fcd251a56287c693535b8df60f029acc7df254a1b443698bdaa6a70d8c1b08084a6a31d0c9e14dbd8fc64f5c3b38dbca69b1d74a4c8790a6871d143c85341a58a268275fcebd1d7e16d47274f019e023be42da8e64a4971b14925855e92571b1449552d39afe14ac6d35169a5a6447a8aad1552eb5169e2d3916886bf2f3c0a491f70ca20d7a99dd1910ffa1b92996d72d06054c7e393872f0f494c4632887a4a60713142618084a6030204a1052f9837608a49cc513fa27e00f483891631f5a45ac89f90b1028a032c5a7c219169d4b8e1208032a2d341c48b185af22d145568aa906b0b6641a22d3c5a725c53de60658f78a5eb039404e5255a4aa3472977d04d25cb16d487552e3a0ea16d48b252d59fb623dc2af52878c9e4a1a2d3c5a70b5641aa969d11d0b6a415a953c64f254d4b360038da29a2319fc343870298c730546318d109ad71dfc98b4d399a7212c46b55081843a08541079080a5973d8c1438fcaa5930e9c0d352c79b0e15d469552c59d0e0f6405c904aa58721248c993d6a57f405481085f9200148060a89200a57b110421e870493fb10e44fe4ed99d0e109c20d8ed8a5730eac1b083bea56f1d1c62552b18aca14922cec59d25114ab695795e8a44b452ca4990d0a1274894849470d8f9e1c343e6529b8aee4a6a953c6b10c8a194426280b724b14a6e92a87cd12a649f48bd8950a5274cf447e528da3264212910c6d10d5608e44249221255e1c4c95e52878c8a584432852798b1a15dc2dd52738aee3612934ce9f15d5) (ReplayFast.packedGroup 6 0x2bbe74385cb1d8a3c247038b211cf5132e19d867b0e4a005c3ea8215045e054c265843d01ce50847688b9e89970cec10a867b0e4a005c3ea87a30d061bf45c98b9f2e76385219dc215002e1e8c34182af067610f4a2f433b802e1a0c10a87a3055e0d94bc88e1d1e123bb412c8f25067509667628e2705ce39ea10ac3c1002e1e8c10a867b0d061bfc2658e8707b2414c7ba904a842b0f04346867b09960854241827b002e1e8c12c433b9d0e0f642e585cd18be319c6108e85176108562658e8707b21cec10a833b20c20c1219dc21509962ffc00b87a3067602e4718433b9d0e0f6439d90610611085610a83c084f3060413c421589963a1c1ec90612a66005c3d18dd51d76132c5ff85cb0afe02cc05b8181077a0cec1b88993042a2bba19dd73b02160ebc0cf833b2e363c12443ce87007a221a5cfc5851c2a4ac40c244cb973e005c39687250f4e376421e867b0d061bfc34684cb1bd938562e885cf0b0a05d40c24ded84f6096671882589bb32e7c39687250f4e37641b695329bb33754341867b0e06172c10a8d8e973f3b2400b4a49827a04dc70a4887910e4a724bec57f0b49221e09e81431c35209e09d82799d0e39947768e7b1c4e390c7598217104e55b212cc68d0cf609e474383d90b96475210ace871d3a39ea00bc0172a35034e04f80d28277468c74140d39c7a392c045825f1e15005e00b814f1c563c0400b9521030654940a78e87007a1cb42e585cd0e4a1e9452497d7261254740698ea30dbe09647478215009a2e7c72b897d01f20384c02813b1c424a744434b9f809a3a1c01e805300ae04ec710929d1c7237b47908b9e910f37644434e5792fa038458942599d0e00f475e8e3b18d237dc7368e951d02109412c804d173d26ae8088e870b9626aa725ce770b7239ca5e3ceff0b6a3bd200bcf01002e3992183c06f00d2132200bc5cb0e5a1c943d295212fae027c00b81811c2e3a1c01e868d0cf6174413d92cf1d465e447478215178e013418396ef1c424a7200bcf012a42061400b97d71df5005e24180e50d1a0db4a99837106e619ec13b8ed100de005c82740d3813e392c0698dec9c9f027c94e4dfd9bfa37b2718ce8707b219ec2e8822b273138ae1b696de9c433b547434c699c9e051475e413b9c6204ea0a3c14718d2395a70bce211c2d27fe40388b707c526ae7238e4f1bda2c84730488f911e27fc4d54147828e0514726413b9cae04ec7154215842a083c73444d180de01a4268535f8a76021a7e6d35f06b61ab4054935f10d2578c19c87811f9949962169624a3ab38949328b809c931a0c33d94730dfd38be037806d2a8521ae7248e2b07163a1c01e8e2f101221ac72991d49c5b38b472681391c5538b609b81431c5951ce5d38702a3c71e0c0df851123c5238624e88e0a8cf44ac2dc912ea46f1d0c91b54638de257b2a2ec2bd2605513e09c81431fed5126054873105965202a1fc517179d191e15f86890d022c3432386fd086e5e626e6d3031b9940de9d68cee8bb3176481b543988624012a1ad6a30e0a1b5cac354338102020c1ba522b875a0d843be922aa09f120c2635005890651ba76ac41b084a3b527f8c03107d935767f890051aba413a915d4e506852c8e591922b03d905de0bb8c32a8631d74a658792a84f084c56d542587560dd265ac763196942d610b821f2169318677b8e1918c14e9e32b8f3b1e514dbe2c9858d1ab537666ec8e4a85331b4c14c520585022f0a52eca5d21c242dc1478f929c6738cc7ab4ed38f1a18926e6c6811da535be6e6858b1add428ea4891e91a225f64c1b508d8e061c1436b97c49f67087c10c908c9ba700f401d90a2982b18146e94bc9982a4e9c5e44cc38eba1da47d94cb58ebe330a0a0ccb5028145069b7953d240a40f224fc0cf093e3f0a7d9c765197d3e86025884b109e20dc8a0880a99a7334c24d849f1f413e1e09783ab035505060a08f8702763eca82ec429084641727f8c1451fe1115622a8490a8471904b6149938a7214dc04246438c72264a320c6410c85137e3a5934a8483090426f46018c021b72038c6bf00e150860a9853c9757488c3328baaa47b164491e9454a817163c25a984a90af1b5c42b51d78a56475a91bc61b2ff648dc8f64e01896a23ba441d1fb1c022514332888299b333648fd53fda19a58b486553f1889630c2956d17325490ab61d092ad05594fb6151924c88c334345d28d9f1822331c2308ddc8ce313542c48670a7d71d1c8eb52638f6a1b4c11b926291c3107447053e7ac3a2e2a797c6ad1e5d0fae3a8864b07d505ee1d3817a93371d44325899b08721eaa484c6991211492e26a924a920b186c48253e5838a5d4a9efc7432ff54f46b0587ac96f3361c0038ca084cf1a7c151823704cd2d1e5bc8007168d3f463118fd0a79b3104c268b7e93ff27fc6314101835604040d453cb8d3a3cfa3c7c7430f1d4f265878eb6a787052ca4053b18e8633b29d0c28f274131ce611800718e54eb66d2800719514e9e5df800718214e96b698d6ca747001c649539f8ea21e927f0c2c71fc14e460f19756a71f1d24673537f85924dfa9c6c3af25210f2e16283ca920b49c44828f42863b5b840f7831c8f531cc43d452158896485490652fb8e964bea9c1c3a72f410e363118c0482f705eca7f838c87bb1a741ee45fb87fe17ea9c0d2ed25d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52d48884c6186da4b5a176c74b06fe0e541764c5f8d524baa62ec6c724bd3116054877506da4e1c3d385390ca1308612292e297ff06541dd4bdf99ee33fc66e8b3519d12f6e5bf93c918812f1e3a48d8e9763511c7e493a8966b0ffc09d435f86be2d541c88b34974f5e2c0d341d983b20c0a5d1c38f24412e7e3a886390d724cca5cac16525920e9c8de91932e8d2de65e7830496a7324c5a88b6e969f4d2c64f4b478f82059460683a7237a0eec1de87310e7a0b6c5c9873f03092c8e3b193ce96270d943d64b098d924fb2580d3d107812bf65bc8ce495df2d1c5a94a6d8b2a367a524cc9b1aca07d45ef45fb8ed617ea517c7491b21278e1db8384802f005c8f146ef802e1bba4d5c01728c5263600b8b22924f005ca244925802e4f0a21ac0170869243e00b8c889157005c6224887802e4bd20dfc017037d209e00b91ca900b005ca40409d802e02723eac0171e051ade00b86b688f7005c23d4271802e09c2191c01706451f1600b8df48f53005c4554757802e45e2083c017020d0bee00b82fa8e7f005cac2473b802e56fa39cc0172a011cb600b95188e4b005c9e3470f802e28ba23ec01708f91bfe00b943681fb005c07e42d7802e0b5a34ac0170d291a3600b873e8d071a6c0ef467ba2023d0a335c7092ff519a634086890df91826015803108ae2bf22e8d5fb241905de16c81768b9f36545c5892517e5173636886cb17b5172e64a8de08b2b32949668cea89971d743c844778e521ea2200c59724950e661c88804855b1b4c156438b8aee495219fc0a71e7503260648f9886771d7465a430f8e864ada15dc321121d06ee13581ba8543089449342798e1e0c3a12cc69d0731085633f8476828f051cbbb420580762d3a0a3c66b0cd104ee2ca8b9481a71aa415040b3842e457a04fc76b1319005e04f80171d0e0f642e585cd0ba2034c036805500ae38bc0598e591ca639845758ddf03ce54e4583857b258a29b2085c5d715d502ce06980b3002e034c717806b00de027c2a28bc681a7027c00b8e8707b204ec0699053087a31b404f80d31d0e0f647a6813b20a610f400b8545029a3584085413b813e3c02069c09f243102ce010801f002e172c6f28abd0c322aa204fc09f002e01ac0378545013e5fb400b8e2f00ae015402985cd1df238d474f84011db9027e33d87250faa027c059801702765f74069413b8166060c39d87250e72027c39680b302fe5a745ff8584816702cc10a40d39e0a39942d78ef88167027c39687390e7619ec39281812d3a02cc24187d50b0902ce069809f02761c94930809f03021cec39287390e5a5a7400b8585104e02cc72a8b01025a14ea09dc13b0b9617449f982588277005c64897d71ca9034e04f86830cf6034c2e780170b9617343e2865281a73c1477685b11cc9027e304809f01a604ec0c1817f2fae0eec2658e1d1466278a09dc0d30c12027cbeb85d10b9a0eec86182bb1d9a601476c813b033e0e2a069c609013e5f5c5248609013e29a4beb98051db204ec10a97d70b9617449f982590eae3a5c37f8e64813f1824584868d030605fc04f8e1d14662c4c0d083ba813f3a1c1ec860916121a34830817f03062bbc00b8ba3007a26ac04f80d31dc214ec09d850b067e38b4102833a81a726ac0698ec11f6609e2069c14701a637f2346caef1d9a5794346468b804e5b2a1c5c38b110e1a2a584c60915de2924341867b0dfa172c2e8825927e6085212ccf09002e3a1c1ec873b0b961734712830904b23172346c0170d0619ec3464aef802e3244a904a6981ce10f45f149e383422c4a435d2610ca51f165d3935a8dff385c743803d1c9d1826341867b0b9e005c2e685cb0ca63924341867b26b61c0a2e7c6ff0c1109e64d58e8707b2172c75c8c690b9e29a413c4609802e182477b468d8dfa3182304c0170b96173476745038a061f141c786088d173b6415d8e2d1c9a21ac72345cf9d0e39b42eb8ec086774a7415dc2bb043e084c73f42bb9d5e084474642799d0e3b046fb8e3b084e209210acd610309005e10a85cb0ba20cec39d801706064fcc346952d295e2c2200bc2bb002e0084b5d82151c3a1cb4392833b0f4e5f5c15d8e8707b238644f385cf13c6414c74383d90d1619ec248804704f1173e10a872d0e4a0cec3d397d709623bb215dc2150e5a1c9419d87a72fae005c220952d0576173c74383d920a6486215dc73b060a0c0c0a882ba8b9f0854396872506761e9cbeb952d0cf61f5400b8e8707b21a2c2e79505092239e4a44814d104f02cc0c0810a8b9f085470e872d0e4a0cec3d397d70cf61f5400b85cd0ba2173c577853902a21614a668175104d2bbe10a872d0e4a0cec3d3801708822c34a96433b842a005c396872502a61e8c117833b2a4a2bbc073951d008a390474383d90b961734712926895df0db4392867b0faa0cec5778e8707b2414cbfb921295df0cec00b87a3149354940c184cba0222bba19dc36d0cf6005c10a822f0f46054c743803d07b21a2c70e84cb067654148298e41087a54749078ed900823a5c5248e648677132c10a833b1be1132e10a8e1d045e005c3d181531d0e00f41ec868b0cf6132ca828e41241e3b645cf8bb1087a120ca8e804113563a5c524c38b14924a725d8c017042a08bc74383d90d1619eca8287a30d061bf41604b9f842a132c70e80b92021) (ReplayFast.packedGroup 6 0x37d40c08f4101120414878819921c2064c8018565019605fc7e790df01d633fc08890b705ce169484592911f9104163eb904c819341340649003026e055c05e81a5020a032c15d83af035e169442585471086427215dc0c92006413409b80cb09ce3dca064c1050576413475380f9019205140a190eb21b60cd42348c64819304140cf90f1057603e475391f701520f840c18f41090a51a417a8c6510e21cb48ab80c8890b0aec1f081831e8247dc16f8105033e43c407c8149073641347538ea51d42436cb288f791ac22134251830d1736439c098954b0a261464487887087c34134082819f066f37dc8784105857604140ab80bd1d4e43840d481a3051e42dc1df833701f218fa15dd04d01963f3c67e8fcf2b064132082d04d14a604148018137103e212ca424105890a41345298ea70c620f840cf90f10f62436c15d81050faf16bc875410581f2289c08283350d191ec640f884b2ca241321f0c631090a4134529881f1096055c06580bd03520f8419b80f91d4e18fe15d8cd50a22263c3464631a09a294c40f884b019618fa275c315078512168268a53103e212c275904d0196294c85b86312116208c3fc881f1096217c753848505be02a469893f510e2060c87787d70b6a46bc87591e50f6256c485047f9903e212c31f904c8c634134529881f1096032c318863faec63f3a318d04d14a6207c42580cb090a0be4275d65121b5121682691f7080746ac80143e1a1b6050c0d743c3826e50021a5c7b121b50c9e2518a66845716bc87841f99c0e0d2a01fd827007d063e44f82df069d00fe03f807b0106436c57d822b046642dc879904d007e063c0fc90e9064e439c1e1845b090a121c87290a1078a0f8445d88c5080603745e243c3a1d208cc0c7822b211601ec041807f15f642dc1e184859a3643ba1e1c20b030240ac1e1813d03063f3a1e1c0d90076013440387f910ba207cabc8f93281e060c1268fcf2aa6437a193d0db010641340fc90e90b6216e487890eb0a0e50820fcd0db046600fc0c7904d0456422c01d807b010601fc57d90b7009a082c4e790e5214251bca2c900508b6121436f90ef0c7e03747c980cb03f257cc4ab83c307c216d445b90eb100e143409b900283f343cc8738d33078a18c4b1783e0831f43cc215842721d2273c872403fa1b64134115807b010601fc57d90b7009a08cc8798f41007e063c0fc90f1033e0664801902b064e10b421384211bc90c9e105807b01065704412961321d107e686d904d046643cc2d790eb03f2109c21090e521ce0f34119822b00fe020c2a287a12c6107e610590db046601ec041807f15f642dc026822b211600ec8268f4101a200fc94e818fa09a018409b8145027a400c8758fcf033e0644193819b01f243c48158bcf0bc23e4c27390e71a6607e4251881d080d00fe8268f410456422c01d807b010601fc57d90b7036608cc879820b1d4e438401f8f9309d6400c0ce818f21e240ac2d790eb126a219c09e8fcf0f6242840fc881710be5bacab24935884e1084872893521cd219e06890b7009a4a72275c20b00f6020c03f8afb046608ac84590b7036600ec8268f4121c200fc7c980d121e604dc18b886721d64f7441e81251aca13ac815819721e1219e09b8f4101a208cc879807b010601fc57d90b70456082c4338fcf128206ba433d08b0076013475387b121ca109c403885d10e2588a0fccf4110e2552a01fc0d1216e01348798089051e55f44118867290e07e418683170be234cc801803f21d60514c244e0785c6437a6fec0a90456466c3a8837488d3141439f445dab9a5ebcacd808908ba11a48dc80aa9bef16ac8774df5a5ca43ba6f6d763128325044254de1ab6e37826f2d0eb21ce439428393289bc314143464ddf9e923c647a48f0e86ab0d547f3416d82da0594a3c4db18422084c88242439eb63ca42d78f5682db4a0c05c86bf1bbe090ca0a8db1237a5fc415b816d00660fa42488de10e4e473c7ff4de187d21afc68b84909bbf0b6c0b493048e3b08dc151871c8ff71da43fd4dd98d4e375650f87d09acb03cc18b811e9ac3022406880c323ce547c426884f0daa2e6c44d95cd01560d3c22282370d56084492e4d018512547a67fc317234e55f266ec58522b132d688b91230b62415a64fcf8f062a3daa64ac39107262c72633c7e90db63dfa62cc22318cd2e5e1fd861f27f52ce65cb8b39072a0e445ac4b979a022e5c1c78c58992303f4a3485e884c71aa462f965d04c50bee84a87510bda181cb9682fb235123c60b7938886bb0db405488f106ba193c58683c08cc71dac3314b738f722dca0f4c2b92d460f040f480b928dd322636193768e57136c72891e88e3f3484052871f0e5616443b38d2917b24984bd997e5186a1d042b98d2309aa4a140a382c7199d1cae695852b0b220c343b3928f2c8a25ac692964d263a348c2b9872a8e3f02946908c871a561d9c6448d2917b24984bd997e5186a1d042b98d23058a135438f4c898a56001c3b38591251e259c46693eb199e3aa461a43b58db60ed2636c3a30ed25dea489c57724811c7e2cb81468cc70ffc2e287b909aa112c49d89130e3e23549d086629243170c311892091d71c649e5472b91ee2004475952b0b7a16ec395929698d3188ca5e43538d3653b219bc337287d042609c810906a5076616781d898cf)) (q (ReplayFast.packedGroup 6 0x144031805500a61e449fd8345093a0ae400544b780ae014425b8635892e29ea25bc7dd0c6a4c2c25b859f137a29ec56287dd096e167c02b958f07361b344b287fd26922a8492b8aa90d5253744ca44b78b4a15fc25b46358c6a53bc562463594ca1f741cd80572b1e009403783ed0e6618d2366d2a524f62a0a31acacd155e282c55444b782ce1efc0358069004a01bc358845312c61234393872f0a7a4a1c1f887ab1922062214dc3ff0ed61b3422580470aee0a6c906813b11ea23dc296852911b2245c4ae84a51ae24d2425a84b7042625dc31a486782ce5faa430ca451442575c4e3467382ce19ca41acae7148a0e844e3480390062b32419c0a5157920763a18ac490330e9c0b297ea900729040038a188a4b14942a247f9957a14ac54c47d78d324d9a3e6c6d127e11ec62c3874b2df11cb602b80550d871b5cb20467387565faa338c4b52199198e36392488c7f162c90f463199a645222abc18b305a0632291d40f032a061228cd307068a0c12289c6730f9913ce5de8c89177509160548c710d19090635f8695048a0902242c239072627dc1bd446b8aee19c214ecd0918de0e3c5d041ad85920e7411d86c91a6a186c93881f502ae225448c811b10060a740d6446989da4512201cfdd28a21e921f1c23b0cc50f86596839318450d2e263845e867f0b243b48938866f1b0c25a8e8b0a450cd62c688f512d254bc2ab432ba8ce4162189c8f512d2254215dc2cd17a107a6b5182af087e07a20f6c43313c9074e2f1918f121d048e07c81312b6e11a2031cf9b00c63e02057c835021d018e02b8fa300aa3e3c0298f6b004601b409b80af02463e240f288ff049a174c0f68f130cae5fdc7b181d31f3e0f1415d8213041e018c7d8803508b6119c72d8fa68577015c7d18f9f0836014ca358f6a83a7015c7d180551f1e0cbc2f18fb10426108473e845b03a507b605781231f1201b401181e500aa3e3c05c826f006a083c06b833500a63dac09b80571f460cbc01c81d31f3e106c94e41d3804a01bc1f64123815e014c7b5813700ae3e8c02a8f8f00d601b401d820d02463e7c0e997f71ec63a2415d824d1062322c4eb8fa683a701547c780af00a63dac789825f1d120cd2091c0551f1e083401d80531ed604dc02b8fa3065e106c0918f130cae097c73e88071d1211ac5cd8f631f5a552c0bf8f6e8247048c7b180af2fed048e02a8f8f00a63dac02b8fa300d601a4036806f1d120934768845b136502be02b8fa300aa3e3c0298f6b00d601a4036806f015e3d8c091865701ae371401a81ed1f123a241268c8b03a63b420f6c0571f46014c7b5806b003e01b41378c851916074e22d89b31f3d048e16f80531ed602bc7b18a751062230440c882d007204dc02b8fa300aa3e3c012832f284e3ec40e98f890656201ca1e8f9f062601547c7820f006a048c7ca80571f46008c03681e727e609347898ddf03da58e43d18fa88657015c7d1802508360cda0e9c2df00a63dac0578f6314ea20c44308039026e015c7d180551f1e01ac036832f041a06cc70681d313ae47c478985d31f4e106cb068f9e815f0b7c0298f6b026e048c7ca80571f4601547c7802500de0be47c4832b067e3c4c12f8e0d05fa217c20d88171f3e20cc057433f865601547c781231f2a0be47c4820d0076014c7b580571f4600940c18fad0b6e3e9c87b923f1f3d0cae32b80d702fa00d40918f95076e5faa091c05500a63dac64f832b067e0d2c0918f6286970cfc195805500a6327c7c782111ed604e41a5817d1f023dbc1279228867f0d14011806d05be0cfc7c481e5069609bc1e0434b9f020cac02a8053193e3dac32b8d5e867f0b847cd4337a87a3e7a19ad7f71ec50cae02b8fa300a63dac2768fa900de01ac1954123a772048a0f6c43f041607b41078f95006a039c0208f6b09da10fc073804128563daa0f6c41f04220cbc19f8f81027a00dc40388b7173647c44189619101a3cf45528f8900120b7c22d822d0156093458d81ed1f3e0c4e2e983e285770b9c53a427f878a00f4027821900ca22f44598e5f097612c410295a30f0a08ae273853a83f3263c0c2410585c609fc88640c9906e212c8f3403fa8fa3f0a01ad04d01923e4c01a90eb007e08ac815403f81923e4c15d90e9209a07e47a080d1007e2e6c01a90eb020a400c09b80f309de116c83c90e7185a55ba15dc03521d616e4826422b832e08aa01fc03f03f3032406e8f92807f41347a080d1109a04142014035a09a00d48748105200604dc01f884d01b206ba01fd04d006a346c877803f030600fc5cd80c91f26413401a90e90b6243c40d090e1032e40ac06c810520063a9c7868313069500fe41680c91f26413401a90e90b6243c40cb902b2b063f3a01ad04d020a400c09b80c91f2600fc595815102a63f3c86d81f921c200d441c882d287507e67e780c91f2641340ca81a1205643c42d590ef03f241e422d848327b23d020fcc1052006439c27981f8820b41340648f93033a43c43eb80c91f2641340ce90f1007e0534595922e81934134064902b077a0644801819921e2041406582bb02fe3f3c07585b121d210f419a81531bd90cd686f904d0196468486d42bba09a032481583bd03320cda082c0c92056413406590eb1bea051408290f10326400c15d84e702fe3f3c17acc2d127d0aee064902b209a) (q (ReplayFast.packedGroup 6 0x2944367839d145a0a346f7870f2ed648ac9cd8bb714062b7c161858715a62a1c1c883e284a756e4029806d04a6367c52889d1073a3dec5164253801a0e6c12989d50ee226fc9ca85872b722734be795d5138a0a6c4e34253801a119411d839d0d921a6c1cd95b92f9e094c5818a8b14622b54433939b15c2161c14d425387365f3cadc805300da1dc4aea84b70a86157c2e284c11ef6094a2afd5b900a601b47bd8a288a8756e4029806d1ef62882260c7b30aee485225bd5b900a601b47bd8a1c88cb0e6cadc8ce914aa4e542c38a3d0b425f3c522829b14850036006846510662a3a232c00d2b72008400f8023004a01b403787850cb626fcb8c810bab72042c30d8a8282170e6c02a805100390036adc806d00de042c52c8a5119d200340528a54821756e4029806d021620cc4ec8b15073a3dec51b410b956e56e4557806d00de00363c2865b0019019e25a915c801b015c028861b00ce018a005c00b021600341068e230efa2064129ca15137e0e7451e420d952626fc1d0881914790036005810b001a5804951806b00de29f454585430a5644ba006c10b1526042c00586df00ae0094028806f00c644ac894841d001a3f64309845b08ca0fb4893400d8abe0b7c005912b00ae44a420e805100c6033c02a90c700a6403c25b810b0dbe01ac034804700da01bc01c800d026a29d4899882b1062207c471942723e23f0c2609135041e0834818857b1536116c35380352262482c9a886f10aca094c7978ad88abf002c8958057225210740288063019e01548638053201e12dc08586df008e008c036855f27fe5fdc7ec8039026a187426088e111be083c1068b9b006a427cae681e504de3d3a30ec0572252014c807841d00a2018c067800d226618744118fc3206215ec54d91310aca2b745c689f48c3b014c807882f2ba5184e06784c111ba237c40f8b9b1f865734818817d1e9d157e47f909f00aa431c1068057225201440318053201e157cbfb8fd888cb1194233913103063d3a2afc41d019e43b225bc10b00162a3c35793af00d60154029806d014a4984390872906860dd41dd43fb87420fea085c28b00a2018c02b800b09420a3c25b89d9014a042a27ec05100c6015c02984fc896f002c25b44fda94a405225bc28b00a2018c02b84a1051e125c2c384b7138a219c40c89c72f425fac4dc844b09aa25fc0ab855f11f223dc957895d134512deb00828b00a2018c02b84a1051e219c40c97a1106a27744bf86a919791286895849d22510fee40c8a588017002c02b80510b0e18d2005c00b075e2b32145c05100c6015c02a90cb093a4332129cae114e248c495287e30eb646b2005c4b7001629ec085c6af275e471c47f806f004a0fc4010806b02320144031805700aa011c029810b019e127457a9015219644dc853813501d6108c106880c8217094c012806f07e223fc89c810b2151094e028806300d6015c036806f0e5a1b5c4e083750a821e4425091528217015c8a2805100c60154036806f0cb2457445b810a801712dc028806307360154029806d00de29ec93d896912ce259448b88cd001620741fd825315ee0a2c24e9017219a0c5451b872d0cb222cc583428b80ae0154029861d126628dc3968b0684a71d743fe8e5d0da21ed402880630736015c02a805300da01bc129828b0c2a19643c7872d0dae2704250849d08523b6c865861d042228944b886a10c25128602b805500a6451480b90cd09da5fe2145c6d10f6a0144031805700aa39c4c158aab15d6170c35084fd0c26451486684a122fe0a2c4e6461380a2018c02b8055008e014c067849d09324054865861d22fe04e4145929484a71d0c48b87b500a2018c02b8055008e014c036806f0be22e5c4a48659257e04e445989750c2622dc8a280cf0932316c40488171046218c460825327012306028806300ae4514067805521961c142e28023049a474c79593f308ba3d42129c05700aa008c03688bf03ce2e04b7f82531e5522de24e85f92199184e30993fa916718644998613893a45721fdc4b7001620741cd927b12ca1ff44b48e5d162a2bcc976861307f62c0a309c34500ae0154c1586d70c2618543989251038a0b841818c48903b0e6c93d89650ffa259c46689691cba1b44028806300ae01543c8881d162a2bcc97688b3160660ac36b86152d460edc92889a704ae00d2459c06d00de17c432c96b4903b1d7440e874311664d3240ec05700aa2bdc9a193070c2a60ac583400b873649ec4b48917096e002c58a88c1103a22da460c39b27fe2c1c5cb8345129225ec02b805100c6011c02989d9017e4c9c44acf8d2539002e9ff84b700162c0c40c83ab19d2001c514400b873649ec4b48917096e0144031805700160fec3c889d5076e0eac382939714610fee25b89d5073649ec4b4891712920d144bc876500ae0144031804700a602fc9938f8d253a3e141fd91ea80170e6c93d8969122e1d0c5cb800b116e22540288063017e25241cd805700a6230430a8f1727f621e424e90171abe4c9a460c05100c602fc1a286d10736015c02a804700a64afc09c9327253a06bc4b78fa1207e20640698ae9142122de368805100c6015c9a6879111671854b5a489587361b444bf80d3103226e23d5d5652852295a005c39b24f6259c466800b0c2a538a3c8d0fd093a43ea005c7430eca) (ReplayFast.packedGroup 6 0x4abc48b895f2bb6361436c87f916fe0abc30a88791b0618dcbaf47f986fe36223c7c39d17cd0bfeb44816c855b0ddc6c482ad07561e3c6508afd17ce25a44b28d8d16d2575c47d87fd18822dfc0ab8c611b0a0bfc4d08d23269252f4b718d8085ff02e408f818b05fe3602156cd8917ce1fe415685fc8ff336243fc83912c7e3102156cd890d521a845bf82ad1b011fe66c4837715fa32846c68c4106da2f9c5b4926d16fe25a447d8c610772361414f869b0f23198c69e478f875632849368be6855b0ab44a9917b236e36243c78c410f223394c368be68f8f164c69e479197ce4a149368ca08f1f0ab44a98f6119ca2daca6a8ca0855b36243c792ed1b02047c620816d19ca0b1c69e8593055a2f9a3c7cd8913424f4c691472d8e8e1d74b7e472b857e0fea38bc14d09411c3e36996928d9b0e3c4a3437b85920dea35bc5770e86220a122c0fd2e95002e00582448483002c120416d801605b21aec00b06b91abe005872a8d23002c62246738016308232dc00b17b51826005860882ef002c0bb4659801629a2323c00b0c8d19460058dcc8c83002ca2e463580164d7a30ec00b2845184e00586408adb002c4c9456580165fd22afc00b2621021e00580868ab3002c981454380164d4a292c00b26c91476005856c89fb002c95344e9801632ba268c00b186513060058f96896f002c35b44a180162b02232c00b13b50116005804487f7002c32843e3801638fa1c5c00b1c090e0e0058aa286fb002c3e3433f8016387a183c00b1c1d0b460058e028587002cb5f429b80162812146c00b1bfd0a2e0058df884a7002c6f3420d80160b420bac00b1b65047e0058cc08217002c5f140f580162f5a05fc00b02e9027e0058bd2810b002c491406f80162c62036c00b161d01ae0058b0c80d3002c58240638016477a019c00b0065015e005808480ab002c4c14053a0323fdc2dc901680a30b242424047918624c2012cdc320b1008e36c869480431b147d2401f826e051480c400da002432c27690ce8017007c006802500da002c0128aa0801700340238025004602940058021003e1f740288b070b4a2a3cb58839b013d0146023800d071629ea023c025004602940058021003e00343ee805100a62b4456b8acf254a15dc48181570d21009600f800d2e7601a4005806f0992008c023802114f62abc78b89630c2a4c7a011c01f001a002c25687f90046011c3b3859115422af426a80250ae626f4bd98ab7263a59145544047803e2a62012d2930b75008e00687dd103219cc012401f80d6015c029806f003e1474292802301ea015c029801f0a3a149c006800b095a2b942c6804700422c1c4de92ac808f015c029801f2e721472012c8031579008e02b8053003e1474035806f0a4a007c006805100a620647c381a52d62055c1cd88610b1a15dc991401f801601a403784cf01ea007c01181570b0e00343ee804702ce0664031820d02ca29fc51e80550aee0092031c00d0da2008c00f80f5008e055c2c387dd033205940318835089629041cf83a1136a0a341b2857718622752031c00d24f62594929919100aa244c5224055801a0df402a8383238208d4a5d897e80ab0154161871724de4de4430404782ae161c0068a8f02ce05945728a59089627641fd887725a9008e028805303460e6c1d580f5158a03d42cf800d00461dd44de8a190ed22a8453d800d001612b402b805330665dc44b584d31002148429392788047002c034806f099e015c0118d6b1032167c2c3800d0fba0144366806312ce25944b588911002200c006800b095a011c4bc8ae115162c0c52a89d5146249e44e481f5168a02fc16489a914dd03d600592c11376498426840c1a2ca13a48a64093a2e61f7a036c5910b1a2b3a010c06900ae01bc0104025a55e25b445488f70ab10086ac784ce801b002c034806f159a133c9de8069001601bc26484cf001a15fc2b984ad122a2a8454c8a7b11de2af2006c00d001601a403784cf00422a3cadc8b0700ae0154bb3891515ae0ffc06090ca8043002c034806f25821322006c00b001a2a64034806f122a133a00fc307001500363e184e72e7600344de97651dad003602b80531fe9002e006800b01262c44010801f00460094b8c86d100d9030608589d88127094c363806d89fa0a2c006806d0b0e0144031805710324c9c6e28137035e212c40f8837053612841d580f5062a1e441db8035050e34dc06089dd1372024c4a740f5826e06bc425883728da357c08f8a3b142226d43b380f512710a6e18b95ef2af9094e006806d0b0e0144031805700aa014c54986c5103228f412997eb02ae0a6c50a963f051a279c1a2836515161d1ca0686150c365bd4541429b873e253c8079059047e04dc0614253903228f4028806300aa014c1d58a15137e0cfc0038a8b014a2a3c34d898513ce0db42728f8d1ef101b60348057003e014402984971526206451e96b118fa0eac0ab89ac801b002c02a95b9001a01b4129939b150626fc50a81f5075e431a129ca87001a168c0b7805700a629f41d794672629042e58381f5146d01b6005800d00ae014403183af0941003640c95b900ae0144036806f04a61e1432d800d13a2273430d8063229e457424e89be801b01b4adc806f04a61e1432d800d0e86014414d810b00c60a3c145429b873656e4011805315fe)))) (q (q (ReplayFast.packedGroup 6 0x347403381ff16c6075c6438007237e333a0ebd34f199e075c5e641ff8e8e1aa41ca89890da62f32037cd2900de2f64696406f855a34ac0ff877f00de171c697406f855e333c3bf80a9059a01bc37a42af800e11d464341ff855a34ac9928d2f055e1efcb958ccf000e321c3c08b910756138c27097ad03fe2f340198b6916c60ae433980b12f250abe69082ad1a561d0c0548067055e34bc3bc89fb1a4a1a84a768d12855f34ac3a18d1c855b0ab469792a307364a2442b8d2d2b1e56b43998d25055e333c17f8c350d4259645e642ffab1e1dcc31d80a9300e1e9c2838c2b23760dbc72042af855a3ccc69742ad855e0ab4176d285199d0abe1568ccf10ae34b4ac792db0c761b5c64395ad0e6634943508749055e52d45b182bb186a0e546368bcc855b215c69686d70c760abc5b183932b1e56b43998d250d4217f45e64247999e091c6678c35014a34ac3a382c7000e321c3ae87550e3e59340339261263a163469485732f7e051c4b2925323220eac09782ad07422f32156c58d055a156c0ab81a31a2602f425a88da855b19d42aa92e8848f02946958007190e11d438f4227874a30020f9c57503d3111c25d848883bf0e4c11c826283972d240038b8680cf019c6c481ad1b16072c65083ad2ece36140ef82ff25222ec20efc0671b1206b46c581cb19425d9c6c2816919ca18f40ef8b7f0726317c4ad88fb1a7a1a6c1d4866283bf361c0d68d8b03963284bb38d8500ce362429b81f30a9e34f491b8d82839705a4033878f01520c340d68d8b1b12072c6c281df1b0e1dc49c4836d0ff22f9c0b787a7044e24c430a8c67244621e46c141df835a362c1f781f2839706b46c593bd122a07cc6c341ad80ce05a41568ce480cf06b46c580672f6636140528d87263a360431186990e8a05a467287b9153e2bf43ae834b18820b1c18e896912ce397447d88cd1c5252a42ed94bd03be536c1e381cb097e12f4299882080cf07a45bf82471b0a0ae41768169014a019c6c597b715f9091e17680a500ce362c6c385831a460c744b4824711f631a46c0431d8f8e5efa123c2ed00ce362c2c18d2309761b142b98969048e12220f4c16905da02940338d8b15fa361c18e8d850d8a07a4620839912d223ec2c18d2308920ea61518be68733515423a8d7283d31d740b481e919c90d2e31187450d8a1d741658a3914360714bdf8fd10b5a242218ec2ed014a361c0338d8b0eba05a46728bd9188207a6163838f28322f9a033c2ed014a361c0b48ce5238e36040338ca103d20c745ec967b18820e6c40d431d80ce07a465082ed014a361c6c2938d1b0624145f3406785da471c0528d87075a5d9c9488d852582194caab8d3d098e019a0f4c2ed16fe2f9c0b48ce5279a0b1cc2691c71b0202946c38ca106920e745068d830db64b04691831d03d2361218ec6a30d92188c25d83cb0ad50bb62b9816919ca36242c282ad1b160bb4650878f063a361c31e834b16fe0e6419f8d84869705a467283930a262f9a18ec16919ca0ab46c5831d277a361218ec16919ca15cc6c482ad1b160bb46508be7073a0b242c28485101a200c5bf42ed875a5d9c9488d851b0634f491b8d8717620bfa0b4c1691d5230046c080a51b0e1f6c6208be705da36144f0928519410bb66358168848f111469e416996b636245f38b7f046e1aa41a58d870c7a0ea46c286c905463aa4620839506fe597c68c826326ee256c6c086150c5e18b40e28d8325c223ecb5386eb01aa0bb465093bf0a7e48443c086810492091c0b4860b0bd60f3401942ed86fe254c8bd895911222f9c3b182c5069249b41768d8b21da0c721d4cd8916fe0d2c6c3863d07520e5435643a997ce317c4a9917b0bd24a1414f8ca124da362c1d483bc8bd317a4356cea9188117a65f3823706fe098c4ac8953038a0734466917b1b021ab49428ca124da61846c5861507524d8c2f4434b96fe1bb47548d890d523ccc1a58d8a8ddb36246c28ea905fd07ce9c687850a7607cc6b98d83035a362440c87430b0e1fa469e86ed07fe4aec6c08d230b8e451c390945127dd06b640481ac903307cc4d887e99b121d0c6b98d85263234f20d6c0a51b0e36145f381ad0b4634f46b9816f03e612d425391531b02591c26341ad8fba4e6c3f48ca11b060ebc3ed81ad19c920261d7967a8f2316448fd93f725490d2e620874b074e46c49428b7f19422f9c1ca8c6c85ff310434d8be705fe2dfc151837f0ffa24bc3c842ff8f861b7c40482ff1a4616141a548098f862022406c3771b121a6c2b987c9055a256c6c588fb0ff220263c7906f19411fe63b880a906da1e9c30a91ed1a790e664068d890d36200c05c87f90ae61f24156895b12ba362c47d88010732047c6c0825d1a790e666c48be704760ddc34d8c410f1e0e6465083ab02ae34f45d3940b0b4635ca3fcc80d1b122f9c11d86c90d361ecc05c86bf0ff2196c6c0811f10123102406c0b90d7e57fc2c1931d02da270c6c08ce51b0e1a643dc8be70ff21b2411d865a8a6f15cc34d87b30f86268435f80b905fe33945f382ad04761b246c587f9101a310429b811f1b0e196c6c0480d847615cc34d8809af720e6232dce6b2966248229bc771049a31049c3816f0a6e14e432d48038e921d2c6c0811f18811fe625a8d3c8f1f33943c782ad1b151e3e6c48c4107221e3c5f393b7114e) (q (ReplayFast.packedGroup 6 0x16344b488a11cba23ec1ec85db297a07140ba85830f1107a603380730d8a07a486b420382ea160c55a41e980ce25a40f4820319cd07a603986c52c8e4c740ba857303d1080e4b4875d00e61b146218747058e16345f4823b156a15cc2c1814711d605d2039c07304060eacbd04203a38e4b04c2694ef05720f0415a943306ea4c04a1a407380e64e341d78b712582019c6cb97cf1a8605d432a8d7880e707fc0398203044f5c6c6e585891b75080e55a858300e602949ea853b03fe15cc5ad8a6d0756367c26380670b4a446c8a8912d1a7228fc1bc824680e707fc55a8573014a2d6c53683ab0b06089c0ab816302c2060403983b904fa161c101806684fb04bc5bb407382c211d40978783075609f41568073068509f639393c080e70d841b187830d7a1eec3468755061601cc13e96db00da476c339840b05150ab639493c0851725cc380420396b629b41d58d9f244e611c1dc873d05aa0acc1018df30e024dac293855b24fa23f42dd8d39048f1f346a1422783fe2ad42b980a516b629b409783ab0b06069c0d18587017a019c6d181751a861b44950831283ff19b42c091e50e9e18d20ebc0fd023105d60ba8d2f03ae0fbc69041d782ea34bc68981d700de1b7c26384b50b1e456c2d089a119b9075e03781751a5e139c0b786df014a344c26384b51996454a0bacbcd017f01bc0ff81750c2a075c696869b044e34ac3b980bf186a0ab43a589b7199e091c692875106ba4d2c8e18c871a421c949ac83650a0a1e2a123c06f03ae34b434d80bf186a26dc667874b055a597c5b1934f190e0d749a540bf83fe089c695877300de075c69686c506da3aa466783a101a62d8c9c88d251466170c3a48247190e4d8414587bf0f8a06fc69084e1238600cc05f85732db90a2e03389a121264d12123c3a10f6a1da493682c92bae4d2c4b38dcf02ae15cc4d084d3051615ba113c06f03ae34b40ba86150c463494113879d16c62da47548cce844f05d403786231a4a075c69687430c5a18bc3ae869b0c2a07fc3628c35055a1cb44db8a9716c6333c4b48967269e23ec4458891190e2c8c1628349063207bc11394712e2e1c84ad68610844f01bc0e282ef21da344c15384b90dd5075e0ba806f014a34ac3118d2503ae300412341d782ea185403780a51a56188c69286b50eaa07fca208573048e089cc078ccb132e344a0bac1d70576321c165835b05da333c11d83a100de1b7c43481c502ea34b40528d2b0eba2a5c4b4896711f63d0c5b194d51a4a59b4461417586b601bc36287b50d36034c5b194d51a4a170c928920b120e15cc8bd925f0fca110c2c3854b02ea019a15dc2ed199e08ec1d081d703fe01bc36287b50ed2001c93695d71a5625a44b280a506da23ec3fe8d2d1e861a6c15d8b63215e07149c8829f17a2349439e961526925a142a8806685db3aa40eb42bb80de1a6c3b9830d0ed20e8c93690af12d20a8c72e8b6324a22e7c69241d780de30d40eb8c87141e49b46958965014a1ff469689992bb615cc1a58cce83af0ab461a806f0576333c0eb8d2b014a496c69641d780de30d415682bb199e0bb45b186df0eba2a5c3a389f314c2075c4b482e11a5a39741238d252cda176a176c67b10910aee037934f16c61a7c1518875215e07bc3ae89111a550ab61d183a105da321a0ffcd2703fe333c1568b4505fd0ab60ff8ccf00de0ab4696869b1a4e0aec61a874b063a0e545b1934f190e0e8c935835d8ae60d2e07a89a0863b0ab469682bb186a1d2c693806f03fe333c34d87650d8a4cc41d182ffa50a321a15dcd2700de186c69586171a4a07fc66786c51ec20aec5b18fc9046e0a8c4888c8703ea0e8c90b926c83ff01bc1568d2d0d36349c36283a1136e034c61a8b6305fe185430b81fe85ff01bc1568d2d1a4e1d941d0977512d2397436280d316c61a6c4db8c35168a321ca6a8a392d2e3492156cd2700de0294695861b168a321c176806f014a34ac693861b0dbe0ddc1d08a9727f625a44b38e5d11f623341238d252cda097498d8413118d01be694806f1a4e0ab45ec80a5186a34ac3a397e5179a49848e380670d9e1c843948d250b8e303430c8d2f199e1634003934d190e0d1481f42ad80de349c1568d2905fe3ccc69786cb0eca4eec6438d2d074e4e0c5b186a9063a5cac0bd87b118690c762c289a122620e8c5e642ff9a520ab4696806f1a4e333c17f8067277a34bc2c6831c85ff333c17f8d2100de349c69482ad1a5a4ef46978591063b4a944b2831d00de349c69493bd1a5e1b2c1ae8c8718c22d445b1431d8ffa34a461a837f1392557c5b142ff9a520ab4696859d0eea34bc2cf8d130b260abc61a839122450abe0b386ae855b34b4695874300de349c3af8d29055a34bc36582af1a42332c2c88791254a187c310896712d6233440082ff0ae618d217fc74314be298c04985bd01b22e62157c06f1a4e1b2c69687430ebe0bfc03389a10b1a435c9c2918912ca055c3fe870d27262d8c8de8ccf055e221217fc06f0b3e05ec6678007190e059c53c42ad96ce0ebc2c289a12c0214ec665916283ff1e74692406f9a5201bc1568d2b05fe34bc3ae81ff186a2f3418e92850756258466786cd2f422d8a18ec2ad1a56321c0038ccf02ca0e9c2689479081a35aa17fc54f03ff07fc9928d2e83ff0ab4695871f1a5a34843b08c350e8e) (ReplayFast.packedGroup 6 0x87c89242879f36415c87a8089014e00d410d814301ae06bca8f884d109e0a1c5cd889b218202ac12688712a2652d416f97d282d71094216841f05da444c892911508fe05acaf98e5b2f4e131a189c0f300960364a3d41e9a18647247e4802d03d25aea188c0cb1dce3e6a17fc0692e790bb620f8425222a0f3488942eb88b62c6a116c22d0bc6581ca1e42bb843a035c87642af81f6062a14dd56f10820a6a156d7410a790a6e27684048523039402b4283845e10dc0738040810b08c404241d3887621a40e9822d0bc61ddc476427784e20a6c1ea423f887a14f211ec223094100fe251803e83fb1b442c984a883d700546ca41c785d252847a141bd847622020bbc5930af6024c38492ba819b1a742cd8767004248ec4b488fb0d06087422286c711b212a406684a507f2013c468846f12ca1ff42bd809321b2277c29689fe82db256c4b4866b251d056e2cf94de82b31114363869d11a2236447d890b08e22b8c1418662827f05cc0bb407b8cc624b43db844b18b900562e98547055a04fc67885d313d2313400a86a102b202e415c807b17e505666d186a1027e33c42e989e9189a005405c8bf32ce2056414f807b80e2020c03d852502d905662e9813f13d2056c3498689002a02e46788c4d07221afc3a6815882db2614655415982b2369c2e985772472493430a8617095a367424889f92e5d056e2e9813f13d200545f980b919e231341c886a12a124a04a0a830b053e06f40ac8da70ffe32ac2bb82e482b3188c68c413f989a04fc8ee81650a8e05a46d48b8b072a07343a685d30f6e0b146a4844b0b9e22344ad82f126fa04342b98188827f05b400ac01519e22d6c0f540f1889a113c3f940159a5e00544a98c4d0ba60aec148401584ee00542eb8c4d038e175401d81eb049a174c93e8d2f088e2b2c07882910af20e4415d92fb2552256c0ac815b09ae07f2078cacb189a09dc0f580151a5e46dc2eb81c70baa00ec163824d0e9a174c2e187b7027e03c442c84d709b2154c2a48291088e0b1c1c882bb0702256c11f81fd91a21fdc2368473102e035405540f19596111c93e85470e2a0ab42bc82bb0aba256c0ac815b11a211b4239842b01aa03c4aa4413f9596313413b81eb002a34bc223927d0bae071c2ea803b058e09343a685d30b861edc2a384d5055a21642bc82bb09e215744ad885502b2056c46887f708da11cc40b80d52a9103c640b88b50fee215424d85f7080d005669782ff24fa07f411e823f0cea199c62682c70e9a174c5658ac7052215e41c882bb12b6256472e888b0bba0bc417583db027e005407880ed0ab9005600a95508523151c15641fd989a174c2a3817503fa254c17641fd855e05d43518447158e2b2c26c84d7189a0b1c13b874d0ba6170c3db8547236e497c156857907222a743e8838112b2056c4458a8505e2087c09f810f105621943f9880f0bea0c4414881fc855f3134163874d0b861edc17f82af10b10bfe62685d30a8e254c69782ed855a0aee2bc83911bb10abe697875b04ee174c2e187b70a8e111c351925f0be60abc156c2ad1b510abe35187b70b86111c92f86c1189a49f416382770c2a1d342e98579072237642ae8aed12b625640ac815b1cba222c2ee82f105d62b2c6ce83db027e043c306882b03de214c3f941eb8ba627a462685d30a8e34bc3ed85750b0a2e2c0e68da9072a425c0f58c0c84ef34bc13b8699189a1d342e98547055a36a42bc97fb12b623ecb798d4884ef31346d18175055e36a42bc9541171609dc1c88cf1299e288a13bc5792a822e2c15c86b30d461d342e187b70fa2256c4a98e5d24a2071413b823517e65e946a442af8ba6151c156c169020e27a2153c6c7124107ce36284470aea07cc19a428b8b1a12ec0104251a56605d20b4c107014a1f6c14582a70d32170c0b486c50f6a47640ba85750976111c19a890b11a223ec2388449297a09443118b86854f05a41458107054e47640ba42a78fb61b142ba84bb088e0cd424488fb170211241518be885171f6c0b48107014a0a2c0ba8c6b1b3e2e143ae86ab088e1634b4c8bed0fbe498c4b2871924a6610a145c7db02d2163408380a52bfe160c60097b31b1e367c5c285c30eba1a94b4c8bed0fbe08dc4b48a011a8509f63a387451885011e3118047297909ee3a1852b0b1e4aea123c775055d080e39095e083ff57fc0ba4107b09a041a0f4c32510d1041e5ad807383d2041c0ff80730d7a019c6788581014a59346d38d9517e61ee4364823b040605d43a98d4884071a6405c9453095a196a0ffc10703d233c410180a51b4e01cc5658ac70f6e111c25d857503fe36545f986c9047607cc480920304f507fe34e81ff17e5041e55a846300e6160c2c0806702ea1edc2238107048e471c6c88bef0d9208ecb0a88f525e60fbc6bd424780e6118c2c080670b0605d4123810684f71b2425d82590b7616fc15382a50a6614c494e42478b0605d42c080670762471c12383ef1ae9091e2c181750b02019c1d884bb0d3a111c3db83ef17ca07fe364823b1241041e67683b107de338a07ec0fd020e06120f4c0a503d233b40f48c4903fe01cc36286bd058e019c2c68203088e1a742ba84bb066a234447d81f308e211248cf80a7053e09ec11a8f3f0e321c4c0a341e983d207fe3ee81fe83d3019c0f4874500e6188c34c86c521ae))) (q (ReplayFast.packedGroup 6 0x4da40c24179857e41bc0328161057202940bc83bb07360c442ab828725b60ab40c48157074e6074020831393de09fc59c876926f2026a156c2bf05720544b5d82ad19a10c4603283bb057e0af40bc906f02c2133415c80a501520bb45e78151211201ac395816b1c820ab43998fe9104e52c4b15818b17fe059c0cc88a3134241b48038fab1eb218c46e342eda08e191493942ad8d620af4035816b08725b1ca174287a3de4724014801b017505e603287ad0df64552080c7570345019608082bf00aa0dcc1db816120de0ae40328179050e41cc05d940f004e04c40d142878c9e4d0426686b101ba0a1c3cd87a108722014246818103450a1e143808680cb0dcc1b684cd02321cec01380c500c905e60c682bf00aa193c080934102c202940bc86b1092210e4143c97d0c4905e6c27858482030dcc1db816120de133415e82b9014a128437c86f30ab21d5c443806503860402032c08702fe01940d14161899a0af415c82bf014a1a443ba856d050e01541b9864f0abe4c7c0b086f90de61564218888702f226bc8fb81c3830a41940c641618eea0afc15e856d050e0dcc2af872920de0154c1491c90c9e4c7c1db8edf05721a4424780a50cd20e140e181610bb20cac82f89ef04fe0de41d18bc282c3313c204816102c600ca143c3bb057e0af42b687ad07f60a1c0948a4a850f0afc15e856d0f5a0fecafa8287033e24a2143c2bd057e15b43d684cd2bce193c23b82b908223cd401580311356303412542838d62123213fc27f03db1f0c0f6839507222d0a13fcb4d19020e3c611420b871605a20f6c3e1182d05ae04f84a10f5905762e58ddc826b471c4354123860239bc97781e3058102be05c82751e6e1d6421b806c811704dc189404182460104805808b1fae03ac09a959720ad022e82b808b015e40bc0ae911f0082402c0c18f4b01a248b40f69057011602bc817815d223e060c7a5911d20be05ac020900b026e012c27384ed222a10c4207802f0416039c2b28cf3099243d4892845b043e2092105cf4b01a200dc020900b026e012c01a919521ea51a44388275289907b682b808b015e40bc0ae911f03063d2c88e905f02d6034401b8041201604dc0258ec703da139c27691152c5a10c43b9840f005e0f4c39f90f50f5a465467990de83db0344020922d201505762da911c815f022c88e905702fe16d488f408b82a20bb482b8ec70116447c2db9117087a14f415685450a0202bc39d873e815f054482b808b223e16dc88b843d055a0bb429e85010a8a082c87a80af213600ec10b815d1e96062c2ab819701520114143415d85da054421e853d0a0e44542a284e70082402c82b813702fa03948179229107a2b6c598945909fa4492057d0f51d8e10f40a880412016415c09b804b121e5aec3ea8557005e1bfc2f280e5224a444c0578ccc8117415c105815105da0104805813700963b1c0f69115011614f4844853b047e10642209113222e449401e827f21360a0cbce90f48117415c020900b02fe40bc07982ed02a207b488a85730a4e161c09b84e7245220e441e8183173621144658f4b011613bcaa5884702ba116c3558547047216148e397592226299c20289d323fa461a176d0570082402c89185b10b5616bc88b911f223a10f40bf81510a7a40bc27394112452060c7cd88391e9603845cd84ef08b62cc2141c73b28d1048e1059056808301041414065979e4eac8fb4041a0ae010489180650b5e4472032c50d222a1414287814d09ce415c020912306320bb42d885ab222e447c21e8545025e082c032842108364494889847f07ea19142634065809e053482b8065224a1e8c04f90f5232a00d2032c43d009e053482b8ec700ca43d409186591fae00d410e8dfa841703441888f4a80cb087c027820b20ae01948ca88bd21be101c07389cb0bf24302176c12f05d90c66763803900760c947eb42ed829a415c7638143027a43d40918fd68417082c141d0570082448c2d885af222e447421e814d0a79082e14190570082448c09785b10b5616bc88b911f223a10f4802820b130e3e6a141c14920ae010489185b10b5e445c88e898f087a5f7415691f7008a3ada11ec5f9196d082e020912309463d1488a40af8416087c02b843f2249010682b80af047a447482f83190326067c817910b033a05147cd80911a02437c11780e70082547c14782ed218108f60ce8193205e415c7cd8091063a44541418fd7027a08f40cf910b1a02437c32c9117093a3de211ec31d222a064c8178f9b029a08f40cf910a863b053405784fa8633067c1dd42ed8652589a141c193205e05340578ec701f2067c5e7819d22160c347cd823d19aa47dc40990c105be0be4889828f2b62426c89285d70f5508f6048905721ea050c7bc951f1a02127414790df222e08f486040af815e0c647eb803920ae0c7409482ec815f02bc285911d20ae05147638193033e06742da902f22163e6c88f809120be120c8278d011156437a057c14b06323f5c285911d0a2a445420f804f20ae0514273831d0326067c0ce902f22163e6c77180ed1a02417c86f8283013e444c89280af1f2218ac29a43198a2e144482b831d1d8e03e41a1873f06310d0e763803b064b426c48791f6863b032c0ce8f9a86330524176d0f50a16447428a9115083e013c82b8145232a417c86f809f253a) (q (ReplayFast.packedGroup 6 0x3974362827d080e3df43118aad281a4c5c2ed4135820e094c2c681ad002a1d7493097b30082471c3a08573026a01cc4568175088e0a046738b5517861a8c93142818f6a101c3518281164a1b4c8c0908485030e3c9318bac84a71f6403341ff802a041c3ae928f12d239746738015071a2d520d6c047035a11d4aff81070e3e1a7402380150fb20d6c3ae83ab07720a7c1458066835b011c3ec95ff17b2041c03381750aea111c23a8d792d324c82023c7d900ce041c0ff801529d2259492989690b1a1b140d68047041601cc05281750686111c19a857525e2617461841ff802a041c02387d9035a082c039875d014a5b94bd9857300ce16340ba8343028e46145e18007177106b61058015020e1f7495988ad0eaa16540d68ca3000e339a0d6c35d0501011e105810717b200540238007194a00540838047000e07fc3ae81ad251e25a447d94bd0c46328cb2681f300cd06b600a82a7020d011e0ff8107015200543ae81ad0b0259343e9867f0d2e10141fa85870b22094c2b482cf09b6011c67a43f58eba4a3c67383f512d110160838bd90fba165400a41ad97b233ac0ff8107035a0cd60838015088e15d40f9833519ce0fd647d8c68854f164c140d3a319ad051e1409205074631ea09ac7190e36051a083c107054e04d43ed91c713d10a9e5ec81351b46471c083813507ea1f6c00a84bb19e22e2c6ca87b90472352434e8445054d04d64048405026a22c2203cb81071e310a202c3f5238e0294083845b0fb600541f7938d098e14ec329905f080e0c466758c47071e2e1209ac3f50622151c8e380a50aea116c3ed80150152293c1f7938d075e131c29d8567026a1fbc1958405080f12ecaab915c880b417c16f93d517be0de42ec817f03263f9c029970f073a2fb2188c3f508b6029403385812fca499c263853b22a905a68fe8969254900560528169002a367a0b4c3110fb2041c9608168862302941058cec82d302946a280a5258e471c7be8175170e471c11c84450d8e1ee40528d9100ce170cb0a8311066a35ec1f78da6802b5f94052816907ea351403392610e42471c08380a517b231242c58b871b22171c00a8ba307422fba1fad2c102e905a60b480a519d90c961928b7887cb4dbc6b741bb8c8e06ea112c36b06d2015a110c22504420c0a117c22f20f90f860a8808687b70fec38243d3843a083c86a43cb8dbe3bf21e3c9f1112650ca1d4c16503150e6661b8c931a86351c26f8d4885cf42ac1738fe483d3053cb6f41798d6210e4220928c80930af4032815100d6128421c8441009205fc0c193410a7647a41d2858517b205e41cc943282f305440358439057e0ae4024818308820af4250934102fe019429d91e9074a161497b8bd92532262c8fb982909ce372420c8e41077607a47b68179112a20a21d2c6b109210e0e109857900cd084e81b8da88093054415e84a100d611049a080650092481c29d4049857a054425082bf1c8201ac220841900ca0e0c29d98290b5256341cc804923924894868916b20e2407455582131b8a59a21c1c2bf02a20af4250806b087211049a083832f6626821c1d6c707050e660a8963f07565b7c8be40238f7a008a1c5c6b108a90e160368d0a86eb0dd46ac85891aa10dd62c7858b1b590dbe9b9839686c31d9c26a933d12a61f3c32f866526410d769aa923504b90d2e3b8939e8687072c5aa40bf8af602fc6de42ed80ca29ca143c8bf2ee61f3a11ac4e107ad01969de8064840b03ac60f41a5809e013486541799ebe36c485c41618e523fea074c88f18c5019607482bd00ca0ae417681610f5a045c3954161857e41bc15e806502f208d483f8547057205841438c5925b60eec1768bcf07ca02a42b980a502a205fc844872b0e661e9c102875b0b0e068414f8343034a1b4c2e643439b5236746788b8b19563d9c5f94135814a04d20e9c1d31ce9070639481c0855b0db415642418e6a0902194c0d700690c9639b892684fb09f48cf431d8fba140a18cc3a726b90c4e3dc8fe086231edc90a42ad85723afa034c069096d06961dd839b0fce25943fe82ad034a32a2156d349034a328a11ac16100ca0afc15e817901d20ae417686b10afe05fc08b81830b4a4da4035872b02d6115421c87ac81d303a40bc81610b4a15fc15f8065057208d4143cb31160108d6020817920de01940b080e90b4a158c2a383bb033206840cf8587074e0e6c2b984cd0572029414f89ef04fe1da414387ad05a6014c30a864513560c5411a8f83178632545d98b291bb63022143c3bb074e0ae4052827f050e06968e485270ed20e6c3f184e512d63e346e28801035e16ec425881f10860692143d2db2b1e4d5c7df41a5a3923f740d28215213a40b418a9028842b327c7ca41a59ed64054abc8fee81d301941dd83a702f2058415c80a5055a03a465a81a50b0a08160b38286834b0ae483780a504fe0e6c0bc806502c2006c8e48fdd0afe228c1899103229a434c83a915b009e10741088315028603647a9901f179e3faa074d06f02c2019415f82bd02f20ae415683bb074e0e6c26686df014a1e149ad84a1087a1be437990050e2e2cc409982150eae1a5400d898d08fe069498981571eca15fc451831320aa4484887909901d20812156cb010c490a1e26682bf050e1eb47f4857116624d02143c2b9057e1bc437b8757013a) (ReplayFast.packedGroup 6 0xba40e681c908c63e2c4ad92e110f623ec1338f430dd6112430a90bb2dc2246c0f78b9b2b9a0a5a174c3af011e08240e38c4905461a7c17492e110e6256c49b837f0cc613fa0e3d4650f7a0d6c00b8d7b0efa578c08d94650f7a0d6c00b8b91038e071451c41c789a651942c382a30d3e071c174861510de21cc55388e7126e0fdc3318f1109ed0826104837b0546023c34f8c4907663e2c4ad88fb0cc64a1466f43b3a50a13f21bdc2091892118c151869f2bb6256c47d86631a890826047877d075e07c6bd68fc91471023e5f7808f03e20ecc1bd82a30412329a1bdc23705461a7c36d8ca7073a21f41bd43b3811e0e4c23141f1811e2fbc1d7877b0ef205bc0f8838f0726312426b84d9211e0e740fa80f7218907c63bc808f06ee2fbc11b82a3049a1a7c36f846103e208264c08d9883e31dec6bd87790e5e32fc64d87b90b1e50b485e8cbb12c6323a047c5d503e20ecc04741f18baa337a047c08f01ab3aa4624408f875e0b640b78d7b17de08dc36482a30d3e13fc3d9837f0e960e54b2f895b04c63b0c97088fb007607240f8890b04ce3d0c375808f01aa02b42158817119242ec2f8820915122924405852d217d17565f782a30d3e198c49787fd19da3aa4624837f08c50ed63be916f0b420ed22e7c71902b101de3908dfd00ed15be2b782a30af10fd63a883f48b9b1a34303932f0bd9172e05a94ae887f0194acc42918b1a15dcc31405581ca10f402a4275ac1e09d49f182b5301610fc148440d881a30e2250c1510941107e220815300ad09163cf82448433458c097812922aa169c8388193033e067428a8145207244c41978fad2296024420f90711a0200d4679916b0b96547c1478abb21a210dca5a8dd30196547c94e828f04324344a5a90b08b9741c4680951f006a0a3c15e8cf30c821be48688b65040d171e25b8c030e921a84a764337866e35da2dfc5a10b3e021a2d6c7bf0b3e2492109d11922763d548b08b212155005600a8212870700541c1415d802a05721ccc015073102fe00a80be838700540e1427f802a09fa14ec015053916ae00a8b388b3b00549d24595802a40da2c2c0151791118600a84608b0700549d64581802a31ca07bc01501ed15f600a86488af3005477840e9802a03a204dc015013515d600a8dbc861f00541874571802a46ca2b7c015235d15ae00a906483a300540e84569802a2d722b3c01516e9159600a89ee8abf0054612455d802a2e0a2adc0153025155600a89a08aa70054a454551802a500a2a5c0150f5d152600a8a5a8a6f005451a4535802a2b0a298c0151901149600a8cb28a2f00545d94511802a2ff2285c01519c1141e00a8d548a07005461d4501802a2e9227fc0151ad913f600a8d0c89f7005467c44f1802a30ba271c0151b51138600a8bf089bf00545df44db802a327226cc0151bb9135e00a8cc6899f005460844c9802a2f8225fc0151b6d12f600a8db88973005466244b7802a303a254c0151845127600a8c748937005462a448f802a2cfa246c0150b09122600a8b28890b00545c7447f802a2dea239c01516bd11be00a8c0888db00546824463802a369222ac0151951113e00a8d92889b00546d04447802a366a21dc0151af9106e00a8c4a882700545c44411802a33ba205c0151a8d102600a8abe880f1efc0eb41ab8dce06aa09dc01514b63702090c0d9103e20dc42195791f86048484e876f027509ee16387b312ce25946e787fd140d06d600a8c49080e31341878c4b036a1dec5d685c70fea30dc6238405188106d661f80151892312c2038c4d186e0c3c13d81752eca31041a985770d6e23bc6238615095a06d2203cc491bc6306a202c5772ff6256c47d88d90d36162c25a91ff220e1c6450043f9979e068a1c6c38d1ab616246a943f5a6ea491a1f4c70b07bf14ac3b088e91296336427a410f81da4b74087404f809e012c27f43c9a0764cb21c6c58f0b1636ba1c0d12f226616bc82c435d829a20120bbc6d102ed0cd602083932ece4ef41d7929107765e841de8345173a2d2c14f930e8437086c6ed41f1846e4b8486e826681e31b4c11b81cd0d4a170c3da82c50ed20e8c3f3896912ce25b472e8f3f12162244c328eab180a462c1e4967509b2109c1ef88bb01e207c440842f18b820fe4ac4421b839a1a943a68239071e0b1c45388a51cba4b84445918b1ba215f43f082f1084e086c7fc42818da20a02188c7670b3600820b4c59902d10a9e3b58b3485171a6c3e4895d1002256c47d84b50b1e198c30793e10b7e0874216852d30a90a0611c844b0f6a2124b9f92af12ca1c4213ec26f1e29094e0a8806c84a322740e7420b84de08a423c8f1511561ce437c848125f107fe05c82c083e71dcc30841ad887e1bbc26741358df652b2083cde1179d029609e8c2d1dd101ce08a8184808f0fa417f4015841606b400a8c27002a04d4675804725661d5400a81ad00e6041c129858d03fd011e00a8175026a094c19a8cea802b00540838253035a01cc09a858d008e02941288ec303e609f4140828b18860eac3eb428ba9d225948c8896712d21b143ae87b5058e373c1458b8106ba2dba145c23930ba0e02140c1ad04a604d400a81070eba094414041f3820e00543ae8755256605d40f98281988e29845f6425180e6041c2c68015014a0c44a748969050207cc3aa82508503))))) (q (q (q (ReplayFast.packedGroup 6 0x7d4863839d27b633da00ed2a307ae003400e84bd0ee24e1c629874b17f657546d6857727b64ecc67b8cb10722144a00ec3bd0ee24e1c00683d7272a161c951829f00820eec1b8801d05822e4c07380df0fd61b0494895d51c66007c9ed85ab079e1a7c12a8259066e507200ec3bb06e60dc43b8929127662b2414f9387001a0f5c3f586c10cf24a8c12682b700da179caea801d01ba031480d8074803b038400e85071a9e352c6a6874900ed03862888bf917ea2ebc5fb80778aee59da00ec07701c2314425f801d1b55038625a85c503ea3a448638f8f2092433486782650b6a05148688b0b209e3ce203bcc1d195a149400ec74b080900369d98077001a12cc1eb939525222b2400e80e103ea433c863852d09da0e748008bcf032606747e59029021e3e3a070c00d003a0ffc03b8771270e306402084db07224f6c63c401d80ee4a4456480e1001a12cc1eb93950282007489490cb03ea0a3c7d1819701ba06748198f5120ce45d480a401d80ee1dc49488ac901c2003425983d70fd61a243de962d2ace545c8da94510806297417d87ad003a1ca44f186170656325c1ce8cda8283161c25a84cf0c2a185c1a58ca303ea4ff2070c0770ee24a449d98ac9001a12cc951814101c20ffc6a140e1a19603840fa8c98828301dc3b8929127662b2425983d70fd61a24951962d2ace51442018a5d0f5a1ca465289e306560e7467540e18fd61b0489490cb03ea0a3c25c95d5197215dc2554077877a0f5c1dd877106ca0dc43d187eb001a1a1c33c939525464a4410383bb02a63f740b791bb0a7a0b042d08579244a123405c82fe801b0f5c0069291254605bc6cb401f84ce3e02006c37909660f5c3b892910f7a007c03b803527660efc3cf800d124a0a1425b400d8f3e0d944928ac9001901de3b8938707ae1ef4679804127660eec3cf8245124a4c54029835501da16e4234401f86961eb43b887a506f24a4455584b307ae1fac9ca92a316260dcc1b88ac9034a01dc01a8a5d07a6007c02b80e106560a1486790cd0b72412200fc0dd0832067498a8b3b003e075203bc0a90e521a2494889e3008233a40a0807d163e01dc8aa84c70172284a0a0c06d157609fc1ce832a80ef010458f824d053201d403b8889005a04c40a093151676070c22d8b0a8533413c14c832a86f312cc1eb87710fd61a2495192912c5a559c20b841528a2100c01880810f5a1ca4b5b8a5d163e2c4c4f1832b22aa010403b8ce905330de414c44b387ae12cc0b793950b0e4a445ea8beb099e185430b834b17d1133e25a85fb175635c225bd2fd225112ce3b8939525464a446058bdd0b4212dc60185c70aee301c15385d10ea24f121ebc5a327290a5e3398fb4851b0e9c03283bc84930e9c0b2838904921a4c2688c0d0e7a1cc439493db1d522d6c25981a90346133c28a828d07ae0a5c24644cf8b4a16b45e7857f07725b2c0c244b39566031224dd1030b624142243c69f0d121c72100c78304010cd663f84d7066a2ef223dc47b2d95120e8b385af22d911de828906b135241da230c0e71da5103e7618b72879f12145ab8391166d0ed627d8485071e126a1d9cc2b040d0dfe0dc86390bbe491a0b0c477088205821bdc48d0aad043e048810e85ff10e482142e98aee019a16bc57724a61ff4995863e852f47dc0c28487031104360c28483031103b608680ed052e06048aa429983021762076d06b027a454c06c81af109a2e6c4258843021a3d5c14c845b05ae1764076958117520e3caa542d7a2aa15ac3124299a0d6454c7f3813d1eae0a4c7d480d9035e21345cd862509de065c2ec429381b206bc4268b9b01120a4c06142979fce41ac2ec915301b23eda149c4b12b99099e7d485b91f4d072e149815d04ce16140e58bf284cf0a5c14c8cc30742099a14ccda309c608846448cc882bb05740e58d9c852f0e744c0876d04ce0882149cbc319d20a4c5b08da319062414687429399d22f0c661814704cf5dd44b4887b05320a4c11b81f51691072e13383930395099e661919d04ce0b24bf1800728322c9a133cb4916d213cc5f64221a48a138a0eec565000e09fa090c13728da46ac090884a838f28e48e8812385961ffa084c64326524cd206ac4b524990306a7092e6802f2e1c00b81dd01820a8c60984cf177a1b145a88bc300820e5406a40c1849a0774060812302121b7c01a97011d5260d2091c3b70069042612680c1002e07745788041038e31241b4836b0dbe00d458f970117260b74073905922565a7c7a78f9d05f212cc7ec81850b6229d48998193201d030601a83bb0182067c12686df127a2c7c2a28abb0c49030601a80c10082093436f83bb074e06fc62481dd18b224f458f85451aba048c104862500a60b4c0cc85d91dc603cc08484e5193e0c5433880c284132c7c55d41238a8a038c091818328b24552060c041049a1b7c1dd83a7037e312449e8b1f002e06840ca819b01be0b74114822f29621cf410680c5005603042a2851e818335ec6df8541081e03020eed63f18924a140e3c041037f0e541c784fc811f0d6c8d28a38802f2fbc047877d075e1ef412686df038e0824054835b0596578c0df97ad10d20b5c1108fc923a20774a328017076a064c1dc83cf1a2e3c5417f848d03150826624838f072a0eca0e3c2370d920a8c04783af0d3e08242f881c71892) (q (ReplayFast.packedGroup 6 0x1da401f8065012207745e186d32eea08dc90b4091837e312201fc22303de0a7c6f58f1505823e2479880e701120954854951f0b623e0a00ec00500820ebc1db801d06ee00fc1119111075647bc0ee802d00ea01940778deb1e2a3f1c32b8797020901d62b48c48807f0eac84180450286001402083b716920c547fe81910336067c8138f892166594404880cb0b6201d485480e300320af4a25401d800a01141d783b7007e420c1d583a716920c547fe814300822d845e181f50322066c0cf8ce90192409c00e9369216647dc7bc877f0b321abc5ac403f87560edc111911103de01140a1800500820ebc1cd8b4923de00b40708fc701de0484a3c8195007e0072090d781165d03be032893d02310386171836f163a2d0407580ef24da1da418f4005874e001200ec0411f120b841cb88af10be00749fa81b1305e3e3a059c04120820b841cb88af10be00749fa81b1305e412203ac84d00ea2e6c0558f3080eb085c02082e1109a213c5cd885d1136007400093f5069e06c40558f39061a60ba01fc0cb02fa06bc40a8104803b0b8410b81ce8033050c7c49027019242cc7bc81490b62128c02b90a90862429a002c2b3049a011402083b7003200147fb904102720b8410b801d069e225c44c883710ba073c0078ab8803b0c3427291110165001600c800505720adc1d7801d01f600fc51c817d02325aecb6d807502fe020407041059f125f2479840e1a2aa021ca2f91cf0f060904290403f803a01140a18019000a065419782b70566093402083af076e066401e803b05c2085c0709111020a085408b80cb16da015a01ec14300823ff47c490b3019646ac425884f113600f47af9083062a357caf8834f0b360b7c2af403d81f64444b5d817f0b4d007600c8005032a011402083b7060203847fe8f8925163f1a00cc191000b0adc159824d076e007416f970314720c0ca58911106021cf408b8057003204c40cd819f000a409482090491f0241d49fa885b103e127c83487170862146a002c01d147200640cd832f076e5c0c18081170262139c0cf82b3056e015c20c804522223d7c0a18121253a00f401d8005214a409c7c490b3007e10bc85341218cae37140c187170b4d006600e8045076e0acc8888f5f05be093400c8ff72082139409c810480330acc15b801d076e0c0408b8057083201148888f5f05be09340a180950076041400c804d062a0bf40ea8f1d0196037410a4019808a00741db82b322223d7c1d782b70602045c02b84192002006479c826d06020c0c51c891d022e060c02b851d21a205841c18174820b0d3c44b8899106e21740e793f5001e2ae4800409582863d7c7fe9027210601de18a824f09d5007615c82b7056609340228041076e0eac03b80950166050c0708ffd204e012c079831521064c4cc178207006200b42f8801d05c60d1c7e381192d76247404090ad07da429401e842505364dc485391e1215100761d583b7305e00b401882b3040e4c4c07982b9056e011402081b5123a1e14b5e83f3214a00f400e805d216a56048d586050c263f1c42590a702a220dcab790ac803b03cc025814306b2041444b889b1f8e20dc42781192d7654c4b2891cd215a14a400e8f8881c301140a183ab05720adc159824d00820edc1708217036a1e141ac88991136217442781cf27ea479c0d781b101b260bc8668f3901c207fcab940b380823fdc82084e502720b8410b982f036a06c43c28250812b0eac02283b7033647dc04a902520823f046f48991036255dc82440958082050c06482e1042e06d43c28359113220b442e80b3039e06c4c174077875601140208077033647dc04a81210193409c7c4913f1f8d01de1d58041008a03240908ffd204e01dc8ba80dd1e6104861708c1a81933fdc8129041027203cc170821706ae1e140da40b3839e4fd400795451f9502567e090250166410203bd0411ffa3e249279026808b0edc82880771e8e01140ca81911f2a3e3480480cb035e2134416817d2ba63f4a022c04507560edc828902d012a40240cd819f1f2a440c0658091019204840618fc31c16208c07c8bcf116a178427390fb064e480487c412189463d1487d40c9876e02548049051033e440c2d790fe812b0edc8169051075e04dc04a81a11f2a032c0d7884b106e210c914909d09ce04ca04ac3b7023601dcc118f4680ef01141db905101a20ebc04a90fd00ee0af409091030342067c0cc8f951f1a4024816808923ce03cc064884b2452210c273815f0267151c2d241218b5e43fcbee87171fa6382c804822b05e901de0738077220616bc87f97dd087a55cc705845b1616093449e854480ef01dc1268208812b414424d81a1033e3e547c68292808b0edc82883ab00820ebc03280951e8e034409081af026605147058f8d21fe2f3c0c8850f033e07e424d804521f904868288f4701a23ad4758839b1096213440f8b9b0242093412f893d163e4244114816b05ba43f47ca845d2b9a3c9cbd7896908b64ed44f54121aa9202ac8168089032a3e52087c22904f902561db9051021e0b4c87e80950a4e16dc06c849b030206840cf902d1f2a0484804410f81c60194bc180e181c60edc09a87ac80ef06840cc819f1f2a40b47c6961b21c5007e19081c0803b4a7406e8794801b4a4495183d7001a00740b78bfb1b6a0eec1b28cb10766) (ReplayFast.packedGroup 6 0x748348f810112012c0008045008208147e0802920ee00ec20e842320ce418c1e6943c807700dc403956b17360b7cad3829520c500a68348f291f0202249d38037000201141db86150856316c8f9956b102e4bfc16f95cd2b4e0124b1d845b20c62c7c7f8401d80960004114804500820edc073960b058241dc10f82051f82012483592ff085a47ca00cc0190002011402083b7021e037400e830d296a08540148a4d007900a60658029062a43348d5884d105a44347e580490b72433a014d01700a616dc024901d1f72060417195811fdd0076000810f01ba007400c8045008200a471b803d27fe3f248008211202e014c2db8049203a3ee40c082e3117251da014c001021e0064022801d005202640be803b2c1600f4acf87232f3100eea2793ff1f92371402580a52356357c7b18fcb1fc6212c42884e704225714af88fdf236a2bd2014c10f007600f46e2946d005202940248fba807b582c105403b9c26493c72240299b8a51b42ec401d876e4a648068d0b009200a46428183022e19048aa4019808a513c00083b71fee001408780dd003a3e0400c817d204a03cc55c883f113e00ec94c91d105be4124108834e8077011455c883d00020edc008835725fe178cb059063151a41a200cc001021e011402083b700310076000804500820edc08780dd009200667e092ef01d6307c008c21f042241dc82486371f9100161868c7709c900060228041075e0edc00280191cce410417082170022017c03080011e5200f47e083ab007600747fb80eb28ee139411191ef2626081c0648f1500521b5c834847b0846418a01dc019076e0114002801100be0164020904105c200ec83584770852582c834401d808a00641db803d075e0014008805f00c2000479480e30832399c0a6819100ae00741189069085641da01ec3ab00320edc1d78045000a004402f806100023ca407184191cce00f401f84e5044647bc98982070192272c78a80290dae41a40a8847b20b900fe0028041007e0e9c13f403f80320edc1d78045000a004402f806100023ca4071841910d20c0c167982f007a139401f81170462015a01ec019076e0ebc02280050022017c03080011e52038c02c841900824104170803b179e052402b823120ee11dc210850d20cd0006820821700820b8412f800111320d3c1ac830d0166001c5c54011808a010400c904105c20edc01e886906060b3cc17904900b613940c8819b204a004479493a704be5c9c7064011807a0edca58800500320c044348303059e60bc02d84e5033e004499f9077179e412416683af053e01dc15e80850a1a419ca8885f902ba33a2042c1830b4d01de01e83b72962001400c830110d20c0c167982f00b613940cf81910336004499f820d20ea0ebc78a804925fe0f92008c149013e0044834405b80320edc01e886906060b3cc179049009a1cf41809703008a410410b804105c200ec0028b49022e097c79480e3007e08c404f8af9010a015c834809708823e0483580cf1fa900fe00c8041076e21a40028303059a0c048208b4904be3ca40be9025030641c428e8117059e60bc82494b1008a085c17083af073641dc99f803f069e0d44a2792ff0336067c19280490a1a41d478a90672a22153411e403f8366225c44c886510ba07ec0fb890d0d9e31fc26b80d3199100f61d580450082006482082e11cc600141d783b707360a7c01e848f16822cb4059837703ba01d40328b3d0d8a1a6ca86896910f623ec3758b1d13da4fe424c8b32807b00f402280410032410417083af093a12a43b482611cc600141cd829f074e13c428b978f0b021b4c8c1896900ca21ec47d829d27f21bac24c8502807b0e9c02083930032410402282e1184d0066022804100320b8401f803d0756085c0a181af109e226c1ac8785074e06d201fc03d0756006402283b706060c04167982f00b600fc20c811700d5016e1d583b706060b3cc17803d008a006410b804105c2050c0028b1f035e2134427885d0002226c1a783590f0a00fc03b956500b6174c314819f2c6e45b42d88abb22b901de79c8f15046243542158427219a4324240957480b71e1418a95650ba618a4b1b9020807f050c0d78851042e00ec94e8341009a0cbc0cd9000807b00fc0ca80c70756066c0d0803d23de00a463e403d807e066c0ca80d101b2011400c821700820b8400280772c16016c7ae8f1d1e723c7c18a803c80ef050c80b903500ee433202dc0dd007f032c1d58045008200641708005076e4e9c6e28e132c163ec40648f8f007e3dac10a8e9900b63d8c41f817d07863dba01fc0051c2603240c88095007d032623c822326261ce478a40958292007201fc19f1f5e06447b780052c160e9c23c8e13008200fc00e818301fe3eb42a685aa807f00141db970329620c0499f8325075e0a7c0c185a70bc20124b1481ca807b13ac02d883e803b04340c488ab163e516a000c85d17360b8412f8001015500661d5801d210601147af8143000a01041db83a700323ff418a827f05be0c0404a834f02fa065444d86572af500660028019163e067c85985b1157642a200cc04500820afc15e803d0322066c0cf8018807b0e9c00e9083000a011402083af076e3ff418a827f05be0c0404a8195033200f200ec3a7076e31640f7801d008a050c0028041075e0e6c14f856504fe))) (q (ReplayFast.packedGroup 6 0x4a1412483a9027e00acb6540098012019415c82bf0092006458b848d0b3e14ec82f804501da3f9a00cc049001200642cf803c803300fc004806500321f7415c82bf0002013429d8635179e060c0d580c5004e0eec195905f28d2142402290ad04be38ca01fc03f000201640d1963f23ed016602482b9057e00040ce8fcd018a009c08c814f0775012601f82b9057e00040d481a7281e062c0c28ba7091a052407c805b2f5604c201fc00902ce00f6246803e80134c0400083bb00ca0af4004816506310026024803b00020eec03280190fba0ae4004848d0aaa01346f8803d0432068c0f497ab028e44c2004c04900761bcc37c800107760ae415f87bf02ce16fc2cf809d0eae068c0c28561131e0c8c004404980761bcc37c80010b4e12343df875702ce06a200cc2bf000200642c3804900b2016e0b392330351016600085870572059c0d481a7281e0024bd58ba6809300642c3806513620124026c48d0c69006600c8049009a00dc01d93412e29013602482bf00b201340b3923280b301242cf8624809b01248f287bf1156613c000817f0b3e06a2024c001077658042ba82b9091a00fc32c85a70082086401e81a302ca53f4271403d857200f201fc2b91be245542d48049007b503c01e401980820ae4032853b007e1ef49ed8045009a455437d88ab003101365b3848c803326c40e1800107760af415f806300320be471187212b9e0ae48aa843704262d9c2aa4045a89a03dc1c98ef2807f010400083bb00ca18d424692d305720af40b3803f0356052c18c85652f5604c43458008807f059c00083bb0f7e0ae415f940f014203140c29731004e11642b29469135602a4ae784e31a9234bc110938f257500f60cb818a8077000432c83ba806f0af415f8001083e0eea00ec0e90a1201040f683950b91006636c83c70775004e07483930a1100463b385912109003e3b38524800b059c8f2981d07c203fa001c09100e900061d58011015200140018191000209bc004812900da04b4114818503160bdc00787170a1e10e408387a9002500460018001000a09bc0c8978a80132f3c0c24005800600041db8009029a00441928005026100460088003000208a40048717033614341d3819f092e0ebc6a4859d029a064402083b70a8a58f458f93410b5201248f48f71091a593c1af4011876e000c0c88009000208a40328f15058206140fc818b179e143c28291f70d5e1e9c487848d045a19f434795048013000c0cf819100020024007862523ee06140868dd6801f000c0cf819b065e00041148045076e0b7c1828117179e4e2c2d3818308c2189412193a700ae027c01b841908ee501424140098006067c0c883a700021cdc398873d0206562c4878185007a1892002c02d2c75000e00c8001002209bc15c824d008a513c1148041075e0edc00e93a70006399c0028f291f0200dc04480ab102e20bc41d910d024a3f04273800920ee003c98a86012b5e0f44138400f8882094a004c04b043e316c9329069094241aa001c04b04de093402091ab10962134427883710ca2e6c416889b221a00ec01f80091c123c6c07d804d1abe2ae42738003001e016479c81b9296a0cb4199805b043e3d74515860304ee1a3202dd29d1f0a0d3c29782df2d763d5a02cc4e7042207ec94e85f107fa106420a8f50809b0c3418a94b51e7100264268b9b109620dc055800901122ae418694b5042900fe78f97c91edd00ee6b4946d2a9200ea00ec019000200441378229008a010400e805d007e03443ca83ab034252d479c8315040a3c6c2508242807f0004008826f003a3cb402e8195003209ac15b8045289e08a402083b71cce00148129069040a03cc7e08357018a128405181ad25fd00760ca801900020044137824d008a0edc00e80051e524094079954925a22ae200ec01d1e3e35a4a36803ba8123ce200ed1ab109a2e6c42588370156552c0048ab907560c54a5a902880330004008826f049a0114a278ff71e3a03440d7884d173602acaa580891fde06547b54011808a004400e9001042201347fb80191e3a034401b944f000208a402081af03aa21344278419173620b401d8f6b0112030cae684af08b6405cb05902122d2109c80a941f202500ee7fb819505ba06847f7901f14d63ee40a885af2031007600e800080230004008801d875652d2008c045003a084410f805d0022006400090d51e72582c866803b1f1e46ac044884d1736569c05682eb219100ee022801d0422087c86a8e93000208a406f82c128c21bc43ab401d80220064022944f000208a4020801d127a2c7c16082dd018e039c01f91ab109e226c01d834e807f513c1868315296a3ce486682931f1d0076008804b00320114a2780010452010415f801d061a0c54a5a8f39006e03448d581d5109a10644168057221a3f2c0a890cf085210b4866960b21a900760088019008a513c00e93a72b42010401dc2df00530e9c014401d800201140208195003a0d3c16f963b28f200a61d5827e803b225c44d8837109e0f0c8f38f1e80230064022944f000208a402083b7000a007406f8195058240940798011074e0eac55c827f031e20fa008c21100224744824401d9e5200dc7338001008a0edc9d38f81011200748348029043e084483b9049037252d4a898c1503a6419c83183c51e4500a67948037274e) (q (ReplayFast.packedGroup 6 0x4f6c6a294ed285a4ec41c98b8682ab153c6bd84630d360e3403384d50aee057408f814b02a90576231854f00ce15dc6bd84d5071a1a6c2ff8155a3fe35120a8c00300ed053600183bc82971d0c5174063830a45c4031414983b60c1a0a3c3af002505160b3848c82871d0c3a384f081a73fb403b401787360e9c1d58143002e05140a3869b01a653ec4b488fb02922da43318b6e8293034ca7d896911f61a6c3318cd681a71b145a480d318f5051e1cd83ab0286005c0a38b490d3e136cc2b92350cc5051e1cd814329f625a447d801708261a7c331840a828b2f0c0a2848909be1a7ca7d896911f6198c264401782860e9c1cd8017178613840a2c6c501a62c9200bc3a705462d540a183ab05462d2400080071d6e005a0a1c3af00024f9c01a414187b23452087c1d7030d01ae36f806a80231b7c08740038006004209fc6df2e0104e613a8010826b0a0c00841338b96004202fc05f002104c636f856e82531b0c0084125874a0042090c3db0021047636f839882230bb4008410d8dbe2d1a085c6510021041e8468010820b428c0084103af260042080c43f002103fe156801081f71b7c68f40f99a220042079c559002103be95e801081db1b7cab940e78dbe24f2071c6df163d017602e801081c35374008401b8036004206fd8370021010e021801081b35dfc00840d187f60042067d58f00210336a5d801081970df400840c996ca0042063c33f0021031615a801081875e8400840b3af4e0042056cedf002102ae3998010814b133400840a38c8a0042050c63b0021027e36b8010813b1acc00840998d62004204bc64f0021025636f86dc81231b7c1604089898a0042042c4c3002101f6381801080ef1c14008406f80de01d61468b4680df05945a38003074e30349bd802705b60624ba583b880d746c40b29745077614fcc1a9701077901a60a7840680cb1d2c13d401f8e62007a030c4dd0819017e00192d880bb000cbbf40598466107a029c457046901363df8554809312c406640478b9a3842022d1410a75004602283ef008a368c0238ceb250a32943b480110b1a0124a9b8d42809311341d382d902e600442a3857912ca240c91887fd02ae01bc9a2919307120e1c6c786890e5201a2023c0110b1a11340238b8500920e446238475194a49dc4b292310ffa01bc9a2811f1b1d0126008844d2536350a023c011089a1aa465e8d42808b00442a3804506ea00dc6cf844d002215dc0238d79241a350a023c44d002223cc93e88e7119a23f45588d790e8615dc26a87610d6e14aca03948310fe16f42dd842102865e7a022cda3002211342bb8045227a35e2022c0110a8e089c22685770e9601146238ea91af22f1c675806f06c20e4c08f8b84808b004422692310e125a543ef4011968e004402393d50a7635e40338045061a29b42d08d430cde5d940374011968e011c0228011006e35e46758da30ede0b24a0c8bec8023019c01b8047008a11340b38d791b4633ac3b78393073e2e14c008bed2d3205d411d86a70af61644008939d12d21c2c5048d42808f019c022859f02f60fbc186844d1b4633ac5368d8d048e311a022c067008a58fc6524045994a01140b88cea808b11346238391008100f61d5979480770f0400083ba806f0ebc006402d8e8e13543db876112760c4c4728615266e501a00ec3ab0672049c26040138fda06a4009801981ba0612009c1a9034e51945e7877d01ba07c45d3400980fa01e407380470709000e00486b10572019400080190ae6009c01e80130f7a388c36c89b12ece58043ab83bb0eb6161c29d803f068a007402080030e861e4c7f3894d0e0e03b2001c2bd2ece000494882071c461cc439083bb0db21ac43de87572c020ae403282bf1af60cd400182df044a0dac18484c32c9e06ec0f3832b1fce11f40168dc90262014c08e83170222411200ec0450081004e00e852700ca002400c8027007a013415c800100820124009832b0c8205541af40138026051c678401d809a002400c86b100ca0afc000803b003a00dc02c917d03020eec37e905b0215016606e80c50716058c9008184803b00ec026803d00ca0064013857305720afc00083bb20be0cac1a2804900262bc4284801d27624e4c11289593052233419d8792807701340328019004e002415c8001077600ec320836302aa0074897404d80ca0064004857f000214ec2d28b77077618940a5864080935eac1af403f82fe0fe201ec0650032009c004857f0ae6019415c8001008200f4948960100ce03dc21d8447054e102a01ec4110816138c2ca80670826523c1c7802b887611d420d4027a50a0922011c55b0fcd006600c80090572019400080230a7618d43de86d92ece2d9c1dd802700824554168802b008a16ac37d81b5031a082c17385530aee0e3c20840238002002401183bb00570af415f802700c5008e00480012c02008c032982100320ae415f802b004e0eec2a18015005f0d7c020402b857e13a41128027898605e48aa402380ca0024c1080190d620ae415e82bf000200bc01883e708a2092c03580230c6a04a40138189031a00f4015815506d60c0401d8464807b1e0c2a1833d253e1972015c06505720af400083bb207a455400e8ecb0e71009e03183ba8033002435880010f825d140b2838903121a248fb810080130ae403280010012) (ReplayFast.packedGroup 6 0x1fc0418033056602bc0f080b102320632058c6bf01723fcc5e0849480e302e42b98071055e0632038c0b90ae601c40c680030066046404083cb0d7e02e492c8f37303e0522038c6bf017200cc2b98ff3052e48740384033806615cc2aa80b1022e02bc17c803a816302e40c6405382ea061c2be857b0b0500ce2b9819f23ca059c0438115022e422429e801f031610cc0ec80b100a600ca0cfc573303906760018173022201dca9a9154801b00342f7415d801a057208ec00d0239066e00693e6800b00340024197801a53f20cac00d0441064e00683e08277003409d4015801a00520c8c00d03d502fe00680be831f003431a40e9801a03a2043c00d010d061e00685748307003435d4181801a27a20bfc00d0ac905e60068a4682df00346554155801a2b2a0a8c00d19f5051e0068d56827f003462b413d801a359a093c00d0b4904060068bb481fb003468140ed801a138a075c00d1879036e0068d6281a700346d340bb801a3132056c00d1b2902560068b8a81170034678407b801a3522034c00d1afd015e0068ac6809b00345f9404b8ace482c12b8aee803b003435c877706ca266c32683ab003a267426082b706ce049c16a83f50ada16945bb40478156040400180a300ee273c34287510eea02b43d387d50a720dc40c280f302ce0dea01cc36d03c61e7432683010c96045c02b806d282d00de2a4803d0a95004e1a48012805b15ec436936c80271d8c0fa978c801b05e401b83ef11e200349ed83af28ca004c0b38155005a011c779803919d100362d183af001a16842c3815527b600b477980470e860ba49f08cd6808f00b49ed841080730ba4a734037806e168401c80470302051a023c037075e16840b38ba6807300dc1d792aa806f4f6c01c8411006e00b201cc037011500961da83cf072a0e4c614401f803e56c40a88153047d007e29d810d06da0dc43d0879b02a6009411f95b1284210e401c801f0afe02e435f899f248603f4248950907aa011a00fc03902a60dc48dd8e4106ca1e843cd802502de56c424687bf124a012c0a2800106da01a43df8185034e09cc2b08563086a1a3400f81f30129012e3cd87a106ca009424687bf124a0db40348039284210e420c815306e246ec11f95b120f63fb47b483bd009601348a18561008e583c0d082a11a0e00d48408fbc809b00943cd87a106ca12343df892506da01a42c3814500320d3201cd421087210648dd836d06e20d943d0879b02a6009411f95b1009a12343df8069124a01ec7f68039028a0d3429181a680733da4075804b20f604f401c86e3091a1efc2a381750ad6158450b868d008e09a405d919701b60754233958128360724154908680f746ec09f404da84210e40a9836d0f421e6c012823f0ae605bcad8857f07d63df4026924303ae06140ab80410aca0c742d586c5125649fc21d404d8afe06040c1804d20f63fb450b83291f6d01361b287a10f3605bc00085a51146069c783835c804b05bc026853b06da0434012942113fa02e403d4025804a1b1429d836d06e20d9402681532b6246eca108e41087210f41f589fd2d8e05fc2d480b92e5e0a7c2c38f7d150201044b488fb304a0d7c2b840258a760db41b2804d06ee508421c843d13fa05fc05c8001004a01041cf827e809b05d40b795b1097614ec8dd942101da1e6c3d0836506da106422f85a90b0e013414f915902ea12ec34e857500421da422a404d8b5205d425d907b22ee346c8ae8555009a16b43ea8f690576034a0bfd5b122ee1b8c83d815308b6122c05b85b70a7630ac777879b0f420d941b68e41124a1f548a28f691366034a09acc2b0a7a03cc21c813482fb5f54242411f80de2f0a087d4532f1210dc05c857f0f7e059c4b187270e5e46341e5811f021d05ee25d863f0b16173a046c4450d8e1a6c3d997cb141202340de41718ea205c207dd7150b3e03ec3124179875e05320b9c0031d6d05c63b987a482d702642494161845e510a0afd17b16d649b45e140ef807603bc986415d8b1e164c6bf4131ad4a5f0207bc4bb02e901ee2b28040805b019c04583ef01ee00b420584b50876235c223402d81160fbc07b806702aa04c40ae8fc508161b6c3bc844b02be10ec2aa84d5094e113c03d8413023e0c3c20d83df058e00b203dc4d508961b6c3bc807a82bb04c436d877901160fbc07b806702aa154421d840b09aa16241d8844b1c021e1c22a8175089e0b240ae811f0aa601ee34f823900f605841f4415d8896162426a86db0ef24f6c18781b507be00b6016866102c104c636d877901160fbc07b806702aa0a7c098855108760ec42058e010f0e10240ba8573089e05ac20983af02b905ae25a844b0b12135434f82a9055605844748901280e0bc427c4161896a1b1c46c88fb267104c6033808b07de05541d681310816057e700843a82630a7c2b98555081610ec253844f02ba04c4209415d823e02e41dc818b03d20632045c06702aa0fbc0ae8f110aee4f7c4ae880112a649f44ac88cd11ce539c3a18a771a76350435b876109aa1624a94846b09f218bc31685bb0b7a09e4045415d82aa0fbc3a18353080a2f920aac06707de0554231869b1af616246a2844b0d8e0b5c25a88d5094a0ffc6cc41558ef21b6c2a7815500ce35ec963838d1a8a135431f88f507ba05d20aac06702aa153c6bd84630d36)))) (q (q (ReplayFast.packedGroup 6 0x15dc91c93e503bd002e0198751004a572cc28814102e9002600484751d5200942bb8001001e0134045839d02dd0026019836d0152001400b83b901ce038c29e80091472048c0e3837f23e900260128547006600141b680170772038c073853d010e12345198325005608a40089023012200fc0d1919902c61cdc398873d059e0024005402b86024cb481d803e804b0014019802b00ce059c012836d048e005c1de80e701c60c9429e81a320460f22012c037004a256a01bc005000204340bf8f8b0175009647d80050d360004012402b80ce0eac0198365000a00f401580a9059628e40918bb1038e26740b0837f02e246ec048402ba50a0014000817f001a53244ad88fb0d3600960cd866300f50086002800101290076000808a801f0014000809502de01440454005806600141b283ab133a0adc159800f040204bc91398470ada080c030873d0e0256d48fa400f803a00cc002836502f24a144ce829f00e2003c0008151027e051c1c880d4803b0014007800108ea01a2002c01d000a2d6c038869b0002006200ecb5b00e21a6c00085c32692256c00e8175021e022c0268067152201ea00ec001003a1b1c03d401d803a000403d401d80e24d244ad88fb08920a7c3a4869b0182189c4a9927d11a2170c5ad800f0f6600040bd9109014e02347f981512e2a03f2007c071001e000402b8155051601ea00cc0bb011605bc172804c801f1d24000800d000b000401980390159000600e800f07c60014000810f0032338c5be8b6917c9006600795610b0e258c39784d30e4e043c1f180010d361b1401987850ece51544b4896712d6397447d88e71002013c00c84b5062247b410e86150f4a149c27c84f50b8204dc1ff842101ae06bc94e884f1d362324319401992d24b8466b8b6f04722d4c03283930756023c61b400f82ea003c000857b000a1b141de829f089224b447d917b02da51542c98d3a801f0e6c000857b000a00cc1d5800f002e00e400c87491aea012469f4019800a00048e18b4e801f0e9c1d5839b000215ec002869b001e012408e400f987e2f944db8ce2800b00040198775000a0e6c00794fb12d2259447d87fd003a00640ba857b097652f497389990c2a1d043d2852702ee091c61b4019afaa0072007c00500021a6c01983ab074e00741238bb918f626dc60d4005803a00cc0b382470b3e069c0d491f70031000600e800f000a10ec2cf802100020adc02d4021803a059c002843b23d2110c8f28573001e00f4029810f02ea1a740158ff3014e11c4467917b29f61152002c01d001e043c0ba869d16b6059c01586c50ece164401085350812138414f82a5077a0eac002923d238a024a007c01d00561b1401b806b00da0094bea83e3027613ec007801d004a258c39e80372faa0f8c27d813b00da00cc1d58365282607bc288870f074247e448f4025806e01fc21d400f801e149401097e3053e009400b83bc80ff05d4036801d0d8a00cc01e824723ca167c2b995bb172a01fc28585032fc2136a03fc02b0f6a164c772815912d249d422a406d806e007401587b5090a00f48f297d50b3e2d242b981752b7611fc3b48593251e3b940ac896880d71a7c0be81d0806f138401b82a3082500dea2a896911f600ac36286eb0d3e104a00ec01d00cd00ae25a840a803b00ac942801d0d3632f45ea8cd707424b7cb1f8c368057007434d86c5006632f42bb8c9317aa0e8c3fd802b0e923aa469f8cd700722d4a015d761023900760359285082200cc0358547005600dc00e86c50f6a1384205844f074208ec9da844b0ced00ae205802b09c2104c1d0869f071e0a02015c06b005651544b592b500d6139c03683ab0b2e1d9c2a386c5024e5154990840112ce055c47381a9030602f408d92970b6607f4205406d8896102a035c06b09c1003e3b4800e80d7014c22a840b0ed260cc4b4887b00da10445ad83a702ca30341c4841300d61cc4243406d8816014c22a8769306625a446c844b0b321b143da80330476585422784b5094a0fdc99a844702d22d140fa86e12d5101ae22a84132e3e111a029c06f01d101162c68531023e11cc23680f109e100ce03580530066011420883a109c1014e0358033002a01b4035803307565eac029406d80fe011454b8967119a25a443d875d00d61b14019803b068a16542088535081213841d597ab06c60ef482c830f00da0a7c4f989a508324fe4317959280ff00cc231404581da00ce022803300760d14362874300fe020c1de839b152e50c44b285270ffa021c2b993de810700ec1a2807f053e007c02280330eba1b143a1869b010e15cc9ef986312b6161c47d921b0c4901fe0198045007601fc4a289430ffa45ec9ef8a972f7e15cc1cd85870b520ef432c85a680ff00cc0228743152a149c02280330e861d7414880fb00cd00ce0208033021a02ec1c8808a806701040228ea90066256c47d808b00f6065412e91ed0c2a1e740564033a7be00cc0cb404581a6020c03f8167015e35ecb8a859f2b761164312878d007631f4022812f025a56dc35740af810605d40248d44810701fcbea857f031d01fe033869b2ca901ae1d3806a80e301c42bd817480a7118c076841108365ea420940058ae6062c05a818900e205d401985550af6061c029800523ca026c33f8687288a064c084830b0c3901c605c857300e2) (q (ReplayFast.packedGroup 5 0x5fa00ac00100de00ec1b88373000a04440018775008e006c04b80a10f46034400e80b70029007624681450b3e25540ad401b800201dc06f80f32e2a1232008c57f024e004200bc0312ab9005600080a501e601dc07c8125012e1e7c1f8918f1eed004e00080a3117e37544a98a1f014205d40c086e92412057c1438bba801701bc00580052c7e0052005c00100065edc0054011800218942d380f30919002e005806f0029002e20d80010222014c009801101da156c005854b0006005c02380b30135005e000811100a61e1403780ed008a005c00d87690a6e2d2410d8848803703b43f3896523222124209401781da328c5c0801708dd004e000801101da3f6c4698003007603fc1b980a7016a02e4068812102ea0174256800917961a8c22740118016019a007c2250075003698f801f1fd1002e00580ed001a003c754963f0b29003e005841a801b001420d400b8002000c00580ed02ce0034008800f07360efc02992b90fe25e8c2a4801302ea15fc22980f3026a4552009c001002603b42ad839b006a04c44b488d915c606dc05e828907ee068c2ae812902563352009c0ed09920e84285400f800200440b3800305be03b400783ab0fe20efcb5283450026161c011896712ca23348c8884909fa050ca4184fa802714ec1c0400f800203b4270800f0166004c2c9859c802703b400984fd09ae005e3b486cc802703b43ae874725864f5c298846d12ce0d2416281cd1116224446682ef0636475ca15400f89c203b466184470b3a164c01186cd12ce13f42988891002500360058001022203b400697d50036026a006c001022205d4355800f00a6000407685930da201d40888003174614c43b4965712d223640db83f7019e33a4006811e801f000403a811101da136c3b4850b073e0e3c42492af12da156c26480230a925c54221840e8017104c005800101da000c00785010e8e059c0088473000e2d241d587f1077e12141a29483128645ec91d847e8023009c07a400f85be0004065817516b60274001803501da059c01d80c3018a50941d5808100f24c040a7815309c2167403185d9020e037496584b10f9632347db400d8002259c4488969122e07d443c978d0c2a0d1403b80df1fd21eb4b8a896328ad002e00081110006059c076809d0076017c07f80b5020a026a004c0010156000c07089cf020500160b98001800a00040764005800200940048191000a0ddc08f80210002002405d8395001a0a8c11b86c9004a15dc91c94c904c618544ad81c511a2002a002c00500020254000804d003a0024002800102fe009436482a3001a15dc00780f71611003e0198751004a) (ReplayFast.packedGroup 4 0x46000800d000a000c00583bd007601040088377072205fc07580c5020208ec00980cd02160d8c0da40138daa002c3a1800502ea4b9c258895b284a28249808eea802301bc045400d800a034a004c0410002000c01a8587000a002c1de803b0012164c2c6859100de0eac5ea83312ac2059c07780bf1a7647a430481050c4a19fc349845901be0394c1a81330c2a01cc161804a8013161c03d858f0b16002404a858b00ce00040018587000a059c077815d23d2041431280e51fe50026000806f000600d4002800b049a0e4c12d815101fa5c5407780f908f2090a002c00100760014004819d001a004402a85568023000401d806f00160dcc1b8819d01e605d4353857b000a000c2d380870082161c0cc80470312287c444813900350036000814c8013000401d837106e600140528003002a007c008848d028a0024312800d012e1e64122946f0309003600080df001a599a004c001000600ec1b98371002a007c008814502ea0ef40378573000a029400585870026017403b8019008602ac004801703c900660008015073601bc2b9803b000a0444005801d01fe000450f86a70ae650e406786e50d4e006200eca1f0d4e01bc020801b8736006a009c00102ea1a9c1cd8373000a0444051879901a2091450f8185016a004c00dc02927d2))) (q (ReplayFast.packedGroup 3 0xe4c1bb800d25ce0d0c09c81e30295004600084530afe03cc0b5807722aa02dc02c400f801e00140378cec801f01bc01d800100160024006801102ea1d0c001834519ae1b449a6861500ee03640428089019a003c01740138c2a132a008c001000615ec3538ead26a100360088ea9011601040058393032a0004008803b06d60d14005800d0e86000c04e8071018e04e40ba81c505e6078c17c92e712b22334a418013028e036c28c920b027a185406440138002002c00687430022031c0ba92e712b62344353803b06b6000c1b5813905f202749a38fbf00e20b7c01a8009257612c48848533005a044c158820f1f95) (q (ReplayFast.packedGroup 2 0xec066834500260362002c001001e003400480050006002c1de803b00820e6c1a28391072631241b5836906b600544b287fd0022005c0ba8099018e03cc5a4807700fa1854593809f26fe2e7200bd2e7153618f200ad85724ee326a008c001000600ec002800f001601041c88c4906d60da4008817506b6) (ReplayFast.packedGroup 1 0x2000c1de800b001200340078005000e1d0c1cd93d712ce259446687fd26764db40ba801107562d22008c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38337 : (runProg 6 (evenMask 217) (s38337,get4 s38337 0) p38337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h48 h64 h78 h79 h87 h94 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38337 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,(R (R Z7226 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z964 u87 87),Z4298,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1787,(R Z5287 u87 87),Z1787,Z1787⟩,⟨Z2645,Z6018,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z172 68),Z3546,Z7499,(R u68 Z172 68)⟩,⟨Z1130,(R Z4530 u103 103),Z1130,Z1130⟩,⟨Z1963,Z5429,Z1963,Z1963⟩,⟨(R u117 Z2741 117),(R Z6410 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3761,(R (R Z7729 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1335 u94 94),Z4698,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2216,Z5564,Z2216,Z2216⟩,⟨Z2908,(R (R Z6698 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z687 78),Z4126,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1472,(R (R Z5151 u42 42) u106 106),Z1472,Z1472⟩,⟨(R u78 Z2384 78),(R (R Z5762 u42 42) u106 106),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 Z3040 121),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3384,(R (R Z7292 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z4340,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z5323,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2675,Z6150,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z213 65),Z3589,Z7540,(R u65 Z213 65)⟩,⟨Z1185,(R (R Z4560 u42 42) u106 106),Z1185,Z1185⟩,⟨Z1990,(R (R Z5465 u42 42) u106 106),Z1990,Z1990⟩,⟨(R u53 Z2758 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3801,(R Z7766 u94 94),(R Z515 u15 15)⟩,⟨Z1369,(R Z5059 u87 87),Z1369,Z1369⟩,⟨Z2239,(R (R Z5663 u42 42) u106 106),Z2239,Z2239⟩,⟨(R u121 Z2930 121),(R Z6779 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z751 79),Z4172,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1568,Z5188,Z1568,Z1568⟩,⟨(R u79 Z2443 79),(R (R Z5784 u42 42) u106 106),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3094,Z7018,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3430,(R (R (R Z7410 u64 64) u80 80) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z4384 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),(R (R Z5374 u42 42) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2700,Z6286,Z2700,Z2700⟩⟩,⟨⟨(R Z302 u15 15),Z3637,(R (R (R Z7596 u64 64) u94 94) u128 128),(R Z302 u15 15)⟩,⟨(R Z1231 u87 87),(R (R Z4582 u42 42) u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2053,Z5501,Z2053,Z2053⟩,⟨Z2806,(R Z6562 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z561 4),Z3854,(R (R Z7817 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1392,Z5087,Z1392,Z1392⟩,⟨(R Z2292 u106 106),(R (R (R Z5712 u42 42) u103 103) u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z2946,(R (R Z6828 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4214 u42 42) u87 87) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z5223 u87 87),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R u48 Z2479 48) u64 64),Z5816,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3493,(R Z7465 u80 80),(R u4 Z156 4)⟩,⟨Z1094,(R (R Z4474 u42 42) u106 106),Z1094,Z1094⟩,⟨Z1931,Z5405,Z1931,Z1931⟩,⟨(R u53 Z2722 53),(R Z6342 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3691,(R (R Z7659 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1299,Z4640,Z1299,Z1299⟩,⟨(R u121 Z2126 121),(R Z5540 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2872,Z6654,Z2872,Z2872⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3880,Z7844,(R u79 (R u78 Z626 78) 79)⟩,⟨(R u96 Z1425 96),Z5114,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2322,(R Z5741 u103 103),Z2322,Z2322⟩,⟨(R u57 Z3002 57),Z6899,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z903,Z4258,Z903,Z903⟩,⟨Z1735,(R (R Z5266 u87 87) u103 103),Z1735,Z1735⟩,⟨Z2601,Z5868,Z2601,Z2601⟩,⟨(R Z3233 u64 64),(R (R Z7157 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R (R Z7247 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z969 u87 87),Z4306,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1793,(R Z5301 u87 87),Z1793,Z1793⟩,⟨Z2659,(R (R Z6028 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z176 1),Z3563,Z7510,(R u1 Z176 1)⟩,⟨Z1137,(R Z4543 u103 103),Z1137,Z1137⟩,⟨Z1969,Z5448,Z1969,Z1969⟩,⟨(R u117 Z2745 117),Z6425,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3776,(R Z7735 u94 94),(R u65 Z431 65)⟩,⟨(R Z1339 u94 94),Z4706,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2221,Z5582,Z2221,Z2221⟩,⟨(R u57 Z2914 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4142,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R Z1497 u94 94),(R (R Z5155 u42 42) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u48 Z2402 48),(R (R Z5766 u42 42) u106 106),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3067,(R (R Z6958 u64 64) u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3390,(R (R Z7331 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z4352,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z5331,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2680,(R (R Z6168 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z238,Z3595,(R (R Z7556 u64 64) u128 128),Z238⟩,⟨Z1195,(R (R Z4568 u42 42) u106 106),Z1195,Z1195⟩,⟨Z2001,(R (R Z5471 u42 42) u106 106),Z2001,Z2001⟩,⟨(R u53 Z2762 53),(R Z6494 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3809,(R (R Z7781 u64 64) u128 128),(R u79 Z526 79)⟩,⟨Z1375,(R Z5071 u87 87),Z1375,Z1375⟩,⟨(R u48 Z2247 48),(R (R Z5668 u42 42) u106 106),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u121 Z2934 121),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4182,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u96 Z1583 96),(R Z5194 u87 87),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u48 Z2456 48),(R (R Z5788 u42 42) u106 106),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R Z3101 u128 128),(R (R Z7030 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3446,(R (R (R Z7422 u64 64) u80 80) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),Z4400,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1881 53),(R (R Z5379 u42 42) u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2705,(R Z6298 u80 80),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z335 4),Z3645,(R (R Z7611 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R (R Z4586 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2078 u103 103) u112 112),Z5507,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u53 Z2810 53),Z6577,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3861,Z7827,(R u68 Z574 68)⟩,⟨Z1398,(R (R Z5092 u42 42) u106 106),Z1398,Z1398⟩,⟨Z2296,(R (R (R Z5716 u42 42) u103 103) u106 106),Z2296,Z2296⟩,⟨(R u57 Z2951 57),(R Z6839 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z875,(R Z4230 u87 87),Z875,Z875⟩,⟨(R u1 Z1677 1),(R Z5233 u87 87),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5827,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3179 u64 64),Z7098,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3503,(R (R (R Z7478 u64 64) u80 80) u128 128),(R u68 Z160 68)⟩,⟨Z1101,Z4491,Z1101,Z1101⟩,⟨Z1940,Z5409,Z1940,Z1940⟩,⟨(R u53 Z2726 53),Z6350,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z387,Z3721,(R (R Z7677 u64 64) u128 128),Z387⟩,⟨Z1308,Z4674,Z1308,Z1308⟩,⟨Z2194,(R (R Z5546 u42 42) u106 106),Z2194,Z2194⟩,⟨Z2882,Z6666,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z631 78),Z3884,(R (R Z7850 u64 64) u128 128),(R u78 Z631 78)⟩,⟨(R u96 Z1431 96),Z5133,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2342,(R Z5748 u103 103),Z2342,Z2342⟩,⟨(R u57 Z3012 57),Z6911,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z914,(R (R Z4273 u42 42) u106 106),Z914,Z914⟩,⟨Z1744,(R (R (R Z5271 u42 42) u87 87) u106 106),Z1744,Z1744⟩,⟨Z2608,Z5962,Z2608,Z2608⟩,⟨(R Z3258 u128 128),Z7170,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3359,Z7268,(R u1 Z16 1)⟩,⟨(R u4 Z978 4),Z4316,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1814 u103 103),(R Z5310 u87 87),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2663,(R (R Z6098 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z186 1),Z3575,(R (R Z7521 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1147,(R Z4550 u103 103),Z1147,Z1147⟩,⟨Z1973,Z5452,Z1973,Z1973⟩,⟨(R u117 Z2750 117),(R (R Z6447 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3784,(R Z7746 u94 94),(R Z464 u42 42)⟩,⟨Z1346,Z4720,Z1346,Z1346⟩,⟨Z2228,Z5586,Z2228,Z2228⟩,⟨(R u57 Z2919 57),Z6728,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4149 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1507,Z5164,Z1507,Z1507⟩,⟨(R u48 Z2407 48),(R (R Z5776 u42 42) u106 106),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3074 u64 64),Z6976,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3417,(R (R Z7369 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),Z4360,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),Z5339,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2689,Z6214,Z2689,Z2689⟩⟩,⟨⟨(R u78 Z262 78),Z3603,(R (R Z7563 u64 64) u128 128),(R u78 Z262 78)⟩,⟨(R Z1208 u32 32),(R (R Z4573 u42 42) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u48 Z2032 48),Z5477,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2782 117),(R (R Z6529 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z543,Z3828,(R (R Z7793 u64 64) u128 128),Z543⟩,⟨Z1384,Z5076,Z1384,Z1384⟩,⟨(R u48 Z2259 48),Z5676,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 Z2938 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z811,(R Z4192 u87 87),Z811,Z811⟩,⟨(R u79 Z1591 79),(R Z5204 u87 87),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u48 Z2463 48),Z5794,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3105,(R (R Z7036 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3472,(R (R (R Z7443 u64 64) u80 80) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,Z4408,Z1079,Z1079⟩,⟨(R u117 Z1903 117),Z5385,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2710,(R Z6318 u80 80),Z2710,Z2710⟩⟩,⟨⟨(R u4 Z345 4),Z3675,(R (R Z7629 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z4604,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2082 u112 112),Z5526,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u53 Z2820 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3868,Z7834,(R u68 Z587 68)⟩,⟨(R Z1416 u32 32),Z5103,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2304,(R Z5721 u103 103),Z2304,Z2304⟩,⟨(R u121 Z2974 121),(R (R Z6868 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z887,(R Z4240 u87 87),Z887,Z887⟩,⟨(R u65 Z1698 65),(R Z5254 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5855,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3183,Z7125,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3531,(R (R (R Z7485 u64 64) u80 80) u128 128),(R u68 Z164 68)⟩,⟨Z1115,Z4504,Z1115,Z1115⟩,⟨Z1948,Z5414,Z1948,Z1948⟩,⟨(R u53 Z2731 53),Z6377,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3735,(R (R Z7686 u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1313,Z4682,Z1313,Z1313⟩,⟨Z2206,(R (R Z5550 u42 42) u106 106),Z2206,Z2206⟩,⟨Z2892,Z6674,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z635 78),Z3914,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1438 96),(R Z5139 u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2347,(R Z5752 u103 103),Z2347,Z2347⟩,⟨(R u121 Z3026 121),(R Z6932 u80 80),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z928,Z4278,Z928,Z928⟩,⟨(R Z1762 u106 106),(R (R (R Z5275 u42 42) u87 87) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,Z5978,Z2613,Z2613⟩,⟨Z3263,(R Z7191 u80 80),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R (R Z7286 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R (R Z4332 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,(R Z5316 u103 103),Z1818,Z1818⟩,⟨Z2668,Z6114,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),Z3582,(R Z7528 u94 94),(R u65 Z206 65)⟩,⟨Z1153,(R (R Z4556 u42 42) u106 106),Z1153,Z1153⟩,⟨Z1981,(R Z5460 u103 103),Z1981,Z1981⟩,⟨(R u53 Z2754 53),Z6469,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3792,(R Z7759 u94 94),(R Z490 u106 106)⟩,⟨Z1363,Z4730,Z1363,Z1363⟩,⟨Z2235,(R Z5657 u103 103),Z2235,Z2235⟩,⟨(R u57 Z2926 57),Z6745,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z747 79),Z4158,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5171,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2415,(R (R Z5780 u42 42) u106 106),Z2415,Z2415⟩,⟨Z3087,(R Z6999 u94 94),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3424,(R (R Z7394 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),Z4366,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),(R Z5365 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2694,(R Z6234 u80 80),Z2694,Z2694⟩⟩,⟨⟨(R u78 Z274 78),Z3623,(R (R Z7587 u64 64) u128 128),(R u78 Z274 78)⟩,⟨(R u96 Z1223 96),(R (R Z4578 u42 42) u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2040,Z5484,Z2040,Z2040⟩,⟨(R u117 Z2786 117),(R Z6538 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3833,(R (R Z7807 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1388,Z5080,Z1388,Z1388⟩,⟨Z2278,Z5704,Z2278,Z2278⟩,⟨(R u121 Z2942 121),(R (R Z6817 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4200 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R (R (R Z5212 u42 42) u87 87) u106 106),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u48 Z2472 48),Z5812,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7052 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3486,(R (R (R Z7460 u64 64) u80 80) u128 128),(R u4 Z147 4)⟩,⟨Z1088,Z4416,Z1088,Z1088⟩,⟨(R u117 Z1917 117),Z5395,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2716,(R Z6334 u80 80),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z352 4),Z3684,Z7635,(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),Z4626,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),(R Z5534 u103 103),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2834 117),Z6646,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z618,Z3876,(R (R Z7839 u64 64) u128 128),Z618⟩,⟨(R Z1420 u32 32),Z5107,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2318,(R Z5728 u103 103),Z2318,Z2318⟩,⟨(R u121 Z2981 121),Z6878,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z895,(R Z4248 u87 87),Z895,Z895⟩,⟨Z1712,(R (R Z5262 u87 87) u103 103),Z1712,Z1712⟩,⟨Z2581,Z5862,Z2581,Z2581⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7144 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3539,(R Z7491 u94 94),(R u68 Z168 68)⟩,⟨Z1125,(R (R (R Z4514 u42 42) u103 103) u106 106),Z1125,Z1125⟩,⟨Z1954,(R Z5420 u103 103),Z1954,Z1954⟩,⟨(R u117 Z2737 117),Z6394,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3741,(R (R Z7711 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1328,Z4690,Z1328,Z1328⟩,⟨Z2212,Z5557,Z2212,Z2212⟩,⟨Z2901,(R (R Z6686 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u79 Z640 79),Z3962,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1450,(R Z5145 u103 103),Z1450,Z1450⟩,⟨Z2356,(R (R Z5757 u42 42) u106 106),Z2356,Z2356⟩,⟨(R u121 Z3036 121),(R Z6938 u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z940,Z4291,Z940,Z940⟩,⟨Z1770,(R Z5280 u87 87),Z1770,Z1770⟩,⟨Z2623,Z5994,Z2623,Z2623⟩,⟨Z3323,Z7209,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R (R Z7237 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R Z966 u87 87),Z4300,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1788,(R Z5288 u87 87),Z1788,Z1788⟩,⟨Z2646,Z6020,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z173 68),Z3547,(R (R Z7500 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1132,(R Z4536 u103 103),Z1132,Z1132⟩,⟨Z1965,Z5430,Z1965,Z1965⟩,⟨(R u117 Z2742 117),Z6416,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3762,(R (R Z7731 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R Z1336 u94 94),Z4700,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2217,Z5565,Z2217,Z2217⟩,⟨(R Z2909 u128 128),(R (R Z6700 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z696 78),Z4130,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1473,(R (R Z5152 u42 42) u106 106),Z1473,Z1473⟩,⟨(R u78 Z2394 78),(R (R Z5763 u42 42) u106 106),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u121 Z3041 121),Z6946,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3385,(R Z7304 u80 80),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),Z4346,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),Z5325,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2677,Z6160,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z214 65),Z3591,Z7542,(R u65 Z214 65)⟩,⟨Z1186,(R (R Z4565 u42 42) u106 106),Z1186,Z1186⟩,⟨Z1995,(R (R Z5467 u42 42) u106 106),Z1995,Z1995⟩,⟨(R u53 Z2759 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z517,Z3803,(R (R (R Z7767 u64 64) u94 94) u128 128),Z517⟩,⟨Z1370,(R Z5061 u87 87),Z1370,Z1370⟩,⟨Z2240,(R (R Z5664 u42 42) u106 106),Z2240,Z2240⟩,⟨(R u121 Z2931 121),(R Z6781 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4174,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1571,Z5189,Z1571,Z1571⟩,⟨(R u79 Z2446 79),(R (R Z5785 u42 42) u106 106),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3098,(R (R Z7021 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3441,(R Z7417 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),Z4388,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,(R (R Z5376 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2701,(R (R Z6290 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R Z303 u15 15),Z3641,Z7597,(R Z303 u15 15)⟩,⟨Z1235,(R (R Z4583 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2068,Z5502,Z2068,Z2068⟩,⟨(R u53 Z2807 53),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3858,Z7819,(R u4 Z563 4)⟩,⟨Z1393,Z5088,Z1393,Z1393⟩,⟨(R Z2293 u112 112),(R (R (R Z5713 u42 42) u103 103) u106 106),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u57 Z2947 57),Z6831,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z859,(R Z4218 u87 87),Z859,Z859⟩,⟨Z1659,(R (R (R Z5225 u42 42) u87 87) u106 106),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5823,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3158,Z7087,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3495,(R (R (R Z7467 u64 64) u80 80) u128 128),(R u4 Z157 4)⟩,⟨Z1098,(R (R Z4475 u42 42) u106 106),Z1098,Z1098⟩,⟨Z1933,Z5406,Z1933,Z1933⟩,⟨(R u53 Z2723 53),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3692,Z7661,(R u68 Z372 68)⟩,⟨Z1300,Z4642,Z1300,Z1300⟩,⟨(R u121 Z2128 121),(R (R Z5542 u42 42) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2878,Z6658,Z2878,Z2878⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3881,(R (R Z7845 u64 64) u128 128),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u96 Z1426 96),(R (R Z5128 u42 42) u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2323,(R Z5742 u103 103),Z2323,Z2323⟩,⟨(R u57 Z3003 57),(R (R Z6900 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z908,Z4268,Z908,Z908⟩,⟨(R Z1736 u42 42),(R (R Z5267 u87 87) u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2602,Z5871,Z2602,Z2602⟩,⟨(R Z3234 u64 64),(R (R Z7162 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3353,(R (R (R Z7256 u64 64) u94 94) u128 128),(R u1 Z13 1)⟩,⟨Z970,Z4308,Z970,Z970⟩,⟨Z1799,(R Z5303 u87 87),Z1799,Z1799⟩,⟨Z2660,(R Z6042 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z180 1),Z3566,(R (R Z7511 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1141,(R Z4544 u103 103),Z1141,Z1141⟩,⟨Z1970,Z5449,Z1970,Z1970⟩,⟨(R u117 Z2747 117),Z6429,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z436,Z3778,(R (R (R Z7740 u64 64) u94 94) u128 128),Z436⟩,⟨(R Z1340 u94 94),Z4708,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2222,Z5583,Z2222,Z2222⟩,⟨(R u57 Z2916 57),(R (R Z6712 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4143,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R Z1498 u94 94),(R (R Z5156 u42 42) u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u48 Z2403 48),(R (R Z5767 u42 42) u106 106),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3068,Z6964,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,(R (R Z7342 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z4354,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z5332,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2681,(R Z6174 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R Z249 u14 14),Z3596,Z7557,(R Z249 u14 14)⟩,⟨Z1198,(R (R Z4569 u42 42) u106 106),Z1198,Z1198⟩,⟨Z2003,(R (R Z5472 u42 42) u106 106),Z2003,Z2003⟩,⟨(R u53 Z2763 53),Z6509,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z531 79),Z3823,(R (R Z7786 u64 64) u128 128),(R u79 Z531 79)⟩,⟨Z1377,(R Z5072 u87 87),Z1377,Z1377⟩,⟨(R u48 Z2248 48),(R (R Z5669 u42 42) u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 Z2935 121),Z6795,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4184,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R (R Z5197 u87 87) u103 103),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u48 Z2458 48),Z5791,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3102,Z7031,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3469,(R Z7428 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1070 u87 87),Z4402,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u53 Z1885 53),(R (R Z5380 u42 42) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2706,(R Z6302 u80 80),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z339 4),Z3647,(R (R Z7617 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u121 Z1265 121),(R (R Z4587 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2079 u103 103),Z5508,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2817 53),(R (R Z6600 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3862,(R (R Z7829 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1403,Z5099,Z1403,Z1403⟩,⟨Z2297,(R Z5717 u103 103),Z2297,Z2297⟩,⟨(R u57 Z2953 57),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z879,(R Z4234 u87 87),Z879,Z879⟩,⟨Z1680,(R (R Z5247 u87 87) u103 103),Z1680,Z1680⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5834,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3180 u64 64),(R (R Z7106 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3505,(R (R (R Z7482 u64 64) u80 80) u128 128),(R u68 Z161 68)⟩,⟨Z1103,Z4494,Z1103,Z1103⟩,⟨Z1942,Z5410,Z1942,Z1942⟩,⟨(R u53 Z2727 53),Z6358,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3722,(R (R Z7681 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1310,Z4676,Z1310,Z1310⟩,⟨Z2196,(R (R Z5547 u42 42) u106 106),Z2196,Z2196⟩,⟨(R Z2883 u64 64),(R (R Z6669 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z3885,(R (R Z7851 u64 64) u128 128),(R u78 Z632 78)⟩,⟨(R u96 Z1432 96),Z5134,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2344,(R Z5749 u103 103),Z2344,Z2344⟩,⟨(R u57 Z3013 57),(R (R Z6916 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z915,(R (R Z4274 u42 42) u106 106),Z915,Z915⟩,⟨Z1750,(R (R (R Z5272 u42 42) u87 87) u106 106),Z1750,Z1750⟩,⟨Z2609,Z5966,Z2609,Z2609⟩,⟨(R Z3259 u128 128),(R (R Z7171 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3372,(R (R Z7271 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),Z4322,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,(R Z5311 u87 87),Z1815,Z1815⟩,⟨Z2665,(R (R Z6100 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z187 1),Z3577,(R Z7522 u94 94),(R u1 Z187 1)⟩,⟨Z1150,(R Z4552 u103 103),Z1150,Z1150⟩,⟨Z1974,(R (R (R Z5454 u42 42) u103 103) u106 106),Z1974,Z1974⟩,⟨(R u117 Z2751 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3786,(R (R (R Z7747 u64 64) u94 94) u128 128),(R (R Z466 u14 14) u42 42)⟩,⟨Z1347,Z4722,Z1347,Z1347⟩,⟨Z2230,(R (R (R Z5653 u42 42) u103 103) u106 106),Z2230,Z2230⟩,⟨(R u57 Z2920 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4150 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1509,Z5167,Z1509,Z1509⟩,⟨(R u48 Z2409 48),(R (R Z5777 u42 42) u106 106),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3075 u64 64),(R (R Z6981 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,(R (R Z7382 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),Z4362,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),(R Z5352 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2690,Z6218,Z2690,Z2690⟩⟩,⟨⟨(R u78 Z263 78),Z3613,(R (R Z7565 u64 64) u128 128),(R u78 Z263 78)⟩,⟨(R u96 Z1219 96),(R (R Z4574 u42 42) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2033,Z5479,Z2033,Z2033⟩,⟨(R u117 Z2783 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z546,Z3829,(R (R Z7795 u64 64) u128 128),Z546⟩,⟨Z1385,(R Z5077 u103 103),Z1385,Z1385⟩,⟨(R u48 Z2261 48),Z5694,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u121 Z2939 121),(R Z6808 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4194 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u79 Z1595 79),(R Z5206 u87 87),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u48 Z2465 48),Z5795,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7038 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3477,(R (R Z7447 u80 80) u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1081,Z4410,Z1081,Z1081⟩,⟨(R u117 Z1905 117),Z5386,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2713,(R Z6322 u80 80),Z2713,Z2713⟩⟩,⟨⟨(R u4 Z346 4),Z3677,(R (R Z7631 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),Z4608,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z5528,Z2083,Z2083⟩,⟨(R u53 Z2821 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3873,(R (R Z7836 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R Z1417 u32 32),(R Z5104 u103 103),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2308,(R Z5722 u103 103),Z2308,Z2308⟩,⟨(R u121 Z2976 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z888,(R Z4242 u87 87),Z888,Z888⟩,⟨(R u65 Z1700 65),(R Z5256 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z5856,Z2560,Z2560⟩,⟨(R Z3205 u128 128),(R (R Z7127 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3534,(R Z7486 u80 80),(R u68 Z165 68)⟩,⟨Z1118,Z4506,Z1118,Z1118⟩,⟨Z1949,Z5415,Z1949,Z1949⟩,⟨(R u53 Z2732 53),Z6378,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3737,(R (R Z7687 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1316,Z4684,Z1316,Z1316⟩,⟨Z2207,Z5551,Z2207,Z2207⟩,⟨Z2895,Z6678,Z2895,Z2895⟩⟩,⟨⟨(R u79 Z637 79),Z3915,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1439 96),(R Z5140 u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2348,(R (R Z5753 u42 42) u106 106),Z2348,Z2348⟩,⟨(R u121 Z3027 121),(R Z6934 u80 80),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z932,Z4282,Z932,Z932⟩,⟨(R Z1763 u106 106),(R (R (R Z5276 u42 42) u87 87) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2618,Z5982,Z2618,Z2618⟩,⟨Z3317,(R Z7196 u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,Z7288,(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z4334,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),(R (R Z5317 u42 42) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2671,Z6126,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z207 65),Z3583,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u65 Z207 65)⟩,⟨Z1154,(R (R Z4557 u42 42) u106 106),Z1154,Z1154⟩,⟨Z1982,(R Z5461 u103 103),Z1982,Z1982⟩,⟨(R u53 Z2755 53),Z6471,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z493,Z3794,(R Z7760 u94 94),Z493⟩,⟨Z1364,Z4732,Z1364,Z1364⟩,⟨Z2236,(R Z5659 u103 103),Z2236,Z2236⟩,⟨(R u57 Z2927 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z748 79),Z4166,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1553,Z5181,Z1553,Z1553⟩,⟨Z2418,(R (R Z5781 u42 42) u106 106),Z2418,Z2418⟩,⟨Z3088,(R (R (R Z7000 u64 64) u94 94) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3425,(R (R Z7397 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),Z4368,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),(R Z5371 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2697,(R Z6254 u94 94),Z2697,Z2697⟩⟩,⟨⟨Z277,Z3632,(R Z7588 u94 94),Z277⟩,⟨Z1224,(R (R Z4579 u42 42) u106 106),Z1224,Z1224⟩,⟨(R u48 Z2044 48),Z5485,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u117 Z2787 117),(R Z6546 u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3835,Z7808,(R u4 Z555 4)⟩,⟨Z1389,Z5082,Z1389,Z1389⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R (R Z5708 u42 42) u103 103) u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u121 Z2943 121),Z6818,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4206 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z5217 u87 87),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R u48 Z2475 48) u64 64),Z5813,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7067 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3488,(R Z7461 u80 80),(R u4 Z152 4)⟩,⟨Z1090,Z4418,Z1090,Z1090⟩,⟨Z1924,Z5396,Z1924,Z1924⟩,⟨Z2717,(R Z6338 u80 80),Z2717,Z2717⟩⟩,⟨⟨(R u4 Z353 4),Z3686,(R (R Z7642 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),Z4628,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),(R Z5536 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2843 117),(R (R Z6649 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z619,Z3877,(R (R Z7841 u64 64) u128 128),Z619⟩,⟨(R u96 Z1421 96),Z5109,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2319,(R Z5729 u103 103),Z2319,Z2319⟩,⟨Z2999,(R (R Z6882 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z897,(R Z4250 u87 87),Z897,Z897⟩,⟨Z1718,(R (R Z5263 u87 87) u103 103),Z1718,Z1718⟩,⟨Z2582,Z5865,Z2582,Z2582⟩,⟨(R Z3209 u94 94),Z7146,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3540,Z7492,(R u68 Z169 68)⟩,⟨(R Z1126 u94 94),(R (R (R Z4516 u42 42) u103 103) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1957,(R (R Z5421 u42 42) u106 106),Z1957,Z1957⟩,⟨(R u117 Z2738 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3756,(R (R Z7717 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1329,Z4692,Z1329,Z1329⟩,⟨Z2213,Z5558,Z2213,Z2213⟩,⟨Z2904,(R (R Z6688 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u79 Z641 79),Z3966,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1469,(R Z5146 u103 103),Z1469,Z1469⟩,⟨(R u48 Z2362 48),(R (R Z5758 u42 42) u106 106),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u121 Z3037 121),(R Z6939 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z941,Z4292,Z941,Z941⟩,⟨Z1771,(R Z5281 u87 87),Z1771,Z1771⟩,⟨Z2634,Z6002,Z2634,Z2634⟩,⟨Z3325,Z7211,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3341,Z7243,(R u1 Z7 1)⟩,⟨Z967,Z4302,Z967,Z967⟩,⟨Z1789,(R Z5290 u87 87),Z1789,Z1789⟩,⟨Z2649,Z6022,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z174 68),Z3548,Z7501,(R u68 Z174 68)⟩,⟨Z1134,(R Z4538 u103 103),Z1134,Z1134⟩,⟨Z1966,(R Z5443 u103 103),Z1966,Z1966⟩,⟨(R u117 Z2743 117),Z6418,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3763,(R (R Z7732 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R Z1337 u94 94),Z4702,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2219,Z5575,Z2219,Z2219⟩,⟨(R Z2910 u128 128),(R (R Z6706 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z4134,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R Z1495 u94 94),(R (R Z5153 u42 42) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z5764 u42 42) u106 106),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3052,Z6953,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3386,(R (R (R Z7306 u64 64) u80 80) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z4348,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z5326,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2678,Z6162,Z2678,Z2678⟩⟩,⟨⟨Z225,Z3593,(R (R Z7545 u64 64) u128 128),Z225⟩,⟨Z1189,(R (R Z4566 u42 42) u106 106),Z1189,Z1189⟩,⟨Z1998,(R (R Z5469 u42 42) u106 106),Z1998,Z1998⟩,⟨(R u53 Z2760 53),(R (R Z6491 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3806,(R (R (R Z7768 u64 64) u94 94) u128 128),(R Z518 u15 15)⟩,⟨Z1372,(R (R (R Z5063 u42 42) u87 87) u106 106),Z1372,Z1372⟩,⟨Z2241,(R (R Z5666 u42 42) u106 106),Z2241,Z2241⟩,⟨(R u121 Z2932 121),(R Z6787 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4178,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 Z1580 96),Z5190,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2448 u103 103) u112 112),(R (R Z5786 u42 42) u106 106),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨(R Z3099 u128 128),Z7023,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3443,(R Z7418 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),Z4392,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1874 53),(R (R Z5377 u42 42) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2703,(R (R Z6292 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z3642,Z7600,(R (R Z330 u87 87) u103 103)⟩,⟨(R u57 Z1239 57),(R (R Z4584 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2072,Z5504,Z2072,Z2072⟩,⟨(R u53 Z2808 53),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3859,(R (R Z7822 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1394,Z5090,Z1394,Z1394⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R (R Z5714 u42 42) u103 103) u106 106),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u57 Z2948 57),Z6833,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z864,(R Z4220 u87 87),Z864,Z864⟩,⟨(R u1 Z1663 1),(R Z5229 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5824,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3175,Z7093,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3498,(R Z7471 u80 80),(R u4 Z158 4)⟩,⟨Z1099,(R (R Z4476 u42 42) u106 106),Z1099,Z1099⟩,⟨Z1935,Z5407,Z1935,Z1935⟩,⟨(R u53 Z2724 53),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3718,(R (R Z7666 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1302,Z4644,Z1302,Z1302⟩,⟨(R Z2131 u106 106),(R (R Z5543 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2880 u64 64),Z6661,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3882,(R (R Z7847 u64 64) u128 128),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u96 Z1427 96),Z5130,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2325,(R Z5744 u103 103),Z2325,Z2325⟩,⟨(R u57 Z3010 57),Z6904,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z911,(R Z4270 u103 103),Z911,Z911⟩,⟨(R Z1738 u42 42),(R (R (R Z5268 u42 42) u87 87) u106 106),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2606,Z5954,Z2606,Z2606⟩,⟨(R Z3235 u64 64),Z7163,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3355,Z7259,(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z4310,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,(R Z5305 u87 87),Z1805,Z1805⟩,⟨Z2661,Z6054,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z181 1),Z3568,(R Z7512 u94 94),(R u1 Z181 1)⟩,⟨Z1143,(R Z4546 u103 103),Z1143,Z1143⟩,⟨Z1971,Z5450,Z1971,Z1971⟩,⟨(R u117 Z2748 117),Z6442,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z440,Z3780,(R Z7742 u94 94),Z440⟩,⟨Z1341,Z4714,Z1341,Z1341⟩,⟨Z2224,Z5584,Z2224,Z2224⟩,⟨(R u57 Z2917 57),(R Z6716 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R Z4146 u103 103),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1499,Z5157,Z1499,Z1499⟩,⟨(R u48 Z2404 48),(R (R Z5774 u42 42) u106 106),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3072,Z6965,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,(R (R Z7352 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z4356,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z5334,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2683,Z6190,Z2683,Z2683⟩⟩,⟨⟨(R Z250 u14 14),Z3598,(R (R Z7560 u64 64) u128 128),(R Z250 u14 14)⟩,⟨(R Z1203 u32 32),(R (R Z4570 u42 42) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2030,Z5473,Z2030,Z2030⟩,⟨(R u117 Z2780 117),Z6514,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3826,Z7788,(R u79 Z532 79)⟩,⟨Z1378,Z5073,Z1378,Z1378⟩,⟨(R u48 Z2249 48),(R (R Z5670 u42 42) u106 106),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u121 Z2936 121),Z6798,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z757 79),Z4186,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u96 Z1586 96),(R (R (R Z5198 u42 42) u87 87) u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u48 Z2459 48),Z5792,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R Z3103 u128 128),(R (R Z7033 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3470,(R (R (R Z7433 u64 64) u80 80) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,Z4404,Z1076,Z1076⟩,⟨(R u53 Z1888 53),(R (R Z5381 u42 42) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2707,(R Z6306 u80 80),Z2707,Z2707⟩⟩,⟨⟨(R u4 Z340 4),Z3651,(R (R Z7622 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),(R (R Z4588 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z5521 u103 103),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u53 Z2818 53),Z6606,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3863,(R (R Z7831 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1404,Z5100,Z1404,Z1404⟩,⟨Z2299,(R Z5719 u103 103),Z2299,Z2299⟩,⟨(R u57 Z2955 57),Z6850,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z882,(R Z4236 u87 87),Z882,Z882⟩,⟨(R u65 Z1689 65),(R (R (R Z5248 u42 42) u87 87) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5836,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3181 u64 64),Z7112,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3527,(R Z7483 u80 80),(R u68 Z162 68)⟩,⟨Z1105,Z4496,Z1105,Z1105⟩,⟨Z1945,Z5412,Z1945,Z1945⟩,⟨(R u53 Z2728 53),(R Z6362 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3726,Z7683,(R u1 Z392 1)⟩,⟨Z1311,Z4678,Z1311,Z1311⟩,⟨Z2198,(R (R Z5548 u42 42) u106 106),Z2198,Z2198⟩,⟨(R Z2885 u64 64),(R (R Z6670 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z3886,(R (R Z7852 u64 64) u128 128),(R u78 Z633 78)⟩,⟨(R u96 Z1433 96),Z5136,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2345,(R Z5750 u103 103),Z2345,Z2345⟩,⟨(R u57 Z3014 57),(R Z6917 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z916,(R (R Z4275 u42 42) u106 106),Z916,Z916⟩,⟨(R Z1760 u106 106),(R (R (R Z5273 u42 42) u87 87) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2610,(R Z5970 u80 80),Z2610,Z2610⟩,⟨(R Z3260 u128 128),(R (R Z7172 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,(R (R Z7277 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z4328 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1816 u103 103),(R Z5312 u87 87),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2666,Z6102,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z193 1),Z3579,(R Z7523 u94 94),(R u1 Z193 1)⟩,⟨Z1151,(R (R Z4554 u42 42) u106 106),Z1151,Z1151⟩,⟨Z1975,(R Z5456 u103 103),Z1975,Z1975⟩,⟨(R u117 Z2752 117),(R Z6454 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3787,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u78 Z472 78)⟩,⟨Z1349,Z4724,Z1349,Z1349⟩,⟨Z2233,(R Z5654 u103 103),Z2233,Z2233⟩,⟨(R u57 Z2921 57),Z6736,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4152 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1518,Z5168,Z1518,Z1518⟩,⟨Z2412,(R (R Z5778 u42 42) u106 106),Z2412,Z2412⟩,⟨(R Z3077 u64 64),(R (R Z6991 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3420,(R (R Z7387 u64 64) u128 128),Z35⟩,⟨Z1023,Z4363,Z1023,Z1023⟩,⟨(R u68 Z1854 68),(R (R Z5353 u42 42) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2692,(R (R Z6230 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R u78 Z268 78),Z3620,(R (R Z7566 u64 64) u128 128),(R u78 Z268 78)⟩,⟨Z1221,(R (R Z4575 u42 42) u106 106),Z1221,Z1221⟩,⟨(R u48 Z2038 48),Z5482,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 Z2784 117),(R (R Z6531 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3830,(R (R Z7796 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1386,(R (R Z5078 u42 42) u106 106),Z1386,Z1386⟩,⟨(R Z2266 u42 42),Z5696,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2940 121),Z6809,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4196 u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u79 Z1598 79),(R Z5207 u87 87),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u48 Z2467 48),Z5807,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7047,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3479,(R (R Z7450 u80 80) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1084,Z4412,Z1084,Z1084⟩,⟨(R u117 Z1907 117),Z5388,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2714,(R Z6326 u80 80),Z2714,Z2714⟩⟩,⟨⟨(R u4 Z347 4),Z3682,(R (R Z7632 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u121 Z1276 121),Z4612,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z5531,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2822 53),Z6634,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z595 u80 80),Z3874,Z7837,(R Z595 u80 80)⟩,⟨Z1418,(R (R Z5105 u42 42) u106 106),Z1418,Z1418⟩,⟨Z2313,(R Z5723 u103 103),Z2313,Z2313⟩,⟨(R u121 Z2977 121),Z6874,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z890,(R Z4244 u87 87),Z890,Z890⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5258 u42 42) u87 87) u103 103) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2573,Z5859,Z2573,Z2573⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7135 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3536,(R (R (R Z7487 u64 64) u80 80) u128 128),(R u68 Z166 68)⟩,⟨(R Z1123 u94 94),Z4510,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1950,Z5417,Z1950,Z1950⟩,⟨(R u53 Z2735 53),Z6379,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3738,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u1 Z401 1)⟩,⟨Z1317,Z4686,Z1317,Z1317⟩,⟨Z2210,Z5553,Z2210,Z2210⟩,⟨Z2897,Z6682,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z638 79),Z3950,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1444,(R Z5142 u103 103),Z1444,Z1444⟩,⟨(R u48 Z2350 48),(R (R Z5755 u42 42) u106 106),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u121 Z3028 121),(R Z6935 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z935,Z4284,Z935,Z935⟩,⟨(R Z1764 u106 106),(R Z5277 u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2620,Z5986,Z2620,Z2620⟩,⟨Z3319,(R Z7197 u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R (R Z7289 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),Z4336,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z5318,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2672,(R Z6130 u94 94),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z208 65),Z3585,Z7533,(R u65 Z208 65)⟩,⟨Z1155,(R (R Z4558 u42 42) u106 106),Z1155,Z1155⟩,⟨Z1984,(R Z5462 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2756 53),Z6484,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z509,Z3795,(R (R (R Z7762 u64 64) u94 94) u128 128),Z509⟩,⟨Z1365,(R Z5057 u87 87),Z1365,Z1365⟩,⟨Z2237,(R Z5661 u103 103),Z2237,Z2237⟩,⟨(R u57 Z2928 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4168,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1564,Z5184,Z1564,Z1564⟩,⟨Z2439,(R (R Z5782 u42 42) u106 106),Z2439,Z2439⟩,⟨Z3092,(R (R Z7008 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3427,(R Z7405 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4380 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1862 68),(R Z5372 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2698,Z6270,Z2698,Z2698⟩⟩,⟨⟨Z281,Z3633,(R Z7589 u94 94),Z281⟩,⟨(R u96 Z1226 96),(R (R Z4580 u42 42) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u48 Z2047 48),Z5486,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u117 Z2788 117),(R Z6550 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3837,(R (R Z7811 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1390,Z5084,Z1390,Z1390⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R (R Z5709 u42 42) u103 103) u106 106),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u121 Z2944 121),Z6823,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4210 u87 87) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z5219 u87 87),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R u48 Z2477 48) u64 64),Z5814,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7076 u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3489,(R Z7463 u80 80),(R u4 Z153 4)⟩,⟨Z1091,(R Z4470 u103 103),Z1091,Z1091⟩,⟨Z1928,Z5403,Z1928,Z1928⟩,⟨Z2718,(R Z6340 u80 80),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z361 68),Z3689,(R Z7650 u94 94),(R u68 Z361 68)⟩,⟨Z1282,Z4632,Z1282,Z1282⟩,⟨(R u121 Z2123 121),(R Z5538 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2857 u87 87) u103 103),(R (R Z6650 u64 64) u128 128),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3878,(R (R Z7842 u64 64) u128 128),(R (R Z620 u14 14) u15 15)⟩,⟨Z1423,Z5112,Z1423,Z1423⟩,⟨Z2320,(R Z5730 u103 103),Z2320,Z2320⟩,⟨(R u57 Z3000 57),(R (R Z6883 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z899,(R Z4252 u87 87),Z899,Z899⟩,⟨Z1724,(R (R Z5264 u87 87) u103 103),Z1724,Z1724⟩,⟨Z2585,Z5866,Z2585,Z2585⟩,⟨Z3211,Z7149,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3543,Z7494,(R u68 Z170 68)⟩,⟨(R Z1127 u94 94),(R Z4520 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1959,Z5423,Z1959,Z1959⟩,⟨(R u117 Z2739 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3758,(R (R Z7722 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1330,Z4694,Z1330,Z1330⟩,⟨Z2214,Z5560,Z2214,Z2214⟩,⟨(R Z2906 u128 128),Z6690,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4122 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1470,(R (R Z5148 u42 42) u106 106),Z1470,Z1470⟩,⟨Z2382,(R (R Z5759 u42 42) u106 106),Z2382,Z2382⟩,⟨(R u121 Z3038 121),(R Z6940 u80 80),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z942,Z4294,Z942,Z942⟩,⟨Z1773,(R Z5283 u87 87),Z1773,Z1773⟩,⟨Z2635,Z6006,Z2635,Z2635⟩,⟨Z3331,(R (R Z7214 u64 64) u128 128),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3351,Z7245,(R u1 Z11 1)⟩,⟨(R Z968 u87 87),Z4305,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1790,(R Z5299 u87 87),Z1790,Z1790⟩,⟨Z2658,(R (R Z6026 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨Z175,Z3550,Z7506,Z175⟩,⟨Z1135,(R Z4540 u103 103),Z1135,Z1135⟩,⟨Z1968,(R (R Z5444 u42 42) u106 106),Z1968,Z1968⟩,⟨(R u117 Z2744 117),Z6422,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3775,(R Z7733 u94 94),(R u65 Z430 65)⟩,⟨Z1338,Z4704,Z1338,Z1338⟩,⟨Z2220,Z5576,Z2220,Z2220⟩,⟨(R Z2911 u128 128),(R (R Z6708 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4141,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1496 u94 94),(R (R Z5154 u42 42) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2401,(R (R Z5765 u42 42) u106 106),Z2401,Z2401⟩,⟨Z3066,Z6957,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3388,(R (R Z7319 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),Z4350,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),(R (R Z5330 u42 42) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2679,(R (R Z6166 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z228,Z3594,(R (R Z7551 u64 64) u128 128),Z228⟩,⟨Z1192,(R (R Z4567 u42 42) u106 106),Z1192,Z1192⟩,⟨Z2000,(R (R Z5470 u42 42) u106 106),Z2000,Z2000⟩,⟨(R u53 Z2761 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u79 Z525 79),Z3808,(R (R Z7775 u64 64) u128 128),(R u79 Z525 79)⟩,⟨Z1373,(R Z5070 u87 87),Z1373,Z1373⟩,⟨Z2242,(R (R Z5667 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u121 Z2933 121),(R Z6790 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4180,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5192,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u48 Z2455 48),(R (R Z5787 u42 42) u106 106),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨(R Z3100 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3445,(R Z7420 u80 80),Z88⟩,⟨(R u117 Z1067 117),Z4398,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),(R (R Z5378 u42 42) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2704,(R Z6294 u80 80),Z2704,Z2704⟩⟩,⟨⟨Z334,Z3644,(R (R Z7604 u64 64) u128 128),Z334⟩,⟨(R u57 Z1242 57),(R (R Z4585 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2077 u103 103) u112 112),Z5506,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u53 Z2809 53),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3860,(R (R Z7826 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1396,(R Z5091 u103 103),Z1396,Z1396⟩,⟨Z2295,(R (R (R Z5715 u42 42) u103 103) u106 106),Z2295,Z2295⟩,⟨(R u57 Z2950 57),(R (R Z6838 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z873,(R Z4224 u87 87),Z873,Z873⟩,⟨(R u1 Z1668 1),(R Z5232 u87 87),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5826,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3178,(R (R Z7094 u64 64) u128 128),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3501,(R (R (R Z7473 u64 64) u80 80) u128 128),(R u68 Z159 68)⟩,⟨Z1100,Z4490,Z1100,Z1100⟩,⟨Z1937,Z5408,Z1937,Z1937⟩,⟨(R u53 Z2725 53),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3719,(R (R Z7672 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1305,Z4648,Z1305,Z1305⟩,⟨Z2189,(R (R Z5545 u42 42) u106 106),Z2189,Z2189⟩,⟨(R Z2881 u64 64),Z6662,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3883,(R (R Z7848 u64 64) u128 128),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1430,Z5132,Z1430,Z1430⟩,⟨Z2334,(R Z5746 u103 103),Z2334,Z2334⟩,⟨(R u57 Z3011 57),Z6910,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z913,(R Z4272 u103 103),Z913,Z913⟩,⟨Z1739,(R (R (R Z5269 u42 42) u87 87) u106 106),Z1739,Z1739⟩,⟨Z2607,Z5958,Z2607,Z2607⟩,⟨Z3237,(R (R Z7166 u64 64) u128 128),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3357,(R (R Z7264 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z4314,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1813 u103 103),(R Z5308 u87 87),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2662,Z6077,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z182 1),Z3574,Z7514,(R u1 Z182 1)⟩,⟨Z1146,(R Z4548 u103 103),Z1146,Z1146⟩,⟨Z1972,Z5451,Z1972,Z1972⟩,⟨(R u117 Z2749 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3783,(R Z7745 u94 94),(R (R Z462 u14 14) u42 42)⟩,⟨Z1344,Z4718,Z1344,Z1344⟩,⟨Z2225,Z5585,Z2225,Z2225⟩,⟨(R u57 Z2918 57),Z6725,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4148 u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1505,Z5163,Z1505,Z1505⟩,⟨(R u48 Z2406 48),(R (R Z5775 u42 42) u106 106),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R Z3073 u64 64),(R (R Z6970 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),Z4358,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),Z5338,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2684,Z6206,Z2684,Z2684⟩⟩,⟨⟨(R Z254 u14 14),Z3601,Z7562,(R Z254 u14 14)⟩,⟨(R Z1207 u32 32),(R (R Z4572 u42 42) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2031,Z5476,Z2031,Z2031⟩,⟨(R u117 Z2781 117),Z6526,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z538 79),Z3827,(R (R Z7790 u64 64) u128 128),(R u79 Z538 79)⟩,⟨Z1381,Z5074,Z1381,Z1381⟩,⟨Z2250,(R (R Z5671 u42 42) u106 106),Z2250,Z2250⟩,⟨(R u121 Z2937 121),Z6800,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4190 u87 87),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5202 u87 87),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u48 Z2461 48),Z5793,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R Z3104 u128 128),(R (R Z7035 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3471,(R Z7439 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1077,Z4406,Z1077,Z1077⟩,⟨(R u53 Z1891 53),Z5382,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2709,(R (R Z6310 u80 80) u94 94),Z2709,Z2709⟩⟩,⟨⟨(R u4 Z341 4),Z3671,(R (R Z7626 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z4592,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R Z5522 u42 42) u106 106),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u53 Z2819 53),Z6622,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3866,(R (R Z7832 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R Z1415 u32 32),Z5101,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2302,(R Z5720 u103 103),Z2302,Z2302⟩,⟨(R u121 Z2973 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z885,(R Z4238 u87 87),Z885,Z885⟩,⟨(R u65 Z1694 65),(R Z5252 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5837,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3182 u64 64),(R (R Z7117 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3530,(R Z7484 u80 80),(R u68 Z163 68)⟩,⟨Z1114,Z4500,Z1114,Z1114⟩,⟨Z1947,Z5413,Z1947,Z1947⟩,⟨(R u53 Z2729 53),(R Z6364 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3733,(R (R Z7684 u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1312,Z4680,Z1312,Z1312⟩,⟨Z2204,(R (R Z5549 u42 42) u106 106),Z2204,Z2204⟩,⟨Z2891,(R (R Z6672 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z634 78),Z3902,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1436,(R (R (R Z5138 u42 42) u103 103) u106 106),Z1436,Z1436⟩,⟨Z2346,(R Z5751 u103 103),Z2346,Z2346⟩,⟨(R u57 Z3015 57),(R (R Z6931 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z917,(R (R Z4276 u42 42) u106 106),Z917,Z917⟩,⟨Z1761,(R (R (R Z5274 u42 42) u87 87) u106 106),Z1761,Z1761⟩,⟨Z2611,Z5974,Z2611,Z2611⟩,⟨(R Z3261 u128 128),(R (R Z7187 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R (R Z7282 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R Z4330 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1817 u103 103),Z5313,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2667,(R Z6110 u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),Z3581,(R Z7527 u94 94),(R u65 Z202 65)⟩,⟨Z1152,(R (R Z4555 u42 42) u106 106),Z1152,Z1152⟩,⟨Z1976,(R Z5458 u103 103),Z1976,Z1976⟩,⟨Z2753,(R Z6456 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z478 78),Z3789,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u78 Z478 78)⟩,⟨Z1358,Z4726,Z1358,Z1358⟩,⟨Z2234,(R Z5655 u103 103),Z2234,Z2234⟩,⟨(R u57 Z2922 57),Z6742,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4154,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5170,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2413,(R (R Z5779 u42 42) u106 106),Z2413,Z2413⟩,⟨Z3086,(R Z6995 u94 94),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3422,(R (R Z7391 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),Z4364,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),(R (R (R Z5363 u42 42) u103 103) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2693,(R (R Z6232 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u78 Z269 78),Z3621,(R (R Z7577 u64 64) u128 128),(R u78 Z269 78)⟩,⟨(R u96 Z1222 96),(R (R Z4576 u42 42) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u48 Z2039 48),Z5483,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u117 Z2785 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3832,(R (R Z7802 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1387,Z5079,Z1387,Z1387⟩,⟨Z2276,Z5703,Z2276,Z2276⟩,⟨(R u121 Z2941 121),Z6812,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z833,(R Z4198 u87 87),Z833,Z833⟩,⟨(R u96 Z1637 96),(R Z5210 u87 87),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u48 Z2469 48),Z5809,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7048,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3483,(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z4414,Z1087,Z1087⟩,⟨(R u117 Z1914 117),Z5389,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2715,(R Z6330 u80 80),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z351 4),Z3683,(R Z7633 u94 94),(R u4 Z351 4)⟩,⟨(R u121 Z1277 121),Z4616,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2100 57),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2833 117),Z6638,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z599,Z3875,Z7838,Z599⟩,⟨(R Z1419 u32 32),Z5106,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2316,(R Z5724 u103 103),Z2316,Z2316⟩,⟨(R u121 Z2979 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z892,(R Z4246 u87 87),Z892,Z892⟩,⟨Z1706,(R (R Z5260 u87 87) u103 103),Z1706,Z1706⟩,⟨Z2576,Z5861,Z2576,Z2576⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R (R Z7136 u64 64) u94 94) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3538,(R (R (R Z7488 u64 64) u80 80) u128 128),(R u68 Z167 68)⟩,⟨(R Z1124 u94 94),(R (R (R Z4513 u42 42) u103 103) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1952,Z5419,Z1952,Z1952⟩,⟨(R u53 Z2736 53),Z6382,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3739,(R (R Z7704 u64 64) u128 128),(R u1 Z405 1)⟩,⟨Z1322,Z4688,Z1322,Z1322⟩,⟨Z2211,Z5555,Z2211,Z2211⟩,⟨Z2898,(R (R Z6685 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u79 Z639 79),Z3958,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1447,(R Z5143 u103 103),Z1447,Z1447⟩,⟨(R u48 Z2351 48),(R (R Z5756 u42 42) u106 106),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u121 Z3029 121),(R (R Z6936 u80 80) u94 94),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z938,Z4290,Z938,Z938⟩,⟨Z1765,(R Z5279 u87 87),Z1765,Z1765⟩,⟨Z2621,(R Z5990 u94 94),Z2621,Z2621⟩,⟨Z3321,(R (R (R Z7201 u64 64) u80 80) u128 128),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,(R (R Z7291 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z4338,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),Z5322,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2674,Z6145,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z212 65),Z3586,(R (R Z7538 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1182,(R (R Z4559 u42 42) u106 106),Z1182,Z1182⟩,⟨Z1986,(R (R Z5464 u42 42) u106 106),Z1986,Z1986⟩,⟨(R u53 Z2757 53),Z6486,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3799,(R (R (R Z7765 u64 64) u94 94) u128 128),(R Z514 u15 15)⟩,⟨Z1367,(R Z5058 u87 87),Z1367,Z1367⟩,⟨Z2238,(R Z5662 u103 103),Z2238,Z2238⟩,⟨(R u57 Z2929 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z750 79),Z4170,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1566,Z5185,Z1566,Z1566⟩,⟨(R u79 Z2440 79),(R (R Z5783 u42 42) u106 106),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3093,(R (R Z7015 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3428,(R Z7407 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4382 u42 42) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1863 68),(R (R Z5373 u42 42) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2699,Z6274,Z2699,Z2699⟩⟩,⟨⟨Z291,Z3635,(R Z7592 u94 94),Z291⟩,⟨(R u96 Z1228 96),(R (R Z4581 u42 42) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u48 Z2050 48),Z5500,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u117 Z2789 117),(R Z6554 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3839,(R (R Z7814 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1391,Z5086,Z1391,Z1391⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R (R Z5711 u42 42) u103 103) u106 106),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u121 Z2945 121),Z6827,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4212 u87 87) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5220 u87 87),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R (R u48 Z2478 48) u64 64),Z5815,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7077 u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3491,(R Z7464 u80 80),(R u4 Z154 4)⟩,⟨Z1093,(R (R Z4473 u42 42) u106 106),Z1093,Z1093⟩,⟨Z1929,Z5404,Z1929,Z1929⟩,⟨(R u53 Z2721 53),(R Z6341 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3690,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u68 Z366 68)⟩,⟨Z1288,Z4636,Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R Z5539 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,(R (R Z6652 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3879,Z7843,(R (R Z621 u14 14) u15 15)⟩,⟨Z1424,Z5113,Z1424,Z1424⟩,⟨Z2321,(R Z5731 u103 103),Z2321,Z2321⟩,⟨(R u57 Z3001 57),Z6895,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z901,Z4254,Z901,Z901⟩,⟨(R Z1734 u42 42),(R (R Z5265 u87 87) u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2599,Z5867,Z2599,Z2599⟩,⟨(R Z3232 u64 64),(R (R Z7151 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3545,Z7495,(R u68 Z171 68)⟩,⟨(R Z1128 u94 94),(R Z4524 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1961,Z5428,Z1961,Z1961⟩,⟨(R u117 Z2740 117),Z6406,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3759,(R (R Z7726 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1334,Z4696,Z1334,Z1334⟩,⟨Z2215,Z5562,Z2215,Z2215⟩,⟨(R Z2907 u128 128),Z6694,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4124 u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1471,(R (R Z5149 u42 42) u106 106),Z1471,Z1471⟩,⟨(R u78 Z2383 78),(R (R Z5760 u42 42) u106 106),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 Z3039 121),(R Z6943 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z958,Z4296,Z958,Z958⟩,⟨Z1782,(R Z5286 u87 87),Z1782,Z1782⟩,⟨Z2639,Z6010,Z2639,Z2639⟩,⟨Z3335,Z7221,Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38337 ok38337)
