import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s40651 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3293463) (lf 8117396136133673811988) (lf 155659)) (node (lf 12953329809) (lf 1026932871938015239) (lf 12953329809) (lf 12953329809)) (node (lf 106115288670369) (lf 9371864829330008408128) (lf 106115288670369) (lf 106115288670369)) (node (lf 1144036915261587614) (lf 1022439171941974048) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 1812045835) (lf 3211591) (lf 999889283538255898) (lf 1812045835)) (node (lf 33538124849165) (lf 1135043454465704056) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107521091) (lf 15301640276) (lf 6107521091) (lf 6107521091)) (node (lf 909355) (lf 1130517868027969592) (lf 909355) (lf 909355))) (node (node (lf 14161207443) (lf 3506547) (lf 6936804530807277813808) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 1144016568389681196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8781650092016033906830) (lf 1022431474018287628) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811059) (lf 1130524467245318232) (lf 811059) (lf 811059))) (node (node (lf 14832377997) (lf 112159112134702) (lf 14832377997) (lf 14832377997)) (node (lf 35738221977645) (lf 105565196386356) (lf 35738221977645) (lf 35738221977645)) (node (lf 103972048106303450790821912) (lf 1022405086409916438) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389566525) (lf 990869989521309710) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1335435) (lf 3178789) (lf 891795194289274902) (lf 1335435)) (node (lf 125906229436579) (lf 688133) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 117660629778496) (lf 1613893) (lf 1613893)) (node (lf 134706081112293) (lf 1022435873675477028) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 9887797121270329483268) (lf 3375445) (lf 999920069864292378) (lf 9887797121270329483268)) (node (lf 1450033) (lf 1144001175226794014) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 9372081014206750490710) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 1022431477239513148) (lf 2056395) (lf 2056395))) (node (node (lf 84023517438318590189256710) (lf 3383707) (lf 7231970454783723536440) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 15301640236) (lf 1515577) (lf 1515577)) (node (lf 6107619411) (lf 1022407284896333838) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 7969633027961332547596) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165851) (lf 918833288956182580) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738356244527) (lf 9371927873127721943092) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608357357895706) (lf 1130522263792844822) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140203773386943) (lf 8191093037137563779086) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 188423) (lf 3440943) (lf 8191102048734865047574) (lf 188423)) (node (lf 2751782949) (lf 14630838362) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 113263388508236) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1130517866820010022) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 927828394254614662) (lf 3490139) (lf 8117423164328507850784) (lf 927828394254614662)) (node (lf 12550840499) (lf 112160789856286) (lf 12550840499) (lf 12550840499)) (node (lf 8707854109071898132676) (lf 139654620758136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1022435875420307518) (lf 1957999) (lf 1957999))) (node (node (lf 1677910037) (lf 981871589245796382) (lf 8191237177614407335996) (lf 1677910037)) (node (lf 16711622809) (lf 1144016568389681198) (lf 16711622809) (lf 16711622809)) (node (lf 102762974726246480931749908) (lf 972855591482097678) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147495) (lf 8191237151226128269324) (lf 8121147495) (lf 8121147495))) (node (node (lf 52231030431759) (lf 12483338298) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325087) (lf 8043645209526441345082) (lf 12819325087) (lf 12819325087)) (node (lf 1567320846287716428) (lf 124807857881114) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3326211) (lf 8117414147233648443406) (lf 3326211) (lf 3326211)))) (node (node (node (lf 598041) (lf 3326265) (lf 8191246163922941165590) (lf 598041)) (node (lf 15637749925) (lf 16912523388) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489704943750) (lf 9298122896727891165262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835916005) (lf 1022431476434206768) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10805715085) (lf 3228009) (lf 7010609514903689986084) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 139648580960286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609573945547) (lf 1022405085738827788) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906709713) (lf 1130517868967493702) (lf 15906709713) (lf 15906709713))) (node (node (lf 14563877013) (lf 8926167084) (lf 7674737355146901635140) (lf 14563877013)) (node (lf 94905178124557991190806554) (lf 16643981358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610110881943) (lf 1022420479438716948) (lf 122610110881943) (lf 122610110881943)) (node (lf 136904835801273) (lf 7010438366023221690382) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 999903581619609750) (lf 12886007872) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362575929) (lf 125356808634426) (lf 4362575929) (lf 4362575929)) (node (lf 69825364353055) (lf 1130504672277626912) (lf 69825364353055) (lf 69825364353055)) (node (lf 3162383) (lf 675621309711040532) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548883) (lf 3244315) (lf 8191237155624174780436) (lf 548883)) (node (lf 87650737709102135901454371) (lf 1144026464464650316) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 869299194305052832) (lf 113262583201856) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 843875) (lf 1022413883442593828) (lf 843875) (lf 843875))) (node (node (lf 5033287691) (lf 3342663) (lf 846777889042399258) (lf 5033287691)) (node (lf 90673421238059478307651596) (lf 810734797835304990) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 17046683732) (lf 14698520779) (lf 14698520779)) (node (lf 109412288176133264657432618) (lf 1022439173552586808) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 46732801155093) (lf 3424633) (lf 7674692308155511570480) (lf 46732801155093)) (node (lf 12819308711) (lf 1135012667535654956) (lf 12819308711) (lf 12819308711)) (node (lf 12396576851988690042896) (lf 1130522263121756172) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007267) (lf 999920070199853148) (lf 2007267) (lf 2007267))) (node (node (lf 14832607381) (lf 9060384814) (lf 14832607381) (lf 14832607381)) (node (lf 106115557187765) (lf 112162266251316) (lf 106115557187765) (lf 106115557187765)) (node (lf 16644776150) (lf 1022408384944848918) (lf 16644776150) (lf 16644776150)) (node (lf 114852565098911132447113276) (lf 6936696425724523053070) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597603) (lf 3162407) (lf 6125039690877872898070) (lf 1597603)) (node (lf 8412526037914533249156) (lf 125353251864660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042054213) (lf 9371927879724791709760) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 1044959919126413348) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1171471) (lf 3424599) (lf 7969741125347505913888) (lf 1171471)) (node (lf 35737416605737) (lf 9297969747952281223198) (lf 35737416605737) (lf 35737416605737)) (node (lf 100344827939109294114947084) (lf 138553095848026) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501029) (lf 1130522266342981692) (lf 8389501029) (lf 8389501029))) (node (node (lf 87421443301523) (lf 3506559) (lf 7231979461982978293816) (lf 87421443301523)) (node (lf 66524279119897) (lf 17046683692) (lf 66524279119897) (lf 66524279119897)) (node (lf 14430134419) (lf 1022418280012775438) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 8191029985643268849676) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636831121423) (lf 981883683739484212) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823350956079) (lf 138550545711156) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610379350219) (lf 1130525562327777302) (lf 122610379350219) (lf 122610379350219)) (node (lf 1148555359906676926) (lf 7305703364793423233038) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1237127) (lf 3211569) (lf 6936804516513626652694) (lf 1237127)) (node (lf 3288670245) (lf 1135026961925505114) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 119860458373196) (lf 56630687948871) (lf 56630687948871)) (node (lf 1044962122311188646) (lf 1130525563401519142) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 3288473615) (lf 3342687) (lf 7969876233336327274528) (lf 3288473615)) (node (lf 1466531) (lf 9298086841542593069086) (lf 1466531) (lf 1466531)) (node (lf 8707854107422429315212) (lf 9371981942711529554020) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 1022425980218163268) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797333) (lf 1144001175697211422) (lf 8117540273311982485564) (lf 2214797333)) (node (lf 136901614280857) (lf 1035933474257109038) (lf 136901614280857) (lf 136901614280857)) (node (lf 65427317923927) (lf 1130524462279262222) (lf 65427317923927) (lf 65427317923927)) (node (lf 7986798679) (lf 666610811921399822) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521357582479) (lf 1135009369605242938) (lf 88521357582479) (lf 88521357582479)) (node (lf 1144019871287689374) (lf 9371810782835944980538) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 16980353229) (lf 124809065988122) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 8191210130727875624974) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187975) (lf 3473723) (lf 8191345243114743496726) (lf 1187975)) (node (lf 1400875) (lf 17046741118) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 126457662455886) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 1022439173015715888) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14027071633) (lf 3359083) (lf 8191201135623248773156) (lf 14027071633)) (node (lf 99517816152213) (lf 102258474074156) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609573945487) (lf 1022413881831981068) (lf 122609573945487) (lf 122609573945487)) (node (lf 130857723298000) (lf 1130524466037358662) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 32437673615371) (lf 1089580) (lf 8191291225207982391364) (lf 32437673615371)) (node (lf 9224227824150620029098) (lf 1144039658134208558) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 118211661586583) (lf 1130511268542185492) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121530463204868280) (lf 8117243010447808053262) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1318945) (lf 1116998269630611520) (lf 1318945) (lf 1318945)) (node (lf 35737953509409) (lf 139650460008506) (lf 35737953509409) (lf 35737953509409)) (node (lf 122610245099679) (lf 1022421579755667488) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293455) (lf 720657306387431444) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 8191291198819703324692) (lf 1204357)) (node (lf 11476983971) (lf 963883579015348302) (lf 11476983971) (lf 11476983971)) (node (lf 97322144410151951708749891) (lf 981890277923520576) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892579) (lf 1130506871569350692) (lf 1892579) (lf 1892579))) (node (node (lf 11476787339) (lf 3457359) (lf 990895278289027098) (lf 11476787339)) (node (lf 34637904994343) (lf 1134993975837818910) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 9298140915524447191126) (lf 13893197963) (lf 13893197963)) (node (lf 1941707) (lf 1022421581634715708) (lf 1941707) (lf 1941707))) (node (node (lf 10268876947) (lf 3375485) (lf 8560136023695180660784) (lf 10268876947)) (node (lf 12819259543) (lf 1144026463994478636) (lf 12819259543) (lf 12819259543)) (node (lf 14027448525) (lf 1044959917515800588) (lf 14027448525) (lf 14027448525)) (node (lf 2056403) (lf 1044959923018727518) (lf 2056403) (lf 2056403))) (node (node (lf 120958896832660) (lf 136348502523950) (lf 120958896832660) (lf 120958896832660)) (node (lf 139100906021045) (lf 9371873829932193398836) (lf 139100906021045) (lf 139100906021045)) (node (lf 16644776088) (lf 1022420479572934678) (lf 16644776088) (lf 16644776088)) (node (lf 1139548161054703804) (lf 7674566188674247294990) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 172037) (lf 3309863) (lf 7010483406417541988374) (lf 172037)) (node (lf 10846892702916925472774) (lf 139646903238740) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97926681115941660810297348) (lf 138551351017536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003056068993060733092) (lf 1130504672680280102) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81605370723245044590043142) (lf 3211609) (lf 6936804522011184791584) (lf 81605370723245044590043142)) (node (lf 12953460905) (lf 9371783745845017919518) (lf 12953460905) (lf 12953460905)) (node (lf 114912724082829) (lf 126459138850916) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 1022439173821022268) (lf 8389500973) (lf 8389500973))) (node (node (lf 118208171548823) (lf 3277185) (lf 8191291218610912624696) (lf 118208171548823)) (node (lf 94300641436780481642561560) (lf 1144050653250650156) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 51132995625029) (lf 1130506870092955662) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852433461) (lf 7010501415318493364236) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636696870935) (lf 12080701492) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216705567) (lf 9371972909123995729972) (lf 69823216705567) (lf 69823216705567)) (node (lf 1126021967399051466) (lf 124805575901210) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 8389599297) (lf 6936804512115580141582) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 204807) (lf 3375413) (lf 8191201127926667378710) (lf 204807)) (node (lf 7046832169) (lf 15301927012) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821735768226848774) (lf 138552156323916) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 846773493613166640) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957261) (lf 3457381) (lf 8191291205416773091360) (lf 5435957261)) (node (lf 1482805) (lf 1134993975838146590) (lf 1482805) (lf 1482805)) (node (lf 52232238784583) (lf 9372081023002843512934) (lf 52232238784583) (lf 52232238784583)) (node (lf 2089199) (lf 972885278296047684) (lf 2089199) (lf 2089199))) (node (node (lf 5972959257) (lf 102263507337260) (lf 8560289152679581302844) (lf 5972959257)) (node (lf 1531963) (lf 13690830894) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 1022399588717477908) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121032793) (lf 7969660050658608447502) (lf 8121032793) (lf 8121032793))) (node (node (lf 122606352326799) (lf 927847085414924352) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738356228145) (lf 113262180548666) (lf 35738356228145) (lf 35738356228145)) (node (lf 69825364451415) (lf 138003608223770) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 8117450176030667472910) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253509) (lf 3547567) (lf 846764694902669338) (lf 1253509)) (node (lf 3959808043) (lf 1035953267681312868) (lf 3959808043) (lf 3959808043)) (node (lf 5973352521) (lf 8486529207877977800782) (lf 5973352521) (lf 5973352521)) (node (lf 1117020816129425576) (lf 1022420481854636088) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1543675923) (lf 3506539) (lf 8191246171619522560036) (lf 1543675923)) (node (lf 134702591025317) (lf 864790088797028396) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609439662223) (lf 846753702403866636) (lf 122609439662223) (lf 122609439662223)) (node (lf 130857454665904) (lf 1022435876628267088) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10404224882845061103626) (lf 125351036813319) (lf 8191327260602071187536) (lf 10404224882845061103626)) (node (lf 1126004372998078634) (lf 837768492375031860) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 972895731106496662) (lf 1130517865612050452) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1040507) (lf 792711602964217870) (lf 1040507) (lf 1040507))) (node (node (lf 1297071879269629976) (lf 1144019867529101376) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 106115691421873) (lf 9298194943326812946490) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202699579599) (lf 1130512368859136032) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227925) (lf 7231844334202947633172) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 828744798566563862) (lf 1204359)) (node (lf 55528894341157) (lf 1135020364855738446) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 1116998268757901376) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1022425978070679588) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42334217707533) (lf 3244369) (lf 972885277557686298) (lf 42334217707533)) (node (lf 34637770711055) (lf 918821190502826014) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132458688581) (lf 138552827412566) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958091) (lf 891816086956720188) (lf 1958091) (lf 1958091))) (node (node (lf 1237015) (lf 3473789) (lf 7674737344151785357360) (lf 1237015)) (node (lf 104465954128022) (lf 688172) (lf 104465954128022) (lf 104465954128022)) (node (lf 114912791199888) (lf 124804099424270) (lf 114912791199888) (lf 114912791199888)) (node (lf 1728691) (lf 6936615359831718608908) (lf 1728691) (lf 1728691))) (node (node (lf 1302559) (lf 139647037456430) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 1135006070466052148) (lf 16980123837) (lf 16980123837)) (node (lf 52232909905995) (lf 1022425977131155478) (lf 52232909905995) (lf 52232909905995)) (node (lf 2089087) (lf 8560009904213916385294) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1220741) (lf 3440941) (lf 8117288050842128351254) (lf 1220741)) (node (lf 15503532199) (lf 1026938371845161046) (lf 15503532199) (lf 15503532199)) (node (lf 1026932878448541828) (lf 9371972915721065496640) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273252903) (lf 1130507971215212582) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 711647915559436422) (lf 3359067) (lf 7010609512704666730528) (lf 711647915559436422)) (node (lf 3959857203) (lf 105563719991326) (lf 3959857203) (lf 3959857203)) (node (lf 121510062301325) (lf 136354877866086) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941709) (lf 1022424880303865918) (lf 1941709) (lf 1941709))) (node (node (lf 14429642899) (lf 810734803271188510) (lf 8117423179721670639676) (lf 14429642899)) (node (lf 12953526441) (lf 1144013269854748718) (lf 12953526441) (lf 12953526441)) (node (lf 51132995510293) (lf 1022425976594284558) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549861) (lf 8191147079233580695564) (lf 16980549861) (lf 16980549861))) (node (node (lf 52231030431771) (lf 918836587491065914) (lf 52231030431771) (lf 52231030431771)) (node (lf 140200686117051) (lf 9372062981116543303732) (lf 140200686117051) (lf 140200686117051)) (node (lf 51133398294605) (lf 124807186710554) (lf 51133398294605) (lf 51133398294605)) (node (lf 3195139) (lf 8191183109130111352846) (lf 3195139) (lf 3195139)))) (node (node (node (lf 204817) (lf 3211577) (lf 7674728322658879438870) (lf 204817)) (node (lf 12416524455) (lf 16644087928) (lf 12416524455) (lf 12416524455)) (node (lf 963883583311200390) (lf 9372062994310682837068) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751456828358694338600) (lf 1022424879364341808) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731956877) (lf 3408231) (lf 8191345248612301635616) (lf 9731956877)) (node (lf 33538661720085) (lf 125354929586206) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232238784527) (lf 1130481581190922252) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718415) (lf 1130524465903140932) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416393367) (lf 105562176487468) (lf 8117504245614475083838) (lf 12416393367)) (node (lf 94905178124558541550665770) (lf 14362001454) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110882003) (lf 1022408384810631188) (lf 122610110882003) (lf 122610110882003)) (node (lf 113643491687329514818043960) (lf 5903633721598635327502) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 122608365592727) (lf 981890280943468608) (lf 122608365592727) (lf 122608365592727)) (node (lf 4362592305) (lf 1116994970223018042) (lf 4362592305) (lf 4362592305)) (node (lf 69825364451359) (lf 1022408385615937568) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195149) (lf 8117540248023215046670) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384601) (lf 3260741) (lf 936836688792256538) (lf 1384601)) (node (lf 24741897609229) (lf 1144039658738401380) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 14362001492) (lf 5302231115) (lf 5302231115)) (node (lf 893003) (lf 1130511270958104632) (lf 893003) (lf 893003))) (node (node (lf 10134659219) (lf 3359091) (lf 8191147093527231856678) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 864793387331960876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191291231262545068174) (lf 1022424876948422668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958515) (lf 1130525566220091472) (lf 958515) (lf 958515))) (node (node (lf 10805747853) (lf 139646903238700) (lf 10805747853) (lf 10805747853)) (node (lf 68723839311931) (lf 9371783757939645825076) (lf 68723839311931) (lf 68723839311931)) (node (lf 66526426882133) (lf 1130525562193559572) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089211) (lf 882783596853805070) (lf 2089211) (lf 2089211))) (node (node (lf 10805829785) (lf 13691297868) (lf 10805829785) (lf 10805829785)) (node (lf 106115691323553) (lf 918839882737614912) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144036915530088654) (lf 1022435873407041568) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3162391) (lf 7010501419716539875348) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 286731) (lf 3326231) (lf 8117414150532183326740) (lf 286731)) (node (lf 864779649745617040) (lf 1035940073541779532) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7121298999747529801888) (lf 927847081992372288) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9371950412022486253726) (lf 1130525562998865952) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 2885787659) (lf 3227975) (lf 846773490995822618) (lf 2885787659)) (node (lf 90671650296583557193433100) (lf 1144050653720461432) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107521035) (lf 15435874388) (lf 6107521035) (lf 6107521035)) (node (lf 811083) (lf 1022435875017654328) (lf 811083) (lf 811083))) (node (node (lf 945853788350218387) (lf 3539315) (lf 7010609521500759752752) (lf 945853788350218387)) (node (lf 9002857885867424645268) (lf 105558753935404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 1130517865075179532) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 999917871176597592) (lf 679987) (lf 679987))) (node (node (lf 14832607393) (lf 112159246352430) (lf 14832607393) (lf 14832607393)) (node (lf 68723839311925) (lf 8412580087702768582708) (lf 68723839311925) (lf 68723839311925)) (node (lf 12691900403601495359512) (lf 1130491477466808342) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389501021) (lf 999877188910268430) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1597579) (lf 3195173) (lf 936831191234068502) (lf 1597579)) (node (lf 125906229469349) (lf 1089620) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042021443) (lf 9298122889031309770816) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307766132901) (lf 1022438072698765348) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13758472331) (lf 3424597) (lf 6789140497428692369440) (lf 13758472331)) (node (lf 26941189365801) (lf 6862999530218191224862) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132727140365) (lf 125358956118106) (lf 51132727140365) (lf 51132727140365)) (node (lf 1663147) (lf 1130517868296405052) (lf 1663147) (lf 1663147))) (node (node (lf 10256777027746147745798) (lf 3408255) (lf 7969840217733447778360) (lf 10256777027746147745798)) (node (lf 35737953542169) (lf 15435874348) (lf 35737953542169) (lf 35737953542169)) (node (lf 6107586579) (lf 1022408384407977998) (lf 6107586579) (lf 6107586579)) (node (lf 8121131093) (lf 7010438364923710062604) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022421519) (lf 98964972666932) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738356244511) (lf 125356405981236) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584816600607743361050) (lf 1022438071759241238) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204511707358) (lf 8191102044336818536462) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 319495) (lf 3457327) (lf 6936768487716607623190) (lf 319495)) (node (lf 3288670247) (lf 1026940570734198874) (lf 3288670247) (lf 3288670247)) (node (lf 47834058006599) (lf 963882476215369804) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 1022435873809694758) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 3539291) (lf 8191210140623480274976) (lf 1187857)) (node (lf 12148170915) (lf 8412634118803669221406) (lf 12148170915) (lf 12148170915)) (node (lf 8117504253868195217548) (lf 139654889193596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735143) (lf 1130522266477199422) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214797335) (lf 10604306462) (lf 8117459208518689669180) (lf 2214797335)) (node (lf 106115288703129) (lf 927847081589604398) (lf 106115288703129) (lf 106115288703129)) (node (lf 102762974726248130400518164) (lf 1022435872199081998) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147479) (lf 8191291194421656813580) (lf 8121147479) (lf 8121147479))) (node (node (lf 86441664369572614550798358) (lf 12483354682) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 105565599039546) (lf 17114325179) (lf 17114325179)) (node (lf 139103053766861) (lf 124808529051674) (lf 139103053766861) (lf 139103053766861)) (node (lf 3416479) (lf 8191201123528620867598) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598057) (lf 3359035) (lf 8191291199919214952470) (lf 598057)) (node (lf 12416589993) (lf 16912449543) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 119860592590926) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659625) (lf 1022435874480783408) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11879456909) (lf 3260777) (lf 7231970443788607258660) (lf 11879456909)) (node (lf 101716973740197) (lf 8486529181489698734110) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912858300559) (lf 1130491476795719692) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906709681) (lf 1022435875957178438) (lf 15906709681) (lf 15906709681))) (node (node (lf 12416458905) (lf 119855693643820) (lf 8117459212916736180292) (lf 12416458905)) (node (lf 105016045559987) (lf 16912449582) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311441649815) (lf 1130506870495608852) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905574121688) (lf 7231799294908138962958) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 999903581619609742) (lf 1026926277083037760) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 35738221944865) (lf 126456320278586) (lf 35738221944865) (lf 35738221944865)) (node (lf 12913148743045081579550) (lf 846764697520144416) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211535) (lf 5903633724897170210836) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548899) (lf 3277083) (lf 7969885233938512265236) (lf 548899)) (node (lf 11208532131) (lf 1144026463994478599) (lf 11208532131) (lf 11208532131)) (node (lf 869299194036617376) (lf 8486430120989594075200) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 811075) (lf 1022418281489170468) (lf 811075) (lf 811075))) (node (node (lf 9597722763) (lf 3375437) (lf 999900278654697498) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 837756396002181150) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 1117018059967332436) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 1130525564609478712) (lf 1958125) (lf 1958125))) (node (node (lf 10182836929063844724740) (lf 3449251) (lf 7969840213335401267248) (lf 10182836929063844724740)) (node (lf 12819308695) (lf 1144019866924613676) (lf 12819308695) (lf 12819308695)) (node (lf 1513254010252525584) (lf 1022438071088152588) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007251) (lf 1022439175968505948) (lf 2007251) (lf 2007251))) (node (node (lf 14832607373) (lf 1089582) (lf 14832607373) (lf 14832607373)) (node (lf 12953559227) (lf 9371864822732938641460) (lf 12953559227) (lf 12953559227)) (node (lf 14564376728) (lf 1022413882503069718) (lf 14564376728) (lf 14564376728)) (node (lf 139104664395965) (lf 7010483402019495477262) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 6493974572352735019030) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 126452763508820) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55531042086981) (lf 125357211287616) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 1022413883576811558) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 43433863667727) (lf 3473751) (lf 6789194540624220913696) (lf 43433863667727)) (node (lf 35737416605713) (lf 7084387480700872769566) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827939107644646129676) (lf 139652607492186) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 990895278759051324) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268893331) (lf 3539327) (lf 8117450199120411656248) (lf 10268893331)) (node (lf 11511056563710483300376) (lf 1144039658134208556) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14698569923) (lf 1130504671069667342) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 6493974566855176880140) (lf 8389566517) (lf 8389566517))) (node (node (lf 52229017165839) (lf 12080021509) (lf 52229017165839) (lf 52229017165839)) (node (lf 69823350956063) (lf 139650057355316) (lf 69823350956063) (lf 69823350956063)) (node (lf 121510733439179) (lf 1044959918186889238) (lf 121510733439179) (lf 121510733439179)) (node (lf 8523849849) (lf 7674638246268285353998) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1368199) (lf 3244337) (lf 7010609507207108591638) (lf 1368199)) (node (lf 3825541157) (lf 1144034161180262490) (lf 3825541157) (lf 3825541157)) (node (lf 98530627489893313900199942) (lf 125358016593996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 1044959919260631078) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957263) (lf 3514795) (lf 8117450185926272122912) (lf 5435957263)) (node (lf 1466515) (lf 981871586225848350) (lf 1466515) (lf 1466515)) (node (lf 8707854109071898083468) (lf 9372063007504822370404) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 1130512371275055172) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410069) (lf 1144001175831429150) (lf 8191327249606954909756) (lf 3825410069)) (node (lf 136902151184553) (lf 1116998268757737518) (lf 136902151184553) (lf 136902151184553)) (node (lf 52232775720983) (lf 1022439170734014478) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 5903624714399380570126) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282391) (lf 1135009369739460666) (lf 105014166282391) (lf 105014166282391)) (node (lf 1581121) (lf 112162668904506) (lf 1581121) (lf 1581121)) (node (lf 138553297944780) (lf 138003205521434) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178761) (lf 7305793436785970806798) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253511) (lf 3506491) (lf 8560289131788860375062) (lf 1253511)) (node (lf 3154485291) (lf 17046683655) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 136353267253326) (lf 5436416069) (lf 5436416069)) (node (lf 16712016101) (lf 1130525564072607792) (lf 16712016101) (lf 16712016101))) (node (node (lf 14027202705) (lf 3391851) (lf 8560136017098110894116) (lf 14027202705)) (node (lf 103916265447589) (lf 376876) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609439695047) (lf 1130500272888872972) (lf 122609439695047) (lf 122609439695047)) (node (lf 130857723297968) (lf 1022439174492110918) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 50031738740763) (lf 360455) (lf 8191345268403510935620) (lf 50031738740763)) (node (lf 1126004373065261234) (lf 1144050653250650158) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122609976533143) (lf 1022425976996937748) (lf 122609976533143) (lf 122609976533143)) (node (lf 136904768684216) (lf 8191029986742780477454) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 35736342749201) (lf 1135012668140126272) (lf 35736342749201) (lf 35736342749201)) (node (lf 4362543153) (lf 8486529196882861523002) (lf 4362543153) (lf 4362543153)) (node (lf 140202699612367) (lf 1130507970812559392) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326223) (lf 882786895388688404) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 8191345242015231868948) (lf 1335429)) (node (lf 1351717) (lf 981897977524863054) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 12885590080) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 1022421580024102948) (lf 1859779) (lf 1859779))) (node (node (lf 13624270987) (lf 3490127) (lf 999902477677985818) (lf 13624270987)) (node (lf 26941189316623) (lf 1144001175226777630) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698504387) (lf 125358687682646) (lf 14698504387) (lf 14698504387)) (node (lf 1941675) (lf 1130507972691607612) (lf 1941675) (lf 1941675))) (node (node (lf 12147925139) (lf 3391869) (lf 8191210149419573297200) (lf 12147925139)) (node (lf 12013854871) (lf 13825065004) (lf 12013854871) (lf 12013854871)) (node (lf 114912858316945) (lf 1022398488803180558) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056371) (lf 5534662810227242549260) (lf 2056371) (lf 2056371))) (node (node (lf 120958896832652) (lf 138547391594542) (lf 120958896832652) (lf 120958896832652)) (node (lf 16980091067) (lf 981883680853753908) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 1130506870629826582) (lf 1794139) (lf 1794139)) (node (lf 1139548161054572732) (lf 7969714093854136991758) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 303109) (lf 3326247) (lf 7231844335302459260950) (lf 303109)) (node (lf 88859811084653856798556166) (lf 139647037456468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904068) (lf 139650862661696) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074083391570215076) (lf 846767996055027750) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81605370723245044522893318) (lf 3227993) (lf 7231952427191074488352) (lf 81605370723245044522893318)) (node (lf 12953460881) (lf 7527136360068471586846) (lf 12953460881) (lf 12953460881)) (node (lf 121510062301381) (lf 136354743648356) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 1044938474623098940) (lf 7315497005) (lf 7315497005))) (node (node (lf 14429659287) (lf 112159112134663) (lf 8191345261806441168952) (lf 14429659287)) (node (lf 12953526453) (lf 1144052852273938476) (lf 12953526453) (lf 12953526453)) (node (lf 51133264076869) (lf 1130507969604599822) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980582645) (lf 7231862344203410636812) (lf 16980582645) (lf 16980582645))) (node (node (lf 52228882915351) (lf 1135006071204577332) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823216607263) (lf 9150620987438333214772) (lf 69823216607263) (lf 69823216607263)) (node (lf 1126020867820241098) (lf 124805710135322) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 211114689265784) (lf 7305739393590442262542) (lf 211114689265784) (lf 211114689265784)))) (node (node (node (lf 598023) (lf 3424565) (lf 7231979443291280621590) (lf 598023)) (node (lf 7046897705) (lf 15435874309) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768159698950) (lf 139651667968076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 1022420481317765168) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288604689) (lf 3506533) (lf 8117540257918819696672) (lf 3288604689)) (node (lf 33538930286629) (lf 117658348077086) (lf 33538930286629) (lf 33538930286629)) (node (lf 61028331806791) (lf 9372081032898448162936) (lf 61028331806791) (lf 61028331806791)) (node (lf 1958095) (lf 1022435875822960708) (lf 1958095) (lf 1958095))) (node (node (lf 5973155865) (lf 102258474057735) (lf 8117450202418946539582) (lf 5973155865)) (node (lf 34638710399003) (lf 13825065006) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038939215151174) (lf 1022405086275698708) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121032761) (lf 8117234003248553295886) (lf 8121032761) (lf 8121032761))) (node (node (lf 122608365609119) (lf 105562042433600) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738356228129) (lf 8412643141396086767674) (lf 35738356228129) (lf 35738356228129)) (node (lf 52232909938719) (lf 127558583386138) (lf 52232909938719) (lf 52232909938719)) (node (lf 3293449) (lf 8191237152325639897102) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384581) (lf 3490115) (lf 855771894291628058) (lf 1384581)) (node (lf 12550758563) (lf 1135032459349426276) (lf 12550758563) (lf 12550758563)) (node (lf 7047094345) (lf 9298185947122674466894) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 1130506872911527992) (lf 909421) (lf 909421))) (node (node (lf 1812111379) (lf 3539307) (lf 8191291207615796346916) (lf 1812111379)) (node (lf 134702591025301) (lf 12080021548) (lf 134702591025301) (lf 134702591025301)) (node (lf 131405532684431) (lf 1022420478901846028) (lf 131405532684431) (lf 131405532684431)) (node (lf 129757943038128) (lf 1130522267685158992) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10404368998033136959498) (lf 125353386082348) (lf 8191345275000580702288) (lf 10404368998033136959498)) (node (lf 1548349) (lf 102266661453876) (lf 1548349) (lf 1548349)) (node (lf 999917878962077846) (lf 1022435872601735188) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1007707) (lf 828740400520052750) (lf 1007707) (lf 1007707))) (node (node (lf 1297071879269629968) (lf 112159112200268) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115691421857) (lf 9372062984415078187066) (lf 106115691421857) (lf 106115691421857)) (node (lf 122609976598687) (lf 1022431475360464928) (lf 122609976598687) (lf 122609976598687)) (node (lf 3277077) (lf 7969714097152671875092) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3326241) (lf 846759197344481302) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 1144027564110495822) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 1135012667535818816) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 1130512369127571492) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887652990688889487364) (lf 3260753) (lf 990899676335603738) (lf 9887652990688889487364)) (node (lf 91277957943850287122169894) (lf 86867056115742) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 42336231399437) (lf 139652339056726) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958059) (lf 1022425979681292348) (lf 1958059) (lf 1958059))) (node (node (lf 47830836387863) (lf 3506557) (lf 8191246178216592326704) (lf 47830836387863)) (node (lf 101167016493206) (lf 14362001452) (lf 101167016493206) (lf 101167016493206)) (node (lf 1728595) (lf 137998238957582) (lf 1728595) (lf 1728595)) (node (lf 1126034062429536434) (lf 7231763265011608305676) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 18144022454295) (lf 837768495663366196) (lf 18144022454295) (lf 18144022454295)) (node (lf 16980091061) (lf 117659824472116) (lf 16980091061) (lf 16980091061)) (node (lf 52232909840411) (lf 1022431474689376278) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523604031) (lf 7305649321597894688782) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1351813) (lf 3457325) (lf 8191075027137100775446) (lf 1351813)) (node (lf 15503515811) (lf 1117010363385823237) (lf 15503515811) (lf 15503515811)) (node (lf 125357547602052) (lf 9298194946625347829824) (lf 125357547602052) (lf 125357547602052)) (node (lf 108203214782563847118798918) (lf 1022424878693253158) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7600770206283894702214) (lf 3391835) (lf 8117414157129253093408) (lf 7600770206283894702214)) (node (lf 3959840803) (lf 9298023791147809767454) (lf 3959840803) (lf 3959840803)) (node (lf 130306155323533) (lf 138553901154406) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 1022431477373730878) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429708439) (lf 864777998933950494) (lf 8191210156016643063868) (lf 14429708439)) (node (lf 12953526425) (lf 864793387331960878) (lf 12953526425) (lf 12953526425)) (node (lf 102762974726248130400632900) (lf 1130512367651176462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549813) (lf 8117414146134136815628) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636696838159) (lf 927843786880041018) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575583) (lf 9372080995515052818484) (lf 12953575583) (lf 12953575583)) (node (lf 68725718605909) (lf 124807320944666) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227907) (lf 7010609502809062080526) (lf 3227907) (lf 3227907)))) (node (node (node (lf 335889) (lf 3227961) (lf 7969876227838769135638) (lf 335889)) (node (lf 15637749927) (lf 16643981319) (lf 15637749927) (lf 15637749927)) (node (lf 1035941177349128326) (lf 9372081008709192351820) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196222757367775272) (lf 1130511270421233712) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10805715087) (lf 3424615) (lf 8560289137286418513952) (lf 10805715087)) (node (lf 93089501971846011145191444) (lf 126454441230366) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 52232104501263) (lf 1022398488668962828) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040927441) (lf 1022439174357893188) (lf 16040927441) (lf 16040927441))) (node (node (lf 14563877015) (lf 112159112134700) (lf 8191291221909447508030) (lf 14563877015)) (node (lf 94905178124558541550665754) (lf 14630469678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748167) (lf 1022413882368851988) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238745) (lf 6493929531958414721038) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 122608365592719) (lf 12885426181) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592289) (lf 117660227125306) (lf 4362592289) (lf 4362592289)) (node (lf 69825364418639) (lf 1022413883174158368) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244301) (lf 8191327224318187470862) (lf 3244301) (lf 3244301)))) (node (node (node (lf 756688309946728580) (lf 3293509) (lf 972865486348091418) (lf 756688309946728580)) (node (lf 33538393350181) (lf 1135033558995271782) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167996995) (lf 1026938369496236116) (lf 5167996995) (lf 5167996995)) (node (lf 892971) (lf 1022425979412856888) (lf 892971) (lf 892971))) (node (node (lf 12013707411) (lf 3391859) (lf 8191201136722760400934) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 12482723884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8781587041621250719886) (lf 1130511268005314572) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974947) (lf 1044959922079203408) (lf 974947) (lf 974947))) (node (node (lf 12684894357) (lf 139647037456428) (lf 12684894357) (lf 12684894357)) (node (lf 33539064504365) (lf 7527136372163099492404) (lf 33539064504365) (lf 33539064504365)) (node (lf 66526426865689) (lf 1044959918052671508) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056411) (lf 891790796242763790) (lf 2056411) (lf 2056411))) (node (node (lf 10805829777) (lf 13690830855) (lf 10805829777) (lf 10805829777)) (node (lf 106115557171377) (lf 112163071557696) (lf 106115557171377) (lf 106115557171377)) (node (lf 1004422578034032798) (lf 1130522264463933472) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211543) (lf 7231862348601457147924) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 548875) (lf 3162395) (lf 8191201126827155750932) (lf 548875)) (node (lf 1335331) (lf 1135019265344110668) (lf 1335331) (lf 1335331)) (node (lf 869299194305118384) (lf 7896134310629814681664) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859683) (lf 1044959918857977888) (lf 1859683) (lf 1859683))) (node (node (lf 5033271307) (lf 3260743) (lf 855780690384781338) (lf 5033271307)) (node (lf 90673421238059478307651620) (lf 1144052852743716988) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 16643981396) (lf 13893214411) (lf 13893214411)) (node (lf 811051) (lf 1022438074040942648) (lf 811051) (lf 811051))) (node (node (lf 1220629) (lf 3252619) (lf 7231970450385677025328) (lf 1220629)) (node (lf 12819308723) (lf 12885426220) (lf 12819308723) (lf 12819308723)) (node (lf 44535523156041) (lf 972854491970469900) (lf 44535523156041) (lf 44535523156041)) (node (lf 111830139851395718072385586) (lf 1022439175700070488) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684796045) (lf 113258757996590) (lf 12684796045) (lf 12684796045)) (node (lf 68723839311917) (lf 9298023803242437673012) (lf 68723839311917) (lf 68723839311917)) (node (lf 12691900403601361141784) (lf 1022407285433204758) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 8389500989) (lf 6493974567954688507918) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1335443) (lf 3260709) (lf 990874387567820822) (lf 1335443)) (node (lf 810740302977712260) (lf 688135) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 46734412161093) (lf 119859653066816) (lf 46734412161093) (lf 46734412161093)) (node (lf 134705812644037) (lf 1022439172210409508) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 13758505101) (lf 3473749) (lf 6936714450018637217824) (lf 13758505101)) (node (lf 35737416622125) (lf 98966650126366) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132458639373) (lf 126458467762266) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023323630321834) (lf 972880880249536572) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10256777031044749778950) (lf 3441023) (lf 8117414170323392626744) (lf 10256777031044749778950)) (node (lf 66524816023605) (lf 16643981356) (lf 66524816023605) (lf 66524816023605)) (node (lf 14698602707) (lf 1130494775464869902) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 7231799293808627335180) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121431) (lf 98961684070407) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823350956091) (lf 126455917625396) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825607806998102042) (lf 1130524462816133142) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204511707326) (lf 6936768483318561112078) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 581639) (lf 3506479) (lf 7010555464011580047382) (lf 581639)) (node (lf 3825541159) (lf 1026940570868416602) (lf 3825541159) (lf 3825541159)) (node (lf 56630687899719) (lf 13690896460) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071984270166999238) (lf 1022438072832983078) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1140973581) (lf 3342685) (lf 7305793446681575456800) (lf 1140973581)) (node (lf 12148170899) (lf 9371864810638310735902) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 9150621013826612281444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 1130525565012131902) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825410071) (lf 1026907585385365534) (lf 8191246184813662093372) (lf 3825410071)) (node (lf 136902151184565) (lf 963875879145439278) (lf 136902151184565) (lf 136902151184565)) (node (lf 1761367) (lf 1130522263255973902) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 8191345237617185357836) (lf 8523800679) (lf 8523800679))) (node (node (lf 86441664369572614550798350) (lf 1026922978548154426) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 140200551866527) (lf 8412580091001303466042) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832853197) (lf 138002668584986) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 7305766415188206534670) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014184452) (lf 3391803) (lf 8117540252421261557782) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 16912539772) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 9298140911126400680014) (lf 5436416071) (lf 5436416071)) (node (lf 16712016103) (lf 1022438073504071728) (lf 16712016103) (lf 16712016103))) (node (node (lf 14026940557) (lf 3309929) (lf 7674692301558441803812) (lf 14026940557)) (node (lf 101716973740181) (lf 9371972897029367824414) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609573945543) (lf 1022407284762116108) (lf 122609573945543) (lf 122609573945543)) (node (lf 15906513073) (lf 1130522267014070342) (lf 15906513073) (lf 15906513073))) (node (node (lf 14563942553) (lf 119855827861548) (lf 8191246189211708604484) (lf 14563942553)) (node (lf 105016045559979) (lf 17046683694) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609976631495) (lf 1022421578950361108) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905574121656) (lf 7305586271203111387150) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 8191210140627843072142) (lf 1026926277217255488) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362575921) (lf 136351925076026) (lf 4362575921) (lf 4362575921)) (node (lf 122610245099727) (lf 1022420480244023328) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244303) (lf 7231799298206673846292) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 8191246162823429537812) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1144026464598868044) (lf 11476967587) (lf 11476967587)) (node (lf 869298094524989600) (lf 9150512907644345892928) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 811043) (lf 846766896543399972) (lf 811043) (lf 811043))) (node (node (lf 11476770955) (lf 3457357) (lf 855787287454646298) (lf 11476770955)) (node (lf 90673421238059478307602444) (lf 981871586225520670) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198019) (lf 1144052852273938516) (lf 13893198019) (lf 13893198019)) (node (lf 1941731) (lf 1044959920468590648) (lf 1941731) (lf 1941731))) (node (node (lf 10182981044251920580612) (lf 3187075) (lf 8117414165925346115632) (lf 10182981044251920580612)) (node (lf 12416508055) (lf 112155823800364) (lf 12416508055) (lf 12416508055)) (node (lf 1513254010252492816) (lf 1022439170599796748) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007219) (lf 1130525567025397852) (lf 2007219) (lf 2007219))) (node (node (lf 103364831641740) (lf 1105966) (lf 103364831641740) (lf 103364831641740)) (node (lf 139101174472891) (lf 113261777895476) (lf 139101174472891) (lf 139101174472891)) (node (lf 136354006220952) (lf 1022418280549646358) (lf 136354006220952) (lf 136354006220952)) (node (lf 139104127525053) (lf 7231844330904412749838) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1089541) (lf 3227943) (lf 6789122477532624715798) (lf 1089541)) (node (lf 1026919682362613892) (lf 136348368306260) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 97926090784102505085681668) (lf 126456722931776) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229124) (lf 1130500274633703462) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81604190059559036492267526) (lf 3490135) (lf 6936768493214165762080) (lf 81604190059559036492267526)) (node (lf 11215908654132681310224) (lf 102265185058846) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 114912724082885) (lf 8486529214475047567450) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 1022438074309378108) (lf 7315693613) (lf 7315693613))) (node (node (lf 118207768879251) (lf 3178881) (lf 7674737348549831868472) (lf 118207768879251)) (node (lf 11511308765289616048152) (lf 1135033558256893996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14698569875) (lf 846754801915494414) (lf 14698569875) (lf 14698569875)) (node (lf 7852564565) (lf 7674566187574735667212) (lf 7852564565) (lf 7852564565))) (node (node (lf 52231030448159) (lf 12080685108) (lf 52231030448159) (lf 52231030448159)) (node (lf 34638576082975) (lf 8486529193584326639668) (lf 34638576082975) (lf 34638576082975)) (node (lf 9224371956933029675210) (lf 124805307432986) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523849793) (lf 7969786151448175050766) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1630343) (lf 3260721) (lf 7674692293861860409366) (lf 1630343)) (node (lf 7046766629) (lf 15301640197) (lf 7046766629) (lf 7046766629)) (node (lf 98531217785703672605851654) (lf 126457528238156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1022418282294476848) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3375461) (lf 7674737335355692335136) (lf 2214731789)) (node (lf 12550824099) (lf 10603888670) (lf 12550824099) (lf 12550824099)) (node (lf 1695823) (lf 9372081021903331885156) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1022431477776384068) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893717) (lf 8925855788) (lf 8560262131081817030716) (lf 5972893717)) (node (lf 136902151184537) (lf 1135012667535654958) (lf 136902151184537) (lf 136902151184537)) (node (lf 48934106488855) (lf 1130525561790906382) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147497) (lf 7231790287708884205582) (lf 8121147497) (lf 8121147497))) (node (node (lf 122606352326807) (lf 1144016568994218042) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738356260897) (lf 9298077849736501100602) (lf 35738356260897) (lf 35738356260897)) (node (lf 1826911) (lf 124809334456346) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 7674728318260832927758) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384583) (lf 3522875) (lf 792721498568917018) (lf 1384583)) (node (lf 3020251171) (lf 17046757502) (lf 3020251171) (lf 3020251171)) (node (lf 5973286981) (lf 138552290541646) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899561) (lf 1044959919931719728) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7674638256168252850316) (lf 3441003) (lf 7231979450987862016036) (lf 7674638256168252850316)) (node (lf 103916265447573) (lf 139646432821292) (lf 103916265447573) (lf 103916265447573)) (node (lf 113813078204559) (lf 1022418279878557708) (lf 113813078204559) (lf 113813078204559)) (node (lf 1071986469257216176) (lf 1130525565549002822) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 50031738707987) (lf 1105964) (lf 8191327255104513048646) (lf 50031738707987)) (node (lf 1126004373065261226) (lf 1144052852273938478) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 999917878962176198) (lf 1130512368053829652) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2056315) (lf 8559964868217642598414) (lf 2056315) (lf 2056315))) (node (node (lf 10625612834976808763408) (lf 1135012668274344000) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4362543137) (lf 9298185936127558189114) (lf 4362543137) (lf 4362543137)) (node (lf 122610245034143) (lf 1022424878290599968) (lf 122610245034143) (lf 122610245034143)) (node (lf 3178773) (lf 990873288056193044) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 720658405899059222) (lf 1597573)) (node (lf 29140078338083) (lf 13825531982) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713411) (lf 1026926274868314176) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 1022424878559035428) (lf 1859747) (lf 1859747))) (node (node (lf 909820592747806859) (lf 3178833) (lf 990896377800671258) (lf 909820592747806859)) (node (lf 34637904994319) (lf 837756396002197534) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698504331) (lf 126458199326806) (lf 14698504331) (lf 14698504331)) (node (lf 1958115) (lf 882808887701962812) (lf 1958115) (lf 1958115))) (node (node (lf 12147957909) (lf 3416479) (lf 7969876242132420296752) (lf 12147957909)) (node (lf 12819161239) (lf 1144027563506122796) (lf 12819161239) (lf 12819161239)) (node (lf 14027448465) (lf 1022399588314824718) (lf 14027448465) (lf 14027448465)) (node (lf 1859795) (lf 5903597691702104670220) (lf 1859795) (lf 1859795))) (node (node (lf 120958896734348) (lf 138547525812270) (lf 120958896734348) (lf 120958896734348)) (node (lf 12953559221) (lf 12080283700) (lf 12953559221) (lf 12953559221)) (node (lf 52233044189211) (lf 1130507970141470742) (lf 52233044189211) (lf 52233044189211)) (node (lf 1139548160517701820) (lf 8117288046444081840142) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 565253) (lf 3375405) (lf 7305631311597431685142) (lf 565253)) (node (lf 10847144904496058220550) (lf 14362001413) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125907840311491) (lf 8486529200181396406336) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1022420480646676518) (lf 1892455) (lf 1892455))) (node (node (lf 113810124972175) (lf 3277145) (lf 8117396142730743578656) (lf 113810124972175)) (node (lf 105564995911824) (lf 864777995511398430) (lf 105564995911824) (lf 105564995911824)) (node (lf 114912724033677) (lf 138553766936676) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941733) (lf 1044959920737026108) (lf 1941733) (lf 1941733))) (node (node (lf 10671546515) (lf 126452897726469) (lf 7231979464182001549372) (lf 10671546515)) (node (lf 12416622745) (lf 837768490630152238) (lf 12416622745) (lf 12416622745)) (node (lf 51133264076821) (lf 1022424877082640398) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712114405) (lf 8191093036038052151308) (lf 16712114405) (lf 16712114405))) (node (node (lf 34636696870927) (lf 1144013270459334708) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575611) (lf 9298194940028278063156) (lf 12953575611) (lf 12953575611)) (node (lf 1126021967331868874) (lf 124806381305882) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 211114555015232) (lf 7674674275065304383502) (lf 211114555015232) (lf 211114555015232)))) (node (node (node (lf 204805) (lf 3473717) (lf 7674701301061115166742) (lf 204805)) (node (lf 11342766245) (lf 15436144742) (lf 11342766245) (lf 11342766245)) (node (lf 118211393151171) (lf 9298185946023162839116) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500738601) (lf 1130506872374657072) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436088337) (lf 3539301) (lf 8191327234213792120864) (lf 5436088337)) (node (lf 33538930286613) (lf 9298122870339612098590) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523106831) (lf 138001326563388) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 1130522266879852612) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893333) (lf 102263641554988) (lf 8191237178713918963774) (lf 10268893333)) (node (lf 34638576050203) (lf 1026933971449659438) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151126) (lf 1130491477332590612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8120901689) (lf 8191020979543525720078) (lf 8120901689) (lf 8120901689))) (node (node (lf 105014031999119) (lf 105562176651328) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592313) (lf 963872580610719802) (lf 4362592313) (lf 4362592313)) (node (lf 69825364451407) (lf 1022407286104293408) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 7969885230639977381902) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253521) (lf 3178821) (lf 882793492458504218) (lf 1253521)) (node (lf 12550758539) (lf 1135032459483644004) (lf 12550758539) (lf 12550758539)) (node (lf 7047159881) (lf 9371972923417646891086) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 1130507972423172152) (lf 893027) (lf 893027))) (node (node (lf 3422724115) (lf 3285391) (lf 8191345250811324891172) (lf 3422724115)) (node (lf 103915996881045) (lf 1026919677798285356) (lf 103915996881045) (lf 103915996881045)) (node (lf 131406606491791) (lf 1022421578413490188) (lf 131406606491791) (lf 131406606491791)) (node (lf 958563) (lf 1022438075651555408) (lf 958563) (lf 958563))) (node (node (lf 10404369013426501148690) (lf 138547391594540) (lf 8191345279398627213400) (lf 10404369013426501148690)) (node (lf 35738222026805) (lf 8412553066105004310580) (lf 35738222026805) (lf 35738222026805)) (node (lf 999917328870719638) (lf 1022438071625023508) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007675) (lf 846754799297970190) (lf 1007675) (lf 1007675))) (node (node (lf 10625612834976808763408) (lf 112159246417996) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691389105) (lf 9372080998813587701818) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699579551) (lf 1130517866417356832) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293461) (lf 8117288049742616723476) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3359011) (lf 855766396733440022) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 119855693643860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 1144019866924777536) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 1022431475628900388) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887797105876965343236) (lf 3293521) (lf 990910671452045338) (lf 9887797105876965343236)) (node (lf 91277957943850287122169870) (lf 10603577374) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132458688525) (lf 8486529212276024311894) (lf 51132458688525) (lf 51132458688525)) (node (lf 1859787) (lf 1130512370738184252) (lf 1859787) (lf 1859787))) (node (node (lf 47830836371475) (lf 3539325) (lf 8191291214212866113584) (lf 47830836371475)) (node (lf 104465954029718) (lf 14630469676) (lf 104465954029718) (lf 104465954029718)) (node (lf 5839167571) (lf 1022405085873045518) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 7305550241306580729868) (lf 2007157) (lf 2007157))) (node (node (lf 18144022454287) (lf 864790093427638324) (lf 18144022454287) (lf 18144022454287)) (node (lf 1135012671898730676) (lf 8412679166894570913844) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 104576584825608357357961290) (lf 1130517865746268182) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69826438225983) (lf 7674584203072756809742) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1613957) (lf 3522861) (lf 8560009908611962896406) (lf 1613957)) (node (lf 1035920284480454790) (lf 1135024762902249558) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1026932878448541828) (lf 9371981922920320254016) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798886) (lf 1022425978204897318) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 927820697673220230) (lf 3440987) (lf 8191201133424225517600) (lf 927820697673220230)) (node (lf 3959840787) (lf 9371810767442782191646) (lf 3959840787) (lf 3959840787)) (node (lf 121509793800333) (lf 139653412798566) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 1130517868430622782) (lf 15906676941) (lf 15906676941))) (node (node (lf 7895918115861830975622) (lf 927828393717252126) (lf 8560145037491505184828) (lf 7895918115861830975622)) (node (lf 16711688377) (lf 12482723886) (lf 16711688377) (lf 16711688377)) (node (lf 102762974726248130400632852) (lf 1022431474152505358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547829) (lf 8191201122429109239820) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882882575) (lf 102263507550266) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114341567) (lf 864793388674187322) (lf 17114341567) (lf 17114341567)) (node (lf 68725718605901) (lf 138001460477978) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260675) (lf 7674692289463813898254) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598033) (lf 3277113) (lf 8117450180428713984022) (lf 598033)) (node (lf 11879653541) (lf 16644104312) (lf 11879653541) (lf 11879653541)) (node (lf 1035945575395639430) (lf 13825114190) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196222757233557544) (lf 1022425978875985968) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11879456911) (lf 3457383) (lf 6936768495413189017636) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 136350046027806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929465358) (lf 1022399588180606988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040927409) (lf 1130525565414785092) (lf 16040927409) (lf 16040927409))) (node (node (lf 10805780629) (lf 112155286667271) (lf 8191327250706466537534) (lf 10805780629)) (node (lf 94905178124558541550600218) (lf 15301640238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441748119) (lf 1022418280415428628) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238713) (lf 6789077437138304417806) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 855771900802154638) (lf 12885991488) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738222010417) (lf 119859250413626) (lf 35738222010417) (lf 35738222010417)) (node (lf 52232641437727) (lf 1130500274231050272) (lf 52232641437727) (lf 52232641437727)) (node (lf 3260685) (lf 8191345238716696985614) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138699) (lf 3342661) (lf 990879885126008858) (lf 1138699)) (node (lf 26941055082509) (lf 1144040758115811430) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107537483) (lf 14630469716) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 1130512370469748792) (lf 909411) (lf 909411))) (node (node (lf 14161191059) (lf 3424627) (lf 8191210143922015158310) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1026922976333217836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8781650092566125297806) (lf 1022425976460066828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974899) (lf 990910671921840216) (lf 974899) (lf 974899))) (node (node (lf 14832378005) (lf 102263641554990) (lf 14832378005) (lf 14832378005)) (node (lf 68723570860085) (lf 864790090139303988) (lf 68723570860085) (lf 68723570860085)) (node (lf 12691760790363645214744) (lf 124804636295190) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056379) (lf 936826793187557390) (lf 2056379) (lf 2056379))) (node (node (lf 12953329823) (lf 13691314252) (lf 12953329823) (lf 12953329823)) (node (lf 106115557171361) (lf 9150503900445091135552) (lf 106115557171361) (lf 106115557171361)) (node (lf 1144036915530088606) (lf 1022438072430329888) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3227927) (lf 6936768486617095995412) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 286739) (lf 3195163) (lf 8191210134026410508308) (lf 286739)) (node (lf 2617548835) (lf 1144026463994478597) (lf 2617548835) (lf 2617548835)) (node (lf 869299194305118368) (lf 8043708263219759530048) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 827491) (lf 1022408385884373028) (lf 827491) (lf 827491))) (node (node (lf 1812062219) (lf 3293511) (lf 999895880608120858) (lf 1812062219)) (node (lf 90673421184014633310388236) (lf 1144052852877934716) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980291) (lf 16912449620) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 1130524465097834552) (lf 614443) (lf 614443))) (node (node (lf 46732801122323) (lf 3408249) (lf 7305757426680649449520) (lf 46732801122323)) (node (lf 12416606359) (lf 1026926274868150316) (lf 12416606359) (lf 12416606359)) (node (lf 44535523155985) (lf 1022435872064864268) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056437) (lf 1044959922616074328) (lf 2056437) (lf 2056437))) (node (node (lf 14832279693) (lf 8926167086) (lf 14832279693) (lf 14832279693)) (node (lf 68723570810925) (lf 9371810779537410097204) (lf 68723570810925) (lf 68723570810925)) (node (lf 136903762043033) (lf 1130493676490096662) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389369917) (lf 6789122473134578204686) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1597587) (lf 3309861) (lf 999881586956779542) (lf 1597587)) (node (lf 1026913085091496068) (lf 1106004) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 55530505183301) (lf 9298140903429819285568) (lf 55530505183301) (lf 55530505183301)) (node (lf 134705812644005) (lf 1130525563267301412) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 918813498284261508) (lf 3490133) (lf 8191093047033168429088) (lf 918813498284261508)) (node (lf 26941189365777) (lf 8412526032412612132894) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114947140) (lf 136354072559706) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1022435875286089788) (lf 1941613) (lf 1941613))) (node (node (lf 10256777031044682629126) (lf 3473791) (lf 8191201146618365050936) (lf 10256777031044682629126)) (node (lf 66524279119913) (lf 16912449580) (lf 66524279119913) (lf 66524279119913)) (node (lf 14430134467) (lf 1022413881966198798) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 7305586270103599759372) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165847) (lf 98965106884660) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738356146207) (lf 136351522422836) (lf 35738356146207) (lf 35738356146207)) (node (lf 122610379350227) (lf 1022439171270885398) (lf 122610379350227) (lf 122610379350227)) (node (lf 140204511576254) (lf 7010555459613533536270) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 1171591) (lf 3522863) (lf 8191147084731138834454) (lf 1171591)) (node (lf 7046766631) (lf 1035947770123173978) (lf 7046766631) (lf 7046766631)) (node (lf 47834057990211) (lf 117661435084876) (lf 47834057990211) (lf 47834057990211)) (node (lf 1071984270166999206) (lf 1022439172344627238) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 2214731791) (lf 3318163) (lf 7674728328156437577760) (lf 2214731791)) (node (lf 1532083) (lf 113260301500446) (lf 1532083) (lf 1532083)) (node (lf 8707854109071898132620) (lf 9298194966416557129828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 1044959920871243838) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893719) (lf 1134993976576671774) (lf 8191291220809935880252) (lf 5972893719)) (node (lf 136901614280873) (lf 12885426222) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232775721031) (lf 1022438071222370318) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 5534689832924518449166) (lf 8523800663) (lf 8523800663))) (node (node (lf 86441664369572064459407374) (lf 1026922978682372154) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 9298023806540972556346) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 118753900298266) (lf 16980353243) (lf 16980353243)) (node (lf 3547567) (lf 7674701296663068655630) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1106053) (lf 3440955) (lf 8191327228716233981974) (lf 1106053)) (node (lf 15637881001) (lf 17046683653) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 125358150811726) (lf 5973286983) (lf 5973286983)) (node (lf 15638257833) (lf 1130524464560963632) (lf 15638257833) (lf 15638257833))) (node (node (lf 11879587985) (lf 3342697) (lf 8117414159328276348964) (lf 11879587985)) (node (lf 103915996995749) (lf 9298194927933650157598) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858267791) (lf 1022408384273760268) (lf 114912858267791) (lf 114912858267791)) (node (lf 15638077617) (lf 1022438074980466758) (lf 15638077617) (lf 15638077617))) (node (node (lf 14564139161) (lf 360453) (lf 8117504248913009967172) (lf 14564139161)) (node (lf 105015911276715) (lf 1035953265466703918) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976631447) (lf 1022424877485293588) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905573990584) (lf 7674521152677973508110) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 999903581552427150) (lf 1035933476472012864) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362575905) (lf 138550948364346) (lf 4362575905) (lf 4362575905)) (node (lf 140202699612375) (lf 1130506871300915232) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260687) (lf 8117243013746342936596) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 7969930269934786052116) (lf 1138821)) (node (lf 12013838499) (lf 113258758045774) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 9298086860234290741312) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 1022420480512458788) (lf 1876195) (lf 1876195))) (node (node (lf 13624254603) (lf 3490125) (lf 936852081955274778) (lf 13624254603)) (node (lf 26941189349391) (lf 10603560990) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698537163) (lf 119861129461846) (lf 14698537163) (lf 14698537163)) (node (lf 2056429) (lf 855787289937690684) (lf 2056429) (lf 2056429))) (node (node (lf 83418980840614172431630340) (lf 3219847) (lf 8191201142220318539824) (lf 83418980840614172431630340)) (node (lf 12819259559) (lf 13690830892) (lf 12819259559) (lf 12819259559)) (node (lf 1513254010118275088) (lf 1130525561656688652) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2056419) (lf 1044959922884509788) (lf 2056419) (lf 2056419))) (node (node (lf 120957017686156) (lf 125353251864622) (lf 120957017686156) (lf 120957017686156)) (node (lf 12685107381) (lf 8412643138097551884340) (lf 12685107381) (lf 12685107381)) (node (lf 136354006220952) (lf 846759199962005526) (lf 136354006220952) (lf 136354006220952)) (node (lf 1139548161054703836) (lf 7305631307199385174030) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 106501) (lf 3260711) (lf 6936696430122569564182) (lf 106501)) (node (lf 1368103) (lf 138547525812308) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 136352327729216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229092) (lf 1022418281623388198) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81605370651179753903570950) (lf 3178841) (lf 8191147090228696973344) (lf 81605370651179753903570950)) (node (lf 11215908654132547092496) (lf 9297996769550045495326) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 121510062301387) (lf 9372081016405773746266) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389501005) (lf 999902478013808700) (lf 8389501005) (lf 8389501005))) (node (node (lf 10671562903) (lf 3244417) (lf 8191246182614638837816) (lf 10671562903)) (node (lf 11511308769138242289688) (lf 1144040757645852716) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 981902380672499858) (lf 1022420479036063758) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852564533) (lf 6936714439023520940044) (lf 7852564533) (lf 7852564533))) (node (node (lf 17044242358287) (lf 12080021511) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705583) (lf 9298185932829023305780) (lf 69823216705583) (lf 69823216705583)) (node (lf 1126021967399051474) (lf 137999446966298) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 8523817025) (lf 8191147080333092323342) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 139271) (lf 3309873) (lf 8117414151631694954518) (lf 139271)) (node (lf 3825606697) (lf 15301910628) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821732469624815622) (lf 136353133035596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1130504673351368752) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 3424613) (lf 8191246169420499304480) (lf 3288473613)) (node (lf 12550824083) (lf 1026907583170641950) (lf 12550824083) (lf 12550824083)) (node (lf 44535523139655) (lf 9372063008604333998182) (lf 44535523139655) (lf 44535523139655)) (node (lf 1958119) (lf 1130517868833275972) (lf 1958119) (lf 1958119))) (node (node (lf 3825475609) (lf 98964972404780) (lf 8191345264005464424508) (lf 3825475609)) (node (lf 9150449853405299277976) (lf 1144019866924613678) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 65426915254295) (lf 1044959917650018318) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440295481) (lf 7674512145478718750734) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 105014166282383) (lf 918839886025949248) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592317) (lf 9371864826031473524794) (lf 4362592317) (lf 4362592317)) (node (lf 52232909938767) (lf 124809468690458) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227913) (lf 7969876223440722624526) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187973) (lf 3350935) (lf 828750296124751898) (lf 1187973)) (node (lf 3959791659) (lf 1035953267547095140) (lf 3959791659) (lf 3959791659)) (node (lf 7047028805) (lf 139651802185806) (lf 7047028805) (lf 7047028805)) (node (lf 16712016041) (lf 846777891659677752) (lf 16712016041) (lf 16712016041))) (node (node (lf 1204243) (lf 3457387) (lf 8117450188125295378468) (lf 1204243)) (node (lf 101716973625493) (lf 837768490630152236) (lf 101716973625493) (lf 101716973625493)) (node (lf 131406606491847) (lf 1130504670935449612) (lf 131406606491847) (lf 131406606491847)) (node (lf 130857723101360) (lf 1044959921408114758) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 50031738707979) (lf 125353251864620) (lf 8191345269503022563398) (lf 50031738707979)) (node (lf 1126003273486450858) (lf 7084387492795500675124) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 999917878962176150) (lf 1022431474555158548) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1024123) (lf 720654007852548110) (lf 1024123) (lf 1024123))) (node (node (lf 1297054836638023696) (lf 1144019867394883648) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 4362477601) (lf 9371972912422530613306) (lf 4362477601) (lf 4362477601)) (node (lf 140202699612319) (lf 1022425977802244128) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195157) (lf 999880487445151764) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3244321) (lf 792716001010728982) (lf 1138823)) (node (lf 55528357437477) (lf 1026933973664432206) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161584323) (lf 1035933474257272896) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1130511269615927332) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3211601) (lf 999903577189629978) (lf 1155085)) (node (lf 61026184060943) (lf 864777994169073694) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 136353804124246) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 1022424880169648188) (lf 2056431) (lf 2056431))) (node (node (lf 810731505810817156) (lf 3441021) (lf 8117450194722365145136) (lf 810731505810817156)) (node (lf 104465954128038) (lf 117653516222508) (lf 104465954128038) (lf 104465954128038)) (node (lf 14027432081) (lf 1130485979371716622) (lf 14027432081) (lf 14027432081)) (node (lf 1859763) (lf 6493893502061884063756) (lf 1859763) (lf 1859763))) (node (node (lf 990895282853150860) (lf 139646903238702) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 139101174472885) (lf 1026919677798547508) (lf 139101174472885) (lf 139101174472885)) (node (lf 51133398212635) (lf 1022424877619511318) (lf 51133398212635) (lf 51133398212635)) (node (lf 9335178535360133824700) (lf 8191075022739054264334) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1155205) (lf 3391789) (lf 7674566193072293806102) (lf 1155205)) (node (lf 10847144907794660253702) (lf 14362402902) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 112163408068740) (lf 9298185939426093072448) (lf 112163408068740) (lf 112163408068740)) (node (lf 65427989127207) (lf 1130506871703568422) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 113810124955787) (lf 3342681) (lf 8191183119025716002848) (lf 113810124955787)) (node (lf 1466419) (lf 8043645194133278556190) (lf 1466419) (lf 1466419)) (node (lf 130306960662733) (lf 139653278580836) (lf 130306960662733) (lf 130306960662733)) (node (lf 2072813) (lf 1130531062436134972) (lf 2072813) (lf 2072813))) (node (node (lf 118208171532435) (lf 86870478667806) (lf 7969849227131725791292) (lf 118208171532435)) (node (lf 16711622837) (lf 12080021550) (lf 16711622837) (lf 16711622837)) (node (lf 48933972254741) (lf 1130511268139532302) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712114357) (lf 6936768482219049484300) (lf 16712114357) (lf 16712114357))) (node (node (lf 52228882915343) (lf 864793392096739386) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115691405471) (lf 9371981916323250487348) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 103360737280026) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 7969822180245194080270) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335877) (lf 3522869) (lf 8191210135125922136086) (lf 335877)) (node (lf 11879653543) (lf 16643981317) (lf 11879653543) (lf 11879653543)) (node (lf 127008023109831) (lf 9371981929517390020684) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282128667113555558440) (lf 1130507971886301232) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5436219409) (lf 3359079) (lf 8560262115688654241824) (lf 5436219409)) (node (lf 31339638464533) (lf 119857371365406) (lf 31339638464533) (lf 31339638464533)) (node (lf 61029271347279) (lf 1022395190134030348) (lf 61029271347279) (lf 61029271347279)) (node (lf 16040911055) (lf 1022438074846249028) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805780631) (lf 105562042269740) (lf 8191246185913173721150) (lf 10805780631)) (node (lf 32439015923739) (lf 688174) (lf 32439015923739) (lf 32439015923739)) (node (lf 103367511432038389123694614) (lf 1022407285298987028) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66527500640313) (lf 675618011176157198) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122606218043535) (lf 963875882433953856) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738356162593) (lf 12482936890) (lf 35738356162593) (lf 35738356162593)) (node (lf 52232909873183) (lf 1130493677161185312) (lf 52232909873183) (lf 52232909873183)) (node (lf 3178765) (lf 8191246159524894654478) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384593) (lf 3195205) (lf 891800691847462938) (lf 1384593)) (node (lf 102266058326154) (lf 1144039658604183652) (lf 102266058326154) (lf 102266058326154)) (node (lf 1663051) (lf 9372081009808703979598) (lf 1663051) (lf 1663051)) (node (lf 1007725) (lf 1022424879901212728) (lf 1007725) (lf 1007725))) (node (node (lf 1812127763) (lf 3482023) (lf 6936768496512700645414) (lf 1812127763)) (node (lf 134702322458773) (lf 1144013269854748716) (lf 134702322458773) (lf 134702322458773)) (node (lf 8781650092566125297862) (lf 1130507969470382092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958547) (lf 1130524466708447312) (lf 958547) (lf 958547))) (node (node (lf 10404369013426501148682) (lf 138547525812268) (lf 8560289170271767347292) (lf 10404369013426501148682)) (node (lf 35738222026797) (lf 9297996781644673400884) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777753) (lf 1022439171136667668) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 855761998686928910) (lf 2072827) (lf 2072827))) (node (node (lf 1297071879269580816) (lf 13690830853) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 106115691389089) (lf 7600977398250670227520) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202699514015) (lf 972865487086747680) (lf 140202699514015) (lf 140202699514015)) (node (lf 3326229) (lf 8191075026037589147668) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204363) (lf 3424547) (lf 882787994900316182) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 119855827861588) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 8043744292016778559552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 1130517866685792292) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887797121270128132100) (lf 3342673) (lf 999917870841004058) (lf 9887797121270128132100)) (node (lf 91277957943849737030778894) (lf 1134993975837835294) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132727140421) (lf 9298194958719975735382) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859755) (lf 936852083230507068) (lf 1859755) (lf 1859755))) (node (node (lf 10256524826167014998022) (lf 3359103) (lf 8191345257408394657840) (lf 10256524826167014998022)) (node (lf 104465551376534) (lf 1144034160575987756) (lf 104465551376534) (lf 104465551376534)) (node (lf 6107603027) (lf 1130491476929937422) (lf 6107603027) (lf 6107603027)) (node (lf 8389599349) (lf 7674485122781442850828) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121435) (lf 864790093561856052) (lf 34636831121435) (lf 34636831121435)) (node (lf 1564735) (lf 119858847760436) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 1022435872735952918) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457101795695841518534718) (lf 7969732108252646506510) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 122887) (lf 3408175) (lf 8191093041535610290198) (lf 122887)) (node (lf 1384489) (lf 1144031962157006934) (lf 1384489) (lf 1384489)) (node (lf 125358017388676) (lf 9372081002112122585152) (lf 125358017388676) (lf 125358017388676)) (node (lf 108203214782563297027211302) (lf 1022431475763118118) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 927828394321764486) (lf 3473755) (lf 7231979448788838760480) (lf 927828394321764486)) (node (lf 1482931) (lf 7600977379558972555294) (lf 1482931) (lf 1482931)) (node (lf 130305886822541) (lf 138555109113976) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 972881979761164350) (lf 16980484301) (lf 16980484301))) (node (node (lf 1253401) (lf 86870478979102) (lf 8117450201319434911804) (lf 1253401)) (node (lf 16711622825) (lf 1135009369000722478) (lf 16711622825) (lf 16711622825)) (node (lf 102762974708232082422267924) (lf 1130517865209397262) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523817079) (lf 8117423153333391573004) (lf 8523817079) (lf 8523817079))) (node (node (lf 52231030431767) (lf 12482723845) (lf 52231030431767) (lf 52231030431767)) (node (lf 140200686117023) (lf 7896071256936496496698) (lf 140200686117023) (lf 140200686117023)) (node (lf 68725718556749) (lf 124807723647002) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293443) (lf 7969840194643703595022) (lf 3293443) (lf 3293443)))) (node (node (node (lf 335897) (lf 3309881) (lf 8191237156723686408214) (lf 335897)) (node (lf 12416524453) (lf 16912449541) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575865442438) (lf 117661569302606) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15638257893) (lf 1130512369932877872) (lf 15638257893) (lf 15638257893))) (node (node (lf 14026940559) (lf 3178857) (lf 8191147092427720228900) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 138549069316126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644899552838074382) (lf 124803965206540) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040730801) (lf 1044959921273897028) (lf 16040730801) (lf 16040730801))) (node (node (lf 12416393365) (lf 112159246352428) (lf 8191345265104976052286) (lf 12416393365)) (node (lf 94905178115550791936065562) (lf 15435874350) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610110881991) (lf 846758100450377748) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905641107641) (lf 6936651389728249266190) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 999887088878010510) (lf 12885426183) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 35738222010401) (lf 9298140900131284402234) (lf 35738222010401) (lf 35738222010401)) (node (lf 69825364418591) (lf 1022418281220735008) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326221) (lf 8560289127390813863950) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006739467) (lf 3162439) (lf 999887084514967578) (lf 1006739467)) (node (lf 33538393350157) (lf 1144040758250029158) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107553867) (lf 1026940568519524436) (lf 6107553867) (lf 6107553867)) (node (lf 909387) (lf 1022431476971077688) (lf 909387) (lf 909387))) (node (node (lf 12013723795) (lf 3473779) (lf 8117450189224807006246) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1135009369000722476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8781650092566125265038) (lf 1130512367516958732) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811091) (lf 1022438076188426328) (lf 811091) (lf 811091))) (node (node (lf 12684894349) (lf 105562176487470) (lf 12684894349) (lf 12684894349)) (node (lf 68723570860077) (lf 8043645206227906461748) (lf 68723570860077) (lf 68723570860077)) (node (lf 12691900403601495457816) (lf 137998775828502) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2072701) (lf 972855590743392270) (lf 2072701) (lf 2072701))) (node (node (lf 12953329817) (lf 1026932874152804428) (lf 12953329817) (lf 12953329817)) (node (lf 106115557105825) (lf 9298077853035035983936) (lf 106115557105825) (lf 106115557105825)) (node (lf 1144036915530023070) (lf 1130524463487221792) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277079) (lf 6936804515414115024916) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p40651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29345398a75186e2bd403d497385d60d3438387650cde27944e2897306fa32d24f2c77907ca0f9c1f08e4f1bc2271e073928d0f5a29cc53a807a938b1a5c3be8bc5138e271494f8afd00f525ce38986970e0e279417e803912e629d461b807b25022bf63778af581d210324b9c37f160e00e44b9807b2502080420649e5975e0dfc57a434d923e19ac1a6491f8e0e1d8c0b38764869b0bac3bc8cb5123e0d34945491f8e0e1d9c0b087130e0e0bf45d1807100f21df4116891f06fa0e1c57e491f8e261c1c17e8e731ac6384416b8ba285d71dec3bc870705d632d494b8767123e27942c3816525324a746518c93190217442dd8e031bfe17e428885caa5370e7c20552998e0e1d9c3b2866f0ef21a5c3778cb70f5a4a9c61549e58e0e4a5c3b2866f0ece0bac65a87790d2e29343779299251a1eb495389e313c94a661599298949b1c1c3b286650cde1de4373928b254203a42058a4d196d489602087fb0241247e94b82eb196a1de494d8cb7079607a438387650cca19bc3b383730d2e4a9c377840b073e247c526c39f0ef61db43be8be11962293c5288ca30d861d1403d85150a2e319c62585d508fe1abc2de879f12462454912827116b9247e2bb877b0eda1df42c38be1196229346518c9319021b0c3a285d10a3a1ca42dd879f236a230448f82b902d647bc49088a10a794a9e38983f125464a960ad8318a5470acc950ca4f14a201ea94fc9c7138a4a0294ec779196d4a6e1758cb525331de4945529785d64a5665a8779067a4a2e9458cb6a5270cdc1ce49e5a51a01ec3d689e4a52316143e8c0650fa222d2947c7cf120a2262946ca7714f201ea945c7ad18550bae34b877d0e0e19ac17586eb0eca0fec1ce52898ef21df41e4528781be01ea0e1c11903854a16209845ca507059c03d48c18e8e1744290859f1182232c435892906ba1a043cf4c618baa3182175c70f0e6e19ac3b282eb0c5d4a0615982b100f549fe137837f06b949f61ae85a524f721b443888c2a4f3039c1015277921622a293ac8cb112549ce0b3826324e303ac03d526f90e221b246ec8f711b9222e344888b10d149b636680ab24d70a9414e526988ae1912933d1ad122146f63ba83a302d649941ad8687237949961d19182a4c7037405d52618d3a1c542d9525f889218ea92ec6b70f21496e131834ea4b31df416383b506e1495e28884faa4ab12142605225917623ac91252538efa45ec1b7917d059a0b3c90e4805921a2012928c819249f1f44032517b8efa1a8c139827522f5493640b924b920a216a924c38b246d217e463885ea48f14842aa52458c8219c23e4c7c91069490e35c86e8a48323bc344523f8da21e8a916c48f2459486e3be8719059a0b3c90d85b4a47b14d48ae49138efa16bc38c83708f871f0c489523b858e211a45cc921117148e61c9877d0d7e17243ca52378efa0b1c1e0836aa46b1df41e287a8a467099415a52318efa4852917c13b063d48b636986a4a4571244246802a8c7f182431f522984b6095431752278c22185411e52258b3a1bfc34448e98f9223a434452238f1248863448911124223a23e2c7c51181487e48a88baa43b125490dc4930055122e2458487005546ae8d588baa433482c49252178c26185401552158a4a17a42da52139232223647b888ca423147c2dc859ca41f183c39c86bb0c5d211e09d83188f8f1f1c42352058ee209ac902520d8d5a1a22905c90b11b54826138829aa3134624344520791ba23dc455520587520a94901c79f23f60a6a900c689117e222e47b88ee8953167425488b91242222a8ffc8b912422442421c8f7108547f63b88271075e0a7c3cf91fb908623dc49351f9818202fc00f8075027947de07c8116a3eb0f4419551f3865e019442e87d191ea1f428f8c41308b50c0e01d8255041608a217cc2f90e1a0c0a8f7c14901e6042c0f891ed8fde47ae487881482ef14942d7417582ee00040ba51e9819a07b28f3c0fd01f61c6a8f2c2bf0631478e2ac871aa3c300e40af807aa3bf184432186a4a3bb082c113822523b71cf417e51d98416089a8ebc2fd05f21cdc39e82610ce147561088276a3a7474c22f845d09ca104c26051d389d611828e8c167239f012c12c807aa39b093c1ee832aa39712243524849921e21222b2c5650e354726026807aa38f05e40bf83009047243c41151c582c6080c8e1c3f708020ff4881487f921a21fa8e0c76f237e16841ad88b90df21f244888788a37f1dbc431886b0f921f1448888c10b3e168437b86790f1107161d680ab038946f638185a2a3771ddc35d87390f2146e61a5834d00f546de39487710e8e14748dac6750f1224443e4886311f20d6434287048ceb19d433d91b38e0a0d648d8c8fd1216219a8d7c0750b1546b64908862a3571f0c4915179a2f216d28c7c6070e5e1ab48c751a99172147c21587c9114214ea8d3c60f0c5946963fe89050fc9468e10982a1050946861508288a33f1dec24485b2a33b0d1417e519b82d60d828ccc77b0a4a179424785aca32f1dec29285e5091e16d28cac92310cb2454432519385720d628c8c607231f086430f518d8fc2243444a518b8d12248c8c4c91511d5461e3b9851f0b7616728c2c4130e6a10ea8c1c77302d60d728c0c921123d45fe3e28928a2fb16cc38c836ea2f716cc8bcc52b0a5a00aa230c41908c1) (ReplayFast.packedGroup 6 0x326c56ac449197929ee3bc8a7b15932b2463785cf19352b262e885d518bd29ee3bd8779147b32ac496cc630bb6323a46dc77b0ef223666198c250ba2308214bc77b1d1639ac7018da91af23bb412780d3008200c44548f0d09660a5c76e48a9984a16ec609408991de1994337864d05d61dec3bc86970e0e22a43778a3d0ece299404488d914f601ec2c3816511b614444964a7b81d2145c46d492d8bf2117c57f8af51875236e30b877b087e172c46d8b0711d732a462885b9190d23663838767165a1de43be88d900f6145447583c891b3161c46c48eb8b9a1c4c3888b77027615d418d8bff08b5236e3bd8afc8f6b492c425408987961c1c3b38a650c2e2d8c04480df00f604fc2c3816502c21ed446cc77b0ef221366618ca90ba232623dac77b0f6a1444274843f0b9635e476e8f0d0a72321a3dac0df0ef61de405e80bf0a3217e403e808b0332125c7358e031af2343c06980310c7b02740f6828fa3d61f62044c7070ece2cb43bc877b14ca0a3c1e586170e9602243da884d00f6030c07280e90a2a145c46c82931cd617e42af843f0c792366021877b0ef21d2c68f8d2b1a9a33640a782450bf200bc2af843f1a760a5c69b484d8e2621323dac7070ece0a3c38987b516ee145403d884d82b60c6a3dac77b0b0e01ec0728517087e172c42682931cce396c3da8cea909b33646a48d370f6b1294628463d8086393c6ee8e5b1cbe09140a78035052f118c8f9428f8ef61de438886a10d2e0c5411e83bb00520a5c2ff845b051e15d45bb42978a2a01ec2c385fd08ba1402147c77b0ef21c442ff845b1a9a36a46e885751dda06bc56a8ae708922b22044c7070ece1de453d8e311c5a34941278297051e330c3bd8ca90eda1d2c65d80c9007e181c3a2863d11b2236c48a890b11d624943cf85d90baa1ed44968931121a23d43f0884d015e0abc044920c965b1c1c3b38a7b1cae2cb4205816501d201ec023804b1a6638e41498994965b1c1c3b38a7b1cea395c1f58c3094f71c4c1cf8a7b165a4a9403d4b2d873e03a42058b2c947b28f419e8b2d8ef21df45968bf5167e0ea45e34b2d965a0ebc1d28b4c965b2db41d08c3e94f70e7c3898a498092012c18f4a3d867a23bc332866f05d629241a08a3c949330c434b88a90dde145407488ef0ec21994337864d05d6185c303877b0ef21db4388877d176a292419b830b045a2cb453d8aff0bf2358c5fa8bbb16da2ccc1ba82a51ca929ee38885cd0ade2dda524c77d252528f63b086070ef61de43b687110efa01ec8e4804914922a1c4e58a7b0ae21b0c3a28a3d0ba2148419b879f1366249415c8c278e5e23f648588fd0e092bf657e8c26992324144594c779026319648687e098c307bc607c8b317e3241440b4bb59cae0fbc6f54aff95fe380a5bbc77b0ef22ddc6578c770b9e32825bbcb7718c232425bbc5d10bb6319257fc3ef1cd52bd63bd8779187e309c6078c230baa2bd2454c8ef05d61c1c454876706822bfa596c77d073a2cb461d8bf116ee2ed26b1c7450d8615c46b1856e9ce71d1436184fd09f6358e2e684410f3e486431d4b7786ea358a57fc7070ece0cf433786650e0e1d9c73983370dce1934303876d0e221a8434b877d15fe01ec8e48049008e272c53d899513da26cc2b884fb0d861d141d4827106ea0ae451e8a1906b2497c46e886895ff185c3be80c301ce03741ce822d1d262f1c57f8b7704320e047084e938efa0e747498b09170a0dec6b14e938efa0e7459383a50ef21df41bb8de71d463aa47088d311d2605442388033042e00fc1e4806503321f3c482881703dd39ce30b87790efa2fd45438341250230fc5998377066e0e741168bbb1ac7086470848a98ef222a46614c1b8e92154c903863a97ff00a411e4897912e2ebe48787d8960f3a1c1f68dfe95fb306c5ff842b0b723b6257ac4491dd922a63bd88a91951293606e807a915323bc3b086e70cca19bc3bc876d0e261a8434b877d197622a42c3815b193217443a286c30efa2f9c150876d0e262c9c5b1826f075e480c117831a9153299403d80dd115217342ea84fd18d922a65f38a65250230c41d28b63164e1d143618577240a1e7c117892512160c6c18b88a9023227949238c9893cb161c940858b0792276609d831a92e7059448fc0e700f523be17586970e0e1bac3748765123e098c07588ef14c2299403d48ef8e0e1d943bc88ef067a27743d68a6892b30dfc1be894e91df1c9c35480eb0e0e1d94131891f0c0e01ec4ac833d11dd25663bc89558f5a29b2477c6970e1e473c323826300f616664f3834d8ef227c43a286c30ef627643be89b70eda25fc1d78271066e267c1be82b906b221a4433886d11ee242c43888ef11fa24ac34487050b321e7a175c70f0d2e1df438382eb069a25cc33586eb0dd218b43b2862f04c603ac01e807b239e006c026864715ea29344aa89b713ce27941bf895892ab1a5c3878647009a1de43be895513ca1eb453f4955870a0de44aa4a4d8d2e1c3c323804d0efa29ec4e589ed149a279257ac263068a0892526c37712ed279675b8e370c723a724e3c66f0dd525ce94a8972938b03a403d4973869a0bac3bc87070eca19bc4b98e73138a0fac1f68e55138e379a4e2c34d0e0e1d9433789c513ca29cc53a9281186d27963bc92a325152716175834d0e0e1d9433786970dde)) (q (ReplayFast.packedGroup 6 0x1994269845b0046180c6fa863b24c6371469f819d13e918ee33291f11d9e1c1c33789e71bea117c2a2845b0052008c3bc87130efa1d2c0cc863b047a390402187110ece3bcc0a8846d0b0622bc48687f9061604946ce47118ec2279231dc1991bea15143a58ebd07b618ec69f80c70e223bcc2af856303c91c460a8846d03ea303c2c14603899a23bc33282eb01120a5c2cc84d308b6008c34b86ef0c0618ee06e80bc8c0723bc3378089052e1a5c37782eb0b32134c266866508be116c01186030c7627d4175860711de022414b86970dde1664269866f099a199422f845b0046180c31d80d50a8a19343bd87790efa1d2c51f855f0ad61c443d68a6b17d232ac4eb8da11b96050c0b681ef069a04824ebc0d508e205444eb47118ef21db4388877d186630b45e18d63149b0ebc5a34a3f8e0e19bc4f38a118276077a4fac779157218f63d68ae08c7718ec26c81a11a3518ee31d8d4d1a3615ac0cd8d168c77068c0ce8d7f0ad63742301c4cd0e0e279c31d86030332498c31e49e792e6235c3b3463d9c0636bc68f856b035e360a31dc7110e0e173426c863d0ece15bc46b81590c7518f64b985870c77293468f46038e0e180c3b389730abe380a301c5450e961d8446b8dfb1c0611c42b58d830082051c2c188af121a1fe409080f71b5d134e17588ef01120a5c2cc86970dde1aa433786070c76134c31e8602916722bc3ecc90d0ff1180e38387670c06134426a84cd0ef61de43ec80dd0bf235323ecc7071a661d9a301c8d70e963bcc6fa8d3302a2119c26686170ef61de406180e301ba340c69f802f00fe136c77c8603033207bc40a8817121e24143ec88b3013a161424b842b087e3b3a31ec8ef0cde1a5c14b86ef05d602242cc87070c0e1aa431d84d30ece235c388874b0a8a15c40ac807b0186038c06e863d1de637d423381510b0622cc482881711bb0a5c477866f0d2e1bbc17580890b32235c6fa81f703de0f6c0cc92891d7918f630b846509aa351468f8cd902a2160c45989051132143c24b84a1087e34da269c6650cde1dec3bc876d0efa1d844b988dd0b0e01ec06180e301ba284431e84d509a6133c2688d1f07da2f0c6928b47184a461c13892008c7b13343bd87791bea340c69f83ed029e00bc03f84db11523be477b85ff0b96066424b863c91bb13343bc8ae70f5a30842248c2c8c770bac4778089052e166434b86ef0cca19bc32686070ef61de44f3876112e639f46f883ed185a30cc6128d250d8a1d142ea847f230e18ec46e88be93cf0a5c77082eb11de02242cc86970dde19bc30b87110e0e1d2c3b38ee508e2235c6f880d502a2279c2a285710b060564459807b120a038c44c8cff0a1e128424b843f1d95279e266891e93af31842c1491f8ef61de465048d782c6247a2ccc6970dde1c9c35486650c9a181c3bc876d0e221a840248047009a13ec2cc837315ea1d841fd857115f2279c36289d708923b84772874924be235c49088cd1222186c3c484210b6e127c29984c113e923ee48a88fb0e09275e51f87ad13ad2be63bc8a1b0f5a2742508ce8109aa34aa2ccc04b00921c4c18d87270d52199430387790efa1d8419e8a110b3227343d689b68b330de42cc4a118e22012402685710d42011c34b84fb1d463aa46988e9d1b2613542a68a10852f0bac04488ef15fe0a5a578cddd15f20df45784ddd86fe0e1c5b74bf183de0d365f887fc852f1c1c14b87670e4e1aa4332866f0c0e0d326d2c0d303ed35e601a853717fe04346a4c8b114ff243c3f749e794fe1eb44f34d3b86fa46da1a6c7791a6629544aa833d069934ce1a0807a9a4b3224687c7ad18252bfe38382eb11de022414b87670dce185c3bd874b018603a428a8517087e172c57f8f011db2399c6ff83ef1a1e10ac19e8bfa9a1f05443bd877917fe31f462e8c89116617544828b4d102e17fc0cc81f499d732ac2de8c52994317e465048498fb221241574ca194f63bb2634c37d15f530ee57b837d16012ffe2368584960f2ebc3e6484b902e07da14bc6e70cca19bc30b877b0e961d8414b80c301ca03a406f85150a2e212c21f85cb17fe2d3457f8b071cce3a1c6a48dff049e06ac596c14f03ea2cb440b4bff8ac22ffc2af8aff1dd12ffe57f8045160e3b646d28e671d0e00d42318145176b093c8f94b4d9e1a2bfe57e8bb49097030c034877b0ef217e422f8a7b1a1e2bfc7458e6b1dda380c6a6802f00fe093c022814f109636a40d18bff05262d347244bff855a02b442788c70fd12d36022823d005247cc21c84631db9212e425829505263b1418a8e489097093c06182ad10962cb6482885b065d0a5e3b086e70cca19bc39386a90ef60a5c2e58617087e1d2c57a807b027e161c0b2815b169a2cb45dac77b16ef31f42df8c48969b2bf4596ced91b4a399c7438dff01a62cb40208b07049e00d411e802923e611742318ee8965b1c4c18d4afd8b7a16ec6224af58e262bd214bc7130a220a5c57ac04900960c6a221c0f102410a5e3bd87790e9601ec09f858702ca056c0b085f908be29ec7458e6b1c0636a46bc8eed15ea2bfc14b840b081a0e7c2214af5994a318c2248c8e88870dcc018804101a6093c53d87790eda1df4573844318be31a422291f2888700c423f844318f22f6c64a85bb0a3e1d148e091b503360ae48f744438082110c8f94ae798de) (q (ReplayFast.packedGroup 6 0x9c48c94a97a05a3e1c0d7906e93e7199426949ef93de2be453049ef811227bc534807100de48fc2cc81d3040527be01e80b113de293a14dcae7045e0a8414d49ef94c20b4404489ef073a27ca4f7ca9713de2be63d689dc95cf199436786ea93df1aa4395876f007200dc4f7899712f20e0c13582a504320a1441e8871123a1e242db818e952f0f0c2cc4a3f8c3e0b843c48539146128ae515913c912323dc4484a2b8c3244d250eca1d0572270250ec9c1131609c41ac49f3807200dc0c6455b8ab61c6a477c21911dd279e15c82dc8fc31cdc3f049e5807200ec48f49d785ba234646888f710a9247e1a2839505f123be39786070d5a0a9413583810c3a237614288db919e242c41c42eb854a0baa44ac69b0ddd216e42188688fdf46c438247e1807200ec15f833705fd1db610c8e0e8e2709047254711960e0192050c065160e0282350c33d076a0c5a34bc4f309ce1ba2316c5110dd1166636887a48a170cf41dd840a89a71b3c32344398bea48fa175c26b053507d619e87648163183c39a866b0c5902260448a61016202243d6877914d102c60448037007a23bc32682eb0d4202c426485b714c225a4354803900761c4c383843905fe0d144ee40b18cca27e453086ab0c9a181c3bd87790eda1df439380b103e910e639386070eda26b41c382190f12180c30e429791ee23420fac9bd12c227cc5188a2b143a0dfc13786c308fa16f491140b18e4e1aa401c8037007600f4303876d0e261c1c21585bf0c3633ec6b48e17119e242c48b878906e60a0416c8301129d0226477866f05d61a5c383874b01120a5c377859913ce07d405883cb05664a048dc813f0ece37840ad81611b06355448f803101e21fbc6eb40b1852e1c1c477866f0d2e1bbc17580890b32279c0fa8df509a6185c3a580b10332142c21c8de112d601ec06180e301ba1c446718d1f05a200fc03f80af0fca1f84482890d10b62254286806300c20cc221cc66f08711c463be8af1073a379a285c7070cde279c6fa81990e0e19bc4f3850b08731d8469980c301c6037421c8ce31a3e225403f803f121a1f84057450b8e0e279c0cc877d0e9637841f08de712d601ec06180e301ba0e746718d1f05a201fc01f80af0fca1f84482890d10b62254286806300c20cb2058c1f509a61c1c477866f0d2e0a5c37782eb011216644f387790efa142c3d680b1079237aa058c7070cde279c6fa87790efa0f546f087611bf611c45738d1f0196143444a890d0fc22fa401f83a3074202c2285c7070d2e1bbc4f38779251237ac619877d17860ec455c41f589a60bac4778089052e166434b86ef0cde181c388850b147e0fb446e81f503321dec3bc89d701ba01ec2c388db0bfa3be24ebcd3f033a37120fac3ed1572053c1f6866f0ef207d44f28c3283eb199432687790eda1a8434b877d1a7e031c0fa8813121a1f8401f89d7016127963be80dd00f6161c46d8bc31df2076c5a383af1d792376175860711de022414b86970dde166426987110a1628fc0a783ed0aee1994337864d0ef61de435080d511ba037403d858711b630846048c33184a30b429086c31836110423284f70a1a17f444d819911ea20640fa48dd85d6181c4778089052e1a5c377859909a61c442858a3f07da199432687790eda1a844f2450b8e22134c38388ef0cde1a5c14b86ef05d602242cc86170ef21df43b38a971a66030c07180dd0a1610e444a889b121a23d43f0881911ba34246a2803f00fe02bc0cc81a907923b0a46ec15103ed142e34b82970dde0bac477866f0112166426987110e0e1d9c69980dd01c6030c3bc877d1de6340c69f8151007e01fc46e8813121a1f84057819903520f2475e44398a1a142c238846508d6125c7728ed5082610e257ac50d03ea226c47a8818952f0f9c1ed8a9715cf037469947cf920a1f3c0324a97952e34ca555c89f03de21bc40d4a978efa2b9c54b92931d452a5e01f8aab152e06746de4ae78efa4a4c6984aab81c6030c01f8a971d8633dc238807f0a1a46340574a9781861df419b8309045a0e7471b8ea91c2209042388151006629ee286928f00c928fe332866f0c9a1de43be87611d0203544b5807b01c603746778d2b007e01fc51f83db1cea0f240cc80af0fc22434409889503de01842864a3f8ef21db4350869713cb1df44f249f5952e0ebc55549e5968e275e6048c33185a2f0c1d78e7292d701d415a471189a60bac4778089052e166434b86ef0cca19bc32686170e0e1d2c1e582b3250246e409f87670aee161c0ad8161123e1c4474080d503ee206447a889b0a1a142c2358497087e39e248fc6170e261c1c11687f9872a0bf2388c7130e0e0bfc3888d9d1ae2387c07880310fdf0b5c125833110b2243c3f7810a8e231dec3bc80d50e22361c3fc850d113623d440c81f50332069c2fe8e268ff311942358e1b250a385a388c6170c0e1dec3bc871108ca11ac3fc82d717362eac5cf8ba50a421b0c2e88c1a8ff335a46b6841308751c4612580330a1a2264482885b0f9e0cc4032821912d5180e467890b122d134e30184d28c77056403d4603899a0bac4778089052e166434b86ef0cca185c3bd87790d421c1c159928123721d9c2c3845f0bf229ec48f8ef909aa353405e8023011610ec26285cb1699134e266870711de19bc34b82970dde0bac044859913ce) (ReplayFast.packedGroup 6 0x1b2c8fe4903809a474a480c77d22f923fe3ba919a91f31dc46e548f78ee234fa47ac3851bb923ce3ba8af88887010422144398ef210e246bc26311ad1a8616386a091e31dd493f48e3809247e2470c77324210d763ba835c8c37181c30d410b8062042a10ec0330439087e019821e843700cc10d442f806a10ba216c035085910c601a8430813f00bc04f409b805e026a04ec02f0139048e02081228243010409041278082049a092c0410249047e020811e821f00c408740ad807e02b2057c03f015d02ce01f80b28467010c1194235808608d2118c043046110ce01a8432846f010c11b410d80620432226c0450899113e022844e889701142254453808a114a228c04508a120de48a8836903f248440f47d392421f4a3dec8f50f7921e647a8878905f23d4417482591ea20923eec8f50fb9232e47a88e28fcf23d43f3489b91ea226a442c8f511091eee48287ba91072414470482d920a20b23fec9050ff91fc648287f090e32414441485790e2215a41ec8711079204643888108823232c20848ad919622b2453c8cb114d223e465888e901f232c40748e791ee4902104c90b0411233e485890890a7242c42948a39216228a464c90b119d21be43788c8918b21bc462487d90de21f2472c86f11cd22de43788b6913f21bc44f488990de2222463c8c711c9213e463884e9063231c4184827918e209a3dcc90f0f7121de4878876900f243c40347b7921a1eda414c90d10511c16481870491db2404382487391fe1c1240fc8f90e091a264798688903b23c434447d591da1a22208c8730821082640f82088fa7207410440658faa01923e6c7d300c91f2e3e680648f831f2c032400d8f8200323dec7bd00191efe3df800c8f771eec00647b98f720032436c86d10e2386e495879e917717641d8816b06b61c0c3b8835d0d0e1bf4340879f1246245445d85a486b31dd41ac43618eea0d821adc77506b50d7e3ba835e8f131dbc3c4479f8ee21e7a2d0c7730b4116963b985a48b3b1dcc2ce459f8ee6167a2d1c7730b451876303861c8c3f181c30f4419809a10622ccc7790b31134e30884d29a13144468449338d7224ca044c7770111385e3bb925c9c231de491f4e038c1e48a26ffc03923ed37ee02691f09beb1dec90a41778ef605da6f8c25523b108f6025823c88bb013422e445b809a116a22cc04d08b1117e026845e88c3013423047a78ef21e9a3d2c7790f491e8e3bc87a28f531de43d442278076089a2d8c77b0b6116be3bd85ae86e31df41b845b58ef616d22d6c77b0b5916ce3bd85b28f271ddc3c9441f8c26107a05ec0470179030602380c08c971844325413d809204f205fc047017d02e602380b88177011c05d40a7806e029a08bc039022d18be307862e8c63183c31846498c221922323c6110c8d19163088644844b00ec112422d807608b2114c03b045108ae01d822a886f00f421b443d807a10f221dc03d087510fe01e843e86d31df41b4436b8efa0daa1b6c77d06d90dbe3be836e8c67183c31947978eee1e5a3cac7770f291e463bb87908f1f1ddc3c744e3808e138a657c76f195d28fe01d8a3e81631ad40584deb8ef649826f3c04b244d378601e91849baf0dfc6e8c16b237e460a6e5c3b30bbe34fa3dbc7b70019371605c809101261a9220dc45d0c26106c38d4dbd8e36040c6ce4daf8d3e09d4139871b1b43149c294802a9b3b1a7c6ce4d79829a35e26cec69d012a485a6c9c31703b20c6a6c3cd8721620fac8564d8787da0fbc8804d7f803e14ba449c7710d9213743cf917f1125138e06f84e31afd106620c845a9b071c243b14d7f812602ea6b8c7350cd61d8a6b6c6ad1ad308641424d55858e0f049174d4d9952176456f4caf8ee61dc46574d458da6184433292689a3f347c02685729a7f1b1c3a2879e993f1d143a38c9e9a070d046814d37a2ee43d430c916a9a630d04099831a9a5715bc692c70b0ecd347e2b9856f0836116a68dcc6d0baa32a268bc15b02b21d9a684c6d3090a13f2681c33f00f533fe337833f0ec932868538ff705ae42da51fc06d003608a250ed0111eaa135480649ef9f92456c26a915692b33e3481981af20e9254683e9039035e3e52499c6d30a221bba48fc6d30a2a1bba431c341025e0c62033d181119900b64f780390076247c4d6803d0162293c4f7806712b225a44c5821914c21ac4044859913de2544135802d13820ae41d783ad12920cf44318285054207f420548638c0e1cac3b78839107a242c43888cf10a6247451f402d84d608643038a610d621cac4f7895107961dbc01c8037005a00ec01e874b1e623fe487689c105722be44318921119a20d442889111942187414282dd0f121a64128846f054e052c2db84a523e61324499495994c227bc0338a1d12a325644cd838712a128760338969143a26b267dc14b23e5287601e80b1149e08641cf876f1382287415c8863124233bc51147c98f92218a671c70b0aba1d9a033c06700e6004c0388ce299ef181c46688510c3a0b7432683210ec933be39386a90c0e1dbc46688511222187c17085390f1127ce30889f299c70cf416383b50d420c64913823d0cca1b3c3b5864519b3158c2c54ca18c0e233441a861d050a193415086ea981f0b741428b4d90aa20ee47b883a95ff11fc8c349ef93de2bfa583c6d30dd52bfe3f089ac95f3)))) (q (q (ReplayFast.packedGroup 6 0x1b3c37453958ea214ea9c9c8e710e54e463b186610ece387c3d3830b1a3d4e3e14b88bea71b186c253938b911e234a9c4c26104594e1e3308768a70b05ac94f53838ef24e0615f871aa6ff09bc1ac537d82ca4dee0748202a6f30cdc8f2537782c2162a9bac52521514dce9b6815b027a1574188936aa6e319bc016807aa6df2c6458e85bb164d4db607f810126d71d6c38d52c1804a007c09692c0a6d30a64118536785ae086a9b2c10101fe1c6a9b1c44b0fd722243f54871819602743ed887109aa112a9b0c0db039202e29afc15b0ac604f29aec53701e2043a9adc68b0d321312265c4cb0d22130a555c0d5155614229acc2cd04e60dba9abc10b06564d5642f87f4a663118c207810d266210b29a9c63904654d4606c84b509ce14629a7c63904694d363ec811f2697066405c5349805e03443e05347819a00bc02080f1268b4c3c3e5534382c6036c96f534185de045a99fc73d0c654cf64448802a67714dc207842c89ff041416b853705fe2e5a27cc4f909fd4186022804120c14ce636a87a8a66f10b443e87dea66b047c0038230a6671a2c34c84c6a66321f43fb532f82ca163a996c4690f9d4cae15f831689771cec3cb44b1896212ec3525329829a03c42a68122a64f0364992c08b01794b5e06c92d6a64718a421d532181be4c7e27380bca63b03c408642f784c200948f382f72637189c114531981021eda98bc0f302194c5604880bca627110c988c7fb261f29fc086530d8b2a4bda985c65f08b54c2610f9307846a20a44105305904e1fd2981c20704694c062098dcb0cc210ea979c07f25e54bfe3d58c30a5fb042c95a8120a5f70b5c08587f30fba209404e8003043d4be603a8518a5e702bc97987e2a5ef03dc0b981210ffa202297ac62508754bce5d7809ca5e3020404d8173100a1f5a977c08b01b202ea976c71706354bae24785ed0b694ba612e8228a5cf097c11352e581ce4b12971c1a302864b2407b87e50ffa0482970c207043e08d430b86350ce14b7e01e807aa5bb11c406a8a7aa5b718a421f52d9970a2c241bd8bc6a5af022c05352d5990616ec65252d395f60e145f352d18ba2328a967c7ef11e54b3618484d2a59703dc08f52c9810e02ba7fdc031006a00cc7fd52c7848608da962c16304052276463889c9c873b8c72186391e0d4a2606e9289124119763e688c70cb94b0e4378802a58336842b752bf84e20a7295ec20704352bc66bd82d91c512bbe06e82b491eb2bc447a837907062bba95dc0db017d4ae636b92b78476192a95aca7f0ff54ace1d992b18d961e7a957c1af1f154ab639d839105821e44349836ea5570e3495352a98e524772953c2c7076a0daa762c7291d894a9616383c306d54a8e3559200a53f0ae41ba835aa53b11f425552999166160294bc3a7252b09ac8cd4ebd866e3af2947c3c30f494a2e1389182a50b0b1c38d4f318aee3cc2911c737244534fe3658d3ea4ff0b1c1da8368a4fb1b5c22b8644a4d30864397861ca4c71a1c1b05261876a0cf41c58406a4bf0ccc15f91daa4bb1bf43cf525186fa23ca75ec2bf1d79491e39d8790a4830e7c3d2517787720e3489ed13d22ee1e4291fc7330ecd1d063a088fca45f1cec1cb8790a4530b2411e5227875a09c447f5223866e1d9a90cc67b0f11485615f833705f5484639e871aa41b05ac1af520784320b728f8c3c3058e47c43d25205867a1d9a901c51f0b3d4806215861ea3630e3c8d851ff88fe1b3426f47c78f8e1a228fecdaf06dd47e635e91f78e7a469a8fac6830b3946d639586b1236947c634d8370a3d7022c01551dd8d5e1e228ecc5790aa9474e3578ecaa3831cdc1a28766a36b0e1c3c451b185820daa6ebc6cd1bad467613a836ca33702ac366829ca32749440f6518d8f9e1f928c2c0790b2145fe15b8368a2fb1cdc8ce517988fe02ac36684dca2ef1a2c3d2513d8e1a1e9434d83688f6b05942c842af8f6a0aba89ac2c105f943d653f87caa1db01d42c850d786ee09bc1ae50a9891217142d950a785821c6a83ac091018140ce0b1807aa0231c6c806c417086d3fe639888fc9e6319343b14f0d841e0892780c41308b11c8639085210af23b9277cc42d10fa019277bc6bb0e721e3a779c92109f53bb63b883b105721e7c47d89229dd31f144764ea98d763aa2772c42b1c813b860b385909dbb0e3c1b74ed99d961682436c3b110da22ea76ac21919ed213e854863921ad0ab63e6884f055938c63558e309c8316e472088e09d9f248c90f88e09d9747fc3c44ec58d621e22761c7b90fc53af639b82fc9d6f048c3ec87c09d531ce48d34ea38d7e1e3a74ec3990f293a4e1cc87929d17186c743c53b1d03229c4694e7d873246ea2e1c6bf0b861e3a73cc0df017d39d635f87909ce7172435f87949cd71afc733c5c90f1d397e29085bd08fa167272dc25d0459395e39987649c9f147c724c47f0b39390629d8e39914622f271bc7cd109e0aba718c42b0c3538b635487889c4f09c41b04e1f8db21e8a6eec0dd017d375e13588e689f31a6427c4dcb88261172470c47d11c133de3978cf69ac71dc46b140a1805e02826e2c77524f934fe3b8920289531dcc2544c1b8ede46d257cc26f1bad24860238dc4922b182460d48c18eea2302487c77b22f119de01d91dc8ceb19dc33a490d8e92497a485c6cb2409242612791f4920b) (q (ReplayFast.packedGroup 6 0x8147d29105081e118c79b8165013e1642102c0c5013a1f6c3fe8126813f1d2c0208035008e036c0e8807b040646e411f83cb2202051409088010ff6217c5d788770f720cc404f842f040a0854168861704564372404d4f9101203c40a081050a8a110c40087fb10be29fc08685350a72442c8828165007a16443a594f51f4a011c06d81d100f6080c11f834b07960cbc88054f5a9ea420aa7ec4cd296953d6a7a855f220e16dc0b981950b720384a7e80cb221212d456085f3296953f6a4f80af22121334a7dc4b50a3153e607881410fe21ff408681210a6a151488594f782ca162aa7ac087210553ce0708f3701b63e9403f80e9221253bc84187d701ee06bc4028172a9df05f4a77910ca9e30344250809ca9df05e479b908301a2128ca76c081013953ae3ef889f0a1d53a60a481a72991539e5708adf0f562b72a72c14303362fc409054e384ce01eaa70c4e9017d514e42f8800a62305049889452a9bf139c7d254dd8bf617f436c87a4a9b702e47d254d9818a128426c92f2a9af13342748fa529ab01fc06280aea9a719ac35a86eaa9a3410c0cd9082a99f4d9409e54cd8336067c821830b2205532e40a81ee86230c4438d54c981e251a2a63c4cd09ce441ca62c40f2987154422554c1860a1c6aa5fc261239125264a5894900f550de06387e5033a50dc964532d808a4cb2a5ec011003201eaa5dc00f002e01ea178c2f105c61c6aa5cc4a5013952de9b29486a96b03a428c54b3882a10f2a58c9f308b552be272855f08b13be625e843685e701142078ef885cb045c17282f30e3552b60d39412a9571b5c32354a982924c5aa53c08d011e1a92a52c0f10ffa048aa51c15b0ac2162aa50c29901594f1e12a93c6a93f1354057549d80ee029c0118436a93706bc964534580624d12a4cc031029a11c49a25497881e18e42265495806e038403d54938db21ea2a48c375074223ca5bbc5f11c3d2bf620b843c91d72bf45bb88ea95fb2bf447544ed89da13cc352548f81e614e4998548d8a9a0482a45c0f305ae042a146c0750d721462141c2830cf60a32a44c6270605521e0ad8561027952164188234a90701e421d8027022d52060a180f703362fc408f547f81e6053429a947d821a51ee6a4857c8acf159c080813ca8f313c422c5477877a17f4300848f0b6551d611e8021017151ce1208207043d51c6133825f0c5d51be0a080f103664c4aa36c51928d71ae4264546983de47b4086546789e23c02a32c23d004202f2a31c03508da493aa30c4b3086d35ae04380ac9ab3356431c8d6aa8bf15346d5545da8ba394c1f48e70a8bb0f7c1f18e4ca5c7031c971545b866e4faaa1ec04900964bb2705d43d1c1639c416c8d5ca8b3031c69e54579aa605346fc54558282514e078811ea8a31c5c18f8a49026a3672a1dc717039e072418f5439a8723b7c2358efa8e2750ec3898e28a57b0b6495e544f82a205246b9544d8fe60432a25c0d92893022c05c5447819a5116040809aa5d3183c30a92e8a88705842c8544181ae032469e543f85b22e5aa1ed43d1ac20b4c6ab543d85aa0b5c707543b849a091c703543988e611bc7665437899a4fd2a1ac0cd01aa3402a19c2ef27d550c6021803f1a4550bea178e6d0486392aa17c251048e38aaa16cd6b0a9a3542a11c0cd0102508aa15c0f31af150a603b8075069d509e6b285371d712e0e2ca8da296f72df45c1842b16f5509606680810336508e04d828f851e07baa10c8130fb2047aa0fc49f0a663112a0ec60f0c22506e1338670a7d7183c30a93eaa83346b4428541789ce116aa0ac6191bd9504e0a18120a82321e43ff540f808a01046cc540d8e2a184430985710ade139422d540b8a722e5aa04d4090ea21d4c74154099d1a1d5478340b5816a13f2a03c60f0c2a09841144e8b8d5610ac74554059bda14dc6fc540389d24bbaa00c60f0c2610ea9ffc8c70f994ff630886130abe11729fdc0e50ddd4fc638b86110c2a4fc29fcce291af60b5c74653f79c16186473b53f581ca14629f9c7170c22185403c816727e308f418d53ef8bb62b1a9f6c5e118bd4fae12f8228a7d31cbc30c82dc925b1e64564892ca7cf377c6ea82d71aa54f969f28ddf07d6376a9f2c3ed07de3932782ceeb1e0a15346d353e384ae08f29f0c7090f1d4f7e461926f06b54f7628c86eea7b71ce43cb53d98db217dc3d453d78ba22f6a94cc34f0e964a6409147d18fa215f29eac7cd10be24229e9c467081e14dc2278581110a22d29e8c15b279f158c2c6524584b649129e6c41308754f2e43c88b4a79329fc0854dff82aa37fa9e3c20b0449192612b82650c914f163198261234d4f0e07480eb08114f0679e90e904fa443a9dfc0e301d613129dec5c524a51b7e37286df0d494eee024804703cd4ee690d93b706e1486e38c921aa76f1a8c1398275121d4e36215938ca76b12242d653b3804a08a2923c9f315ce474c12b939aa3a71b3c33286e887230e449234e5f9cbe16f48e946f3a5021bc6379868b0de12436304890ca7631ccc70b53af82ae04f29d6c7190b4e45ec1b853ab87721e929d4c7330b85486e2da849524354e9e22b856c90971f3c42553a58842186a942c77d25094e8e2448df4a74308f418b539f84ba0ad29cec2c523ce0c029cdc0eb0569279e19289e6a733129c28186e8a32310ac8c853978cbe) (ReplayFast.packedGroup 6 0x51a4022803f0342441c7d2910f0ad651e28ebcffd02920c9c8218e531caa4db431080ff1ffa00c417b802527a2163488385450ac201149b294f5221e1f0498d91d709a221fc31a8450a617030c03a814905ee03bc7298e5501be3e9401f934523b714dc88591c3a6da1642310c327208650448838621220a11b4885815b19b10c9e7fe80ef003e009c19391070c4244148ed846d08d6442c88494af221e4d7485693d3263e0504236910b002203bc013846b221252bc887935d215a4f4c8e495190ffe1f9c02e930b099a470a985c025004e4c2c113442580fe10929e9c1a708d6442402e814101be03947d28f3700fe532c212c05d175e29fc04e842502194d760b2930ea3b73ff40a08031004a4d749e98225044e0b148ed551982ca42b4a87c0ef004e543c887855f2a2f51e47d29477023d543e0d3811ea6bb0094885935d04494c7e98f8fa4aa1701d4a4a80e91e6e1284884535daa16189c30b8ffd064e441c31091050a6e0504020803105ee007c00882d1058a4d7417e87f310f2493c21980c3092e472405381631e6e0334856550b864e441c31091051ffa0504020811900620bdc012822905a20b149ae87f3249e542c17e870b0205542e00880c32392009411480271ca639540b190ad01aa031c8848fa505e2139c2948458aa0303448844327864e5046231862122090c9e7fe8141008200c417b83272216188488293d322025044a808551221e542c2c5858902ca1d2c6c391f2aa17006400880c300f6059485680cd01aa031c79b91091f4a13a49fa84970972420ca47910caa03103c02082f701de006400881230ffe2214927844b0186133403d8165215a0334063947b9e6e4c947d25411881e010417b80ef003200442a2812327921fec3ff863510ee2214927844b0186133403d81650b0e42b433880cd01aa185c79b9109085e125c9fa53d380820bdc07781670ec252f4a8880c30a8a3ada9e4c12325334cf42274621804e4c8a193c025004e544c99487fb14fe050494c935d0c2e0b4411442f78c4244041299111049643747298e5505ee1884880824521ee08fc0128327047946968d2811ea53314dc2079329282210c2193c0270c42440412590dd04a6444499191051ffa091487b95012086017c31a8641220e4f2488592990a9a0c9c9e953c98c42440412590dd04a64444012823f279208a433085890c424404129911104964374012823f2636007c00c80111ca639546d0947aa99b0594a4a53c9804e1884880824b21ba094c8889323220a3ff412290f72a02410c031805f01de0b4416282fd23ae1cdc31a8641220e103c94c910b0b1215149e4844ea8f70b2c38d53cb8c5219c294cc54d00c6017c9ae853728f547469e5857ca387526c8414621803e00640088025004e394c72a82cb23864374120824d21ee444494c864108b611746d0871b0eba491431094cd123e4742a66ce551ca6470c86e824121ee0b2c00f802500220064013824d22224a64320845d1b421c6c3ae92450c4a44143108739042a03bca80904300be1514091845b0612440c885856f2a1e179427284eb221a13044755299a386437412090f70612440c12691112a02410c031805f047e03bc7298e55220e542c19e8341066e1d743b091e722163ff42a69299265214dc3fd9105175e5332a85cee1220e442c07795012086017c2a681230ffe22143fd8baf2386437412090f70612440c126911100c608fc01294cd2a164412a66d5012086016c0138e531caa10ec21b8625092e479c7fe90830362533429a910d2a2b12f4a768f36aa274c8c882551182ce1632a85c40f089e18d411e51c39caa394c8e1950b004a08fc1788224aa1f1f6440987fb14fe017c077950f1ffa14dc086550faa02410c02f805b047e057c841834f02fa06c41e581ed2159542e888824721ee0c248819501208603f47fe90830362542aa86c1670b15542e02f9501208603bc08f87fb14fe542c168810aaa1708fc0128224a99b540482180ef2621470e1659501208608fc07780251ca6395417b8ffd299a08a48e186270c521c6c8828529210606c4a84910b0a6e4c42a84c1670ec21632a66ce531caa0bdc7fe802705a20bc419b83350a524c8c8419105299a163488554cdaa02410c02f80ef004e4d743f687d902464ca408f854b220e06bc88794791f49470e7298e5505ee3ff416595012086017c02d823f01de009411486270c521c6c88285292106470ca66816702c6442c856853703364c42a66d5012086018c02f823f01de009c1a786610ec2442c22e8537220e153494c51c38796470c85694cd2a0f50840f65501847e394c72a950122020c3487b824704824444a7a90dcaa0354047298e55048a092c12990f721ba541c888530f803200444e248b18b024c3c4585507a9124d92a82c75f26c94f269e48880aa0308fc07c950105f2009407f82fd0e7a089a8f6c10b23da07b2a81c3cb04055406a809111047e394c72a830d21ee53d412090dcaa03091c12994ffa1ee0c3488054f981763e92a7ac101004a4d94178931aa8ef067484152118a6e202621b9104842b0afc9084205882610da04fc1651ca639542db809f208607342b38561290e162407f91af0e36080c3af94770809027e0b2809f1ffa20242c5409f82ca162c0bc8f372106020407b9105094a00e42a2855f220e))) (q (ReplayFast.packedGroup 6 0x10ec30b92fb0a6a4424985c4b322194bee02080d10cb94b064448064a3b712d421b518da42201fc24b809c9df31d442c1487181aa1f42402c45909ca51e488480cb1f4910ce095911110e244242398433215a035440291070afe3ff401882f7004e4b0422c84cd1df2410c0ad9083297a476c7d2803f28ee46349644ef981aa441c01882f701de009c02087c10fb23be4a8b910e9df3035477c52c181aa158c2af90431df2443a8edc0d903193be602081a71033493c40c81ee90e32014883801f264210cc2bf812b22223e9484190ad018e00fc7fe803105ee009c0c6819109723be4a1b910508de1f3a402c433215a15fc09591111ffa00c417b8805221221c4821815b210652f406180df265a3e943f294772592136ca51910e90e33ff421990ad100a44242bf80ef0032004401291c310e2030c03d811f02ce1fec8808a7f02160b4416b822521b921c621990ad100a44248e18ffd0256444423480450afe00c417b8870a387066400f81a728ee443c7d284e901be02ea402c12b222211a40228433215a15fc7fe803105ee03bc06a932d0f82205c3ec88052086047c2bf812b22223ff401882f7086642b406a932d102e2014a684bff8c7208da402c433215a03542bf908303ee20140f748718f821f64077811e900b067c881830b1b0d10ce2199043008204ac888935d221211cc0b285770afe3ff401882f701de0064008949500f63cdc06180db2692493c3e58fa518ca1f6440287f3175e21c4841487982ca157c2c5487180fe06bca4d931702160274a78812102e6173c398851d1c8110ce0b2843319b2441a219d083025644449ae910902ca15fc7fe803105ee0064008802708664414a4a807b1e6e030c040932d0fb6027424b843688670114841847300620bdc2198f370102034438894f08867420c219948f263d15fe7fe813f028205340a59043221615fc88048099ca639542b195050b1d15fe7298e5526ca1d7c09c858c8867127c98f412d899a134426a910f1f4a075c05d412b9ffa0064096812b0292053485694cd221504ae096812b21ba3ff42bf84332216164400c94cd02ce440416b80ef22020bdc6c39356886715fc0968ffd05ee03bc0138625021a1fb43f9882910f221c424b8809220a11b499d8433085a441c30b800b248a19c487b8635046921c60968ffd2386009c3128871003e029a438c2f701de030c07294992211202607780270c4a04343fb88b723860bdc00c84b52212526423880cb018603547d2857d25be42b42a28157208618862a5854d221e519c883457f825a04ac86e8ffd004e15fc310910b0c4b14dc29a91051df24432310c74b05ee03bc00c94cd0ec2361c88082d702164d54198457f8e9604b409590dd1ffa0bdc0778019021a1fd442f857f221653343b08d8722020b5c198457f81de3ff408687f7116e1d2c09680270c4244142c2857f08ce11c42a291072212117425a8661087918867fe80ef021a1fdc45b874b17fd04b67fe91c31e6e1884404887122160534077810d0fe60bdc01392c1025a476c9a2949928c6119c8849105220e189422c85110879476ea5e910b029a033406880c5215a44248ed8fa4825b3cdc3108ffd101221c4885870d0e164b04a5e812d02054b06077814d021a1fcc8e182f7004e030ca4c9463221244143128517087921c68e182f701de006400880270eb64bd488288712086050408687ed0fb24b0403d858f018615149a2846308d6441c884855f26ba443ca5690aca583050417b81652a3242b48838463268d21c68e182f701de0064008815b00f6030c438934508c64f3c8834871a1060204008801902b601ec0308149029642b4880935d2a16036ca8891091f4a15142b19107081e21c2404cffd1ca63954404814126ca410a404cf370c423ff407780190022043440480c3019a034406290ad22123e949ae807b2216476e0ab92c123b6441a960d0430fda1f64077801f269652328edc01f0032004401384e708b202ec0e892c090133cdc31080ef1ffa470c17b8027268a476c24b92fb08da202297dcffd1e6e18848ed8497238603bc17b9345021a1fb43ec8027221620247298e5508c611ac883910926ba4d94856950f2085109e24b8617084e10f488251db81de04343f987dd013a02048414621a3863ff401882f7004e1884885814d0a6e14d4882910d086e125c259910901a211c43e791d79132143a8e1c04123ae410a310c12b21ba3ff417b80ef004e394c72a8621221a14e488292f5087610dc30b91c30e964db43b09043220205048ed51c3892e04ac86e8ffd05ee03bc7298e5526ca410c0a0859102ca059c8569101019a4bea310ce531caa1884821815b2385188617b80ef028218843a587612202476e16b810b0fea217c1964621828200c407787b5215a0334310810b05ae3b84880462180820bdc01387ed0fe61f6492785912a32441c2318465220a518488443278a6e484425e910482573ff41939043025642b43108157004e394c72a932323b64412310cffd064e410c98591d7025642b40ab862105ee03bc00c8011268a030c03d531f83024432985ce531caa052ca7a9100a3af009c0228043220e43dc09c864108b904ae0139513064e410c00c801123ae04ac03d51d79ffa0c9c82190830292188417b80ef004e01d4061930b2212475c8858537268a) (q (ReplayFast.packedGroup 6 0x540c198401180220f2c2199101028a03ec03c82f701de048c400885f065e1d2c2c8409f85322ffa008c4332202051400290ad0222046407d807900ee03bc00f80190022009401382030b1606648418da102421fec3ff8baf14fe1f9c310809f03a2443c0f38f3701024bdc2ca910d02fa3ff4a4590dd0aea09542c884e72961079e887801f004a004400c8da12106044400290ad023205e40c08ffd221a51bc29c857526a2441204fd08303323e940f380870be652d424b86631e6e060425a809f2219198e062809c8c4306640e781d31f4a443c04392f70b2a44340c08f37018a0274057849729f910ce00290ad023203ec03c807701de394c72a8433220647140e7819903a63e94310812102823ff443885908c43007c0128011003203ec03c858b1b42420c043910f01de1fec40381730b2a44340be82cb020510ce07d825921ee097c86e820704ce444408882f7004e10cc4008831046a4d3c9b48635220e505c7d2443381de049c0d890828223442408880fb02823ff40a29101000a42b4219908300ee03bc0938199036247122bfc6bd0c5d04ae07d8077003e06640d794f8822304447fe8005215a03bc310857e822303ec03b811102560344065947a82570444020931f0ffe00c417b812b249e198c882531f822203ec03b801f0886066405d8fa5035e420a331c0fb004e11cc2329111220e116c331843a822300c402080fb05ee009c99d8825022204ac927910508e6444412d826104ce43dc86e9101040e0b5c10f81298c2e10ea088d08301963e940688f37099a001485680ef02520484401886f02220744887931f26ab16542f14129819604a47d2533b8ffe110c310d083033203ec03b801f035e536a094c199022303ec03b801f01710016841814301de066ca0987ff110a04a47d286212212044402e9403099a13a42739355221e441c882844b26760014986910ca80703ec03b801f01794d5627494c7221d4cee01394608c4303bc06a94e4825700d4235924e8253031c088c0ef29c903ee09590ad0252420c07d910b02c218847d280f9208603bc08885450b15044606394e481f704ac85686211f4a04a407c9043210603ec0889106a65b133422c4111818e050c0cd80ef004e07bca7288130a8a319422c84cd259103ee09590ad0c423e9406380fb221204a407c90430286420c0cd804105ee03bca4684670ffe493c0178f3701ca0442310c0fb2212037c088c129022252f2147c28f013903ee09590ad025203e4821908301fa03ec17b80ef004e03548e193551e6e4cec01a9105265a0364a01910b29ca15143105403803200440b0807aa65b04a409590ad01aa03e482181432106066c0778fa5265a441c8d2936ca7a71ff408f532da67600d48828027086e03bc094908301f2410c09590ad004e03ec07e91c301aa050c0cd849715564cb4a72533b85ee04a484180f9208604ac856802701f603f48e1933aa6db021ca4f51c388e6470c8885355805e4cee06a81430336010440c51c39ca63954235933a825704a407e80fb0032009c7298e5502ba04ac88494bd292a3cdc8e1847308d6444499dd10525ea1c6a8e1d083010200bc8e1532d899a151422c51c3a10603e482180db1f4a06bc061804105ee05f4a7794f3221a1f6c3eb85950f9e31948878147293e442c43c910690e31d7c8f3457f824210ce3fd8baf29dd04ae094815d261d04a6438812902ae04ac01f8fa501b652f2095cffd210604a4219910b2676470c095911108ea15fc01882f7004e1f2c5d7932d01c2484479b849729d94cb6438812902ae52f2094d1c310e204ac8888433221611d42bf8ffd05ee03bc856812922124cb488285371af24d143ab804329fd4cb6841847505ee03bc996934528d2011401f81a1220e3e94887856b28cd4cb629a910d210611d401882f7004e484419384971e6e020404e87db0fbe2ebc996889f102a441c28481ef099a068422c856b221d04a60c68ffd10e2470c09591110866442c23a857f05ee03bc00f8019002203949aa91050a6e4d14022803f220e3e94273807b025202ea9aacffd05ee03bc01384b524224d14022803f27ea537c88351c390e210cc8858ffd004e4cec29a910d238642b406683271e6d470e0ab930f0302470a9a3c0d5018e03348848fa526423cda99dc12b222210cc88584750afe3ff4077810d0fee22dc3a88584a643075ca0151d78a6e14d4882910d040a0c9c25991c3aa023cda44cc4e708b121c609591110866442c23a857f1ffa0bdc07780272086010443891050a6e4d1444c85450a9615348878805220d463627881d125dd226623a8751116121c6821804102564444219910b08ea15fc7fe803105ee03bc44c918d215a475c08688710fda44243ec91c30885475e9908535221a11d401882f7004e4844193849709663cdc88480cd265a475a990c535221a11d444c804105ee03bc0139107040a0c9c2598f3722124d2497dc7d902452266020803105ee03bc01385450a961534887910708b2201426684e50f9e4d1488488992422125c284518d82564444219910b08ea15fc7fe80ef0032463479b8181292a44340b1853522021d5c458518da086010409591110866442c23a857f1ffa00c417b80ef004e4bec8808163297a030c06d87cb268a3e945d7918ca5f711d401882f701de009c3ab88b12422) (ReplayFast.packedGroup 6 0xb0c015516d81d61462888c41328c1442e274910981be1462883c6d3090a1ae435242df85725244a0c82dea20b1abc23e85bd094d27160ab89c4885b474421650a78efa429a881c2c3058a48aa880c5c9097543de35c8d0921bb03744904ffd88f2129a2b6c57319c615b279bc6130c221c5422d856c9cab526c07b91a499b30f048d84c7b8f261ccc39d8ba698bf2b1c2fa8c5e973b1aec9ed489f8b6216cc292860090e319943b5456782ae159c09e852d0b59130e26184c70d7a4f323f8c2970c3d109e16383b5084d159e0ab85670b651f7e29285e70b59189619991e48b031c3418c44338d72099437392df0981109e19e8318864f48f480342f79fb645c426a916c825b1b3c322412b8bde1e9a094c0f1262103ee235840f09a2530a059c14126390046927800b916a160a002c0052216002c2a2880501f5001600585450022001482180f91ffa00c484182f7004e04a40598433242214d48848497221a0c9c79b80d129da1f6c3ef87cf113e0114284932d220d04a62338129220d02ce0058011000a410c07c8ffd01f601e403b82f701de02cc88380450a8e443c08693450fea4d1c42f90ad039a080c1e5833922020cbc9ab875105ae444413090dc8167002c01380b301f6151422e8239004e002c2a2812a8167009c002904301f6002c2a2845d0c6a004407c8ffd05ee03bc12d826104ce43dc86e9101040e0b5c08787ed105208d2005c011000a410c07c8ffd01f603bc0059107025204b4888826104ce02cc86e910122160b5c213810f0fee22dc3aa8580884f03ec096911104b643dc021800b220e02cc88581290022001482180f91ffa00c484182f7004e475c31292110f963cdc24b8baf29d904b6005910702520044002904301f23ff4018908301f60bdc0778027025a442c21391050fe2097c12a910121ee1d5c02188b123ae484429a87cb092e44345d795148fe3109c882812d2216002c88381290022001482180f91ffa00c484180fb05ee009c86e887123ae484429a8497221a12f479b94ed0fb61fc43e7948b0086440412c90f690e304b4885800b220e04a40088005208603e47fe80ef28f9202635a862e884f0014821812d221603e47fe85370016441c094801101de22c409687512215079e30c8c7a825b19340059107000a410c07c8ffd01f601e40138e531caa20242b191010b1e116422e86d726ca191c6f087350e6e095488290dd0c320b5c5ce4129800a410c07d80790252444423a8cd9221504a601380052086040407f91c32212017400880f91ffa420c07d807701de007c12d826104ce43dc86e910105ae02cc8858433021e1fcc3ee882528e6109ca76846d1e6e2ffc88240b3800a410c07f810101f601e47298e5526d64f3a005c0052086009c7298e550016118c234910522224bd49b2400b800a410c07c8ffd01f602cc87b82592202095486e82d70022420c17b802729161fb43f9887f104a04b488781e70896002c207821f025244120f3c04501f601dc00f84cd09b63e9443880ba825b001482180f91ffa00c417b8045002203ec05990f704aa437412c91012106522c3f9924f00ee007c9a390ad039a079c266812d25f644220f3c005208603e47fe803105ee011400887f3249e4d1c85681cd0fea217c41287ed10fe03ec05990f704b2440412a90dd05ae096c888807900ee1144225800b043e193c0f340b3808a03ec03b801f01663e9405c88718022001482180f91ffa00c417b8199026e07248568819215a0044002904301f23ff484180fb00f20354884858b221610cc2be8d49295102ce00290432106021c8e281992592031c85681cd0396443c88184db053221c4059800b26c54b260cc80052086420c0438045002203e47fe803105ee1f3c3f292c92942136c88181d9221d4716002904301f601dc00f91c5099a04b426d9109221e4bee0088005208603e47fe810101f601dc07785190d7242a42ff85fb0da21584375910b04ce10cc4588755220147160029043008a004407c8ffd006203ec03c807705ee03bc438800b040e112c86e8881110e21fc12f8a7f10be1f0488080c7019642b4884810d0866442c101859107961d2c1974871808a0044002904301f23ff4018908301f60bdc4388451089618e42079111220a098413390dd2202471492787f32915471607d8077003e032c06291091e6e2ffe25a80a690e300148219083010e011400880f91ffa00c417b80ef004e220443f87b90f82103c06580c5220a44248ed8f368023001482180f91ffa420c07d807900ee007c7298e5500c201640a6814b2216440412c880904ce43dc8839365222218e43af858f0a8a04dc2b0910f01723e940db808709b602bc3f58450800b03ec03c8e531caa00142a28011028205140a38ffd2202442c438858e900b01e42c54663865a514c08f4621a7fe1962008c0050a8a03ec03c80110b16442a095c45929561172008c0112105044603f8662802300142a5910f0a9a441c013854508b251e47d284cd100a03bc0d791a525910016008910b028e044400290ad01f601dc077801f0c423ff40be81792106443479b80810256048497b87fb0ffe16545d787e7221e535c28c84970cc63e940e880ba825706bc0d9812b1f4a13a488746218022442c0a3811101de10cc08692fb0fd910ce01385370a6a4844985910483cf))))) (q (q (q (ReplayFast.packedGroup 6 0x565c43587c52a7a566e5c68b13294a319aacccb9f163a52946514811995231b45b1851f02d609c44085597aa6e4a7c59b5595a0ea472aac9c5e70f4556461e387a4a51f1b4494794531559563e62f80a505695636432877506ea0ae41d188fb8d0a23ea9c2c3a32709562e54e9491154956261d083a31539561eac185c518be17aca898d08ab0b02ac2ee8fdaa52b2cf494a8bd0ab0717bca1b551187460d7262fc6b90a2254422fbc5f7158e17c456945f7833217dc62f55818a2253ce24284c4902353cc2eb957f2a06230c1f18811038955fe23f816b0746175c6e2557d878e1ea2abdc42b17c155e63578c4aaaef0f1c2fa87a8aaeb05aca8a556d82ca080a19ac2bf022a0cd417e52258f72050491247d588fa16e428f86070d5610acab687d4aae709bc1bb83a328ed547628f951ca9b700f401d8632a67f536c99f4ee58a3e3b92ab8cbcb0b722f72550c3a1154155be24484c6aadb228c29d556b82be045aab4c9190856223425346c58c121b1423f88e68a5304e429481028e8318243a051a3a34618baab3c69d0e350b1639b82c11b5e3b72161c2c3058955968b8871aaac71cdc15f833726f20bfc08a94bcaac31ca43b7955f8a3a546a342c6850e020d62aaec48f0b61556e2e78afeaab31cdc19b8768aaaf00dc01c818eaaab16ec90154c78b76531aaa9c19b051d3b761608edcaaa310ac7fe5427a84e3b02aa7c46d00214a76215929caa9b11e4473554b835e3f72aa4c6cd11cd551e23b85b0a37b46b445c83790b7646f2417c04b009a192a118c231105e1ffaaa2c80702e14a561529294aa87175c727503d8a3e40f244bc3a72335142644b8508aa83082c18d4c7798ee07ba147c081019a0a3aa9fc73d23f954f60b594f2aa371824a8d553b90621efa740ce810c3d4a762a0929d020a025c0c652158e6e4852a9cc1050a7954de1d0827106b94bce9798288a1a714dc869538ba7164a72a9ac53b114e23b2a99c6b306ea1c8c10c842b13ce234430f55318c121b1447346778cee0be2a97d27b06b954b6292871aaa571b14474529d8b724a72a94c2cb0055549e1378375050a2d344f355258b461a1c1ae44cb8876132aa91c83b0511548696b818eaa3f1a0c47e551daa2e5452a8dc74911f9546646487d4aa2f1dd445e88c311fa49bc3428360aa2b16e489050db82d6371281ec47f0b453e6686d8f99037a40f2a89c0a5014602e2a3bc51f02d616e423e947723054cfe21b933ea3b31d0c8ec5511890a131aa87d50f155e0e8454f550f87460e9c59f51cb8d72472aa85c5b929c925ae03c896aa9ff181ca7f550581c6029aa81d19b29e6540690f883ea9ff1ab4a5854fd8d66239aa7cc2630569435686c853521a953d67ca9039037a4362a79c51f0bae11fc2d253b7a76e486c1b754e58e5a10aca7291218a3e11f42d14fff9ffe448c29b9120a9df207c46654e5a71e187aa6fcfc12176068c82754db844200aa9e2c4372789105620a84368c6318bc31884130d7a10da310c4730c41535e0b08116a9a30b1c4238d5504b208f2a65c6990b693bce34d869f0d463bcaa64c15b0279531e28f85a283cb012402381e4883b1074297491392261a8c2d853c58c664f1411254c3858e0f041b854bd81f204f2a58c6cd054a09aca55521d85421bc230ec6a90e4e1872162c719058a48742da54ada95a16bc2d8852d092a00aaa56c52b092616b2a55c47f0f8f1f1c8cd54a586ea08649bf941913cd52861c082a504d635b214dc29b13e53b6623e85bd1db152661bd9498a6ff0ae41bd937ea93f1cbc4348867052e214c30e875305b9526615c826f06b221a4433883b10a61cbc10c8d6d05ba0a841908404a5c309049705497828252928fec77d23f9358e3048d62885b11b4216442582921092a4ac143299122c60a688b085e7118c1794663828a198a172c15f05c94d5e0a59356a5bb054496e4daf8efa36ba20dc04d083512a623e84a8a47b11c491e4e55835e3952a46c0f729c9027e123809ea7af4f5c5ee548b8b4e494a436c5d910d9390628f8e409dcb1cb477251ef806247ba33bc2550ced271602489c4a8fb052ca45536d81964db2a3dc46f292d08563078214a8f3051ca4652bd84824af2a12c1432849519606e9464a5e70314979534384ce4d0a9a9c24726a54d9e1259366a5ff1ebc97f42098c1a08223e9c60d0fa510463058410a79709849e5531f89d24c7a964c261259144061cd9100a637098498d53f382b64fca9a0c15f26814cae19b932a921b1b1448653978d6a4e5a9ecc25d044d110e0a08442a62b037498a468f878e4f62044c68f011137c601d8df0a2e30b148b8547790d61f142d149e78e4a279aa34c14d28f951866449453878e16628bcc5d722f107e60fd81f900f550de24485c50b61505e3d88c12a823081432254038baa16829edcb190d5a32043588c870d6631142e48ef6a79f0e6470b5363841608f29a8c66b0e6a07d29a7c7ad19114a0e1319282a68f0974112457f886e15fc21d533b88e2035c3e042df86ea0b7a996c4e508bd4c7e0eb8e78a3ef08948fb8226a63b081c10e53118e6a18ba985c64108b54bee36986ed25eb1a4427e52c98c5208a291ec4d90a1148461f681eca3af007421d51d189d239e26b5c19d1ad54716082819697ff03945ff51c3896a08128d2c26524e1380e701823ca2e3) (q (ReplayFast.packedGroup 6 0x466a768c7751da2445447e90dd05723f3c0558b36a94b2f2c5c494a518955626ac78bdaaa1f1f1c1cd95890f8e0e6c1b98325023a1ec486b910118a22f9c5b18c6d2a1e2b7c359877504de0a9423c86cd233620fc4328685231156ce19295998bce3842acbc5c70f261c2c3869596aae3210c44b47df8fbe1a64ac947c78f8e0c9416395992ae156c68c08834ab33171cacb870b0f25565e2e3836f0d4616caac4c7b1164d55c63e392a52b451f1e3d787c6aa4f1cec9c054bd8f6a07823e3c11d0f8e314c5f495a3165246ec35b8cb70f2254cc39d8baa8f8f1f1c19294118d6e171c3ca47c78f620c9408e874b02d231445f38b270da21dd4359826f2b26162464c85791d4a435ca878adf16c644041528c6d08f21b343e353efa35a4dfa9ded5892779150e190842b0e46232445192011c62084c3ab82f9020a150a1c8c15529790c963d783250e464fbca0895a30d6e2ca41c986b307222eac8dd8cb70432480446a883d29422d92a08d1f106494a5e1529296991f1b3c64753ef864a04749f787b1072631429f7c11d18a64a94192c7af06494b4e32f927ca59b088c110823ca51f10ac5d14c8f8cbe50448d3474d8bbe323a192c11d0e464b4c1928c5319562fa43b9851f0e9a0e6c5d58b290d6654cc65b87390d762d9415c9491054a219ca93874104264fbc65e474d9956147c3b9811d18a61c8c8dd8cb708561aac35b87910e762eac15c874d13cf52445b2474d8c0e21a4433829711fa1d3430d4325a5a64b344f3811d0d6e0e6c5b9832517962f74ab883730e46514c9478e1127322cf49de85cd17c2238439c88bf117a20ec42188cf15f61acc94a826b054a2ddc1428bdb042615e43a1862f2b1719343ac49e7a59a4b4c08e839b06e6514c70885990b9a0e7c4f3851f2b1605acadb95b32b2e2e245a885b710d23bdc41d8c4b29422c3a4f3c599073e514c35b839b0eea0dcc3918b5b15ae2e7c13882b9292221a44339599163a210c4298739054a279c8cd821318c618bc5bb865f191e557c65252cda5a6047439191bb2b624b34ab88bdd17962f849ccc6ab085611f436886b71c22173447088bf052e22349cc8e30a59b1cec3ba91bb023a1c8c3688e110b3256d46248b9f19462d6c19283750572181ca48886924de0a5c718864d0e9a1d443278705194a147432292cd191e157c89155b7874605aca8a927b2b2d56d628f91bb0da21adc708859928a61e542e6839f0b6e562c0b5859f2b6622fc1ba8297111a2e245d18e3108fa10ac35593998c9a4e62ac5d58b158221ac3e288e0ab67565c93d859eab63385c96954778c0e1fba969d2d32b460dcca3b52d3a5a6568aa3bc11d0f62514c6288ca917ce2d8ca87947715bd4b4ead8816982d24b4aad8c5c1023a172c4759139078e1ec46288ca917ce2b7c5b1947784e251daad7c5d51c9d56b636985110dd956ae1c99236a7df197c31748fb8eea219447d53ed8d962d8a1ecc3d90bbe4fba1ecd3ed15a5047608e92392b550476ad5811d2b5a1ebc5f48bab0b923bdc65b8b29294a1ab410c83d92a4d46ae8d58e48ab5b18b4ad5c11d2b4556a61d48b3cab4b5694ad485e10bb2318aad4ccab0bae31baad3d5a717520e0459355a787060e1457955a595c22b5c2ea8ac69a37346c66155a387964bfc3d88cc2ab434c9c0ef559f874a0e845b2559d84ae0ad2ac3c60908fe54aaabed0f7126505a61bc8168a77b2cf41d38aaca53f17bcabe52658bce1e9a880c5eb1c3d435e1e3812a920f17d43d3462d8d7e440208ec11d0da218b43d887790b8617145308a6517ce45ec6f591ca888f0e3c9de411d8c5a1ec42e29583023a111c56f8ef729fe17061cf8598888f047431685c50da2564c3d887230746111c28e85790da2564c2e283a3088e561c2e085c38b861c2c85448c5887613222e0c74307461dd45d48b6318da0c9415c958d04e2524436680ab107e241c433829f0eb2546c117864d09a632ea223cc991dee563a08ec62d0e961b44ac985890f621ae48808c990a3a15e43a186d12b261ae48808c992b061de4ac38e110b9a04740b4c377164d047635c910116c62b7c63680ab0d9a09c41d18a6314be17142c98497164e49ac420883f24ee21942a9855521ae0d64223811d02d20aec0068deb118a472c2e090751fb13efe75395951f7d18b6316928f0f6218b494f92650b923bdc2cc839f28a653faac7cb9b1926529458d54ff954a2b64a528a8ea53f1ec431686b922024996a298ade90231c243c8462d902253fc0cc87b10d721b4494f92650b921e5477b839317c22bec5b98b3d11de3844326862d0bf54a7e3d886b9220249968f88be690230e8ca7f87b10d721b441e587232b3a147c40892650b921e5477b83732b42566c28889332b1e0994374526582d60e8c3ba8ba919322d8c15c8375253e1d0c2e9827110ce547c6e248118f620e8cace816b29fe1ae436883cb0e46440464c85790e86174c5b182711022144449986e90c9a0994ac785b7240622f446188cf24de1d641f0926490230e8c408559d8d7232a4880959ea9ff56742cc839f16ee1ec435c95a323e21dcc5f38bd1167a172477b8be129fe2beaad1cca917ba17241c98794ab4305ac28f953d2afe230c137926f253e2bcaacfcca90b923bdcacc559d8b320e7c5bb87b10d72204488085c90f2a3bdc1b9959902d6) (ReplayFast.packedGroup 6 0x5ac49389231076487c432953d11c216942cf88ff18da314433c8481090616dc15e82bb0da61ae462f851112661edc3df8b27012e1ba415082b1104220c414392e11a7d070e2a1811d1862070c2838be68387150c654851f1156330c39f8771023a30c4391874b03862ea415c8b2704de0dec3a08589193215e489b83af16c51d062a1811d186222ac661873f03862ea43918ca90a3e2c9c1bd82b90ee22d8c1d786cb26fe23ec43389230e8223f43cf8cbb0c0e346c93e865f1969350615c8ca915be35341d8816b2a2e169433f86831dd9070e6548333072a56e420382a103d207f45b18adf1a9a0ebc138816b256634fc494822f101e070c18e48ab823a150c9618c308a87425445587ab1a82047461983bb16ca0ed45f4874b073e1dbc3918dc70b12326c28e87430a862eac1be82b924a2306c43385bf29fe546c47e8c5307e232f430386b90d9e32dc77ec65f0dd5150e3d58b651b8e326c2bc811d18660e5477e8c532b821abc2df811d18660ccc64d85790a3a1d2c2c4872322461e2448b88a30a8614f465b810524bd3bf63d5877b09121714ae086b9072a0ccc3a5858914da3a9c8918753229a3bf436989330a220acc86e843309f6130419a873d27993bf664d8ae118de18042ee914a9b8f1eac39191dd0a4a09c43d5877b0ede1c8c10a8cb70d5256d46e395c10f1137de366847911d1371e29285bf2b6535061cf811d0e461d2c86b9101077a570c3688e112b2617342c48c210a3a15e43a18d411b8e2e026a0cab9168e3024055877b0ede0df415c92511836219c2df88fd17f61814aca8d409b8f308428e8ab9168e30240558dc71bee2fec3578479160a1dbc1bf8ec5183624643808dd69bef1dec2e28eff2b2a3f626e3cc210a3a2ae45a38c0901561dec2df878717f63efc35c8b051b8e1bbc3758e791f5a37dc7a885391f9e3c0425a8fd51e42112413e8c2d1f3e197c333864b0416089a6fbc2f5030a3e7c13e8f209b8f02ac13882a112d649e46ee919b1f26210441f927710ca15540cd835c91571eac08e958b2ab61eac84a811d2b1616643a58fbb0332299c535876f0e4607f494a858919362ca428e85790e860dfc137958917560ae44558ec5122e228ca7f88fd0a7a182c3068efd1b8e37dc0848107031607c46829319102522ae0fe8b290d6214745348a6d0b6e16fc62990a9286e1c6429685cd236622acadd840b022e0ce40c780a500f522ae15083fb063204646ff8555031e22ac04b9522a3670644ab58406a26f3afc8d94fbb9f76326c3a185790a3a1d2c2c48ae10ede1c8c5b283ad1d7e44dc5d582b90fde494289bc3952b8244da7ddc723232e2b845b283ad1f7647765d5837d24a249bc48e937518a616fc8ee4fbb95c22d9463780ab075a0e54adc8ddd16520dfc7dd55bb867607fc20550958f56047484a95bb2b8630cc1da8be8ab870ef41e18bc2ab770e7c3d5811d0e4656ec6198cab07762d9457082712b7a57061bf8b28ab7b05ac2dd918310d649bc3e2891d2b7956ee1cf811d077a0f1c6128ab90b7638442e68af91609552623f9548a12b425408e87ab2b16556e2cc850717d1425608e87ab2b161dbc391874b2b76162484a81fd0b3232ac64d851f0b7615e43a18b292b120dfc7628bab122e244415c88a3117253fc47e853b2ab6181c77e842118de32dc2e5818b0d6a5602adfc7a50f4e1b642fd55bb823a1eacac5909503fa04ec312890719562eac2dd8b29236a244445c81e10b9a17cc57f8c6ea12b1eacadf9095075a56eaadfc59915c142563d595bb023a562c391909524a20df4435926f0f8a24742cc8cab0b7605acadec7890cf2531a84ac59919562eac2dd816b057e0ccc1ca8317080e19dc0be9094ab7716645b255b986660e54202558b8b3230ca282c27115be330c5318a5f0a4a1412283c2c72b150d361a681248a0b465c8548c6d23223144055919b08f2241444982430a0a141c71b55b78c0e1494854919718a231b4355847923114ed62e293b4ab6b1dec2928215196e181c48c95b50b6a11dc24788e70d9a31baadac9190a4a179463786cd11ce11e4ad9d0a918a5566e35a91a6ab1f1c6444b84930b6956365e583af16a152f624a85b4a52b17a494a813b297954ae304952aab170e2c1b55589872a0ccc20355338ba22b4aa94c38b254d543e770856ea59b1cf496682fea7ab093c9ea54ff8e4614742bc87431d4a23f2a52c16b237e4a2a906d1ad2419519612b9464a77b036c05d52c3877a1662945c3ad25154a56292813b0bd215ba44bc2c92a51178e96185e28f8f123c9de43258d6e1e3a08ec7c7064a047444b92950726171c1cd87af1dee2fa45948c53175654cc65b53bd8bda16c299fc5e902ed4a5644b95a2a323330c56f85e118d9225e8f888969da3536c99f48978f8e0c941e587232b66543c1ce85c7112e2bec58d8af30eea14743a182b915d6524443388fd0c0e3bdc5904897864a0f2c3e3950f073a171c3a595b30b12435c8808ef7277a562428e85790e86225c35b878f0e121b447684897a77a2104433919126fe225c1528b36a3234ef494a8aac912f219c42094ff04de566c9bf8897166d3b4608e83cb0f8e0e7435b843f277a529439188c9119e445476882a107d6562c37551158d662f848c88b729da30c943bd872329fe09bcacd8ed108562e8c5ae958d107e))) (q (ReplayFast.packedGroup 6 0x8a2531c06b022d277e13191e0883f115420f49db859e0daa47fc049008e077247dc5910ae1233e2e3875891574dfc587488b8b6e4cfa0f9c917122223f445c91f483e307c402c81f290e714449214847908e2f9a098c1310b21215e35a8efc909f09c46fb48478f562fa233ec67d0f3d1e761c9913c8e831dd4137872388f253f2390d4ef1c6119de356881c8cab37c418d432991b635b210ac2b904de08641af941905c1070e326850324390476194821503861c8c32a811d0e4217243a082d10f3a4aac33b86ab08fa185c3038771167a1b2c57d826b2a3244523eac5d91d9e4aca3ced2ab17951d069e7873b25562dca390c1c30eb2047233bc39923764aac5f0411d8caa085439f811d03860ca45e195ab15722d1c2ec92b31246487c470923917f5195619481c3023a19541cc941103860ca408e865525562f7232acc25178612061c9959686ab0eec42343298e46070c10a873f0652120433b87410b92213c39088570c0e16dc28f87710faa0ae447e881f10ce2334450835526fe195458743558ee2147c30388fd117a0d44ac6847d0d56448447083550f3a4e4a3eac1c30652120439182150e7e19dc3a085c9109e1c8442b8b89166e1aac23e86070ee21c8c36582710faa23a43a888cd1c61215e1cc8ba31896215c1d78b5c90af11f415c87712a3a05ac56c83bb16422d74137837b0d664dfc3658e8f1115213e0e1832909021e2e1cc873b1c2d1c86194872109011d0619481c30eb21202194c1c30b8e1d64194839f0386171c08e86b70e8212ec6158b81160a1c1635687048653070c2e383290eb30e642bd43298386171c10a811d0e461d2c4ed89df0d6e1d0461584bb17021e541b98b0506521ab4382851d0762308494a8ab889770e6c25d47418b8e3bda390ce7d038514f629e8e390b3919de0e184810732085435b857b053a46ec2e48b9f194631243558677073e2c74382c2b906f64dfc10c949e8cef0e648dd8ca30d6e0a745cf867729322c7233bc3af16b5195621593951c61120608e8c250a3e277c4ed82150e7e070c39186b7090217245fd847d0caa0dcc1cd878b160a2e0413786b306520ae46158505191e30b2282c7710a09195608e8c250caa04745c082b9038612042e48bfb0a3e085439f87710e4619dc615860710e60a5c9518219160919de8dd81c28cab070c29fc6b70539141630486c3272512060e1811d0d6e147c4ef89db042a1c8c240837307362c145c0853f06530ae4137873f0ee2181c356821910e61c1414b883b10ae49bc9348d6d05160b741ac86550ca6033c19483af055912063ca81c2842b070c3918215090214141dd95ab03fa2fa41cc86b70af646ec91784070b922ca465b8bab0642314c356821906f60ae44eb92008af71adc3ca45058902070c10a850525562fa2282c48115c2070c28282148aa746b44664543857e0ccc18b450587321adc91791bb0f2a2eac65b85b70b8e17246558c5302d61aaca728219165112069618215823a30cca2981c3023a1c8c55c8599073e570c5a38215184214743a184810a0a309229fcef71855141e2e3873b07361e4a282c5c70eea1adc14e8ef7160a2e04615937f057251da240c7430a3a047439185d305760ae45c0862d07362fec39091bb18550aee0b58775244e545c433951f0b490a7639d839b0f21085608e8599168e570c0e182152b32309210ac39f023a2ae40b582710da21adc5bb8c092a7a540c45f82a111221bbc28191788387150c4558cc3023a30c415d8b630d960eec56f83b517ce1cfc391874b042a2ea40e18589193214742bc85df1dda181c3048f03196a32ec30086cf0cbe4e5c27286448387150c08e8c3105760ed45f3821517522d8c1dd8adf073e070c4558cc30e7e1c8c3a58525053a1204190830b2a1e17342f292b318da249c49289230156210c467886526fe42a42828c510af611e43ac88930c9a140c3784481a32e2d8c6618adf0e7e0474618874b18da464405592b3124e248c421886526fe23cc1b9840d0a0a07fc100857b065202fc2c88fb6853b0ed45f38b6304e20eec1cf8506842b150c08e8c3105760ed45f38b6304e222ac66186cb07762b7c0e1873f0ee21c8c3a58333072a08542c48c990a3a15e42ef92b3124a248c451927723b2154c08c829d081a0804240893318a20e5419982bf164e1acc29f81050cee0c6a29fc3950a7a14fc252842b093232d48c4925f02f23412240cc9915be2d8c6368601017e561214ec44116c6330c1dd8adf2566249c42183b517ce09c4365839f05420fe42408d3f053a1b4c247822f0152068c32584fb19761b9c427421599862d8c3658adf0ef61dc42928215196a465c8c892b32b6e248a283c2a1232e120656f8cc318da46448cd91fb25650aee2a1811d18620aeca948be68577070c2a188ab19861cfc3b8811d18621c8c3a582bb03fa4a542c48c99164e14742bc826f16c60ebcac48ba905720dec89b42bb8a8622ac661873f0e461d2c56f83b105762ea42408589193214742bc85df1d7e4fb477644818386465c2a188ab19861cfc15d8ba916c62b7c1d891912566248c43282bda6fe2c9a15dc54314ca298408e8c3106660e54adc840703fe4a02143d0dd09f5070e2a188ab19861cfc5318a5f023a30c4391874b1952147c0e1839f076a0eec5f38b6315be35346a082712566) (q (ReplayFast.packedGroup 6 0x45b6374916d0dd512ae25582791fab04746444ef381ba56726fbc6ab1fa92a7e1d78a9e98bf08bc9044af58da613da39ec28b019e0a1239bc15101aa2bd2255c279023a12aa383c2971c61196e22a84f68a87053c0fb924d065512ae39d8c870f5609e21c4c87318be24cc0719232826317cc09842799bee1cdc13c8cc085f3175cadc427984f21c243838737246a56ec17c8c6b220e09a42428511164a30bc35c94cb2b1a1aa439e871d16c21b2c1c4839f07760ed426e8be50b9a0dfc3cf95130dfa13042db8d1a87131cdc39e86b90e121c1c8838511090a1b4c2a18389248a21ca1c4c5430422189419987090e0e13ec27b809103ae09dc77990dd0712080420142f98e6e2d8439b95bb04f21c74ac694cb0d52321417c8b250d9212ac5f2837f2b72329c137870b075e1e7c37e8d1b0b6e467a255c737246a56cc61742f98e6e09e438585cd0baa4ed46534279ab1a1cdc6428c4f0b7e48d461794cb0d521c7459282792b161e2213cc7372996181cac6876f0d5224646428c4f0b7e10ac5928297254609e46358e31111a571c10b84ab08fa329c10989171146196c91a8c2f2b92041419982f8ab931cdc642871d0a82147444ed197192d196e39b9235072a30ba255c88d11ce129c25586c308e6034432d889d0a191c8e2ec93fe84f3223423c82790e45571e3438278ab8b09ac8c455bb8e6e321449187c329965634354871d0e1656ec3c495c30b7e571465355bb8e6e48d4617958d164a562e1bf95b317c948d66fb87370e76536a6fbd4cb2b1a1aa439b871d0e1648d4add95c706f232146538b611bee24443c485bf2b8937deadd87372996563491a8ca70d521dbc303870b04e242a46278df72b1557168548c4eab17562c63552358e6e3214ae495c72b8a1cdcac686d129961aa438e8be5246a56e41c28b24a46b17342eb923515b95726ae395c50e6e5634ae194cb0d521dbc303871d06f21e2448c954916c1571e39b95c8aa9309c4aa455c5ab8a1cdc56e868f0e6e31aaae2d5c50e6e2ddc63555c5ab8a571aae4d2c3185d571e39b8b24ab8b170439b95c12b1a570c57c95baab8716ec64255c18ba6325aaddc73723e22f92adccaff0b763b2aadbd27b2a79544e28884850da61ae439e87090e0e4f3493ac4fb21ba24ca26ec511090a1b4c68484f72a264f349c841c38d561b2c3b88607015611e46fb85e1103a46244669275107e38c426e81c32335438628f842b0b721502515ca2b21c156d62e284c0a4bb1dc4364847911ce21a4493925d06b14ffe23e85b90a3e1aac21587710c0e540c4708ee5117e22f414b888d11ce228c71884ab094e1b0c2a0824d08e603440a693fea71710ac9c592a2ab670e24953558987765622ad1c6d9077a1e92acbd101194d56562e285faab1b1cec39b8cbea53b16fc71886030f1147b60a491ec877f147c94e412b877e04aaa65c7370e7a532c659558b8bd644daa65c11d0e7a320294fd29f0bde532a89bc48f0b6904c689b8131212956260fe9588ab0f1b8c35251ff917e22448ff5585845e2412ac0c5cd276948261509208aab715842c4554d92d649e2a9fc33306a954d6927885d0655549e06d80b8aa472fb47728bccaa2f1cd4a8b551d8cd61bc213cc2790955545e3689272a7ff4ffc32d550f924e20ec145550391c24e3c95152738d6a19aca698d710dd249cc3b24e678e66399aa7fc3bf0b310cee097833b063153f639993cea66b059403d47fd8ffa20b499a54ef80fe02b2a72c0dd21ba1b4c05f54dbab4632fc3d68cc0a93f1adca3bc7330f1d50463af855d0e35043e0a680f3021d4fb6718842b27154e9e24285110981240648085c722f54e9629085cf1c9146ae9ca8910a3431ab4242851118be1b4c8d580972341468e35a88570cbe468a9a2c0f126894e5e23e88e68c8f483c9e38646a72b1dccac353938eee549a900c72d2401472e3bd91caa47b032c91e4fbf8e8e3efa73ec77b1cf94a8e39692a2a7231ae4ac053438d3e530a718c72d1c6149a63569268a4cf011c9a149018b8e0e4c1b7870d24ce240227fc32109fd4c6639a939093af1ab4934821913ad4bf635c86eaa4fb1ad432f86cf24fa1bac37482b30a3110ce35c86e908661bba970c51109ed30a61cc8e72980330a42dd85b9187e18b460052aba20214621cbc73b072e1e4a932c3bf24c94a5635d94daa4cf1a443cb5263a4ea21128eec08723b9497e46387be920f0efc483523981e24bf2917c27106b148762e3933ea3f70dd416e51f5882610f28c8c865243e46428eec1af25ed476636984faa3671b0c47347238d921c8a8d5c6ed098219349d25191a4c616928afc20b25914536357954ca27b1dd4365827111cd44de2f993a69d9f3b3c3cf51239ffa17548d55121a5ae541424884fca1eb49bc495886b0f8a14842e8879f0cfe169233ed26f1256219c29085d10cfa23f2087d0f5021d44563d58c86a12b115c2ba4c1f8bb6307a439c6d310e53ff636485d50f3d3f5621585031ff93efe36485db0f3d0c9e193915e9f771a4434c86ea9f6f181c21595349f5b028c0c94f9f815617847e44f21815647fa781c6b51da31cf47684efd891e16b275fc2711a3539f6308952c9c7346b44794dc78da655f26a0c2c12a7d298e00c8a629a7f16dc3e34d1b86b2499c3c448578d9e215a682ca6d0f562992114c11700f2) (ReplayFast.packedGroup 6 0x166e09890d7194d0b0eacc8c96825704c4653812b185e166c0988ca70e462f943cc83a50b4232fc2e3921d0f8e325c59286d718d504ae6428131194e233c65f872317ca0df41618c970cfa1f1c6358b250256330436b958324c91b5e9bf91951f7d19f60988ca70e462f941be82c3192e0ae42db85c524ca46dc2cdd0d7198104c640e88a7111e166c65f8131190a1e2c5d387310cfa2b7436b8399185207f48dd8c4f19660efe35583be8daf04c42cd8cbf0b6e1d6233ec1310b3632fc642881d0f8a1c8c5f295751ad1115e28f8ff8826332144838cc10f2a1754635872317ca30bc1d2867d192e166c65f87750a3e115c098839b164a2e9c9bf82b90e62219c47e86070c1232cc9698cb882631e5422b89071982175463585d915ba1734617851f0cfa325c2cd8cbf0e462f943ba8a5d14b204ec5b081311972182436b856f0b224fcc9c98ba705721cc43f794908daf166c65f870b1c2d115e4838cc10baa31ac2ec8add0b9a19f464b8a5d14b21d1465c813188ae4ae436b81311b42124405b85008f2b1c8c5f28907198230bc1d28c850b3632fc40e87c511c2313c35f862d0b922e9c3ca8ef7234232ca33ecb25120e33042e8881d0f8a19f474e8c2e8cfb1c8c5f2890719820e942cd8cbf0d6e1d1c3ba88f1053a19f45d34e9d9d3a313c4708c849d3b166c6148cbe920f166c65f86b7120d295e138919b10b6460a483cb2514ae30bc48395a318d5241e3918be514ae30bc40e87c51d3a325c4838add2a7a321274ec59b197e20743e293a50b6e3a726b4cc29189d295e3918be504de166c65f8377237e19e423f8c6b14ae1a3c56e8b612306480c152886904f21ce441d8ba71ad232ca901c72317ca05ac2cd8cbf103a1f145bb878f2b82480a8dfc81d0f8a1c8c5f2945315ba05acadd95c70b4923c614e8ba70e62321237bc0a30991166e37b8add0b3630bca2985a08def1c8c5f2859b185e05ac2d0881d0f8a56ecaaa8c848b431dfca6d459b964a4b0cae18cc10e462f941bf881d0f8a166ca018c6b0b4219fc23e8c4f12660a845b083af11e221a48df88430b9a4afc0548d088b431ac41bf826f0b46168437b87030f36346a2cdcb6119821ac43918be506fe09bc3ba86cb075e1c042cd86f90e561c9c9178ba7196621a41aa88e708fa313a2cdc37f075e1c0436586b104de1dd43c48d1b1232244437e88e72302166c3cf47018dfe1bd437d87011835213e4278b60a3f31844307867091171d1c94f4435a49a07da161c88b0bd2297452c9437189e32146fa86af0e521a743c48911235a10d45d38279058654b221ac5e9286e1c8c5f2926524a22d821aaccc1086a54dc7d6953f06aa1ca46424fad8e462f941bf8b24886b1b2c5b0435599821eb4617872317ca2c9435884350f12346c48886fd23021e7c1aa85cd286e329a21accc10f5a30bc1ca860f04f21ae43918a5d14b216dcae18ca7086a1b3c42b865f23964a04317820d04ee07fc7d6443599821eb461783950b6e570c6538489190a2c9435886b914ba296465c87452a1e08849e5887323f210d4854889f0a5a07f47d6802aaa1f33043a286090d6209e43d68c2f0e462f943ba959d10d2219c473958d2a1e23f2acec27919821eb4617872317ca0d64a87c2b706660bea9e5c489042608849e594ad0992173404b950f0f3d54fe391953f17c9211648c829724d1207640e8845185d54de3918be504e22d82739c5bd0f1119de303877504de19da40ecb61125221ac3918be52586330436583af103a329c1aa959d16490d563918be5056e1bf415c879f174e17442ec8333192e0d5456e481d8e462f949618cc1075e1b2c138892910d6246c3ba8b2526fe56745d386f90e021bf43c5879f197e1734358837f103a1e2423b85b70b61227656e85e10bbe22746354845964a2d84435872317ca0ddc422826f29220e841529537174e39cc29f94da9ce71c8c5f2945315ba05ac8cd959718d5295e3918be507461a3c56e47238e46295c9534a5b84c2089a52bc38b0e450b36166827306e11c8e3918a57072632fa52bd1f12b6a3302391d23715ba30bc5928b6104d6297452c8a5b14ae47c466094db072624049568e7323762e9c6538c4f190a32cc3978722ab933ec40d19048a80711fca0155c78a3e3212addc5cd1c2156d63d68c2eab671b2c1d4879ea40716dc9018c84aa5b1deca96559d84de4dfc1ac8ba706e60dfc13c8e17197d563628f8ca70a3611dc2d95339876217843cf529f8b9a4acc5b052658e560df415c8c4f0d5e49943c485bf19094996932953f1981499648b8775073e2d841d08c2f24ca0eb456e52658bde499494f9339192e146ca8d8cb8ab0754fc660958315ba562e1d68b60aa7f0ebc5b051a18d7e0dcc398839317ca2c949bf82b904de1ab410c886910ce21ac14b883b10a61f148d0861f05c231ac29c8e4e8cfb4dfc15c867caa2709e401d803905fd52c624a84891da14b8615f953e8c4b0ef4312480d890a4b82255c775101909e613c811d0955490e1d394b08e771b4492144ab89561cec13c87b12586304a913c52102d61692406c5d702d611fcaa48869117e2034913473b8e76321a406c7030b4907160b5847f038a203490f88650b4a1c0c71351ff8156550c2eb91fea997122435c95b4909f1dd44275245841a09da91ac4c103161312904c4af0dd1)))) (q (q (ReplayFast.packedGroup 6 0x334a73ec70903ea34ce4aa89f099a7193434a868d0dd203ac6814cd18c9a1a54307868d0c221c246668a87150a33443278cd30dd21bac67f876501d634ca70bc6110c2a4f8c9764d6983aa0f226aad4151ba934ee6608b3306f6383a408c68d102133066668219166532fe16b93568ff31c5c38487f8997300cc125884a8def1a7434686f6994f30bc9764c978572207a642cc4f170d31ee6ad85371cb131ae346870902fe06043cb4c4f843238a261ec181098130be12d8de683971c5438b870f0e12072c6de4bf7a8ba37946ef83dd1bb52f96307861527b12ee60e58202976f0ae4397826f043235b45a682dc974f388c30c8ed696c31c243b48b25a81204aa56ecfd502552a06a6d8c3293ab4bfc095433986720cf4346869f0d2a49fc1fd91f90dd5274e4e98c3d0f6233424e9c64f18721ec4666490d97722ec43278bb6920f1a4c34d86ea920b0334383c14903d9004e92480128c4b047488a40138c4a004c38348f7823a304a478c47d08fe2fda462c0e729f122b608e812a913b1eb4643488b8e8a448a312c3c124760cf41638d5504b20dc43128693248d1896166823c847700a411d845a87fb1a2c97a40158f5e1eb4540401380e201bc01b8013002a00f46aa83c124760964163813b06d60dc411e86250d261a6c35183fd29f233640c1834f1a8a51b43c5930b0dd9215e394929c8c4b01bc007862510ad1c1e6aa83c1247609641638a4902763364a1483710e0e07e413a8857817a0772427c66f00f521063858680903b45cc7ee84d522dd1fbe292868086c3123c1b047c98da60134023848524ad1e8636a882e8f2b1ccc75144e18da61a4427086e88f17199432247598d625712391c03b297d1c1e09d85f30782530c166827529a2368484a46d984d649aa340c049009a15d233ecec3015d18fe3d8812a8c67274c4ea807a8c4b17cc0f045c3890a12d420984fa8b63248c432892510a6249c41d82970d5a09bc15c837b26fe1cbc10c9269050a0b7439e82e1074a187c237825119f51686a4887c92941166e1d185d7038a11fc138816b2afe16941f19571117d159e3a390f486771c641dd833a8a5b467405c452b833a3f22283c841241618fa1b0c6d90a010d562e8852121ea46441b089230d021e7a17ac707124d0b0e15c872b1a35070e3a385df0f3d05de13c877b0d3a1254ab241318ef6559c2da412b8262329c3918be502562b741aa8177197e171c77b8b2519661ab40e18c4f05864dfc10c8869052e480464242c38262329c0bb8cbf0b8e2e9c1cd8c7a838705dc65f81310b86329a0bbc131194e141c64b91970a0e325c17a8131194e05dc64285c502562b7463582c3198216846178c4f0d5e2d843648c4f08f20d543918be50eea09c40e18cb324fa32e4304918b11ed0b0e0988ca70586141e0988ca702ee17146278c850b6e04ac56e83550a0e31ac7d686af0e521c8c5f287890e02213c488450782ee32142db812b15ba0d543918be50a0e33042958ba7057234ea295c5a1185e0e5413c817714ba296419a82bf06660bf40be92810819141e098959685eb173417a8e1119810bd60988ca702562272110c7450f3d05de1108ba704f205da110c131194e0bd4244872b164a088464242f5964a04c465385b3190a1ca4292851b0e1616c40958add06aa05dc17a8ba686ab1c8cac58be485eb325c3918be505722b740988ca70eea4dfc434886724de210ca8d892b19720bd4880888b19810bd63918be504de2b740988ca718d6227c36a87a516c20ef405586cd24d630ba110c72317ca0ae4358837f04de04c46538c4f24ca16fc68d4177964a1ac43918be506fe09bc0958add0262329c52e8177192e141c38c8c850b120884295859b0b62159c2e6872317ca2c941bf812b15ba0d5462785bf1d8a244417a8c2f072a0ccc31290912292413c18d8cc10a9e06bc117890516c10d563918be5164a09bc56e8131194e1af41aa91012b1631ac5b080ab0d9a1894617954d24d6166442087a124161bac42b864d121a32e2295c22102562c943918be506fe2b7413786b102ee141c38c8131194e14b424485670a5630bc1ca83330caa0bea110cb2502561c8c5f2837f15ba09bc35881770a0e088429687190a5630bc1ca833303220bec1c886548a5704c465384890a561ac43918be506fe09bc2d083a3220231ac5b080ab0d9a0a94935883f0d7220dc1448097118914b66598c850e462f941bf812b15ba313c57e842b0b7e44fc762839512220bd461741778262329c3918be514ba2964292919902ee42a42d98c6b0b9a179c6278493092a33048b883b11cfa49743048cb884431c8c5f28b2506fe04ac56e8c850442313c2df8ec512220bd461783950322064c1c892d729bd0bd6358872317ca0dfc0988ca70b420e8c8808701109e31aa110c12b0a0e04c46538a5d0b3616c42e68221004214ac38c86bd0146064c0c784c905ea0e44176857f0636197c70142218262329c295852d0a36325c0958a5d14b200ac110867d0d7a0d5431991011e0204c4653910118d62b7440e88ad16c20304055875919721d2422485571ef6066c7c747598daa4ada33eca5d0262329c296852b1e05166e295852d0d2252c2283c131194e37ac2d785b3091e4e0c30043258b8e0c92095c131194e04ac5d3859b0a0e32fa2cdc59b02562e9c2d09589185d) (q (ReplayFast.packedGroup 6 0x1a54346897a936b0f2c540490d80220f2c09c86950d1a24344bdc9970dd5243609c801107961a54346890d12f61bbc4cbc0e329f125ee09c8011006e03944aa8d02921b507409c485799e63a5c2508ea0867f0de41c28b0080230f2c0088a8085bf1aa494e401190ae0f2c09c83390c1e1a34a2d833f066e0d0400882df073a2fd41c28eb51c1e2a4c946821913690b7e19c813910ae516c19f833700220f2c09c833706721a344bd839d16662a4c47a8eb480230f2c19086950d1a004416f839d166623d472986ef07de03a46f242df8796183c073839d15da2cac5998af716020e8413886a90e4e23d416182df0b6e4712008c0c30e960f2c38b870f0c221c241ce8bf5070a3ad47078cf30ec200cc13e8ea71ca6039c06e80eb1bca34bc7508de702a200fc2388e350482004496e854509aa106c74d485782720ce434f8717121a265c0618b3928b62ca41b783710616215c66783ef2902362a42bc37300d201bc34e87150e2e1c3c346870901ba03ac6de8189098e215a5b4cceb1985215e3078cb71986314c64486ad10ad2ce61e594290d3e3b724cbc3cb02720ce460094f9132e2da41528b3896d3183c308941b1cd92ce65b687b116d5265e09c83cb29f20ce4307945b066e0d0460e899713322da459c884f189d307609c8341067e183c9468139066e0ce434688ef054a26d45498e6c9803243409c83390d3e1c5c346897b06e20c2c6008a93283930066888dab284a374a549c34126e129f66708ddb04fa3752486c69f0e2e0dbc53e83cb02720ce434f8717071e2a4c1b894c3061630040378069121930061e588c502c6183c3468a8304ce50749b8928d136a23bc4cc4a9382720e3c9f5869f0e2e33846ea827d1bb653e406e93431a3a0dc46d6830b1b0206bc5704a7d879604e419c86950d3e1c5c346860512f625e49a1837115260c2c4868e051b0236b4a0e81af0682213c68e80df01ba1bba486c7150e2e1c3c384817b1b7a036c96246058e2e1a7c1b74139921a04e49f2860494ef210c36c460599961814486813914ee1c5c3848a7d05fe06240c28b0b183a37ac6008e9c9ad335f468c81a31b5934ee12d823c999f36c46da827d19bd29f63028b870c1e30e4665890d027229dc53e839d16164d0c10c8abd1baa36140cd8db094fb18145c3860f1872332c486813914ee1a54346839d16164d0c10c8abd1baa36c40ce81a11a42389498f86ee94ef1c5c307870905f62fdc61c8a7d187d04e6486860519961c5c307870902720bec6678c3914ee30fa668c2191615333e6678ddf07c23792667c3e7199d04e670b8605199650f438b870902720e74a8982ff022606146ce8ef31ad20c5a666c2571bcd04e63028b1512d6385c4868ccb287a0ce430786110e120e3c66882b515de038c6ce80f902723334338858b0ecd33461328dff199b381474693f907da2e1a58ac07300de0ad2486c6110c2a2c549f1890c97eb183c61f8b3317762fd41bb8cc11c1d243658a8e1702ae181438b890d062d329e03b807904052c56302943d0d2a1c5c34686ef01d2329c58a831b02ae2ee258ac68d0d2a1bac30786110e122c5412d81650ece19c2653d43d19991816a1e87170c0a381c66883f3194d33463028e0719a2332c34f87170c1e1c2417d927f177634ec5fa4e078e2e39c41fc831699a31814a1e871703fe334458a831699a3181466583f316521c2438b82fb1756382c1c381791c1e394c13e8cf2999b1c5c653c319062e055c58ac6950c1e1a3430886ef0dd603a412d93710ce11816665833919a22c5473e8ccd0d621dbc75183730d2a1814307868d0c220e2c205839f07762a0c3778ca7062a3b0c5f78be316820864934826b0d8e382470388cd11aa23244748293107a245c690828b236a39e424e851117953b0e307937f10d20a5c9348cb6999b39f46688ea3162a0ce43078ccd24d223348d6838b17ea4a6c9bf4ea38e2e0fc473883169cfb39f46684e9d9cca388c13e8d0a9ce3184430a8e709cfb0e545d54b1599a22c541ca8af6962b33441c58b330e2e184430a8b15073e0c5c2058e71856208f2597c6950d1a1bba58ac72b0ede33441b983390d3a1814307868d0c222cac5978b010d522bb4363925104e221a4161829711ce16dc30d8deb0842126458f8b1108fe13042888b1499a3332c38b870905f6103470b8cd11ce22bda668c717081a385c34f927f0e12332c17d83cb19a239c66ff8e0a99a31c24665871705f60ce45dd8b7906fe3ad47078de51ce21b9c1258ea101aa150a665c60f0c2a4f646654ccf87da39c2665cccb150609848fc4ccb8e121d945f9c60f0c2a296a3b6c7090ecd0ce6384864d06721d943b64b319c5e18e473d4a7d97ee29de5c38cd31615274e30886130ac61172486c0e717711db632686950d1a1bac307876d1996184453b83390c9a24323b6c3390c9a183c3088a7d1cfa1db4667890d93a63a74a04476d867239f4668864f15021c5c30786110c2a1c2415882271bce2cc418b83b507e22fcc17d837f0eda243274ece1702b650f49404e7d8c9a2a0e34a868d0dd529f653e864f15050ce632686950d1a0ce43754cd3870e1db2598cb310c9e2cba19cc32119a2183c30882a119a639f4199890d067232dc751864f17c63a745974ea396622fcc74ec387176d39f65408cd399a219343468e7d005a) (ReplayFast.packedGroup 6 0x52c0bf91cd1d2d2eee3078615045527a604080cf0135265e04f8e770c1e1854462c2d7045638523f3c253049e2eea19cc817249609360a5824b05ae0caa00ac01513d1027e19c8ded013e2ebc6df824d19f21f9c4628e588fcf033c61e9444867336fc1268cf90672027c5d78149288e467461e8e971cb2098c0759170849b36fc0798f030672027c53f8e6d1bda052408582d127d638543f38997049209345ddce590dce3b7a3f3c3390c22184c02e8bbb1d6a3b7c73e84691b2e425476487ff08b61f9c26684e7293634d25ddc0e5006e3b4c5dd8e0708ce3b7c0ac8ec904ce4722736d13f1cb245bc736919d81e6027c53f810b05a20b649f58e14a2df058c19c80e5006e027c41181411b2e473c4e28e3b04be38540bf8e9704f64af289fc339006e03cc04f8a7f04c644fc0858141138a365a89fc6150c1e4f6470a82d91cd9265e6df80f3013e29fc6f6814902160b449f58e1505b23a5c89f8e5907f6265a89fcded029236fc01880d30f9e1f9489f8d351ad60a4c14a8e3b06123ae289fc0311bda05240698dbf006e0ce408287150e2e18543098047011600ac08193211db606841f791929ab31334286433986722cba61ec60f0c2a09f48b74339813e208c6f38e3b227e33e461e8ded17ca0ce470a4c3d987a34d46f38e3b222a010c6ac803102922f9470a82410f9e205c0f7819d1b7d44fe13180e3227e45c61fd82b4a27f185430793d91c2a027c53f8e9705b236fc079810b029237b4462c401118930f604f8a7f008e45c470a8c3d1bda052489f80370116485c077918b1d2e464616c810aa3171a74346818b09824b5a89fcde71c76027c41191711c2a33e489f8e9707f6460e06e94f8a2e3098c3078615044d30f604f88231bce38ec70a8c3d19f20ce619c8e97227f0a0495e433999f2027c88a8baf030636fc76b833929d9445676680cb01a2035469a8cf9187a37b204fc09f1bcf09646f350959b2e18443098d591c0e3ad476f84691d92116c22e84e509ce151476d8d35037a110a75ac2670ec247e2703c7170e1e18443848ed308ce50347034d598c1e184476684712872425476944458392080a04fce3b0d2a11141858eb9013e356243cc0d503dd027e1858eb91056183c3088eb5029205346f68ed310f20734a438ec9003e027c76f90958ec2506a04fc09f2a4e34d275ac30b1d7220ac018860f0c2a3ad484a91151dbe44fc103916fa5ce385289fd369046a34d431c81d7017e13c476451159d6a0c2c75c8159009220ac13391151c2a081c9b48d3503ae52ec05c511584ce00ec03d4eb59d6a425612082431f5b38545f28e589d6b030c1858eb9008620ac30786110f9639f476f941b28b61d8470a8ed3040e11c49b48ecd01be34d2222ce3b008620ac3fd80310e2e1c3c30887091b2e0c7c0a080f128aa048c2a28fad1cb2090c88a909501863ad420d87cb1a6a3b241498445258d44560a080f10246151438b870f0c221c240b3841b1da64ca47644eb58e2e1c3c30887090186037c20d8eb50f9542560cc90951bda43d60cd8dbea12b0fdc1014ff98a8a1844309855108ba3b227d6c19907ea3eb469a80dd1b7e066c9628dec9f5b06640d192e51bd93c0e02180411c760c346cb4bb982ae2ee2761c0e7064208bc38b8ec3062e0c6c5dcc3f917713b0e190815725d93ad676684651d91382670483309cfb2eec2348e7193a63b22704ce090e962bb2736c17f1d2d30f634e868d187a4b5a704c7531dbd381e20d8ec89ab33b6c67bc7a919d71e6c0084cd1818e034c6934ccf8d2a1a347388c2f0dd532ce65987af1855332e12d91f898cb31940cd819d1a2933066c580f91ab5321638487650ece05844274c7b8d2a1a3437780e926e131966c081af1a3929f653e8cb6989f09bc68d4c3fa35a33da61dc84f150530e6632881303d930766c48dab0c723662600cd591af52fd65fa8dee814309f40504bf59bb218e47024bbb88de11d47694bb79d92186470c4b879bd623aa5b5ccf91a0e14dc66d4b39a80a354a599cd551c092cae1f283e71bb50b7e39682de961731ec7314af79ab650ac6da4a7d8aa62ca23c7c1cf258900463c780110e124f3a4bdc83d051523be34a868d0dd62a4c751478f8f1e30ca2a9d2690aa64dfa3c7c01115ba1c2434687910f1e0e6c38487650c9a183c477478f95ba1e3c594833706420a8438480110d1a1e441b9860f07262fa465b8bb717551e3e30a860f00222b743848cff044e1a343c787910e961a54375940112f606240c193e50ec22ca453e8ccf07de3964731942b1ab523be5948cb7175623bc5b24af18d2a1a34375941d27c92bb613291f892f71a34384879103161e3a486c68d0d2a1ba219cccf909463b3209ccddb04f63792008c011186604e419c82670c1e184419e86708673004409c833912f62bb461f83331526243475a4aed82720ce434f8aed06662a4c75a927f13692bb600881390672183c61c8b0b15da4fac6424aed82720cdc540497b802204e419c860f12f60bb49f58e29152630e46688b8695271a5434683fb0dd525ee09c83390d3e1c5c3078eb512f64fac714836f136a33045dd49b598760e1c1bf8b7892f70ce475a801102720ccc61f869f0e2e0dbc5e4837f161524369f58af1177500464da890d150e004409c86950d1a25ec54980e327f525ee09c80110796))) (q (ReplayFast.packedGroup 6 0x3b9c090840f15971ffc442844a8bc7034c06a87150e2e33447648e61008e022c01b9217159604642f18e651657061c08145e381a6334476480d51cc22b2c5958047006e022c90b80ef00b236d466084cd09d2139c7348e5d0b2a15442f1812099833b2466880c326492cae0cc81a725de13a47344acb808e00dc04592170e2a1c5c3848cc11b164c846da81311cd2068478194a914fe20540f88b2b1cca165409a8aca965707a40c58b2b1ca53c0e02380370116485c660809f0a72399425c92d69bdb1c246f64edf9a724ff46a543df9cfe0f7c7504edb8c1e1854a1793d90e253b5e761830d281d3b4e13392de932f01244cb4ecd87d2212a764c0d3019a33a26cfc1510286367a761c045008638f25ddcbbb1dcd3a0e0a78e829ad7067463b8d6a9d730354a2c4e979906193c6404e7d823a2e5273bc6950d3a4c9c05c8e7183b613da71dcf0728be3bba703c26723c137b63b28753025536fe0e892ba813f500404f4d9993aa00426cbce0b1361359e26695a4925b13344964d5999fa136c6864d3583a61e9267cc1412689324641887e8987b16542a892f6977303a40da81af19ea2ee466e4bbb9dfe15346d147e786fe1e222a0c51d0a81198e3c38de48a8f3c2c77385511b4512ee1d7801087c73c141f185470a9636621f1cee30aa2367a04fc09f1ace0f8c5dd85450cc63b4c61e856b1d92119c25d818902fa061c6df8e971bda33e40a887e7288e1f6c648857c8977027c6b38c3d01f205545dd8663126a3b5c6f584ba987b2eec331869d0d1a1c246cb8c3d1c0e3b5c6ac879711d6503426049358e2a012402685708cc72eec2a283e30c224ff42b08ec9281e365c3318047009634d471d8e711bda050c87a80c71cee3b7c2348639048e24d43e087d91b7e03dc0904e778cc6012c0368bbb07c6158438b860f0c2219c43b0831a9ce32eec1f185611b2e30f476b809f1ace1a7438a8e6d8b66385634e868d0e1239b225dc0390d1a485c08b86f7097623aa331c68d17760f8c2b08d97187a1c246ac87971d2e381c76b809f1ace058401c869d0c1e185430988eb09821bdc264802b02f203942c880ef022637b403d822b0e96340c87a823f1c2a39dc16986629ab3027c6b3817b030a37b46ac8dbe9c134b5465d4bbb9776027c9bb8d669777027c6b38bbb0722365c61e8deb013e359c5dd83911b2e30f476b869d0d1a1c247048ded1cdb05e40bd8e6c9c13027c6b38bbb0722365c61e8ed31dae0f8c346861121ea2b3456b8ad30b72153456089031d9130f604f8c3d1acd381e04f8d671bd630f60be8dbf1bda43d461e4bbb87c6027c6b380390d3a1c5434f868d0e122eec02480f903ae485c04a80a3030e061476b85b31c112eee04f8d671b2e36fc5dd807902be4fc25ddcbbb013e359c34e868d0e12381c0be817902f63b5c736c4c91c131e5c4754e0787c6027c6b3869f0e2e37b470381851d2e0dbc70494809cb3011c8f54e09813e359c01c861101aa034c0638ecd1cb234d4996804703b613a476491a51d72519476f83531c7618e45f14e079bda356667c80cd290130f60a180f7013e359c0c481871d2e33e43f3944727a61f6a5ddc199013e359c2c98dbf1bd603dc0c4817d030e3a5c6f68cf9019a1f9c978499781f2485a2d6c68d27c10f8e76d83e31dae36fc2ca869d0e2a16b4307868d0c2a265c25d8bba932f1a7434683e3132e132476b87150b5a23aa5ddc22b1c2a328c5cf82191639265e76d83e31dae36fc2ca869d0e2a16b404f8d670d1a1c240c28e970f2e1e1c65447f5828607ba1f1cedb013e359c1f18ed3031205f40c38dbf1d2e37b467c81a102a21fd2462c6110c2611721f1c3e31db6027c6b3871502c2162c3408997013e359c0c38cf902c2162c2a28dbf0b2200e438b870903420334a468d9701f237fc6ce8189250e3a5c1a38e7705f6053c12e942304fe39621f1cedb1d9a2eec6f680d51b7e0f8c6cb8ff929190f8e5dd8ded118a0f2c04f8d67187a062474b83e307be39648c18e76987b027c6b380f9007201240c38d9c9777027c0be8d66918b027c6b388c5132f05f46f648c59d9a3b6c04f8d6701aa36fc0d088c5029e39dca198e150312061c0f88e9719f220541408baf2889231676d8dbf0342027c6b38189030e3a5c67c87f5a8461f9e140827f1f5915f62be811d0b05027e3f3809f1cee093c1258fac8fcf1f9c766809f1cee052c3fa8d9701e22314085899701ae385c72c48c5813e39dc307861505a223124cbc0f100823b3404f8e77029600c430886130fda1fcc3ec924f08ca3b2422e854502451fd63fa87f3013e39dc0a5860f0c2a265c70a8dbf01e6042c168822a932f1fd43f9809f1cee51f46df47f58fce445401887e71d9a1fd404f8e770296493c0228ec9113618443098d5908b51fd623884651ce23b4a3f3c09f020a1c5c38487f505fe2f9472c8e7707d636fc079809f1cee1fd416887e726ad1fd66df80f3013e39dc0a58997021629fc40a8bbb1bda1fd472c83e901a607b40d0819b033a3b6c6cb931f1a691fd65dd8ded013e39dc1f6809f1b7e03cc73b814b132e042c3fa885f0fce38225ddc09f1cee184430a8bbb1d864f8c71d4bbb977638546df80f3013e39dc0a5899702161fcc3ee8e59187a33e413e89e8987b39646df80f3013e39dc0a5899702161fd442f809f1cee) (q (ReplayFast.packedGroup 6 0x337c07b804f1a1a13440d98aca809f032c66b80d719d20034670815d0186074410184011c2d00e60068ce10072027c2078cdd00b201740278cd7019233a43738d1119be03dc5dc81210ffe200c44288b7089e18e4673804b04ae36749ae857d1a0d013e0068ce1013e103c66e80c319be03dc0278acb099a05f404f84210d3a1a3426494b4809f337c0cc81b329c23432006c05d013e033406385e3011650d466b86e7199a34446738beb19fa103c31c800d19ba337c07b819b009e086c227933d2825086e5f58cfd0a8a15349bb8d06809f022c066800d19ba0174a1a80c719ae178c6668ce70dce34445f58cfd0c72337c0cd804f013e103c02380c319b607ac2a68cad1a0d07ae94c8442809f027c3078611007607ac537400d811603342f180c719ae333467394350dce34445f58cfd0c72011c04f869f0e2e183c3088cdf001a00e40aa804f19e60dbc5f1835319ea075498f8d0d250e068412e8ae303d71864672404f811603342f180c719ae333467394350dce34445f58cfd0c72027c307861117ca339430c804f03aa0fc457181eb1869013e66f86950d3e1c5c307861119ea0dc40cf8be315c6075c3d484bb16cd0036066808b19be178c0638cd7199a339ca1a86e71a222fac67e8639008e030c04f860f0c222f946728619001a29bc60e921719ea067c09a8ae2801b022c06685e3018e335c6668ce719ca081c04f94350dce344430c8cdb01e62fac67e8639081e013c02e80350c1e184403e821b19ea067c00687bd15c6222440581d728f6113c0b985cf1a19086e04f86e71a22339430c8cdb0e2e183c38481d5263e0c2c6868ced05fe068416b8aa68117178c06a80c3013e10843078615006e4f6410d8eb9231638740458ea11b860b4c4cb8c1d1ade3aec16c83cd033e47ba169c0d50436366c2f1809f0c2a183c9ec8e1d05a6186477d8eb9008e00dc04592170842462c75080c30e2a1c5c6e1810303360cac3ec881306d2330475d436984ca022c01b87150c22184c05c8e7703b611748e481610add0cae10d8eb9008e00dc045921701de016408f42d381aa18542f1860f27b2086c70e8eb9199a38fc02380370116485c077809f0842462c75080590d3e1c5c16983690656208441287f307be366c4cb91911add0f7e02c80c326990cae103805b0186183c3849473043a0e1c1bd80a71cea2fb2169c5e305a6098c10d8eb9008e00dc045921701861c5438b8c1d23c2040a169c21b01aa178c75c8ccd1c7e027c210918b1d42185430793d91c3a016402d8e7f07be0b4ca39882310b20caa10dc6150bc618449f180c70436112c6a189d31a72027c2f186e71a9e185430793d91a42186430887091a4618e451c8763198928e637387511a9d112e063821b13a634e404f85e30dce353c30a860f27b2348430c8037018618442258c7f1a4618e45388cac8897112c04f80c70436274c69c840f0bc61b9c6a786150c1e4f646908619006e017406186110092056c03d82571a4618e463884ff294638444438d4b0022176c22744ff840e016ca42444b818e086c4e985e30c2a183c9ec8d21006e1a5434e85010896528c01b821b0c2a178c30793d9018e34844e9844b0092133469c809f0dce353c30c805d01861c5c3848d431472348c12b830d00f634a40aa84ff1a2528e604f840f0c3251ec440882310ee51cc21882d10a6e37fc689444b899a031c69c80c71a2a027c20785e30dce353c30c805d0186183c3088ceb1a8650342a6844b193a28e4440863910ee348c21882570a6e385c03d815f1a2533ae063809f0bc6016c0618c7f1a4651ec31c888710624c0a63fc04b19592b2e02c805d1595274e2f180c3009a23142a384e519d6030c06385e30436027c3738d4f0c2a183c9ec8d210c3223142a384e518fe274c6a1809f1afa14dc0c38d129afb183c6404c7f9a96013404f860f1a8e466467589d31a32350c2ca853318fd33ae01b87150ade32b69418e1697d7139c2a34b8385b248e210dc08b0186086c05e45478c22184c22d421b8436011c01b808b242e03bc2f186e70c2a183c9ec80c30d2a133427484e70a8e2e0c6d58c1d0f5233ac7634b838c2a178c30793d90116086c26684e909ce030c5c18ccd013e1a5434f87170c2236cc6d88d7d1b8251ec1038c1d0c72221c3d483711b762f8c4188011075e4d4a5c1c6150bc6183c9ec86e70116011c01b921701de086c26684e909ce151c38b87090e2a04c466680c3170630745f580b8983b075405c4b83813e1c5438b860f0c22040c6c28c1d030e18645c18cac97d7022c0238037242e13a40f4813503c1151e38b87090e2a04c42f18ccd009e030c04f80350d3e183c3088e471c4a373c6d38eeb1e22081c9a5840f0c3218e4a3d8ae3195a22040ea87b906e205bc5f5421b843606640cd81a725de13a46e7421b8bc6022c0238037242e1c5438b81190206061430a860f27b203bc0c38547199a016402e80c3013e02f426684e909ce086c7238e3d081e1544565cacb0241086e0778059023e178c02e805b10021fec3ff87d9104e201c44288131cd23b247758e191d36165410381f102ea0ddc1ba821a9d93027c207844b28f615443738f109cd3027c6e794c51b813346207844a99830f340f84547818637340cd8547017908c6118811e8a8f046402c805d013e133427484e70a8e) (ReplayFast.packedGroup 6 0xeac59d40998336050ca8340398d564e32007c00f22d213548b2400f89b613648b04007801a027c38a87170c1e18543848007001e36040c0817902fe368c6a881031b2214e401d8d15019200e46c58dab27b236148e38619287d00e600780cb0192366c3738d8a806f13942a3400f800e0034061809f08421a7434f87170c1e1a3430a8709001e05e40c381851b5a37f43cb8de506de00dc9ec80391be61304065849f1a3a198c5e68c5506a62ccc1b48de880730034003800f02f21854307803727b236b40c28de50d1a1c240c387971bfa027c21086e7166600e468e8c65010e02643c3860f0c22185466393e317e902660068059118a151c2728545261a380201cc6150c1e4f6404f842102f21b9c59987170d3e06141b78de50d1a1c240c387970c22333401d8beb17ea044c5f18bad06fa331a01bc007001e00340bc81850e2a1a740c385b31bb6032468e803b022600dca1994071bbe37b470240378d1a1c243cb8dfd1baa04e49b7400f801e001c01b800d00b2030c04f84210e2a1c5c3078615020600ec01c8d531a3a36b407880cb019231946f98ddb27b21b9c63f8dd51666376404c818b1bca0b64085930528e502660068d53013e37f4027c539025100e638a87170206003c003803700b2030c34e860f0c2a1c240b2818102fe31ac2d98039019603240f3858b0a8a013c9ec86e718fe471c04c8d751b9a3ab471181af1705026604f84210c22382447584970dee485c0268c01009a027c07885392662269c74d82d91c31013e04f8db51cca356c07b81af0a724c4a01cc7150d3a06042d9809f18d6059401d80591a26351c68c80f10a7223ac2c584970a8a4cc4a378ede801f001c01b809f0d3a1c5434f87170c1e18543098709001e4f640278103013206040bf8c6b238e16cc1b780391a86344c6a38d2f1a4214dc16c89a716e22e4c5cc802b06fe16f40518b0c80731c5c003800f009e02640bf81810e12185430793d9238e31ac04f80cb03ce1b9c01c8f071ae638847538eff0c320b64a0541e78e2a1a742d9809f08421a3426088eb1de900e630a860f27b2027ca0688c50dce00e46ba8d57285a35ec29981e68073027c210860f0a6e00e47778e9b1c322edca1f403981e200e204cc00d00b2027c6fc8d531a3a36b429b80f1019631940868df30fda503446287d928f237ba027c0070e2a1c5c081803a8073153401c400f800e1c5438b81030076003c04c8d430a9a013a04cc5450192398c462854d1cb9013e6938d3904365102007c05d001e032468980f10072350a01dc0370c2a184c72c403980ba027c29b9468801f027c2108e631ab62c2c0789468800f003402c809f084200e4067800f0076503446280071cba376c6c58e630a9a013c0be8d5b161603c49988099162d013e04f84210d3a1a34264804f1cc9001e6668006811722dc2be405b8a6e04a2003c3cd00761b9c007940d118a003402c805d00b6030c04f808b063e37e46ec8bf51bde103c2a6844f2792221c0039484863f1b9c38b868d02c610049628d8324b60c7c14e83c71b31022e1e68039018a003406187171b02022c68a43cd8076003c195c6e716c10b4e1fc9278801f003c01dc03901a2033c73080c51a7a33340068df301861c5c01d808b88021e3c18f403b807203440678e171cc1003e01c80cf018a030c04581650076349c02382d30f6a30ec00780bc85a700ec01c80cf018a349c5f5808b02ca1c5427485750b1500ee0458039018a030c37382d3009a2fac6a78e1702ca030c04f860f04c64a0c01d8d210c324a82169c32b1c2e333437382d31a9e34e431c8d228657333470b86e70c220b4c6a78a55013e183c308928317ca29bc30c8d2085a70594200943b0405022e01c80cf018a0034061809f0842183c3088d1d1bb6011c5f586e7199a2fd470b928300762ccc537404f894a14cc6214039807233f40068ce1009e022c9fe81d119ae032c680821ba81a2312045c04f007233f4026800d19c2030c04582d319ae0324674821b03960fe403982b48437343434a821a85a734340068ce10d2a073c10dccf719e9022e0068ce1013e108438a87170e1204c40be8e151a15013e0068ce1013e108434e8715009e05f47368d0a809f00e467e88c5013e108401c8cfd009e34349fe8b6b19b633742a280f100b202cc3f687d90242337c06181af19ae13c405f404f99b600e467e8cdd001a338402c80c3013e1c5438b860f0c2a173446285450ade0594101804f0a721644685818319be33cc8be81b3247208ac16c8ce4809f336c07880b30fda1f6409081b319bd00e666e8715088200e466d80f1009e17342ba808b0aa2337c0d98ad2811715442e6809f081e11040068ce10d2a1c5438b870903322b2c6ac8cd7039e1ea4098892d0021013e01c8cdd001a3384686804f19ae07440458d0101ae33a410d81631c2d086e66d80f1001a338402d80c304060f2c20083ff17ca33b47059356811734340068ce1009e335c0e880c329c1013e01c8cdb013e103c66e805d019603246808ce90dce3444027808b1a16086c30c8be519c9086e04f8539086221f43fb80b28117003467080cb1a0203246748cdb00b2060c66f8cf3177248e416882d925d23392027c00d19c215142a694f71a0d00e666e800d19c2057401c85450a9a162c6834039813e103c66e80391a02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4026801d008e01b44c993a913fa10dc77b92a1085613c410190c5218e13547c6499394ca264c8cf88ad003a27f421b89a1933610ac4cec0b114a1266e026804722ce3f4426a9162932716fc8cf89fc903b250c2f0881d0156263240ec04700923dac0268fd700d61fbc51b858b0a9a0bda1cbd0d11f2e1354867423b8bfe29b411d83970f5a1ebc532949f14b90e5e0358069003601b44f08a41142a20744cd8a65072e3bdc4c9896d044e26c4950821921e5266e2dd8a26932701ac034804d0036011c03683971dee25b411389b12542086487884d51f41207602680471039263e470938f1c61262e49985110d72121436986130c22027c22e842109f64e449df9448930f0054439893304ca144436984851a1213dcabe80dd23921c2438a91f90b0e345c2b74139840e04e217fc27905fd2606200927892f331842be497584f237fa4b7c27f13d125a600a94e292c7066c0904961818e35aa313c14b067247a2178c71b05e24c6c313941b0d9e4ada4adc25f05de4ecc9a040bb89ce02ea2bfc161022e09e49a095090afe105c1724957802a1d8c69282672065253618e9229063125160a7921086531cbc1bd826f0652275c1e885528fc32754540478d828e048231dc01500f64a0c13287648c67005407591a525061d92276c6b50cd64c4218fc015009218ea039d1591e7e12848a9403d8e5216ec76594c6802b13b401e89dd13ca005201ec03d0f6200543f0812a80e31cac1be8ebe80df136c88c4015935a1e344ee8015007a1ec452c403d863e2982016c2b9292250648fd40158f1a0c7c00a803d016200b4542899314e627ac2cc89750b420f0c4e4402d8f1a0c7c00a802d146225a400a807300e201bc01e80b1251a284c4bc402d8e5600f4058831f0b323844016839f0b9a1a9c4ab863313c6263c514896f070616fc511826b0f12290c48c91010bde210c50b926d128918ce4ab8b150c66256c4c38a13129918ce038806f00e62a9c319495b863e00b435c86a71c2217342cc872b00de0e0c4ad8961253a288c326896325561bc24adc5a114260f0c4de4957863e00b435c8599007a02c44ab895b130227fc2d083c3137125a65008a0892af0c7c50089ce929f4dfc10c8c3e927327cc332859906121d923c6d2c313f10c7e27693b1073613b41c989f928a629a41cf839900e201bc10183252aae172418f899b133a26a44d08939129e55cc4d143258e660c9218fcb1500e201bc10183732aae1e342e489570642270415c831e92af27e4399807100de1d9c2c58b770da24f7218fc31f138228b41ac886710a6255c4c58a4f0b4225a24abc9e31472255a534c59913f128e63979206945b09c4137894c93f30054534400f801e3f347e984d11f9525ee35b86d10dd525c62dc9398802b005418f89710f5e293c4c5812b0d6e4ec414e8393135a25a42d089c092e325c400ac01514c125c64ee8399276213b23c5c7330f211276904916c802b0054038806f00e61eac3d6849d12e228b224cc3870d5e181c24c449d8f5627e435780150ee200f44c389a3145a1b2c0588a290c0e258413583870933086424e918f093246d448c883b0f16239a24cc499094a25ec344449d870e1abc46688d5119223a441e8917051612748da478b89360a2a1b6c6cf0f15005600a836d13ca0db401e80b100e201bc03992a1147227e61b6877f005a1ae44fc4aab8e521754adc401595561eac00a4aab8fc21eb44ce803d01621dfc3d6802d13c61ae44e78aa79426255a537c3af24a128e62df842b135a180c4b4495b8d72256a00ac77f0029288e2dd87290d5e3b2c4704a13885616fc3014a018d7200b24e9c869107635b2301d1b50c06463a35fc6bf1ccd269e39693fe92e32794319495d808233e24a9c6650ec50db63bf836c928310ac10c90ee925b0e949bf48858ba2397a412c0411d6d1fce9f4918e8f6b181c61347a984fe437a370c6af1db11a5e0db81af2075198e7cb81b31eb1190e85182d92161178e83992af206114269ef859e89e7432c8698ff489e31ccc74944ed915a288a25dc6b1189d112e3968e8a865349a41bd832887bf09e415f952c879b10ac8c7436d82561eac5304369a37a56f44889218863f1ce494a423b847617642f08a12847724f42ea89408437176452041e7a6161904014823c817b044426a850880a702f435c80bd20c21ad40f3821b20c6010c82080bd0d6a37c481f80531e5212844ae8a0104fa186482386e320d5086e0219041017a1ad46f8903f00a63ca483086e50dc247d4823906b20be09f430c897080a708ec8289061007e3dac99384e720c60364a248199099a02f4349804320824b5c24b80532076073c0fe9057204e0db47798353208e086c4a9405380a2014c555423ba0c200fc7b5932709ce418c06c944903321334028805325ae05fc24b8aab2075086e05e803f1ed6010c820827b04fe40fc7948df10d7a4b5a0f3d1f520bd02f610d803f1ed602f406f80dd00ee010c82090611b52369c276823b047a190c0f3421b807e3dac05e80dd01be01dc021904120c21a6c108823d03cf190437640bd808641048308da9007e3dac04880bd0c821a5a05ed061008641046d4803f1ed602446d384ed042213cc273823d04ae096c3764091817a008c048809323be116a09cd367260a51f2094c10b169e0e8c5a0410b8762) (q (ReplayFast.packedGroup 6 0x1ca470e8679117e1f14421891b12521e24110867b0d4e19cc616877f0f321f8414d8b468cf3176470e851f0b761eac3948e4f0b3a1a1c33c867f0f1224644888843230208840e18b4511e2303460586b905362d0a5a2c77f184230b43cc8d450fc12d0e5a58b43168a35145a44e1d87662d1a63fc04718fd38661068224883b172c297841d030e105c2624135803e04d405c4def809a381a6f6c0e529f5371e06f804702ce25a26e1c6291be137069b293ae9163153407888b09b7b1ff45904697833a1a5a6dacf7120da068c80b4db3804a007c13b48db843235b446d92a29b6317444704daf954a2ab4547855315b136a608c89510336068c7c04da1a1163fbc16b90809ad735ac58e4d9d96b217445ad4d9b8d66253a6ccc0dd00f51d363a68ae11936174c6554a598e8a21b24f7c799099a29642ff89ee95370ec41d78a9a9b170124025831c9b0b1d1422b4d7d8096096c03d4d738f4617343fe4d6f8e5a46a4a8a420f841e08aa4a7c2b906f6253a6b5c5d11635359e348868b008e013428047f3973e17445cd47a98e5a1cc45d8474d8f521d3456b47a98bb254ca140d3c10f5209ec1408f388f531ea479a443586f61fca198c253029e10d41984d5ba282401429b914a91a328e4468918e9ab30a0430cc6191641355e01a8033005e3cca564c6ad1da91fce15c855326fe193443488670ed60a5c42983210fe528f65648a3c9a9f17545894b35a04e068c7c14ae995160ecc574498b966a0ecc5514987930e262c6e34d4b84f20cdc3b24d41849e3b3269ec271075e0d7269cc2b906ea0d620bbc49302ed34be2f68c4e9a530afc19b82fe86530ae41944d23a00a0b5c874438d871a4ec46914d2788563a1c9514d23a2ee2b72690c26104ce0bfa68ac81d0ddd1ed615c87b49a27197cacd4d118ba232a2683c4e50bf1340e20b843a9a0316cc07e811699fb1adc36886e8997f03cc65f4cf9805e033c92748b3828e160c459878c99ef53c42509336983b012c1058c1c8b3f17642cf4ced8c1e1cd438d47fd931e3cc47724231857e0bea056c0310292034c3e0400384861ff43f280ad0002000c11842d383a60b4a675c7af025531de0628c77142d33a61d792b099cf097417d4ce589ce442266fc7330cca2b9c8e9882f1cae1d8c0b3863286b71c0c1ad4cdd867a07f41dd840684431b0c1104cdbaa5e40f266bd5450fc5334612a9362816b145405a4667a94e029a11cc2390cce134a662c26504ae134a660c485277e03746e584fa995b1dcc9cb43b9877216620ffc20103fe213a64ec66b0dd1323e33c859c95970e3c56549158d8611242ed89149877479ca6b48858ede147c7748afe85b71cac4424283857200bc0198031125a21a4433883b10a60a0c1f582da969b0b845a6828a8e23033c121871113d1005600a8c3a990b00546424997802a265a63fc015250d072e00a81ca909f00544274177802a05da0fcc01503f131c600a951698c3005493946f3802a1bca62ac0152669240600a8900989f00549dc4c43802a350261fc015276d225e00a8896986b0054ac74c27802a36ba162c0150589111e00a8446983b0054a5649c5802a2712600c01522052fb600a9282979b00548d24bb9802a51425dbc01527592e6600a921a97270054a454b83802a47f25b8c0151b412dae00a8dbc96cf00546ce4b61802a340a4b9c01512e5235e00a88d6969f00548bd4b41802a4a0259dc01524a52c5e00a922a891700542454b15802a485a487c015121d2c3600a91c880570054015407b802a01ea585c01523712b8e0358202959718145004aa78e4e38b2542c01524e12a0625a949c8e6f11c439b49718e5a25c222bc77308ad026607b809889331dbc24c4071857201c23fac0cd0fe90b0e1be82c28eb31dbc3ac43558e8e0d5252bc3ad14ad07161d681c494e71aacaa842f98e520be2534c7732a91298639495b882170ecc0854a5d87f63a8a3f3c6b10fcd29663cc8d668f1f036c3c74a4f8d924ce2521c72d21c128c635593ec945b1aac9c5421586f60852514c6ab2a1526060b189808177037c05d452788c6334220fc527083d0d862f58360942f0314a774529859614a219ac2790669282613c9134940309e485349ff84f2520a4fcc27927050bee13c82fa860309e418042fd84f20bf2029c04100a527ae2f387ee93cb057c0b0876a93c71dcca5549dd8e5a3eda15dc3ad057507ce3b981f28a0b1d1428249d78e5256f24eac7732485273e36990f6939309e48e349c18ede45324dec3b31f3d0856397821493731ad464742f3806a0bca4d6c279273926a600a826512e5106e320841a934709e4a4448f78d3e0dc23eac7af11ed08ee023804d047613e43ea85fd091e47624d0d09d1fb206bc832499b8e661e5a4c9c19d1ed11f564c9823b233229b452089fd0da620bc52a8745128626343ea8a2693271f2411d48fb8e6601ac02680490e1623ea40ec68b0d2213ea11dc23b14d913c629c80f102824cc2171c70b0ae108ee11d8a15103a18045138525103a250c3bd804d00360074024806d115a15c427889931336500421d873523c619ac276822505c61d924cdc4890d7213024c9c01d13fa10dc4c98a650b7e26824c9c01d086e27f40358069002e011c024806d1dee4a84215899b014e264c0d18fcd09463c6a4c9cf2509464162278c8ad00d6) (ReplayFast.packedGroup 6 0xae44424b538d6209bc5a98c8318ba2d5c3a285d50d8a0ebc493879e96a716ec5558b53171a0ebc0384f9d97ae2f4457d86b1155526fe335884f14a228545138a4112da1ab455549ab95ce53f46368ba91952321c5938cbb17ce2d8c23f82b90e62147c1378745075e19d428244c787160e54263839f067a102c0fe8be916ca0eb457044c792ce32246558b6517d22eac59485bb098d259ea7e8cc2898f1ac40384487890e131a141ca67137e259c14189aa9dd3011c77444cb82ca49e2243c48709953e3e26c84d11f1d3e6e29285b49f33161c3194f85a9ea3e1483481a31fb93e2e0db8f8a9f2348d42e541d5809204dc0ea8b669eb711940f54e9b9d363d6a7bdc12b023a31127b2c3990b953d662078463089d3b267ac829320512cd634b8f8f206a06bc83b46978d2e3dec0d190208d2f06740cd8f648cc71a5c3318b35034e3b22076c0c101d93a1e0b58e869f1b465c2e54f89902a2412132c0f704c930d6a5e8c34937b31b456f8cc3137a2d8a790c525233d15fea00857e817b119405e41cb839e072a362c7730d8935be2dc8d6e99bf175c79040b58da602d24b1c6b719bd0a0e1c0828284cb050c4b141e784ca079a7b8c241260507162eb81c491ef090498e480d8da620323c7c71711ed12361fb878e883f123420f410f8062043a4f1c6cd13c502f606880bc9eb73e9c7ad81b11ee13e160d381ab1ed13df61ca8c3a9ef32b7c56b85bb15993db61839410980306840d58f809793314c2df8c88825313e42ad84fd009a3002085c12902160eb41d38bc89ecf3ce46198c090baa3092336c7350cda1d92111c22307393d8e5138a650b7629020f1c1dd0ac2078a7a7c12b0faa2b72454c8a9186139fe15f8e7f1a513d2e7a28b568ab713e42ad869d0d2a13f27a2cb5b0b762d8a7a1c3e9049e2cb218ec31d1afa07d2239c4730cb135ae6b58b288947128c8b98f45094245aa7a0cc9325a232da251c4a31e82127c7a144a3894612948b44f19818e033478c4f4982924002794cbcb161e314c6258b89074a154a67dc03119f539a67348f0d9e1a06840d390249cd341f481c81b321b1361e7348d86987330e47cc4e878a3e14220cbc4b3032d391e7238e869b0f3ca46c3485b90b64afa47ac8f525b1386670c86a49e8f386431586a49e7f2b3456f85bf15812aa61fb876495472aa4544837f154507de19c81f69e7330c46048c2514c2304a79acbe7129e32d26b4c7090e2e1c545b54c6598ca35a2723c0d31c8d3cce1ce81909e6302940fd81929cbb0d1417d499393263cc40ce8e5c9e633df40cd8f669e5b3e9484181af20853cae582838717013ca61f383e121551e4e39987929e4f41347de81af211d0aee29082ba9e4b038c31d4f1f87da212a55dd2ef031d2ade55a8abb14462ada78ec24f23253b2e399839b187525664ac8ecb033a066c7b14db59b6a3c740ce819b1eb53c767c281af20553c6e06d956c9dd3037431d4da9866e3c6a4c9d0371f2206bc83c49519dd236a44c989508cd319a403d4f0da142066c83442e785ce3c32775c48f090a172a61ccc391dd63db2001c14500053c6e69482bf0ca93c5ea0084c09e2b0b2410883169e27443c85681a7208501be0378faa89831a3434e84c09e0b1a3434e84c89dab1c5c38a8ed49e072fec61885bf18253bce035858a969301045a44eeb834e3f7a774cda9204936661328d989993181c3048cc89c7308341154a9191ea569c618461b8e5e186c71c88cc95172a2c1be8a909dbf05248c94ed99c5235ec6e98cbf1d1939668688f9109b643325a4c0451cb1178e5a485e2815f021c0574ed582062c52766c1b120e13b2e7bc81a3203d3b260d58f569d8f13f475fc4f9091a1172613c4db22592d1606a80c71e9e309c7da45e38bc62d147b781bb20293aee0cd81a5034e425a1a6c143069a07b23fac1a70fe939de73b8c30841f083c11586150e353ae6411821e9d6f012c12b807a8c87190c16a82d721493a6e74d90850376405a74dc1b5035e4112730ce9b1cc13a8e23584309b33011c6cc4ea1a976029a74dce9b033a066c7a34e9b9fc606bc7a54b49968a2d240d481a51ead30f60d98c3c9d27300427d4e879d0e3e140628f2a9d173a2c74980d101963c52749cf2d018a3e42745c0cd01aa031c78f4e87819a031c78b4111892e044273fc31b1be219849664e7797f616f46124e3f81ca38fa736c1fd07ee56fa734c3e51b0d399e2068165040201ea730cf491fd2068c7f04e5d8346408a605c5211815396601f8f649c8f03240678f14987306ac0d1906a815f30e40574e3fa9762ffa71ec6150d1a1c5c8fb82fe888b055c06d84449c5b1ae49d34e218e6a469a3f9c7f3175535e622192b5016534d624b820499ef1de43bd85fc8fd71a3434e84c48a4f13549b687eb0a4d0c466ff827906210ba613c82e90e3532e60a78cb898c3056c5864c2785a20b5c9a38f9c88a31534a3c933d08a130361638c26981711f486d4b4b9f1241c40d7902e9693407483981a31eed2d165a281b5033e06c47ac4b458bc606740cd8f6080070a4c00143118aba0c4234bc6630d2e066c0d08f6a8cc72d1434b8662968b3dbc80a81bd20fd002679384d51e2500066bc85370002002467b4b439f363ea413e8f1c91e3527c0c193b08cff34d43d1467b8e6a318233cc16301d225a2339c5d90b76))) (q (ReplayFast.packedGroup 6 0x2adc5594b5187622f1a564cc890b0e2d4435b8ca514da2b22652c6b715ce2fa465586778cee32f25a8c0b501da0dcc6198cc317d22b8465583698e5216ec1d183689607227460947419ece2c143588c30816b004c05a921d016a1adc5738b03194a1d045eb8c7d19060e945a88cef8e8a4f6c7fe89270d8a2d4e1378b188e83329405a8b030aee1d045a8c733293e1adc1cd81830b921ea45ef8c4118ce2f445c68b130d660e944a747418d6e2b9c1ab46fb8d6e2d421abd49f0b6e1ccc1cd85c90f520d5c1d286fb173e328c58e8d9b18911bee364851f2b5e448c45f88bd0df61d145a9874116450d5e5ee8b7317960d5c2ea87311c81329605a86b715ce161c5368be9195632f433b8ac9971631ba33bc47f0eea1ccca4f8373073617245d58b290f52314c15c826f196e1acca958ac8816b2c0c05a889d191102d60768ba1195e2c0c07685870aee02d433b892911d633bc111c7ad04452776620842b18cd0d5eabd8bca844731445f38a6518da1b4c6a28cbb0c121b0c3a28357196a13b435a866b04461bb428a807a86af147c396842b0d5635bc4ee853b06ae32b4452492992661eb4636475f923e213a33bc0b516060dcc2bb8ca511d633bc36485d508fe24a4ad786a70d6a1f14530875f196a19dc5934ca5994a33be3d68ca8994b1ae42c385d5125216dc7b185bb19b62f9c35c8ca5124621947a294911a962ea266dc6b90cd6213c28b80a5090d24a62ea95af0f8a24a4652c7ad15ce2f9c65d83a50441305699986ec8cdb1ae4ad6434b874248ba05ac0ed0b0e19b4637893306e61b4c2f980b506961bac6b3839d00f609e41a38764816b02d4348891e86970d2c543884e98231ae428b80a526b61bba336c58706e615dc6618be919561ca42dd851f0cda2fe662986af0f12245c451853b084210ac0588cb68cdb29b435c8ae7197a18245fc86f10a2e01ec5b28c03196e1cd43364c03954e1aa4534891897f319ac65b8aa70d5224645348b6497630d1c03d4b8b8da6247c5bec84f0dd52c0e076837317162ec435b839b293e1ccc90e8ae7030617243d48bdf17de300c6088bbd16fa2c0c60b8bf9182a0ae41378ac90d664e525f7c577184a2fec6048c2b0baa3b925efc5870da617cc48f86eb0dde19bc4278c7f0092077a5d8c0ed17422e465c88c12974314942f487ef0b6a05dc1ce4b918aee0dcc6188c250e5216ec28f839d160a3b1448b88a32a722b0a5c5c0ed18652b0e09d83371cfe352a55fca23157e2b0c5bcc6a914c103b696180ec96a34bf43778517109d2c7e0b58cda95cb46546744a7389761b0468d47a981121cd435a82e70cdb51c433646c18d522c821a5c66b0cde1934427928d05be2832076c38b072a53f42c3857706961bc4a8e864d0eb61d8407687a908160e7c3608ae514e62e5458c8bd70aa63202539c38b072a0dcc58f8b5114e62c3a5a8c6b104de2d442df82df05862e8a572cc5117522c9c3598f3492cf1ab44a746c186e632246618967137e1b045888a7385be2c823d4c18303fa08ec0ff46c18f521ac413784bb05861c0c5c5844b176103b6a8e86f10d7224cc3778699246a1b0421d8201014a008c28580ec935707f4285434b87160e54a7e83730a0626ac1a58ae514e61b4c6a2894129a623ac5bc8b95163231145eb8c81190609bc361849896f32c7c5bc8af316422c8c58e82b90c0e2a9c3a28457122d2de63b886b104de3b1448c8917111a2d4c5bc8ca3196211f430491b296f3284c2159105173d2d4e5c48c4b1892313415c86071b0929ce044850307160e5428c807705ce29cc5ca8b19188a31745eb8c8104de1b2424c4a7387160e541b98b1f16a62c4c5878b210b7e29cc9098aa696a72d442df8ec51232244444691ad16a62e345398ba296a7284c5378b5c96a32e2462582b9043233bc8d68a6f16a12c7e5e58b7315f6284c5f04ae5869626ac1c5839529fa2b9428c8d4512822c9ca7e8ba9195231446438be719760ae4398847d0a3e1acc137850496031acc23e851f0a092b961a589ab011253f403b851505ce2c9c3b8838b072a53f46368ba918a2321c5f38cb50d9211e4359842b04de181ca8c918e958b1b24359826f26fe497493786fb1c351d7ea918bde869726ac044850329fa161c1a589410a3252d403b80df05ce322466189bf0ebe2ca24dfc5bf18a51d7e1ca8c8906e63b1448c888d0ebe2e2c5c88a7317611d7e1ca838b1912259c13786b105860e7c20581e31eda178c3af4967979e2de45808a1317dd25067c6919886970224281838b29fa0dcc475896717d2250428c86d329a632241a58b11163e2c84357847d2ad22a9a1a5c395191253f44758f6506e609bc7628919122222348d689bf05720d7c1a581fd0ebe05ac655475f958a284c572434b8d6209bc161839f0ebe3a841a5840a937f2e2c5d08bb1085644124a0c39529fa23ac7b2808900ee0b9c21f8c89045a314c5d58b29128232da173c4ed0e6a02c417390108ebf09bc35882c3073e102c0c7875f1ef926ae2c3851726ea131a442c219235a33ba360c66b23ae213a263c6b915ce24cc1c5839529fa0dcc65784c7135626fc97e86c1110a2f745ad8a4118fa2c746528b9f075e29bc585807b0e521ac43048745057201c443488670cda0a5c47e8ca30a62463a442cf9d16a62c4c5918b1915e6353c30487450e52) (q (ReplayFast.packedGroup 6 0x12142af828681db2b7c1d58d4d18da03b447586b9105e32ec110892710864a5c5b140ed98da1b241d5851f1116550c4f988bf045e2d8c42182ea81730dcc5708cab19862964594851f0b761ca46378ec5122e228c29d8421016232dc2158c530d7214442428f911c5901de0098009816a0dcc05c85cd0ab215842af80ed06ae1ddca7e87330d6e527c38d85b7056e01dc2cc839f0012270c4a18491148100262cc839f0f3202d42c387331dd253f426587771d961dfc3a5854518e23c947cc8e8b19fa36a43268daf1cd639844c9843f0f662564497893108d6525c44d850d0a1e128400440778ab21c6c15b855f0ac217342ff807714da270c4a18a4113c20e94248ce87144d01de369858706da18ec7cc80770dd20f243b0894c86af02e42ac80b506ae16641f8859e86af03b405c855f06da173405a858706e60d5c2488c7d1912321c3d686fc892302e407685ff0b9a0dcc2488a6514821f2451189fc8923161c05a80b90b9a03b41ab85ff0abe15641ce82790da6161c0448f991dd23a4c38d441f8f5a2f9a1abcb410df625b453289c3128629047b183b115f103b605a80ed293e060c2c387331dd202e42fa85f30abe0db40f1839f06ae31f46448bd7190633bc62e435781da02e42ac87330eee17d405a85f3293e161c77481831cd6078ca608e570c9a1ea41cd94fd0abe0db42e68577083e2fbc794835718c6263c633441f97d232ac33b8c6e81db02e42fa85f3016a161c1b980ed1912289c9ed8c8716821eb47b340ed817217d42f9837301da29945368a41142a2aac358896c81db161c05a8b41073a09e405c855901124e0205cce11016a0a842c383730aee02e43bb87330d6e527c1cd8e6b1dd220bc0c187a9087e03b44de8f99083e1c043a093db17ae2c645ca8c811536253a20fc6d309fa156c20f8491112d1d063998e6b29fa0dcc380894b06ae318c5e88ac7162655cc620470195c22fa46558c6f14ae2d92076c0b9293e02d40c185870e663ba450840b99c2202d42c380ed0172132c4de87410e0126f6024804715911d062c380b501da02e43a085b7157d1d060768587016a02e409487409297353c612474186e638442c380b501721d041ce82791dd22ad41e4894b0f5a26f205cc3ff05662d0415894bb01720124564c663128503b670880b50b0e0794076870092f7011c02684f881db161c05a81e51c2203b455f897b159204a636980890b0e0e7413c8ee91f3204a255fc5871ec623ac1ce82791f323c9455f4ac994ca29b4561c7ad13c125ee7088373073a1d0455a894b12f60e943d68ca90a3e222e65d888b18d92afe35c933319b61ba255ac6651a9503b62c381e501da0e724bdcbdd1f3a2f9a4a5cbe91956330c65e8c6f165209bc35891ab1d8907961ff83f103ca2d0224ec5250efa17a499f92310fde2e64348869926d6127229ec51f0a7922367ee819d214120be2c38cc50d9e20bc54291d28df70ffc1f88b410092011c2f1894a81db062456140b586e603b405a87790df61b442cc8e110872534cac98b7706c617342ac856123c64dac39986f125fa4df473c85cb11d6254456f8ad7157e2b3237dc0b50ef203b42c383730da2384421c95930ac2223439988f10d6e25ec8f186ef0ec219bc15b8c7f156a1b4435b86ef12f619bc63f876111e2534c5648ad7194630945208db50df60fac1f7843f189210ac8594ac9a93e16dc4788e110b9a16641cf8ac9152e1b44a69894315b21bec4b88ac095932ae47438bc2911b02d4076888c956b31f46098acd17ae36d40b583eb07de41ba54bcdb507d60fbc54b4a958a2e4dc2446ce110ab2167e4fc839c816b167c19280b501da1c065818c88816b167c19280b489bf0e941d48a94816b167c05a8701156a250426f87ad0883314456f8c6d0bc21b241d584790ee22c9c3598b63015609ac94b8441107e32ec304918889bf167c55a89410e0202d41b98cc315c231bc6298729137e1abc3c4891910862ca494b8b64888327cc1b6822f08820a7c93184de8e03167c292877b016a03b41b98c3318622ae43948ab51e062fec4a086af18121e2423c8919111a1c045e182c719da4dac6158df70de11c061d88701227a2d1a55ad3750b3d224e34886990ddd167e05a80ed0b3e2ad444983931605224e2cf839301da02d42cf8ab51a3603b405a859f156a0dcc55b8ca50bb20eac44987ad18da35144998cbb18a21b0c3a28ece91270dcc07680b50b0e167c55a8ab7194a0eac2ec847f0f5a299456485b711d6336c35c8ae70de232ec2818745112602ac7a24ac987561eb428f91230e8a32ec1b68b63088247fa55acc8906e60e4c65585770a3e330c57087290b762964637893317f129662dd87290a3e175c7248a61117a1aa44518cb70a761084058459f816a03b41b98ac90b3e2c0c35b8ae717ae31f45668a5919051bf655a8bbd14b2305a2cfcac9016a03b42c383730aee088c35b949f0b6e2b9c2cf8a410dfa2e2c63146fd86ae30922cfcae70a3e353c6b383ab0dfa448c6b7816b117649ec2cf4d6f93862e2c5e846fd8bb21bf43a28e8717c5359e5738aad12862b6c1d2874522462e2c5634d4f95722f0c6168a598d862962111c2231a3732a4494c7ad1849088e3b8858706e615dc55b8d1b125223ac1114d1b994a1eb45f395b7117532963d68ade956f30c43398ab89567) (ReplayFast.packedGroup 6 0x30cc2e684ef157217b43d5812b18122c146198bc318420f3c5c08a4d0dad13be5828bc318661f841d884ef26fe10ca277cc210e8e49bc49592b3168d132e3d5812a898f0d245d844a9909e1d8a1a3c66f068e1daa24ec51700f50f96703876287c3094432e43cf83223c0c08a8cdb2ab107ce1c883c92896178a0f1c3e7079e43020eac1e303aa07cc1f0914921760f942e685fd0bf20664266849d184230946188bfb0e6e148435784a9012e064a24ec19921760d441ed83ed07de44e4892910d03b2076ca7c904f1f82424406180f72936021c66b43e5a29e48dc3a643e183e6078c0ea83e10fc212741f390d907ca17e224ecc31160a0e1c219d22317010f96369877d2b4e3b740c9869304ea199ca82891e87c323646b58385109902be06380ae869b039433341f383c607546578389147a17e486c8f09229e0f9c6048c21184a30cc61893a508fe1b243a385210f0a1e0445f88bd2246239c47e839f04d245fa0f1c1f303c62da43d68e7683c707cc0f183e10f060e241f285bb069a3ce21f2c3e103c60e242fc87e10d7207cc9a78c211812491c616845f089245121f0c389147907ce4758cc3193232a42e887470a4230c40f183890bf231b485e847f07da0f6c1f791271ffa443c131892315de487c7e185a5033a2b7c79894f883c71e1c4758c991986344461883e707c20f941c485f9215e42dc0c980a529f107560ea92230fc107561c181d51d5607cc20f83831d5607cc8a490bb02a20fbc1f683db221a449489c830b209e127464c8ca919861d1c29085d111821534891914f03c6450c63681db032606442778d0709d63f04071815f12c210cc64386cb1d9e314224ec7ad069a326c5d585210a9e0ae43958c1a83e732bc6108c25178630cc6188b8111b21d1c29082b90e5623b40f987c5191e1e220eac3830fc222a40ea841f883e2fa20eac49d19322ea46548cc30e8e148415c83a506aa165c643873126de075433a826f086a21a42828cb5107632ec39a91a2893b1eb41a684418b7632221c1c7e106af488c548434d8f5a32aa192d3d717d10af61bc838316e5088e369851124e9083e834954b2141079680c8f73034641ba0f1cca902d62b7a0eac2bd175103b63128c88817b1b4c2804077813e11bc2318eee802b22b46434009802a00242d680090c1e027c03b80150b9202d65138a51085627f203bc009002a01dc2e38dea80ef005400485ad002a0e4ca7e80090d2a1c5438b870f0d1a1844384858706e606240c185c9031601dc05a8011129602f4774852916cd02f634a868d0dd61d849f240b58b0e2ddc708916d0ac219bc24e8b6a80ef062c0c1818900121a5434687090b0e01dc77489c7093901de38a87170e1e1c240f181d516d500560049401013e1a7438a860f0d1a0dcc00a8a65144e1a0452885cd0d5210ac4fe92350a22285453080771481005605a800903ca37aca00860f0b0e0dcc26588eb002a02f47088f0b01da00446a6838f02531eb42488c12817b37ac2c39401099623ac04f87090ac2157c1ab8ee71dd23e647928d471dea342c25080bc81db161c0049401099623ac7088f0b044604a4ad24015813e1c54387860f0d1a18443098709079603b41ca8b41199e1d94742820f002a391463d875f1c46030c0218dfd08b632e42318ee6816b00240f28deb28021a542c385452aee132c05a88eb1b9a0c943c784410ac2074c0038da3291a37f2192c3250abe0d320f2c0090d2a1a7438a87170e1e1a3438485870312062c0f28df51f3601dc8cb856116d6442c2638d990ddd132e34e868d0e12132c9df863a89971a5434686eb152a1bba263d10b1bba1bb224ecee918fe1bba220c7090b0e1274774863b1e4a039c220449d8d2a1a342c386eb0dde19bc63d875f19b64fd463f844183aa077a1abc5cd0d2a1a3437586ef0ec231ec66d910b27ca23ac6a38ab31b46068c6fe4223801200441118b02864b0664004809f0e12161c2a283251dd23e6455f8d471dea37342938ee6869b002438a86810332027c384858703ca0c947748f991e4a2afc6a38ef51a165364785432580121a5434685870dd61d8463d93e51721079600494010d2a1a7434687090b0e172c7c885171f322df2076c761152502d62c380090e121a3434e940101da0f2c2a2819903fa07942b08007016a23ac6fe834d1b4502d60fe94011e0a1bdc05a81851daa131c1f888fe83cb07f400494010d2a1c5434685870d02079400a86eb0dde2f7c6088eb527ea151c20581d50ae903b62e58f910a2e131c1fd80b98dce1d9205ac0a51e0901de2e28dea8013002419280b50012566405c852514020e2c3bd937501da0d5c58180092b32149405c8a01016a01dc1c593750ef603b41ab894108821eb4248435786ae3222248cb0517022fec5098c2a88831104618435799862ca4173cbab18a60a1e5098cb681db13b412e82e68173161c05a80b900120f7c1ce40b987f60fc46c58b4080ef002405a85870bd207945d09197093900260048393001202d41508077071602e463e8a2727b62b346098b19113a32242cc8c7116ee0e7c6408b5718ba181c13589e2817300248f8800900ee0e2c2bb80b91a3615dc03b80b900120e2c1b98ab70f5a0dcc05a800900ee0e2c2bb80b9156e1df45938adf1a9a0eac07686d31a8a32ec3a286c31d9e314435c89cf0a22)))) (q (q (ReplayFast.packedGroup 6 0x33dc5c54bb18bfe3c843004b8b8bfa48b430041e583ca2e2c7c381af20592e2e0ce819b1eb906965c581a51d9a40ba4c9c95112b2127c4c94ba18256505c6434b99ab9242c25c8d01b03463dd20d2c1a5033e406a5c5d0b92096066c84640ff82ae03fa5bec4b927e92dae231846d1dc52b569078ea9044a00a421b49578d7255ba07fc13d004a03fc9d045738ae62b542b7804d12ad100e201812a96d31ccc3c58b3f80121d9a2c1c7550b052cee69285709607002469548958d2622521fec6d307fa1bba57ccd0502552ba63208d3a95cb2b940a78f4895cb42d40a58ff48c334544874914105021862571c2cf02052b56385856e9593027c6ba8dcd28563bfa55fcf8f1cb12ade13e821c956713642688fa8955f161c03d46618cc23882553c041007e3d7a551c12b023a2d5a54fce7d02552a6e23885828d7b4e2413086bd1c312a5610c86ad05150d3e036806b069e362a4b1c6cf12c52a4e26a900e95172d3ca61492f878224ba544c6b5193929de5a0840494b3011c02680bc8bab29642ea85d11809296660f8c06949b48cc3744a118c121b1c6564a0180521172142c2a504d60a124f1c6b11bad271e373876a937f19ac6a54945902625124dec2bf05fd262e3a4851d12df1dd415c8731259d25863038c02929f22b460948dd878a16621adc35b2a4921ce356821910e624cc32682a111ba49a24a5c72b0dc125063d68c98926356c4a50492fa776313a476c72d00710d5615c835490931cd49c3455b8ab62124acf95a891b30ebc57288f2810b33a48ca80849183348c89348998d520e840384897891251aa445c5191125032679784a121c5000e0648002909b0a5414c90f890932f0c5268c32908f1c2c3b2455b96ca30cc1d08be889c313848ec43258ab60c94861482f866641cc0df90148fd7373c0cd8da681330f4c04c47b5818a39523d9c6b725111ea604f84210fd51e5e5db85b28f1f097c11247858e2e2f94180478380d22b8a3c0cdad036a34723a0c7410e0206c47b5466d8cda20349809390841b08349ec475f80922d823a0c1b50e0109fe13f884912dd13f636984fd25f6199475f416982d22a8a39bc0e92589156e192855a8e033f2484b81af20ad1bf68ae90670362427a37dc6651a751bb635c8c148daf1d9c386831a8d930afc17e40bb8176008c44c46c19fb6067484f4677a21e3f0c14990fa802f005c00d8277096114ae33b819f0a5519de84b81a91f050c961928ebb204e06b480e46758eba1c6a2bdc6930d361bb2199c1b3037240c2192c19f0336415a057c19d015d07c60ce819b1ebd0756071866682d32a2c1bd8387155d00562bd8015254e05a200ac1f102d20ccc0ea81f10cee064400a810503261b5c19286c904e221343f9872b0572025c6b586b10bb62d34109821909da3d02199c67503aa07c419986778e9a55741ec41f182d21b040f8433383aa05a4a1b833283e3075400a90bd2296453c8498193032205a41e581f103321b5c6ff88eb0cee568236bd55d1bfe56820f8c151072241440cd80f7284207c200ac63b002a47040b446c99b3a2d9233ac675238222b2360d1c10bb519de26685110e6e451a33acc791912174463e43d987b2326c57085dd18dd07562bd81d488072d943d58b6286771d9c39a843e8667064c96b819107760cec0ee84951bfe541419984028cbb1aa4abc41d583aa05a466e85da867706442d9833b2b1234020eac5fd03aa05a42ed870b240919561d983b1167918ee32a863b070e31a232acba916e60dfc579463b964e0dec5f34015915a00545eb837f1631176e09588ad01d9167e4238b27196a154c5d4455ba0fe06c481d454f8a2a47820f6c14303d902161d78e268107021404188e68a5309e49c04527867a1daa287c6b10d81140635294a7248913be3b583e58dce10321c1c38307ca262c1c38ae887cb0df41bf83b115110e0e1c18aaf07662cfa1c1c3b1153d05a61f281690e121a343cb84ef0c0a05a4384868d0f2e004404f83831d4e3ab4299889c89df027c210860f184a30c446c8c13083e16ec71685f91e15107e6158c1308562fea1f2cdeb02d305a41f2879302561ebc56e43e598261e4c45643578e664a120f9c7750f69078e15f83370caa48520eac5b30b5e123c300416983aa2cec1ab841f03e60d5c0b481e303aa1f843e38193012e13bc64d8cc3165231bc64486b104de3b141f289191e0220ec058828b196e084c10c9215175513be3d68c9909de31b21f2d14306da2b520f1c357083e07cc1ab81e30792567c89c41e383e60d5c1e481e283e70d5c20f81f306ae075428087ad032606446448add137e42a4052870b07ca3492280cc99198613bc3e38c6c89df2c9c1d286d71752321c91188ac83e70d5c20f835703e60f3e6528ae083e707cc1ab81d5079e1eb4a1b8bc8879f0d5c1e78c9919862c9c2ef84ee83e70d5c20f83cf06ae140431e819303e60642280c5cd164e13be1378cc3074a32643a38adf07922d8c27790b90d9633a40ce8a77124d13be64c8be719862b7c5b1874715ca54421e7c16906af07546108c3318620f3c1ab87e109de14048a785db2aba3022280d14918662f0c2f68a4d1812308489c8fbf03b2248c82787c30a9a2a9c8a18c2b1e0202c2277cc3317862ae41d883c922710d5e609835711590f3e0ea83cf286e3c0a1e7c1d51862) (q (ReplayFast.packedGroup 6 0x7dc9748185098a02e46cb44c583ee061405c84c50e2e2f9417d44c583ee1c240c287650dce02e434687910002027c210869d0baa4efc2628c8526e2056c0518ed48bab07dc97481850172000431381611c161752313c1f70e1206143b2800101721c5c7928c2f031a37fc18d428f813e183c05a4185851e02e4346870900021e440fb826302ce0614075863318fe543418f8a6318ca0d144a189e114ca10e44aa44c99f1a1462147c0b903ee183c30a8717051e02e4346870900021e440fb82630ec2059c04f803508421a7497486270dee4efc5868de71dae01dc18f87130f0e001c26494f90796212a37bc1f70e1200040b3809f0c1e061405a86328c4f02e4313818509720632313c00103ee098c0b3818501d63a8431341f781721bdc5fb868d0e2e183c30a87090f221d942068a5b05f607da37bc0010ec22a0a2a3c09f006a151a313c0b90319175604f860f172a0fbe9478b8883ef183c5c08c311856334c58240b9800200249bb83ef01720004004870903ee3c5c373841e83ef0004004870903ee107ea86876483ef02e4000868d28ee0fbc5f287611bd623ac6fe841f03ed13260a481431aa1107e1f68e8487df0fbc000800926ed0fbe00080b900123bcc2c5815b07de027c21086f71da90fbe05c868d28ee2e1c05c8e65000200246fe86950d1a0fbc375809f0c22184c22e8ee708c60114006874b006a1d84742814f17690fbe6fe83ef1cc907de6fe8e851aea388c572800d03ed02e60c4870909921c4405c841e8a8f1db48c9441f80021c440048695083e1e8c3d2818b0a8e442c27481db2b29107e26493e50e121d94000871100122fcc20f94fd0316027c210869d0e2a162c2a3815b128216d42e59391147a189a20fc4c927ca027c30785d50b92107a2eac70909921d94000871100122fcc9f2818b0022027c210869d0e2a162c2a3815b128216d42e593910baa189e7128e011d1235dc68687eb0c4d250688584e90b8a17e2462c19923251db60a4814f1ab91c460008009165e13242c5815b1c2d151e387858b1de6056c6b444c980020bb6004950c830b00043b0890c800300043b6411f999a3b0a089c24504863932087cdf91aa636b459c89a5021d0006089818503260004176811f022600046ff940d118a069460f800714c6027c210869d0d1a06142648deb02be1c243b1947712d223ac06f8eff1bfa25445dd8978830b044c3468001030a266c08f80e51bd6057c384876304ce25a46f7831f126a28dc7b18bba822700040c38547000250cc34f871706de047c0af868d0e121d8c3c886e71bce0f9c31d81130e2229944e18379068a2782388c96901be2d9a1f3c09f006a3a9c6dc8cc519e6383c7298e3508da09f40218710823f000404f84210d3a1a341f384c5023e37ac0c982ed1bfe307c42b809f1bfa3bd46e68d0b1b461284aa948f5813e183c633411f87ce151c34687090f22000419b811e8a8f062400043e7813e10841f38df91be6151c260941f1bf9151e0c3800087cf000404f84210c1e1a340c384c11bd651dc47581851d5a0f9c19e841e87c700346ed80cf19c10f6e2fd83c50bf100060008c690e960f8c1ed8ac9031e16b40728deb001a027c01a84210c2223ac7048f630dee3b5458a8159061a25a476d8547118a2fac2a281372862553c7bc8c8f1b91151e04f80351dae0694721853325210f6e19e83e300021d2c04f860f0e120f6c2e4841f0ec61b9c1f78af7013d131e79b8a3c87c71d2c65c809e87b7131c0c680010d2a1c5438487630dce099c1ed90a90a2e24cc18f8547281a23d43d183e30022250461048f58d2a17ecac885f887b71c2404f87150e2e1c3c30780b50b9604c48858d6907b64a4a263c001013e183c07284b9016a2c2c0c5868d0e121e4400084b90c1e027c05a874b0316329434f871706de03942638a90800300046f5809f084213043a58ac910af16b44754001867a00021edc69f0e2e0c2c1b84001965e1d2c34f87170c1e1a3430a800106de1e2c6528a91051f4f6418040018e121d8c597809f0c1e0a3c0248d1710ae107c0c5800107b60c2c5994857813e108434e868d277e213a147cb2f013e108434e870f0c1e1a340c59235016a35a406e8b60834b2dac04f411f8e121d8ca19815f193a37fc08b8c1f01de099c34f871706de0cf408f830915220694147411f800e1a7c38b836f023e335c66383e711e90a3e04f84211bca215c679828f1b71047e60d86950d1a047c6328aef0ddd047e04f8035000e493c3ff8819023e360266bcdd504823762663cdb929023642662cde502a23a9a65ccdf91aa650ac6d6499f936e267c1be89ec994b027c7538d61285636e257bcaf71cc5307e6cf8c1e989f313c7418df8800332743a5809f1bf237cc0008d52993b027c235846d1de1323e0ce8d4298d3513ca2b40018002338259cc09f08422ce2599c74b013e3b046b2942b1b751e1e04f84210c1e18446fe8de517ea2ccc3c38cc698cf37546f28ce11ab23812627c15302a2377a60fcdf9028e360260dc0430082362260bc12b023a3a5a60ad4e71bba178a327c12b14a2193c52a4c078d2a1a34a0e86ea980b01b48fc4c039bb2001c04f8035281e1f344188bf51ee12fe65fc8ddf028a36025fcc143029e36325f7c6950d1a1baca0e840a97bf1b4c27490dd0ddd2f2636e95869717) (ReplayFast.packedGroup 6 0x53aca78400d8002027c210860f0d1a185401b8095288600348c285911aa600ec8fb81670a72381471e8d5527ce2e5a006c0b9006e125c04a80010c1e184460b800d0002027c8c285910076056c6bd8dab0a7253a42788f1127fa3bba05cc0b90002183c3088c168173025401b8007000216248769185007602e477d85192332215a05cc001013e127c7bd40b5800e39140218e65013e00d471b82ad1d3a4b5c0fb4095800e00dc000860f0c22461401d8077982e3c3a01dc00123f100de00086110c1e305c01d8007013e00d4307868d0c223c3c7028f07001a11b42998151190228946f58c7d006e321c47585bd26de01dc40c87d105e6174c2a28eef12063c4203bc60f0c2a08fc10b82271c5100ee0038001013e108430886130076125c2608e2d0dce5074665845b189e044c095811d1906317403b840f05e61124006842d1bf101de77187551cf500ee0038001283a16b40958b87000e3bfc3aa8e84806f16b4003c007000201ac2c8800700230004602804d0092183c3088935146e193c71d40078d1a1c2400881890f221c5c3848715000e00440988189030e00dc000803b28861b9c00086950f462c9437382632866153c2638626807700440c3803a806f00dc008868d0e1206243c84037802205f401b8a8280771c5c3848715000e00ea01bc0770022062430a860f14b600043028717180e103417d8ccb28860f8a008c011006e02540c184a9130233340e5943b177100ee3d481310b950046346870900761e44541803b0e2e18543078a5b0602000400386950f46301c05a8010812b060401b403b830600de3468709006e1e4401b80070076181400086950e2e1e8c008809517ca0bf405ace0b02561eac5d440958d2a1e8c00087e107ea02d43c2863a806f001c34a803707321e8c0008f4e806f00ec52e803680ef001c0c580010d2a1a3438487a30f22176a01dc0070d2a1a343d18b2f00761bac34687090f220004a0e83e50fc100ee34a868d0dd6001c34a87a30022000438b860f0c9a47e4690803b17de0e7c1c5839900ee1eac2cf4077800204aa01dc0070002183c57886950f46004404f87e1196617243ea8c1908562ff201bc00700021a543d187e0800f043c081810f0076000404a800728860caa003c095021e2f940c283cb00761b9c01b8077023e184430a81a527c602e400388f50eda0a3a003c6e70c2a184420393e301722f9470587f9079600dc03b811f000212e4003932103b2541400f9487189e50245d982d317e90696087818500761b9c4774185812a043c01d86e700020614a218b24830b025408784a90316043c1c18001021e00ec3738b25012b043c01d86e7006e01dc08f8001013e00d434a826307ce06141e583fb07ea20443d281a52866061c47a800d199e153c3898095183e231460a40958d3a1a7c04a41a5821e06141fa803b07f618141f386e7006e01dc08f818d07961b9c000860f0c2a4f6425c8ccf25ae1c4c0d28df91b5a37947028b391bd21d441a98bd8830b043c01d80eb29f1040e0be8183030207344c084a88077043c25d890c800f1c5438b8007030a040c2a3803b18c912ee0008aec8953000438b8be505fa0fde7058a9e87cf03ac5f6438380021c3caad918515de35a2087c10f031220441c14113822638ac1278e2e8707043c0be810f0002510c08783830c0a2a0c0c380010e2e183c30a8a5b165e507466583e505f60f8e54883e6812b265c98f80948707062408742ff80020bfa087ca830002043c17fd18523f10b4e006854718ca027c01a84210c1e184418a8ed92a6a4fdc5988bac834b31a404f8035084200348c987cb034a29fc6b28dbb284e52a2087c6950d1a1bac08780010e2e301c8fc82fd04c2382c0008a9e834b1e040cf81a91a31043e34a868d0dd61a5434686ef006e062c0c183e300022bc463491f904c208fc6658c07034a3b0c147871705fe4f9c087428f813e00d4006884a84f709bc4d340b58d2a1e8c0088eb10f363a42000c4a9000250f202dc37f0975000638b800100b612a403587151d6a2a0ca7b868105a6292202dc4a9008e01240368001013e108434f87170c1e1a3430a80b528ee0a3c782817f02f2089c6f5836f13923d8c02d8ead1b9a368c6a381fd035e05a205ac4a90e121d8c3b3804d034a0124003806d0002027c34a869f0e2e183c3468615030605f40c0879106de02d437382270602016c1e581fd07ee1e94008827b1d4e394c7078d611b22092429b895c84f701b430a860f044e0124003804702d20e0c74d8e131b7633d4124827e80b71c5c254806d0c2a183c11383010092000404f8783152206647538d6100b6364205ac0010302027c254860f0f5202d209ccead1cca3a147228e231aea373413d8138895300042548709098a059431986f70002175426281650d1a1c243c88c7b0ec91bde00084a901d21a54346816312d2235c37544a98952000459789a91219189e3138eb087bb3ab474283dd1cc9189e04f860f1e2234346ac8e24839b1c3c0e645d5898a0024a7b8000898b360c00084a90e1219e43b344a98e1212a43b341cd83a207346b444a9965e000438480e702c612a20fbce651c8a0a4c6a3418580ee02e45fc8c031ba902e605c8253048e38ba05cce8d048a392a000c18503ee02e438b860f0c2a00049ec82fa80031314000801929ae))) (q (ReplayFast.packedGroup 6 0xaeca7e812b05a2184c3828c8081b303642d28c830d9e14246448a27144228943bf85db0c4a19ec6a28c8118ba2c642d88a4e81b31694641850919120aec513873f02560cf49a8823929fa27cc1b68d4510e2321c6f88b5718ba00242c3855f155e0df458c85e101563f0c5a080d9050116962848c8903320aec168808518fa2d5c2d28c5d0bc217d22d2c50919120ec415d93db2332233c2db8071190d02162848c890e8a0ae40b585d9010a2d5a284d2c30577304c3ba93db0a120aec35b8c89163224b4137926f0b4a51dc4b18c830c121b0c35f85c70d12311423e8c7c8b4b142415d8f4e8a13304c5138c870f5a2e846448c71190214245ab883529422c62284c2b906ea46b41a58b568577304ca298509159a191c434884302560aec62e8b57252e2c6215dc72505722ddc63c874316ee31e48808e1f16ae31f42e682ba8a132b341d183750572191c43587c50c9e317470f8b772202173463c8c7d0a4205ac2d2850908fa16dc3ca8c448c9f2b3432388690eea4f6c35f8c4508f2258c6418b532a61191e1d1937f163117d662e8b95159a1e641d888cf190e0df42208c45158a2c622f4c8d916ad1106a1b85c517610bfe5eb85bb17b903b6076812b0bd217d42e68cab0c8e30cc17f844119122eac35f8c5311c2230c93789e6888317d432382ff175617342f485f3198630cc6558c6f16ca524443587c515fe322217fc5f50bd217cc0768647027630cc6378cab02562d9417f8cc306f211044b089bf196d0bfe15f833704f21ddc17f82f31675191e2f485f5195617cc63780ed02561734a7e8cc3191216ec57f87c5123653f466187290fce2ca2076c0ed0b9a17d42f9811d0e96322462e87d525c22a7c6148c4516322a8c1bd83af158903b608e85f501d918ce32f84d3278e20220bbc52502ee37d214fcf7b29fa0a7c5fd4523872646ea14fc29f07264ec47bd429f979614fc5c4829f0796311c29188671155148e15c87990ee23d3c622851d0e621adc923951b18990a7e1d283a907562f2c1c992371531071e1c993b0812741d404980c0838b175c23f86cd01564a2c13883ad02d6295c0e2886910d6371406988431122203c291829f19be45e40e3824308ca050c4124627857e488c431858a8c2b1b3c2698c5f0dd5184e367865f0c8d1846004858714ed183e0a287b48c0b324450b41ab84f20d148e087650b0e213a0d0c1ab0c0a183c0d08f950a6a3e4a307cfdd0a6a3f6a302cf810a6a3dfa0d5c605033a06ac84f85352141181686a81b720fa14d483d45d59eaa06747f7432599a24caa18bc279098e078a0c5c70d062d044e192818b022516b672f86e102d62f522cfcb170cb600aa2c2d15d22aa14dc8034565870a29822a3c38f141100f60b5872905720df43c4803d12221a1c906409381260b4a295c5df044114a6483836e855f093c157832e800300045e4451380022e2a280c0010d7913ee00087b283ab00040ea40178002005a27cc0010ce90ba600082e884470004111434d80020d32278c0010a511386000850086af00041ab44c78002533a262c0011e8d0c460008310898300046e044bb8002199a258c00118750bc600082f087bf00041ef44a980025392228c001282110b600090dc883b00048e5440f8002441a1fdc001139d0fde00094b687eb0004a6042e580020b921f2c0010dbd0f8e000928487bb00044d643bf800227e21c1c00126e50d4e000936a86670004258432b8002248218ec00123cd0bfe000856485e700048f142d380021a92156c0010e350a3e35886af162109fe3d68672842f1ae48e941f78d0e00f20ecc4710b0a352405941cb80021b4c34986a303950736349869b0dd1002e465800a83972f7c27d41b5857e0c6a0d2c3ab16a1044e1928113105e3aec80e418b835a20ba0c2c185031606e40d681c11edd062e0c2852b20fe06d47cb4185830a062c7c59072831706840d58f76830b14ac861417f8e1a1d9a01bc46b006d05ee2e68abe8273138427c41318f2e244a08fc7191869044e0d08332821f1cb41df4103867a0c7205cc009263102d607e841c813f05444bc40958a26330203bc0d31e8500ee23384508023119c458400d8e5a349a003c24b197d0006000800700d616440088007801a01dc00385ad016a025401d80071bd6000404f84210c1e184430988eb092e38b422d8c17013e3c1c6bd8dd31dde0534a4740b5800e37ac01d800d013e108470a4095800e16b401d80071bd60034000809f08421c5c307861511d63c1452d941d02fe27241fb403b8076001c17f800d02ca000434a868d0b5a1ba43758b410fc219fc9bd407782ca00042c8403b801a001c04f842100761304782817902fe02e404a403b800e37ac000860f0c2201dc0038eff001a027c01d817b02f237346858081020602d477a4103800e3ab400086e7283a47e473283dd047e033c13f40b588da00da01dc0071dfe35d40a680b51a16000404f80071dfe11b401d8f7a816b00340bf80b50173001c00086e7283a47e46658261027102d60038d751dfe053404f8537001a3734079810d0fee22dc0bf8c6b08da000434a868d0dde15f42ed84a9174215147364095800e3bfc04f8d750a6e3c3c21080010d2a183c30a92fd27b21d445d38c8a8077128477a86e7283a47e46658e651d0a08fc13080cf07d602d201bc4a101a2) (q (ReplayFast.packedGroup 6 0x27844c687150da22a24528804b136216844b6423b836a1af453687ad13c226344b686b10e260eec4e1839f047616dc025807113611c4e3d689e10092109a35ec1b50c5f1dfc57c41b5836a173a1fbc9cb0e12251a0dac1b529fa29920dac1b514ca011c02486b70d7e4ec40e3949f0e721c4c0c185c70de219341e481df0b9a0fdc31241b58da22a240da8a7529fa1af20dac62f0097012c02481b48c5f0ef436886bd13da1b4435e89b323e218ba35ec6b70e7d18be3688a89147e01ac034801d00da1db43268cfd0e76272c21e8a050d7a3a844bb839d043218ba3b6c76d0d6e272c19489768edb1b4439fc6ef0e7301a403682b48c7310ac026804b0b76263c8b1863921fd1c6e023804d23b211dc3e48a030c121b0c110892313061d644af471784d6284238ad1f113850fde1fb8a511482263c4fe467182561ec44f0464b808e0134369881d02721e6457c804d009601b4389864b0ce11c4e14e801b003a3bdc39c85c927891c462df80848e1f07f447f4709808e01240fe83b703b91c160fe86ea8dbf1b7c88d41b5866e06d237bc04d00961b3c32546eb877623fa374c04d008e012459a46e18a4a1dec67646df9f5e135488e41cfa5ae073c0c646d58e62557a35ec9b306ea267a20ec6d108391a9636581c28d3f123c2f6890e8d3b46bcab6463d8bda50da2fbc9a30559165e28f859a83971ddc2e48e2d081e14444c393cd03950d762cb835c86230c441c845e9819a031c79e944b1f8517660a7833581a6350218bc1b90366412a07ec2791dba30341c7833519b21df418b8337071e3af43be84f101fa485419a8279058e3b74621869304ea131c768831b082e198466845c183220654285c0e104050f3e29181e285db4ec43358d7105da395a15dc0890bfa0aec30040b98c7a2ab410b85cf2762527c4b1839b0b92171c56d8aa5151e021405c8ac115ae0ae4398826f16022b8210bc63d155a2a741be821715b60f3c2e08ab90bb22a942e782f384f21de42cc8e11066e0afc6a5922307060bcc18d850b0b15176656f83790b9e02144a182b924a2219cab08ad31c2231c4acc85f70bb22b644b08ad68b830df41de859906f90f3e2e0837c842f0df436a9241153a2b7c31e8aad042e2b0479f86af00e20f3c55242178b9e18f45568a9d04e22b7c1e78aa524a221a442186b90536085c28885e8879f0df42e7827912710df631e8aad153a2b7c04285cf15c20ebc1e78aa506fa29bc433926f123a24ac3238ac10d3a2b6c537886910860ebc36582710d720a6a34ec63d155a0ae456f80850e521dd43048745044223f422b85cd0a364ed456b43cf8b9e250c1e78345157118f68f88ae10b9e071c56f869d0b9e071c31e92a68d3b1eb455c463d95be0e2c55c91f10c791a56a7e85ce85d318a468182e883a7074c3c1468da1da00248d7468b85de4f1a344c9750319024606f8ce509ce1ae40484681a67a099233fc143259519065748641140119d60408c3c8ce71d9c6f0856c8ccf0024a7b465b80121642327c4e51e01136626c8fb92262135489744d989b23ecc2688fb489b3136461345658d621592323c5bf25510b6647088bd1146540c16c8a428c5f0324872462d96c204cc59d42f5948a291c50f82f5044118965068a331496263c53c400f801e287429b82f68c27038c9cf45f580121da22ecc5d91ef117a63668ac68b531a642d487a28bb7172c47589508bb316dc3ef45cf8256047404245a583fe2aa2291cd17098d142618e93410c5d12063b789e2878b514c05c434b8742216c1a540b9810a0f1408e812b0e6653f45568ab909020e6c5528a8f0a46259c2848ad90b9a3bdc05c8e1f0b8e2b4c56385cf15ad148e1d08a9c8a1309bc08e812b0d7e2b04a7e8ab90e6634e44b3886b15b21f1477b88e10b8e2b5a240c11d02561afc56087330f261e2c8dd85c70d162b646b98ad6878b04740958733078a0e4c24086bf0f1646ec56b8ac10d1635cc56c43c5878a1e72042c3f7191202148f88bd687ef02145eb80d9159a0fdc64387ad2492304a1fbc08517ae0364ad58acc81b30fdc609889d16320364493883b010a2f5c513890118fa0fdc6098b570d964f6c13585091902181c65694a1188a18b45ca40d9810a2f5c513890118fa176406c4509810a148c5eb43f7810a54a45eb42bb8a221ae424491d3130e088ca6585e51b9503665ab83b32566088439f8c8312c604aa042c0d90a12304c1bc83f70576322436893db0b4a2b340428b772b26317463e816b1b6e12ac5ab408581b214241fb877f010a2e545d08ebd26ee488a2d2c2bb28c1142615d92c319110fde0428b95072a142406c82bb19121dfc0428b95057e1b443bc8279144e2e84a29922319fe1e8c332833700120fdc8d7807b0636142e0b08cd11a51142606c877f0a122e840428395172914260428d4b17290aee06c8d0f144e02145ca82bb068b0e541a28279244633fc19a8b411ccd0aee3cc80d90efe176a06ccc87010a14fc5ca4085857614246448085159a0364643839916ae46ec1dd83af1902526458c40d98a121dfc2ed837d010a2b3415d81fd0a1232249a8850b16ae320415083af04e249444e98b18810b142464480d918f2177c3a38085190e0df42f440858a1232241d880850bea320a042c2bb010a233c63e40d98a1232241d885a51906036464385f59632) (ReplayFast.packedGroup 6 0x226c3ee850d0136135c26888e9082209b43de45878a3e16e42158a43029a14ea27dc26f057210ac1e688db11a223341e893ee887b147c13782b9042a0d7c434886b052e1f148c785390b450ed62dc808484d31adc27d83b50ddd006e21e80090b0e1d8400d93c304d114f61a8810b154214f226fc10b09be14f22d2c72d1d0214ea14fc29f18a5167e18482308a7b042c4fa8abc899f055c93c44c7a5f24dea213c279098d0ffe1b6866504f2254c3b2855f100a46bc1a48b0c824b050c5f88124876b037c195436b884e1a8419e83b506d60ffc267840b04ae14f44e344cf81d2055c6be86670a4d0ffe1b586a1067a0ed420286e704ae133a1b5d261076a0b1c1b8836b07fe22522a7c2b3058914f60ad8332899f149c19e8069080d12de1bd88d889574bcc36c449d87d23c7218ec31d2ad5005e00b869e81fb005c07e448f802e18b2245c0170b49111e00b8a8a868b005c1a24177802e05da21ec0170c2106ae00b81aa886f005c2cf43e7802e0f9a1fbc01716810fd600b867887e7005c33443bd802e2aba098c01702610ee600b89de875b005c2a74015802e00521d4c01709390e8600b8cda823f005c08f4399802e34ba1cac0170cf50d8600b8e6683ff005c0ff434f802e3b4a199c01715090bd600b89a885c7005c70342c5802e213a0fcc01703f109a600b86f28477005c638421b802e31520eec017187d074e00b82c48377005c2234105802e5332081c0171799036600b8bb680f7005c5c94073802e4b7a036c017170501ae00b8b7080d3005c4b9404d802e2d3a025c0170915012600b890e808f005c8f0402b802e00aa00ec01700f5006e00b8b0a803306ec8134017810a00642e794fd14ca1ca400e8a370a3a005c02380b90bbe006c52a86c30c121d1ca94804b13863bb44d840478e0a006200ec1d3003a1fbc00e80170efe21040428a411ec6147c02380b904360124491921f230e392423b8a591429012600b87990efe2be400d8a55003201ac034804904420e7c08140478092007400c804703fa077a00ec04d0aee0064082806d03fa005c3cc8af90172036403985cd003a17fc52087c913fa10dc772899c809b006403680170f32013402482e3240a2be20e9c06d14c9041608280730172074c00c80170f3201ac02680490b220b8c0ee8af9073239d20eec047009201b42ed41d380e604140e980b880e701cc03485e526ea14620e9c017003253f402380490f32176c3e485fe820b1bac00c406d803223ec9e7401993c20414035807300da4dec00c8017008e012405c83ab0cc617341108923243e03640e985c90b8e27f44708a4083a7006409cd49f0b9d041637b8a5480db1bdc52a806d0096173a036c0170e8a0064ad580470092270c4f089b106ea263446c85cd19d623c40ef401b809a0db200cc0171586299200bc5cf00e601a40268047003204e400b8519293e29b41b08e1f0b9a2994058804d06da295452089fd14a218e404240178272006453686bf00e61de43d086d10b32384405885110b9a006c199801704d2074c50a806d148227ac2f78a55146e02e422486e880db299423f8a550a1e1b1445f91870109006e03985111c22166435f801b03a6063c0258a628037225c7b1946b08ee1e8405887131c2217342cc839f003601b4a7f83b9044e06d40828a6323820e5472e857713860adc532850f03ba283c50f893f095626220eec7290a7a016c4b241b5831e0fcc0ca40178ef201cc9d580168273007421d8a6d00d201b4368859929a60ef415a401994da514c00c81b5027216641de85b7003201cc03485930b9612bc25b87790da20b4c0ee84b900d6080c0c68a630f420bca0eece1104d217342cc839f06e60d940ee8947145e286458f89ca83bb270c6e880b88273164c3e485ca803301cc0348019003a171c35f851916ee3bcc2978138836b013402381b506c229020dac07300d214642e28a4082731de4399923f07ea1662039c1b5074207740398599009a011c17a86d323b23454351823b075a04e41d49259069d0ea649b83a924b224ea1d6c06900da1c2415a423b938608ec09c83af074a25fc387893685eb286c4c283a907660ebc4e8893d0e1226ea039c1b50b3207741d08073027318bc023804d1436476424787c912f6173409c864d0da62a24312407383ba0e840da8a15003a1f24369897b0b9a192c544843d009a0db438d804723b2123c09c864d0efe01ac034806d05ea16f47508eeb00e507761d081b503b90d3e1d983ab12fd07760ee869514324b0c6c5833d0c962a1a0eec0470092299435b829d069e4ec4a3b818303ba178c05c43a1836a0eb41fb83a114ca1adc14e834f0b321adc0358069009a011c024806d276251dc2e3818303ba178c4f7894887ef06d434a92c31b160cf457c43a187421a544ca83f725862a1a1fbc3b3075e0fda1d0c5e10b320e84267897f07660ebc49d95ab136d133e1d083a90f5e133c0e38990874301ac034806d133227c41d083a7139a56ac4a445e1932a27b41d483a7150e514c4a344cf92fe26641d2897c875b06d41d68599099e34cc56184cf8e1e02e21d6c1b50b321dfc57c8599009a0db452a898d01561dbc026804714da25b42f083b304421ac41358fc51f8e249c267953084770ec41d68998836b06d411d86bd077a19c2389c6070c1229c235ec23b077a))))) (q (q (q (ReplayFast.packedGroup 6 0x357c3e582d71d71049e02f8ea508ce0114028860b0c12181c01a946300ca2174444887d089e10c42bc8537065a357c1688dfe80d3173c1868e6f02861c2c3b3805f82b6017c03481271c660c3473786c90286094c125870b0aba3acc70683030416370c2c686230cc2380a093c06919aa09141208247024e39bc7068eb30aba158c183845105e1049e12282471cde5424759406980d203ce0ad858a80d303cc306860900d238cc11a88331112017c30585450ac204ec2b18eaf1d32114c26684db1a5a4bbc0c640f38c1a18240348e33046a20ac021805f1abe00c43058db701e61ee403e808726c234b2034c1451bc653dc0a28de3062a3a3c1868e6f0626017c6af855d02b633540348e5107a2049c75983530b2101a612b8068824f00c40ad8127028e221c061885f003a093412a8e0c828f158c74c804500a2049c23492c0828b0c54747805f061a1b247378d5f02b60f4c0b981491d2a051c2b08eaf035a1c1c409881710fe492c1268e0d024e05120a3c3d302b6067c0a3858c8293056c0b9830d1cde0c5474783d300be357c0188153033e2cb40a4874b008a4f4474c419f833e36da0a4c17300a205248c9846f1d6505ce06a80d31d3e394412b833282a7017c6af803100a2158409d85631d5e3a640d6804508c6464c063c0cd018e052e678944b1a5905266be858d0186051e3a58b2c828b457c759414399aa0914129824b1c663acc70683130bed050698b8db6824f182c30485450ac63a64234844e80c3090c1238e5105ea3aca02fcdff02b63354278855d0b150146306860900be01446f18149029e050c6af8e6f1b1e0c346ff8e33260e015202cc6090c0e195a02ac60d0c0e0182028c05900be183430480511d4a05340a381531abe363c73780f9061a36dc719823510562ebc02a406185a20bbc0a5405599aa05f40bc8eab19e2020404e94b9092e3a5480682e480a30154028805f0c1a182c30480611b1e05046af8127042a38ca093c1f900c2363c0a28e6f0282357c02c805500a23354306860b0c0e0c2412c8e8f02fa05e47558db719e206c407b80810f6e1ef43eb87ff101652e404e812702e63a5424b85bd0a8a16e4345857f15a22b3c1ee950915a907e60308d8f028a39bc1118e3304b207e2111c1411abe0154028805f0c1a182c3048215846a20ac6db80f70f7207ce04081db82f233c20e5c0871b6d052e10f8e0c826b03dc6db406180c204eca7b406180aa014402f860d0c16182409a8d2d00c203bc07c8db71abe021c0a587b91cde20ac186816d846a38ca030c06100be3354306860b0c124ebc9af85450aba3a64278844f110e20c411a81ca826b018402f8cd50c16182406d8135275e4d7c2a2855d1d3213c42278887106205b40e5ce33061a39bc6ff814b1abd05b63068609046904de3808109821206dc0d98f6082133ddc0de901c820f0eac1d38b64814b3874619406b8a6a02ca01cc617007205b405281cb0b26185c01c816d014a01ac64480b91756330c5f486a9007901ae24286b90efa13742fe82230efa103c13a827300d6144435c93cd08aa15ac92a93910056061c57140a5807205b42888c89020e1ae408480a529e610845d58cc30c062ca2052c617007205b40f98137090a14440528215097a4f3440691d903a2076c115838b041108ae0c8801513b6535a10ac1f3007205b428884850d7248d491b42098a221b4c35c8a4d126504de3be840f04e609d428886d30d7217cc035880d086e4f34167813724aa2cac9c841f3807205b40848bab19862fa44da8b2904de21ca0b6c03902123224083816d19862ca48da8baa82db330c59489190c0e31bc23f848116c904262e4949f15b9041e2db85bb15ba527c66140c98652168413783750572147c303877305520aac0f988d1147210a4211885510a2041c41d91ad103e042454a835f070e09b40b687db105a03243dd41f385560aa419486ad07a20c8c9bf810710d210a43f8403d8b7600f20b7c7bd2899032611b87d2807300e45d5872f0c0e1dcc0648c890a3e08ac5058a0716222f3c356821905720dec137835702de35b439e828b04a2041c136809d02121f6c1708215105a2154428816d052e46b440f861f26fe108c3dd87d3052208da0b7c37b05720864356851f0c9a1cbc41c883b1192214c0f989190c3e0b8416e853906421d3c8da8c591cae316a083c26f06f60ae410c86ad0a3e1cbc3e787c10fb620a41c38107071a0a2c41c88351192214c0f991ad05ba0d7c3a7816f19f6168411b861f0412108c3db42378c6e08da1c6c26d01390e1e137837b05720864356872f042a2d340b7809c86af147c329847508de194462c85a518ae16ec4b18c5a84db0dec0408483087908ae0648c8917562ca41368fd502562fa4a7e837b09f630ca064cbab0c2e164c62980c9071a0e2c1da85cb165208641368c8d070e08aa136ca131985043e2dc83cd11a6223c453810e8457439c9ac822a819302146198b290b7210ac355847d1756185c5098219079a0e0451688d311aa025c447883d094e52845b6839326b208ac0648add15fa0d5a0b8c5d3244d00e6644803918a5026e42291b48073147c5d5872f0c0e1dcc23e842b0b721aac518898f1c62112c01c88cd11a611c445c88a72a2a290c2c38081020e29ac04d88b5101615f42e98549192e05c204dc0d1005e) (q (ReplayFast.packedGroup 6 0x3340818e9f0086363c0328d5f01e200d402f846f08c63acc74c86e719ca394469683e9084a3e22057c32100ca357c0818e9f03d200d402884b916fa36dc266814b00be11bc2318eb31d3233943738d2d1b0e02ba02fc0431b1e0104028849d028e3944129805e82971b4c66a80d31ca21b940ea41478086363c02083ed1dbd040e0328d5f00c2182c303846b1d4610bc29c84a11d5633c40c08de301aa010c6c794811b6d031e0218d8f01aa1514a46406580c200d4305860702063acc237842f018e378c0a38e6f02b2010c6c7804100a2182430383e71ca20944069806511ca195a0a3c0c71bc6182c303806102063acc237842f02c200d43048253033e39440a98e9f01d60ccc75b825d1c6638343a98f710cb2239441940c78c0e182c03081031d6611bc217817919e21294063410382c200d40a3816d1d3e040c72881731cde067c6f180e90295067e0218d8f0082014419a41738ec2510a0b6c6070c1601840a38153085d056674f81538942127c67881871d55052e1628590828f0584306860700c6017423584631d3e3a640818e510006378c0a180e910561c8c4118e0d043a09f40ed40038086363c05980031a5a371c06f8e6f028220a44a2400382c2040c72880431b1e051c1718d7d1cde000c71941478c1a18240728cf1028e38cc14986050465051e28a930b00522ba20a0c60d0c1205846be816c80c3010c6c780611bc603ec43a87d90cfe36da07dc0431b1e02ce0cd8db680d315347ac406190ea00d405980611d4a14dc06e8d5e80c321ec418814310fa21d401a80431b1e0104028860d0c1601a406180e701b603840328e511a5a33c4030824f049201fc7198e6f1c1a1edc34580f11abd01a60a08e9f02ca21ec418814310ea21fc01a80431b1e182c30481471d3203ec2268eaf099a135403492bb1a59051e43e887b0086363c02080510c122c3411f806501ae394475b825d1c6613fc706414182ca21ec418814310ea21fc46386090c0e03a400e859129ee08fc3a585450cb23d6475981411d31050e304846d08d611bc2318ea51d3e3acc74c816501d205066be872301f338cc7b88e0c816721f43fb80431b1e03e40598d5e81f321d401a80dd8086363c020860d0c1605e46788db7010203dc3db40698086363c020860d0c1607446db8d2d01ee01a2063c17d1d550286040818119e101ce072818c80d3021c3db405f8dce3aca005c75708ea002c056404380a201a4719814302b20c2c74780a11d2a010c11f82431ca201cc07380dd01c6378c6968cf103520a6463b4043818e357c018814302b201a4719804300be3a94028860d0c16182411a8833105220c444480f904be050472881471d3e11c49a487cd19e2030c06a80cb161a378c6968e9903924bbc266844c828f03ac18f4141828603e412f860d0c1201a471982351052204c0638d5f00620c2c747804300be3a94028933b1d3e271418f8de301ca037c1eb8cf11a5a06a448240f98c1a18240348e33046a20ac41180a11d2a050c0ac805f1d4a181c70688f701f211c423a8e9f1d66040c1338e511c7e09f467840f98c1a18240348e33046a181c0a180c7106623944188d5f0062028474a81590086017c75280510f9a030c1a78eb30ea21962063c14300d238cc30686090c0e03e46ff934105a2383412093088143050c0348e330142357c07c80c704824d0470640a180be3a9423680510a6e028443e87f70281050e0348e3300be3a9430686091cde091411a882b10ee050c6af81471d2a052623680a0828f39bc0348e33048a183430482351056208c0a18d5f028a3834364805f1d4a20cc47280ad1d6618a4964802908750516306860705ae087a0a1c05f1d4a39bc306860900d238cc1228235106623940568eb319aa031c74a8dff024f0ba411840c78c1a18240348e33046a20ac43b88290086017c75280510c16181c01a846d0f8210c42998eab02fa061c6f180cd19e102b630486070eae094c23a865880d30c54747830d1cde017c75280510c12181c0348eb30eae094c23a865911ca218419783d307a2378c728815701ce3ada050c60b0c0e14dc2184069862a3a3c1868e6f06263354306860700d2031c72883d101420ab427889a31bfe38346af824d05ae3ae442c40a18626335438580ad028a031c728806904b60c54747830d1cde017c7528051008a119c0508e9f01ae049c74a8417264608c47068dff0066357c16b93d48143017c7528467008a01444e28de301a6049c74a900d082e4c8c24b84b51c1a028467840ad818e3944034825b062a3a3c1868e6f00be3a94028860b0c1215142b48e99008a119c227888710fe217c48482d11bfe357c01880ad2676378c4e28e9e818f031c09d813302063a7c0a385691d32050c06580d10295051e02f8ea5018e04cc0818e9f08e21514034825b062a3a3c1868e6f06263354306860b0c12181c27882ad1bfe268c6af8e0d05ae087c410882310fe2164227824d1d320f4c58680e71bc5031e03483151d1e0c34737831319aa183430380c7055a13c44d18dff1c1a357c16b821f104621641ea824c818f0c4c66a870b018e050c0a2c41b1d31031e66a80c71d3e03540658de31a5a072426040c78186096c4e28d7d1bc604bc063414380be3a94233804500d20c3473780510c1a181c0938e951b8608c47068dff0066) (ReplayFast.packedGroup 6 0x3834314895a8017013c01a8e950086363c752803300ae33c40058eab22223a64233805f02fa22246f1880304ca36da02bc033009e00d474a80431b1e470c0bc8e991bc636dc233868100bd002e2db804f012e015c706800b04be0182005c0571c1a00d474a8cd51cde01940058eb3264618a401481270451002e01980510015019601780351d2a010c6c780410c1a182c01380ef264636dc759808124be02b2030c15f26824c3c0c94057809e015c124824b1ca239bc07583b880af00cc02880571d6611d40058e6f00c222d477c4061805e010c6c7804100a2493c67c80c30772394202bc02f009e010c6c780410c1a182c30480571bc603a40ae8d7d1b6e38cc07b80812a763dc202bc0330086363c07d80cd0249011e6db8033005e013c0218d8f0082183430580f701021ee43fd878d033206cc0d78eaf23a234b2019c545009e00d474a80431b1e152c2a68eaf0c9e3a62017c0351d2a013c0188d5f006638340178cf100ae3a9407284b50c12294c0218d8f23862a04806843f25b63a6402385711d66153473788490eae28ea02bc0e502c22a0400e404f806a3a540218d8f00a2335430486071d3e013c75280651bc6035403080310066015c6af8e0d02c236dc0cd948d10f2151440b858d11061d2c2398eb30eb60ba4258407d8a8a4dda030c0651bc6010c6c78db71d3e03540278ea5010e0204678807d14fe201c03085b7291a15149bb819080c301946f180431b1e066c74f80d5006a3a540278ea50d061bd437f8eab097a061c1028d5f1d3252a4030853b018e154445088b9235a1674a8681751cde026434240878086363c07b80410c1a182c3dc807d902a01946f180431b1e066c74f805110f1019601a8e95009e3a9474f80431b1e0104028860d0c1605946db80f700ca33c401780d101021ee43db87d700fa34b406d801d047e1f2c23294ed1a6a3a6203ec0431b1e03dc0d7808a80cb01940bc8d5e80d3010c6c7804100a2183407b80310c1605bc0438d2d021a1fb443f807d0c1235e4a3781991d5e4ef48c684cd08a63a62032c0351d2a06047558065082a10fc8068b9d0b6623aa032c031006a3a540278ea503023aac082823f01c236dc0b28e9f0086363c02080510c12181c25f806900ca0284a7b85911e42157c3a5899b1c120fcc324936f1e8a3acc72882a70c4102860218d8f00a23abc0d98595088647744018d2d10de4d54266932680d3038403280431b1e0104028860d01ee00c4305816f010e34b403e934b1af101962a294f680c3182c3048f5a809f010c6c78135009e378c0328e9f00c236dc0348d5f015e11c40218d8f036206bc7478d2d014251fc75540a188e2010c6c7804100a21834305848d1cde160c45780a10f6d01a60578471006a3a540218d8f00a236dc0d78d2d01ba22bc54d858300d102be018802f03b6357a030c0650086363c0308d2d035e36da032c0431b1e04d474f804f1bc601946af80b31a5a018405781f31b6d01860218d8f0a96018475740af8086363c020860d0c161e343fd80af0f7102ce74f804f1bc601946af81cb011602be01781da8117032c01a8e950086363c02080510c1a182c3dc809f0ff6133426a81211d3215147804065806a3a540218d8f008200c4078808b1d5e01942a2854d00c23a646968f01019613340e5809f8c1a182c33e40658086363c23880648117010c6c780f108e200d474a860b0c12152c22188b303d61ffc74c82051136125c91e8d2d0eaa01a63a88e6f24ce3aca027ce9f08e2010c6c780d5009e357c0348eaf0a96069c0454069806a3a540218d8f00d233c407d808b0a9a3a6404f8535040a12f4755409f808652546c7408b8086363c032c44300ca200a034c0431b1e01a404581a31a5a0184032408b8086363c078803100820144306860b03de204c3ec87b7088601fc0308d2c80d3014440d80fb03dd0196028808a809f010c6c780b3009d018601a8e950086363c2a2854d28ce3a62027c04f1d3d017e30586090a9a113a027c0d508e2021408e812b013e15dc01a8e950086363c66a85450a9a3a646e593cd1bc24c0442486310c56142201ac60b0c0e01840278ea508da05242178d5f02b2013c75286070c16018423684310a663aac0a48d5f0086363c3048db701ee05f46f180fb00be00d474c405fa8f24cf4034403580be01840278ea50292357c305860708da10bc24b84310a663aac0be8de301f6010c6c78db701ee00d402080510c1a33945be8d2d0a3233c478c808701d61ee43db8e510fc61f2c3eb89e90546285a02fc061009e3a940a48d5f0c16181c236842f092e10c42998eab02fa378c07d80431b1e36dc07b8609099a00ec74c8ce509ca34b4757854b25c5013e030860b0c0e01946af81031d3e013c6f1816501d2017c2178431092e14e42c8858b1d564ec4264405f82063a7c0278de302ca03a400e823f00ca357c237846302863acc74c882b07ea1c8c4118e6f028a3832027c0fb02063a7c01a80431b1e01040288607009e39bc0b383e70b2239443a5876101a63acc23783e0809f01946af80431b1e017c0278eaa80bf040c74f80610c16181c0578cf100be125c217846f1d66051c1f486e71ca1051e305860700c202bc678805f092e10bc2378eb302063a7c25780cd00ca357c0218d8f01e233548f682d105ae383436d850080bf))) (q (ReplayFast.packedGroup 6 0xc44a36946b099a23ac8928fc11e76413c307909080d7439c8019125000e4242034cec92055019687e911305263f22030cb1d17ba2e7c21a8ca2803f4b0c00f405f8e1a1d9202ec4f50859002e349800a80af1e6426f404b80a2133a021c05124f100d62028051080d00be262822c804b044c05c401f81120ac4159833d003e015c1de870b0e1a1dac162848f1a6204cc0f380350ade13ac000401f803e01741f8833d05620acc032802503ea1c3418d802f13ca010c586812c805f01441b5833d00ba0fc415983bb00be019400f802503ea1c3418d804b26a2396ca7e874b079606440c6944b005e029c15d85c50cc61d340b48060805f01440c6944b011253f40118021011e028c21d83e51cb63fec05c80850c762e647308f2712b22a9c23583ef0c862d1416b802f21d5012e6d991d529ae01a2012c06500a20acc19e805d07e20eec00f836b29fa0b140b081910dc60224012831b059201ac0008513009501ae13b8069811a0632025c2c90596012c08f85ca804b1994044830f1a760d4c0148025042214bc2d5800080cb014415982b1067a01741dd801f0ed61b5c43886e31a7651d4108851300c7198c05c401f80ba0c544f983bb0112148c15983f100be0cf46ff93511cb60daca7e80510796007c3b584ef0dba1b8c1958063057612ec34440639d8e18ec1ec90bd118243a487d91270bd209042a1401f80ba0eec044852305660fc402f833d1bfe4d4472d836b29fa1d2c02883cb070653243448191003e029c15d85c50e9a18ec030d0bd22a2230489385e90661017e9a8808904f206ac1e7405d867a4d441b582b10566017436e82c50dce1b8c332894d1a2e04cc0aa815b025e062c32094751a7600a478a843b0a263b1c05c808507b21614007865518dd017619e8051080e07d43b5858102b60166004858a80ab2c845aa8bd3171e31cc63a826b05720ebc539405187f2100407382b10b9e014402a831902ae153c3b5801b03fa03fa02bc3bd24090156438836d02ca2c32028c17f0e1a0bd43b2404f809e414484981b12275013e18b908d037e406a023c7330b9d01162788dfe80874f8c66880250b3e535a020c5bf164d00ee02284670bb100d61088ae8806753dc0b2865a805f053c1298f1e80171a6c25d40038006357c0058ea5006600ec07d8de3005e3aac29a803519e201a46db40358016011c752402f809e00d474a803b01f6378c25980e90a3213340058ea50066010c6c780031abe03c401780410c1a182c304818119e2014402a8e9880a3013c272805d1d5d00ee305860d0086363c0018d5f01e200bc020800b1d4a00cc3c687fb0f72013c3048051099a00ec74c84e7039634b2028c60b0c1a010c6c780031abe03c401780410f7229fc0058ea5006a3a540278ded19e201ac03f8eab1a5a12cc884400b8006013c028805f00b234b400580351d2a065c884405180be016469680571d32002c67880351d2a013c0218d8f00a252d473c84b31b6e074475586751d5d017e02780591a5a015c74c800b19e2010c6c780031abe03c401780410c1a182c30484cd09d23abc2a8805588a6220402a87b880b3015c74c800b19e2010c6c780031abe03c4017804f008218343058609018a01fc3df87b91062220402f84cd013e016422680fb1d66018c6f1823502ca03a46be8e3280bf182c30680431b1e000c6af80f1005e01040058cf100fe1ee43fd9455009e010c6c7802f0006357c078800b19e20104305860d00fe1eec3ed80fb1bc60444a5a4057801633c40218d8f0006357c078802f009e00d474a80410c1a182c20994af1d5e017422c854500ae34b403f81bd2449015e02f80351d2a104c0058cf1009e52bc757805d08b215140218d8f01be146424b8057036636da02fc00b19e2013c01a8e95082652bc757805d19aa030c06780c50a32394469684ad262a0f9202bc0031abe010c6c784430ff62ebc02b405d8086363c0018d5f01e200bc0278041099a139c69680c500fe06f404f40598c161824234844c801700d474a804f23b6008c5ff4003806a3a54027800b02c2000c67884b501ca527400e40038016058402780431b1e014430380031ca203ac1998eb704ba01847198e0d105620c4411880128e6162c1688545022e03bc091400380b2017401a8e95001600bc02780431b1e000c75984691d32104c10294af092e3abc02b87d7175e037440a87f51bc5015e04e8055810236da001c05700160584306860700aa1fa4001801d028209844158e0d10462ada02ac05900ba015c005802f009e010c6c780410c1a182c4188827028203a406f8de31a5a03ec03f805f1026000c3f287bb01de535c02a8e6f07d207b2001c00b00b2017402b804f01d2378c0018e9901f6037c6968cd529aa285c26d829505263abc7478e3326ee510c2ac830f06a5017e02780351d2a015c00588310282037c696807f104e00bc0218d8f00823354306860b0f6e03bca6b8055024d016602b800b005e013c0218d8f00820144305860900be21fc41480611ca2033c3e688c700b23acc0a080e91bc6000c74c807d089d016602b805880c3002c0b0804f0c1203ac1998eb704ba03e202fc057001600bc0218d8f00820144304860711be1f0406680cf1bc6394417a94431d661d2c32c4057806a3a540058161009e08fc1998e51049e09441248e6f1d66) (q (ReplayFast.packedGroup 6 0x318a051c5450132173c1e281992b7e011c735808507862f745e5807d17c1028604c826f12ce328c6058c4a813f173c04b839b276102763598716812f1a5404b40998b8e04e204bc08b1701015e08380a48053015c01440918ef609e41ef852326f1023e13c945312720bca045c5cf01160b4434a83c5010a023c0468c2a811f1a5409c85c7184a173c3998e6b17f62c144788219021e28a41c9816b1785022e048808f011502462e782d1011a1a54615408f8b9e023c1a887330d2a156c4b3408f8b9e1a540e38bc2811b527c2e4808681171a545824087a76219ac6b88009100a2b5203ec7330ff901d61d2896680cb019427990c90a6a3fc2037c6df156601ba039c26b00d501b61d8816b06a901ae3b784792442191a034c7430a42547c0b8406589e614cc29c8ff280b3016403240198e8204dc00c8f8280bf06cc0db8f6880ab130c102400b802a002c44a805e801701a403585cf00da0b0402a92ad002a1df41b793590d261a6c3518275056a073454480e3041a0bec27c800b032501b6160827900d9002e00580b480d701a408a83f680d30b0417e806906860fda034c2c10602184c0c640618efa037c03f4015802a173a02cc84d1f460a447d74015802a00761a481151411005602c8347058209e40368015003e4e6a00ac061003a38441d493b100b20b040ee8069060213b41d68a3d0b9600544e488eb05022c841fa843f1a6d01a603082ef00d20b144838edc80d303a40394061803a38441d493b100b20184074801503ba172a030c059058a1daa00ec01d05821454075806700f6018417d836f0d3609cca69822680cf17e41ed859880c30b043be84f90a510166160805905fa0f9c03087610a51018616080591dc20bf202fc2c106dd01660b0859103a6162a02ac26319cd0126075939e808b0b143784035821206fc0e081b91ead00ce7c081bd204900a6085853d1561008611d812a80370ae436a400b8b4e0122003c01b073e002c1b5834500d600842bb92c3067a53f405c863b17562cdc5b9800700122e6c07986a50e8e177c492892324ee21949178d3d0e060adc2aa831b035e561200dc01f00420cf4205801b29ed002e1b5834500d6008400f808926a20cf4a7e80350c9a1bc47dd8847017218ec0428029000e0024019858b0016056c26986cf06da2b9c97e8091051a13942da8f6511d63e12014cb3d16c62bac5ae82b9110a4dfa005c33d006a1934042834506d601ac01094fd0c7602e402f801f1f761bc49a892c329ee162c8d7880502b62794116831b047a51d4014843b08ba3fec022805517ce2cf457d8be10016284c35c8bca80ab056c5a493510e9601545758b5d16be2d642d8852a80ab23cc365800b24de0a3449580bd038617341108c94808b2fa464d8cc9197a262c5b2403586d64d44a7e8045006a32d45f38553164d011603580b9003e0084044833d0cca134c11c86cf06da1bc41b092fd01221a34019851918c2139461c4035804201ac9a8836b067a00d40198007008900d601a8045967a2d742a98aea806b007c2068009258600d4928926f125602e402286a514f9011658d8553192500d69618be301722bec5f08be917b649a403388f880430cf400f876b03fe10341b9840b073e01ac961836b0cde19346928871068a4d44a7e80b9010a011402a8bab16e62ea45d2803504e224cc35c89d70042018430085c51ac604cc1d04055810a01545908cb717c232d4658850f00e200f43a285bf00c212dcac08c4a80ab0214303805515f62c8c5938b290e8a143c038896f0a62186a02ac085086a49a45f38be317d2233416f809b23022f2c17f95810441011659e8b5d15d610d459b403597122e8c16f8ba880430cf40058d25000e53f40358089003e4b0c0108b030ce615b40998b0d123e304422d8419004616d406095a51eca00d2010c33d00161dac3268d25068a4d44116801f000e53f403580892586011403a891f00aa1d34010813d11c6009c01a843b1822172a010c33d29fa01ac96180210dad01569da85b5087e1a64449834d1aae16d4449850308ee52f406093b508be16bc2db8189042e02141ec8055171223b45d1405599423684360819d1f723f5c01d8fae808b0cf4692801f00d6022403f8045286e44dc44585b4808b0cf43b5864d240a1c74692801f08160e7c003836b29fa0d14035837326a20224961874d006a16dc2e58933010a01840228be719862ea464f88d8808b143c5308055171a026c5894035842e021433181a1008a17547fb400b868a4d44116800700b201d409f81610112001ca7e806b00fe0cf400f840b001203cc9a892c307961d2c03e85fd0c02144c15d84cd112a241c005843f265a06d42d38353061e0df45a48d571c8e07946da8959006a2ed42318b430d2e41dc72a806880ff02fc369832a804308f401080c100fb198c1be406b803e26aa01ac1e5055e36d2003c36b067a4d441a28089003e4b0ca7e840d006a07fc245852700be211c31d840d29ee1bc410080350776001c0c084c9126612cc22092bb0bfe569430c83030ced001e20694f71f761bc41008035077616cc00380bf09ce4744a258195062215d2003c361081a53dc7dd86f1006a0eec1e5807d02f2001c181831b2946158c33b80bd2b49001e03588eb12662ec4ad2909321d24014003912680fb08041dd81b513fe) (ReplayFast.packedGroup 6 0x13c0bf82fd020500463d38f4f017200a49be80db0f4e00dc37e874b0ae602ec101805702ba415c8039157064e004201bd37d258a3d3c2b9808880533c6c3d380b900ae1e9c7a780290f4e036c3a5857304064b1409f817f011200dc0ae915d22b6401c0c1832703b100de05c852d009e040c08a82fc80531e9c06d810500b2060c0c0852d0052365482a8f23010200dc82980db00fe4aec34886b50d7247d457a40598f4e02e402c805720ad01663d380db2ada4b147a78d2b1a4a0162082c7a70172015c80e410189c6224a044c5cd1a4a1d3489b83d880b317343a68efd07b100d6025830b061a016401a833d0f4e041201ac30b0f4e3d3c18587a702ae04f408082cb066e022427c8157027a0b2c025937b088a4bec1ec857b06e200a405181032275006601a8018825f04bc0644165813e03947344163a09242240d78fb082bf084c2768cb682b3001c61686650c2a2d1a097c12f170101363bd85c50882013420740fd837603f2068c6af1ce5007e0ac80d1168e0e2c00f415991ba029c0aac7ad16c9034692480d080173b7400581fb023d054e8239087035e3eba0a7c199221e410c78981bd0406036c7d2405f80be491a09bc1370d3900761c7801c80bf017c573414b80be2bba0a4c3b30d49051e51185ac828b12440674143823a0da2046c337011905069778134804b0784012403d98c62f4401e8b8c827304c405640d39ce2476200fc1fd076e007c20440d191ba3d3a050c0a101a20864069405d80ba377209bc007265d022e08e83cb011602f209acb4b03e22e42091d1af0245026e04d80ce8267488c6ff4131817a03342cb80a68243048409840ab8156047404285cf15f608ec1d1816b13ae143c0fb4121815604741e580850b9e384411d85cd0a1e288c5308b0f16261ae42f88047a48e011a055cb1d026647c4880859915d618fc57d827101720e7c08e83cb162602ac36686d1011e08ec57980a30a1e524403882b9000621a42db834b13820a841f58b0f25fa04841a083a08267435c58e411d823a0e14098c7ad165104be3d68baa823b04741b992a4823b1eb408e833e81230f7c3138090825b38441ff82f2823b1ec415e808f0255008608e871f00410146028954c80bf007c2e74033841e017c0194127824e41f47ca81b721b1049e600888c824b008c6bf4123900a0ad2090cfb11bba4aec6c340eb81d63cac067411f912a48cc0e6400b871e002a08ec72b0e4e2dd208bc4330255044e39a866b0ed1026e6158b8101362c12088cbfb18a61eb4057410f98a61c440624045808a163a086c75d0639042e63780ad0f5a3022084c38f03b9022e1bc808a8037006c454410780360692082c01b0805040e00d8a9081ff006c7c840fb803639da07cc01b1e9503de00d8f3281e3006c78140ef80363442075c01b2b4d039600d88ea81c7006c9b740df8036353206ec01b195d035600d8cb481a7006c61b40d180362c22067c01b1861033600d8ca88197006c52f40c980362ea2063c01b1975031600d8cc2817b006c5f340b580363262059c01b178d02be00d8c50815b006c63640a780362d8a052c01b1845028e00d839c8143006c5c2409f8036172a04cc01b164d00ae02682cd02620dc42498495059e00aa04bc19102c6170204ac15d00850236364839107924792045c01b164e0ddc61840878592550203ac01b1986006c2ef8c988083006c02040478d721b4c49980950411006e05380750036173c47880470d2a1ddc35b86d10b3208ec21c8b6906162c8421f8269161e021403a8047013225c421589591519006e00d8047163501d6023801b1636173c0238099163a01d4023853f010a147c399877115e61cc4a4f81c72762258c04685c915f600243b18b2316422c3c15c864d0c121d1439040759652011e04288ad0d7e22b40238099038e1adc9d8829d06e6021c03a8c4917ba2e7c27d8ca280eb026434a808b16fd011e05080b3013e006c2e78075008e02bc04b40478036027c0598075008e02945b980a317c20f3446a883d29422cf2052c0af0b9d011e23e851f0ee614fc2e7804705da173c05283a504de1acc4b193b100121d8c32680ad17462e943038e310d865462056c26f0e6210d415c8505196101d62e7811d008e1a546108c9b146a2f6c176853f192601d405640b3813e006c34a83c501663084ab98bda8167173c1da8b77015e025cab98bd1167a175c7279501252d02be3bb84f1066e0a741cd8ce30d76078a04fc09f0a7e2e2204fc09f0143071c456409f85a222b404f808d1895027e4fb89fb115a011c5e5826f05721cc404583810036311c356821906520324607864d064217d49d8407d8d0e0d7200dc09f0a8a026402385cf010a1d2c29f80a1014602940e393b11cd60a0c1b9829f015a006c58e8ca309f62f7200dc545010a173c3a5853f0142028c052809f038e0a0c0238e6b053e02b44b187710ba236c403e88bd17c2006c65840ad813226bc5798b9f17461fcc13d8b72814f011c73540a5813232ac01c8cb681470bb42e740a18a7e173c0238e6b010e173c1e280a5008e39ac04280a7014236f458740a1814e173c1e280a50a8a02640cc95bf073e011c735853f010a027c05183772ae602845c440a78b9e0f14052854501320664adf839f0a7e011c58e8b9f1946259c05140a5813217342e985dd1c3e)))) (q (q (ReplayFast.packedGroup 6 0x294050851d0b49003606a8577016a026428e800d08960864326809b0191009e09b950d017a033c215801b01720e8c01883ed004d00c605c83a300360f248944027879242fa010c09f01ca17f48b5401b8b3200041e183c70032173c708808f0bf6001402e801b184a033c081807a803738442e6808f047600040598bc116de2efc5e280211cbe0b645de4011994e02e40338e110e9a004400d8031258a038406d80350066060c9ac8337004d004607480108063019c70880b90e96011410180c301b600c41c8817d006500c63a68ca70a8e00ec8ba90132266447c8b98fdd006205341278471007e47ca022c0671c221d34653874b027e00740ab815d00a600ec8ba90132266447c8b9803101ae11c45da403b830606049ac8027844a0a04582402381ca1ae4243866b0dd9006e028800e802300a400792c5138e02e400780290406055c708874d1cf2131c008801b0066038c0a982a501f1006e014800f1c221d342638203002239e40ab80b9003600ca008c20302ae0074962877d03060604259805726b2004405883671c720c6c37d80eb0c31003e02780ab0046018c1c8800f004e12cc25a818e804f013c708874d005202ac045800f1e020214085802300c60e4405c82f7008a287429a804b097a06140c6830b071e044c26c803b027a009c21d403b8062054403c896b045a01bc1f4803b1b4a0ce4878400f810a013c70880290156022c085802300c60e4435c874d017201840258065001e06141c88e110e9a02140148315061627cc2a3846101d603fc6ad4065872202e43be92230a2e03ac3af8d5b00ae0d940c240618b6e01940d086c10a664022011c04f0156022c35c806125de1df416380c10126008c092935b19da10ea025c0b921b2049c0258f0c8157039404f80b902ca049c1c8952081171df468483fb289619b202bc0570db61daa014c08b0051026e76e838f024600542bd40978d660a12014c04f012e00a428881370172026c2c580e502b639a204dc0970052144404f4029812e1b4c3be8a89009e38444c3805d0e9a00a404d809f0945026e36992d722420ff2014c6d323ea0db4014409781e6022c0338137235e02e405f8662809319ac27686b50da62c1c0248a88812b30cc0678c2117020b6c612408b8782530c1638123235e218c16289068113032469c80bc8103050c5f4407f803e2cf203dcb81017205ac2de872b129603442e68911117246b41ad839f29250176057805d07960444000805d023a021462485cf1c2208ec2e6865d14c23104347801880bb01ec02e8c5280f74b0c5fd40698da6534a005c00b071e005202ec0af0f32044400384ca80b324c40a440578d7212bc169404fa9ba0f0c2fe404b87222aea023c08b160a033c1bf8bc2806f037c06240198032173a012c01902561ec401b8001004a02e406680ad077e146c2cd80a6806f000405c80250eea0d4400c83cb0256040c01b80cd019202b4065938505721c94433886b0f8a01a40e280a6804b009401bc0190c7d00968f880bc803300940008e110b320e7c2e6823b0172023c8f88037003202b409880848033047400080850032050c07c8b9f1946168405540379c22173411d8001017a04745f08bdd010a2de45e8402581720f2c0008e11011e47c42e685f1004a02f40108005179604740a38bdc804b47c40478599073e38442e6823b000202e41e58103010a00642db838901c9006600c802505723a1c5ad88990199009659b80c9294a2e7a00ccb5d01aa529465140058d72011a000d1f100ba384496180370bde02e401285cf04761d9c3b582790cde040c0008019000a052c02b4005800a021200cc05d0002021401b80250b9e1dac961876704f208ec09980050da21b8c051877903aa0632002c0a31b0e0512000c085258600dc70880250b9e1d9c13c8103067608ec2f785e7000204cc02593af0146051400283eb1ffd00069618e110bde17ac26385e70b9e08ec01b80250ed60214332845f067601643bc8001017216cc00c8893012a013a000c0251c2217bc96180370b9e1d9c13c85eb098e1dac326823b0ef216dc2d4818300f6039c08f800080f74b0c70885ef0bd6040c01b80b9013636fc0b183eb1e59016601b802500b1017601b80252152016669285ce806f4b0c70885eb0bde009436887790f4a47c418583050b9e488c02c805d1bba4744378810d006d01768f880250b9e488c3bc86d11c2217bc3d2830500b2040c18580570171016639b89810de2028c08684f90b4e025a027c04f00b2017429a905d213606bc7e8405da0b63f3c0d7909880b33d347f281af1fd5013e4ee804f0a7214cc7a88a932015013e4d085371fce3d4c0d78fec808b05ec1cb40258da2564c40291af2586009402282b525f90116012841d0da2564c2c485991c221de43ad804506ca0d9c03d82ac808b1b44ac985892586435c8d7956d004a0b140b0812d0b8a03da01bc0b90206028c0a0818c804b1b44ac991af0b12440486b80bf0a3208ec21f80b9258655b42cc8e110ef2009402286f12a1a056c0b0803706a6013c096810300af028c09a404f86c639840f28a9712b204d416a8acb16f500de2d38a9713262fea012c6d12b264b0c09140198d22017408040118172009400880188053372c27b880d2965004606d80b90f4e00a49be8011030605f49628f4f0a5a) (q (ReplayFast.packedGroup 6 0x210c451951b04d60a9404b82890db20bac47382070106535424d847b0fca150407a87ba802b0004006811d000a0054026812100ba173c042864701fa24643d6829710762eac1e6815f012d005600086090c6a003408e83c90f5a326c5f487490b9e021428e896f17560c94ab1400f801a1eb4000800f01720e9c30083d90d8e182431a800d023a001464d8c6f089200541e4804d02420a3c02e80730109005622f9156801f0004006876f000a003c2ad80150f5a2fa464d8bab0572524443386d5010900563d68001001e2fa4637827100020afc64d84490e921b1c304811d0b9e021419b81210d6201ac02e94371b2608bc28382ea80271eb4637400f810a1b1c30487ad000204746378121088e09ac35885c500d60172006c0a7000a003c05e800101323d3c006870d057e0b2467f812f044a168427680d4801b0004062877b0016021406a85a1019213c41ef8d4b2446146c05a800d0c9a19942bb80ad122a031a007c001014e0264152826b1e9e001404280fd058e03ac097800b01aa236c02e804d0b8a111a005c66b0e6a35c4370841e800b00047a780010e96003c002800b06a2156c00980cf184a30cc5a386cb002e040c5c082b911e61cac434886724de210c48e80d100ba1ae40ac86090e8a0062009c00100160d442ad80050e96003c00980cd014e005400080c5018e1d1430480a706a2156c000827106a2005c044812f10ce0ae400cc4570109005e09d8279066e352c59f866b03c5005600080c50d9609c406683510d9e19946a280ad072a352c06a80890c0e21a453488430d4e0a6a009c0010f5a32ac0428001002a1b3c0098c6f16ca04742dd8961072a32da00ac001002631bc23f80ed16ca047465e8609010a147c39485bb12c232dc05884ed027610846fd821319a2347c2ba85770e3214ec4ec88a506420cdc240802d15e5004e00086d302760e5465b803904f20cdc59f81e280170004002800b0026005c5f44013800a1d2c009800e80171d2c0078013178500163a5800f00160014582874b001e005400580050f5a0262005c0010e96003c00a8351001600642ad87ad019a02d407780a70e8e148467486cb04e22364493892512460324421927710ca0d6415b83370132242c36c822f015227cc6c9831b018e046404e855700ba112468480ac80330d44023400b80020d442ad8c21184a2d1c3a385d10d961e7c49180470f86219413880cf06b21a1437c8b050fce01f43ac40058032033c5e186b10036000400a8c25019e002c04a805d000a3024555808480330064023801b99b203aa00cc07f054a09ac00a8019003602d407780bd01921d1c01495b3124e20ec6b680d509da19ac39a8769298609cc3c7401b8f5a005200cc0150f5a002c05e4015800203146558c33023a02142dd81210d623b1448c883b002a2fa400f8285042613b465b800b0071005600083510ab6000404280c51866048408e8cab0b763b1464d80dd0e52245c00a8ab5197a09bc48888b9274a2464421883b0d6206645b282a5013a1b1c2554015800214845d58039057232dca8d87350c6632f2008c00b1755003e000812b00321d342fe801b0052003c0088a6b018a32ac5338c331936048408e801517561cac72f805d010a00040628565011631ba00ac11d0efa02e4095838f003a0054213914720a2452c021814f01ae11c408d82a914f615949484011803204ac01089290256006401080b9002203ac13f808480230004010801b001e00a42fe838f003a0054101850b0086036c27e87ad002216dc07d86b926661bba010c0010036003c01485fd0172033405a80cf0e8e14841d58021071e007400a82030a16010c06d84fd015a448c2db8022804302e405a80c90132033c05380591ae2035200dc085000202e400d80c519560204619401b8172008400080b9019a02d405e810700da05ac0648567011a0dcc45d4019817204ac042801b004a03340678019004e031c6a28138804f02f43618745008e21b200cc001004a00dc06680b903a6026406780c9004e031c3678d45072a02b406a86070031009e04c80cf07560884493883b1086029c94b94a1015a012406a402581720094075827f1251009605c81d3004324a4023827e8037000404280b9018a32ac619814317d204840e98001018a021408e85bb1d8a246441d86b1007232dc2768213050a2d9200bc7ad0179000600092c30036005c06784390049006635689d5014d00062e792c3003610e405c80170b3208ec04280010a1e023c1e18019020600f417c8c24802f38442f8801a801b00340038588801b543400680210bda50dc2c594f702c2056c0f081df016e073c00b892f0146021c4de402182461624006802101ca027c02e8199235e20143a5950d00d210fc06a842b2256445c03b821b2195008640291af126600844b58b0c804320148d78021090a1444369950d06da034c4a64021890a1444630880d03ae4762006c589100a006c006805d1266009c01785fd004100be28886b90da61dec2e28957095238b42e1843a804f14443698a888043052c684400d826e02e400d84970b16056c006809f01ca17f4734400d8b12201400684ed092e02c420a900d0da61dec278877b005d003624b8589003602e403a8577087e035421586ab004e008407e8031001a043c02080b501920164053403181e2) (ReplayFast.packedGroup 4 0x2144dc82e6802f0004090839f005646c42e28bab010a017400b8286802300047a78001001a003c00a80090026006409086b1054a09ac08e89f3045e0bac41f8837050a084c2768cb71ada004200cc001000a003400a8009001e004c2ad87ad17d2048435880190d9a31bc31e85cf021e01c455a8baa803300040068015001e004c2ad8121023a3d3c4f9805f045e1ae4175805d107e02143e186468027000400940098002003c006800900271eb465e4009800a003400a80130d9e1dec00486b50cbe005c269864504f226e43188d130b8a12242708c1d07be193c02a40098002001400680150f5a004c5f48121196e16845d58279079202e41d3811d0b9e0db44f986650ec64f346f88a2b0012558a009c0010f5a04740268013024201745d5826b054a005c65b88db0109005e31987350b9d005600081550019004e07e85ce801f000400681550c12003408e876f000a1b1c0078013274637d402e8477010a1abc323891911ce09ac0904013801e1b1c304800d000a02e41d3919726ea048402e826b054a004c8cd84790eb220fa009c0010025003e0008005001e00541cf855b074e0e6405c40158002003c26686c70c12003408e876f000a00540cc863d0f8e4bac042805d0b6e146c39486af0c8e1eb448c891714d6299c64d81211076))) (q (ReplayFast.packedGroup 3 0x30ac39a83e2801700340058009129e00143bd892f058e111c1e080d90b8a02146768144801b3364005c001001230cc0068c2d0e8a18240028b47019e156c5e18b05008e1ac40078b8102ee308400588691232249c9178fbf0df2302469f87e6801700040048005129e033c6198b47001a30b430487450ab62f0c0238b050d62003c5c081770e960a5c15f8d4b022e002c326858b1856187408a82131a51003e1388a6f11b20b0c43485cd0b6e551c89e400d800200244a786650d9e30cc067805f072a1ae46a58128801300343d68001000a003400780150012004c00c8121002e00443668c6f25d617b431e870b0212) (q (ReplayFast.packedGroup 2 0x2e40018c210292248c3e188650766033c00292511786013458280f12369000e00283df000200240678b4718662e040068bc314de21a415c810300161cac05c83b3000a2c1405186b100b6000c89e85b708ee466444f400d800200245c080050a4a30cc5a3800b0d96033c0268b0500ba09ac3d584990256) (ReplayFast.packedGroup 1 0x2001c2e7400180023d3c000800900062e04005800501fa0f240484003800200245a38c330016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40651 : (runProg 6 (evenMask 217) (s40651,get4 s40651 0) p40651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3927 := (m.poolC true [37] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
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
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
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
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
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
  have Z6504 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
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
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h77 h78 h86 h87 h91 h100 h106 h112 h120 h123
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40651 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3428,Z7124,(R u1 Z12 1)⟩,⟨(R u78 Z798 78),Z4491,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1649,Z5597,Z1649,Z1649⟩,⟨(R Z2452 u112 112),Z6338,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3644,(R Z7317 u77 77),(R u1 Z180 1)⟩,⟨Z1093,Z4722,Z1093,Z1093⟩,⟨(R u53 Z1888 53),(R (R (R Z5768 u48 48) u106 106) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2729 53),Z6512,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3840,Z7633,(R u65 Z428 65)⟩,⟨Z1339,(R Z5114 u86 86),Z1339,Z1339⟩,⟨Z2029,Z6006,Z2029,Z2029⟩,⟨(R u57 Z2927 57),Z6676,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4206 u87 87),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1511,(R (R Z5345 u48 48) u112 112),Z1511,Z1511⟩,⟨Z2266,Z6174,Z2266,Z2266⟩,⟨(R u64 Z3171 64),(R Z6928 u77 77),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R Z7181 u77 77),(R u65 Z29 65)⟩,⟨Z899,(R (R (R Z4561 u48 48) u106 106) u112 112),Z899,Z899⟩,⟨Z1712,(R (R Z5618 u48 48) u112 112),Z1712,Z1712⟩,⟨Z2597,Z6382,Z2597,Z2597⟩⟩,⟨⟨(R Z254 u14 14),Z3707,(R Z7392 u77 77),(R Z254 u14 14)⟩,⟨Z1182,(R Z4936 u87 87),Z1182,Z1182⟩,⟨Z1937,Z5816,Z1937,Z1937⟩,⟨(R u117 Z2749 117),Z6546,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z515,Z3881,Z7689,Z515⟩,⟨Z1394,(R (R (R Z5172 u48 48) u86 86) u112 112),Z1394,Z1394⟩,⟨(R u57 Z2095 57),Z6046,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),Z6726,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z709,Z4266,Z709,Z709⟩,⟨Z1555,Z5396,Z1555,Z1555⟩,⟨Z2319,Z6216,Z2319,Z2319⟩,⟨Z3257,Z6956,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3539,Z7224,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4624 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,(R (R Z5656 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2649,Z6428,Z2649,Z2649⟩⟩,⟨⟨(R Z333 u87 87),Z3739,Z7457,(R Z333 u87 87)⟩,⟨(R u121 Z1268 121),(R (R Z4995 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1971,(R (R Z5851 u48 48) u112 112),Z1971,Z1971⟩,⟨Z2806,Z6582,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z548 4),Z4092,Z7745,(R u4 Z548 4)⟩,⟨(R u91 Z1430 91),(R Z5234 u87 87),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2161,Z6081,Z2161,Z2161⟩,⟨(R u57 Z3001 57),Z6860,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z725,(R (R Z4394 u48 48) u112 112),Z725,Z725⟩,⟨(R u91 Z1591 91),Z5513,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z6266 u77 77),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3327,Z6997,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3587,Z7275,(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),(R (R Z4666 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1817,Z5723,Z1817,Z1817⟩,⟨Z2694,Z6470,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z371 68),Z3795,Z7522,(R u68 Z371 68)⟩,⟨Z1313,(R (R Z5041 u48 48) u112 112),Z1313,Z1313⟩,⟨Z2005,Z5970,Z2005,Z2005⟩,⟨(R u120 Z2897 120),Z6632,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4150 u86 86) u106 106),Z7797,(R u68 Z587 68)⟩,⟨Z1473,(R (R (R Z5295 u48 48) u87 87) u112 112),Z1473,Z1473⟩,⟨Z2222,Z6130,Z2222,Z2222⟩,⟨Z3098,Z6908,Z3098,Z3098⟩⟩,⟨⟨(R Z754 u77 77),(R (R Z4444 u48 48) u112 112),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u64 Z1619 64),(R (R Z5566 u48 48) u112 112),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2421,Z6308,Z2421,Z2421⟩,⟨Z3382,(R Z7037 u77 77),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3445,Z7149,(R u1 Z16 1)⟩,⟨Z833,Z4510,Z833,Z833⟩,⟨(R Z1656 u128 128),(R (R Z5601 u48 48) u112 112),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6354,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z188 1),Z3651,(R Z7343 u77 77),(R u1 Z188 1)⟩,⟨Z1100,(R Z4905 u86 86),Z1100,Z1100⟩,⟨(R u117 Z1905 117),(R (R (R Z5773 u48 48) u106 106) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2736 53),Z6522,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z456,Z3860,Z7646,Z456⟩,⟨(R u91 Z1372 91),(R Z5125 u86 86),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2052 u48 48),Z6012,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2932 121),Z6689,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4216 u87 87) u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1527,(R (R Z5356 u48 48) u112 112),Z1527,Z1527⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6182,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3183,Z6936,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,Z7189,(R u65 Z33 65)⟩,⟨Z914,(R Z4566 u106 106),Z914,Z914⟩,⟨Z1726,Z5631,Z1726,Z1726⟩,⟨Z2602,Z6394,Z2602,Z2602⟩⟩,⟨⟨Z281,Z3719,Z7418,Z281⟩,⟨Z1193,Z4950,Z1193,Z1193⟩,⟨Z1948,(R (R Z5821 u48 48) u112 112),Z1948,Z1948⟩,⟨(R u53 Z2758 53),Z6552,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z520,Z3885,Z7697,Z520⟩,⟨Z1410,(R (R (R Z5177 u48 48) u86 86) u112 112),Z1410,Z1410⟩,⟨(R u121 Z2125 121),Z6058,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),Z6761,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z713,Z4282,Z713,Z713⟩,⟨Z1562,(R (R Z5401 u48 48) u112 112),Z1562,Z1562⟩,⟨Z2323,Z6224,Z2323,Z2323⟩,⟨(R Z3263 u123 123),Z6975,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3546,Z7238,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),Z4644,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1782,(R (R Z5680 u48 48) u112 112),Z1782,Z1782⟩,⟨(R Z2663 u123 123),Z6440,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u4 Z340 4),Z3757,Z7463,(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5010,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z1975,Z5856,Z1975,Z1975⟩,⟨(R u53 Z2820 53),Z6602,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4118,Z7759,(R u4 Z557 4)⟩,⟨Z1436,(R Z5242 u87 87),Z1436,Z1436⟩,⟨Z2195,Z6088,Z2195,Z2195⟩,⟨(R u57 Z3013 57),(R Z6885 u77 77),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z736,Z4414,Z736,Z736⟩,⟨(R Z1603 u87 87),Z5520,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u78 Z2394 78),(R Z6274 u77 77),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3341,Z7006,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3594,Z7287,(R u68 Z160 68)⟩,⟨Z1023,(R (R Z4670 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u4 Z1828 4),(R (R Z5733 u48 48) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2701,Z6482,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z378 68),Z3801,Z7528,(R u68 Z378 68)⟩,⟨Z1322,(R (R Z5059 u86 86) u87 87),Z1322,Z1322⟩,⟨Z2012,Z5982,Z2012,Z2012⟩,⟨(R (R u120 Z2906 120) u128 128),Z6640,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z613,(R (R (R Z4162 u48 48) u86 86) u112 112),Z7805,Z613⟩,⟨Z1495,(R Z5302 u87 87),Z1495,Z1495⟩,⟨Z2230,Z6140,Z2230,Z2230⟩,⟨(R Z3102 u123 123),Z6913,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z758,Z4458,Z758,Z758⟩,⟨Z1623,(R (R Z5571 u48 48) u112 112),Z1623,Z1623⟩,⟨Z2440,Z6314,Z2440,Z2440⟩,⟨Z3388,(R Z7053 u77 77),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,Z7160,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4520,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1680,(R Z5609 u106 106),Z1680,Z1680⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6364,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3684,(R Z7358 u77 77),(R u65 Z213 65)⟩,⟨Z1134,(R Z4919 u86 86),Z1134,Z1134⟩,⟨(R u117 Z1913 117),Z5794,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2740 117),Z6534,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3873,Z7650,(R u78 Z467 78)⟩,⟨(R u91 Z1379 91),(R Z5137 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u120 Z2059 120),Z6022,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2940 121),Z6702,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 (R Z701 u77 77) 78),(R Z4244 u87 87),(R u78 (R Z701 u77 77) 78),(R u78 (R Z701 u77 77) 78)⟩,⟨Z1533,Z5372,Z1533,Z1533⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),Z6194,(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨(R Z3206 u128 128),Z6940,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3505,Z7193,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z938 u27 27),(R Z4586 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1736,(R (R Z5636 u48 48) u112 112),Z1736,Z1736⟩,⟨Z2610,Z6408,Z2610,Z2610⟩⟩,⟨⟨Z306,Z3726,Z7434,Z306⟩,⟨(R u120 Z1226 120),Z4978,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1954,(R (R Z5838 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u53 Z2762 53),Z6558,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z526,Z3890,Z7720,Z526⟩,⟨Z1420,(R Z5191 u86 86),Z1420,Z1420⟩,⟨Z2141,Z6064,Z2141,Z2141⟩,⟨(R u57 Z2956 57),Z6797,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z717,(R (R Z4288 u48 48) u112 112),Z717,Z717⟩,⟨Z1569,Z5407,Z1569,Z1569⟩,⟨(R Z2345 u77 77),(R Z6238 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u64 Z3277 64),Z6982,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3563,Z7254,(R u4 Z145 4)⟩,⟨(R u4 Z989 4),(R (R Z4652 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1790,(R (R Z5691 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2669,Z6453,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z347 4),Z3780,Z7476,(R u4 Z347 4)⟩,⟨Z1288,(R Z5019 u106 106),Z1288,Z1288⟩,⟨Z1982,Z5868,Z1982,Z1982⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6609,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4134 u86 86),Z7766,(R u4 Z564 4)⟩,⟨Z1447,(R (R (R Z5251 u48 48) u87 87) u112 112),Z1447,Z1447⟩,⟨Z2207,Z6102,Z2207,Z2207⟩,⟨(R u64 Z3069 64),Z6896,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z740,Z4428,Z740,Z740⟩,⟨Z1611,(R (R Z5535 u48 48) u112 112),Z1611,Z1611⟩,⟨Z2413,(R Z6284 u77 77),Z2413,Z2413⟩,⟨Z3355,Z7012,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3620,(R Z7297 u77 77),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),Z4676,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1836 4),Z5738,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2716 u100 100),Z6494,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u1 Z389 1),Z3808,Z7549,(R u1 Z389 1)⟩,⟨Z1329,(R Z5075 u86 86),Z1329,Z1329⟩,⟨Z2021,Z5989,Z2021,Z2021⟩,⟨(R (R u120 Z2910 120) u128 128),Z6654,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4167 u86 86),Z7834,(R Z620 u14 14)⟩,⟨(R Z1499 u77 77),(R Z5330 u106 106),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2239 u123 123),Z6148,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6920 u77 77),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z4468,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1634,Z5579,Z1634,Z1634⟩,⟨Z2444,Z6324,Z2444,Z2444⟩,⟨Z3415,Z7074,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,(R Z7177 u77 77),(R u65 Z25 65)⟩,⟨Z882,Z4548,Z882,Z882⟩,⟨(R u65 Z1698 65),(R Z5614 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6374,Z2576,Z2576⟩⟩,⟨⟨Z244,Z3691,(R Z7372 u77 77),Z244⟩,⟨Z1146,(R Z4925 u87 87),Z1146,Z1146⟩,⟨Z1929,(R (R Z5800 u48 48) u112 112),Z1929,Z1929⟩,⟨(R u117 Z2744 117),Z6541,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z493,Z3877,Z7667,Z493⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R (R (R Z5150 u48 48) u86 86) u106 106) u112 112),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6038 u77 77),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u121 Z2944 121),Z6721,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z705,(R Z4252 u87 87),Z705,Z705⟩,⟨(R u78 Z1542 78),(R Z5380 u106 106),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2306,Z6206,Z2306,Z2306⟩,⟨Z3211,Z6944,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3530,Z7198,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z952 91),Z4600,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1761 u100 100),Z5642,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2623,Z6416,Z2623,Z2623⟩⟩,⟨⟨(R Z328 u87 87),Z3733,Z7444,(R Z328 u87 87)⟩,⟨(R u57 Z1242 57),(R (R Z4984 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1965,(R (R Z5844 u48 48) u112 112),Z1965,Z1965⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6570,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u91 Z535 91),Z4058,Z7737,(R u91 Z535 91)⟩,⟨(R u91 Z1425 91),(R Z5207 u87 87),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2154,Z6074,Z2154,Z2154⟩,⟨(R u121 Z2977 121),Z6826,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z721,Z4374,Z721,Z721⟩,⟨Z1583,Z5416,Z1583,Z1583⟩,⟨Z2353,(R Z6254 u77 77),Z2353,Z2353⟩,⟨Z3319,Z6989,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3582,Z7266,(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R (R Z4662 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1813 u100 100),Z5706,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2690,Z6462,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z361 68),Z3786,Z7483,(R u68 Z361 68)⟩,⟨Z1305,(R (R Z5036 u48 48) u112 112),Z1305,Z1305⟩,⟨Z1986,Z5956,Z1986,Z1986⟩,⟨(R u117 Z2846 117),Z6616,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4140 u86 86),Z7783,(R u68 Z580 68)⟩,⟨Z1469,(R (R (R Z5278 u48 48) u87 87) u112 112),Z1469,Z1469⟩,⟨Z2216,Z6118,Z2216,Z2216⟩,⟨Z3076,Z6902,Z3076,Z3076⟩⟩,⟨⟨Z750,Z4440,Z750,Z750⟩,⟨(R u64 Z1615 64),(R Z5548 u106 106),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2417,Z6298,Z2417,Z2417⟩,⟨Z3373,Z7027,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3637,(R Z7301 u77 77),(R u68 Z171 68)⟩,⟨Z1082,Z4692,Z1082,Z1082⟩,⟨(R u53 Z1874 53),(R (R (R Z5754 u48 48) u106 106) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2724 53),Z6504,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3833,Z7575,(R u65 Z415 65)⟩,⟨Z1335,(R Z5102 u86 86),Z1335,Z1335⟩,⟨Z2025,Z5998,Z2025,Z2025⟩,⟨(R u57 Z2918 57),Z6664,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4186 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1504,Z5339,Z1504,Z1504⟩,⟨Z2245,Z6160,Z2245,Z2245⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6924 u77 77),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4486 u48 48) u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1640,(R Z5588 u106 106),Z1640,Z1640⟩,⟨(R Z2448 u112 112),Z6330,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3422,Z7086,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3430,Z7133,(R u1 Z13 1)⟩,⟨(R Z809 u112 112),Z4496,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1653,(R Z5598 u106 106),Z1653,Z1653⟩,⟨Z2453,Z6340,Z2453,Z2453⟩⟩,⟨⟨(R u1 Z181 1),Z3645,(R Z7333 u77 77),(R u1 Z181 1)⟩,⟨Z1097,Z4726,Z1097,Z1097⟩,⟨(R u53 Z1891 53),(R (R (R Z5769 u48 48) u106 106) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2731 53),Z6514,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z436 u77 77),Z3841,Z7643,(R Z436 u77 77)⟩,⟨Z1340,(R (R Z5117 u86 86) u106 106),Z1340,Z1340⟩,⟨Z2030,Z6008,Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z6677,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4208 u87 87),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1513,Z5346,Z1513,Z1513⟩,⟨(R Z2267 u48 48),Z6176,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u64 Z3172 64),(R Z6929 u77 77),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R Z7182 u77 77),(R u65 Z30 65)⟩,⟨Z905,(R (R (R Z4562 u48 48) u106 106) u112 112),Z905,Z905⟩,⟨Z1720,Z5623,Z1720,Z1720⟩,⟨Z2599,Z6386,Z2599,Z2599⟩⟩,⟨⟨(R u78 Z263 78),Z3710,Z7400,(R u78 Z263 78)⟩,⟨Z1183,Z4938,Z1183,Z1183⟩,⟨Z1939,(R (R Z5817 u48 48) u112 112),Z1939,Z1939⟩,⟨(R u117 Z2751 117),Z6548,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z517 u27 27),Z3882,Z7692,(R Z517 u27 27)⟩,⟨Z1406,(R (R (R Z5173 u48 48) u86 86) u112 112),Z1406,Z1406⟩,⟨(R u57 Z2102 57),Z6050,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2949 57),Z6755,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z710,(R Z4274 u106 106),Z710,Z710⟩,⟨Z1556,(R (R Z5397 u48 48) u112 112),Z1556,Z1556⟩,⟨Z2320,Z6218,Z2320,Z2320⟩,⟨(R (R Z3258 u123 123) u128 128),Z6968,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3540,Z7228,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),Z4626,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1770,(R Z5663 u106 106),Z1770,Z1770⟩,⟨Z2658,Z6430,Z2658,Z2658⟩⟩,⟨⟨Z334,Z3741,Z7458,Z334⟩,⟨(R u121 Z1270 121),Z4996,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1972,(R (R Z5852 u48 48) u112 112),Z1972,Z1972⟩,⟨(R u53 Z2817 53),Z6584,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4096 u48 48) u112 112),Z7750,(R u4 Z551 4)⟩,⟨Z1432,(R Z5236 u87 87),Z1432,Z1432⟩,⟨Z2162,Z6082,Z2162,Z2162⟩,⟨(R u57 Z3002 57),Z6871,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z728,(R (R Z4396 u48 48) u112 112),Z728,Z728⟩,⟨(R u91 Z1592 91),(R (R Z5514 u48 48) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2382,(R Z6270 u77 77),Z2382,Z2382⟩,⟨Z3331,Z6998,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3589,Z7280,(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),(R (R Z4667 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),(R (R Z5725 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2696,Z6474,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z372 68),Z3797,Z7523,(R u68 Z372 68)⟩,⟨Z1316,Z5042,Z1316,Z1316⟩,⟨Z2007,Z5972,Z2007,Z2007⟩,⟨(R u120 Z2898 120),Z6634,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4158 u86 86),Z7799,(R u68 Z589 68)⟩,⟨Z1474,(R (R (R Z5296 u48 48) u87 87) u112 112),Z1474,Z1474⟩,⟨Z2224,Z6132,Z2224,Z2224⟩,⟨(R (R Z3099 u123 123) u128 128),Z6909,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R Z755 u77 77),Z4446,(R Z755 u77 77),(R Z755 u77 77)⟩,⟨Z1620,(R (R Z5567 u48 48) u112 112),Z1620,Z1620⟩,⟨(R Z2423 u48 48),Z6309,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3384,Z7038,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3446,Z7153,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z4511,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1657 u128 128),Z5603,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6358,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3671,(R Z7350 u77 77),(R u65 Z202 65)⟩,⟨Z1101,(R Z4907 u86 86),Z1101,Z1101⟩,⟨(R u117 Z1907 117),(R Z5776 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),Z6524,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3861,Z7647,(R Z461 u14 14)⟩,⟨(R u91 Z1373 91),(R Z5126 u86 86),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6014,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z2933 121),Z6690,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z698 78),(R (R (R Z4226 u48 48) u87 87) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1529 78),Z5362,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),Z6186,(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨Z3203,Z6937,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7190,(R u65 Z34 65)⟩,⟨(R Z915 u86 86),(R Z4570 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1729,(R (R Z5632 u48 48) u112 112),Z1729,Z1729⟩,⟨Z2605,Z6402,Z2605,Z2605⟩⟩,⟨⟨Z301,Z3721,Z7423,Z301⟩,⟨Z1196,Z4966,Z1196,Z1196⟩,⟨Z1949,(R (R Z5822 u48 48) u112 112),Z1949,Z1949⟩,⟨(R u53 Z2759 53),Z6553,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u91 Z522 91),Z3886,Z7708,(R u91 Z522 91)⟩,⟨(R Z1415 u27 27),(R Z5182 u86 86),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R u121 Z2126 121),Z6060,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),Z6781,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z714,(R (R Z4285 u48 48) u112 112),Z714,Z714⟩,⟨Z1563,(R (R Z5402 u48 48) u112 112),Z1563,Z1563⟩,⟨Z2326,Z6226,Z2326,Z2326⟩,⟨(R u64 Z3265 64),Z6976,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3547,Z7248,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),Z4648,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1787,(R (R Z5687 u48 48) u112 112),Z1787,Z1787⟩,⟨(R Z2665 u123 123),Z6442,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u4 Z341 4),Z3763,Z7464,(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5013 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1976,Z5861,Z1976,Z1976⟩,⟨(R u53 Z2821 53),Z6604,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4120,Z7760,(R u4 Z560 4)⟩,⟨Z1438,(R Z5244 u87 87),Z1438,Z1438⟩,⟨Z2196,Z6090,Z2196,Z2196⟩,⟨Z3052,Z6886,Z3052,Z3052⟩⟩,⟨⟨Z737,Z4416,Z737,Z737⟩,⟨Z1606,(R (R Z5525 u48 48) u112 112),Z1606,Z1606⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6276 u77 77),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3351,Z7009,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3595,Z7290,(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),(R (R Z4671 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1831 4),(R (R Z5735 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2703 120),Z6484,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u68 Z379 68),Z3803,Z7529,(R u68 Z379 68)⟩,⟨Z1325,(R (R (R (R Z5066 u48 48) u86 86) u87 87) u112 112),Z1325,Z1325⟩,⟨Z2014,Z5984,Z2014,Z2014⟩,⟨(R (R u120 Z2907 120) u128 128),Z6642,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z615,(R (R (R Z4163 u48 48) u86 86) u112 112),Z7812,Z615⟩,⟨(R Z1496 u77 77),(R Z5311 u87 87),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2233,Z6142,Z2233,Z2233⟩,⟨(R (R Z3103 u123 123) u128 128),Z6914,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z766,Z4462,Z766,Z766⟩,⟨(R u64 Z1624 64),Z5572,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2441,Z6316,Z2441,Z2441⟩,⟨Z3390,(R Z7060 u77 77),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,Z7167,(R u65 Z22 65)⟩,⟨Z864,Z4524,Z864,Z864⟩,⟨(R u65 Z1689 65),(R (R (R Z5610 u48 48) u106 106) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6366,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3686,(R Z7359 u77 77),(R u65 Z214 65)⟩,⟨Z1135,(R Z4920 u86 86),Z1135,Z1135⟩,⟨(R u117 Z1914 117),(R (R Z5796 u48 48) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2741 117),Z6536,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3874,Z7657,(R u78 Z472 78)⟩,⟨(R u91 Z1381 91),(R (R (R Z5141 u48 48) u86 86) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2060,Z6030,Z2060,Z2060⟩,⟨(R u121 Z2941 121),Z6714,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),(R Z4246 u87 87),(R u78 (R Z702 u77 77) 78),(R u78 (R Z702 u77 77) 78)⟩,⟨(R u78 Z1536 78),(R Z5374 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2295,Z6196,Z2295,Z2295⟩,⟨(R Z3207 u128 128),Z6941,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3506,Z7194,(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R Z4588 u106 106),Z940,Z940⟩,⟨Z1738,(R (R Z5637 u48 48) u112 112),Z1738,Z1738⟩,⟨Z2611,Z6409,Z2611,Z2611⟩⟩,⟨⟨Z307,Z3727,Z7436,Z307⟩,⟨(R u120 Z1228 120),Z4979,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1961,(R (R Z5840 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u53 Z2763 53),Z6561,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3927,Z7727,(R u91 Z529 91)⟩,⟨(R u91 Z1421 91),(R Z5192 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2147,Z6068,Z2147,Z2147⟩,⟨(R u121 Z2973 121),Z6798,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z718,Z4308,Z718,Z718⟩,⟨Z1573,Z5409,Z1573,Z1573⟩,⟨(R Z2346 u77 77),(R Z6242 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u64 (R (R Z3285 u48 48) u56 56) 64),Z6985,(R u64 (R (R Z3285 u48 48) u56 56) 64),(R u64 (R (R Z3285 u48 48) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3566,Z7257,(R u4 Z147 4)⟩,⟨(R u4 Z990 4),(R (R Z4653 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1791,(R (R Z5692 u48 48) u112 112),Z1791,Z1791⟩,⟨Z2680,Z6454,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z351 4),Z3782,Z7479,(R u4 Z351 4)⟩,⟨Z1299,(R (R Z5022 u48 48) u112 112),Z1299,Z1299⟩,⟨Z1983,Z5872,Z1983,Z1983⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6610,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4135 u86 86),Z7772,(R u4 Z566 4)⟩,⟨Z1450,(R (R (R Z5261 u48 48) u87 87) u112 112),Z1450,Z1450⟩,⟨Z2210,Z6110,Z2210,Z2210⟩,⟨(R u64 Z3070 64),Z6897,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z741,(R Z4430 u106 106),Z741,Z741⟩,⟨Z1612,Z5536,Z1612,Z1612⟩,⟨Z2414,(R Z6286 u77 77),Z2414,Z2414⟩,⟨Z3357,Z7013,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3629,(R Z7298 u77 77),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),Z4686,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1837 4),Z5741,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z6496,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3809,Z7554,(R u1 Z392 1)⟩,⟨Z1330,(R (R (R Z5081 u48 48) u86 86) u112 112),Z1330,Z1330⟩,⟨Z2022,Z5990,Z2022,Z2022⟩,⟨(R (R u120 Z2911 120) u128 128),Z6656,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4168 u86 86),Z7837,(R Z621 u14 14)⟩,⟨Z1500,(R (R Z5333 u48 48) u112 112),Z1500,Z1500⟩,⟨(R Z2240 u123 123),Z6150,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6921 u77 77),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4474 u106 106),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1635,Z5585,Z1635,Z1635⟩,⟨Z2445,Z6326,Z2445,Z2445⟩,⟨Z3417,Z7077,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3475,(R Z7178 u77 77),(R u65 Z26 65)⟩,⟨Z885,Z4552,Z885,Z885⟩,⟨(R u65 Z1700 65),(R Z5615 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z6376,Z2581,Z2581⟩⟩,⟨⟨(R Z249 u14 14),Z3692,(R Z7373 u77 77),(R Z249 u14 14)⟩,⟨Z1151,(R (R Z4927 u87 87) u106 106),Z1151,Z1151⟩,⟨Z1931,(R (R Z5801 u48 48) u112 112),Z1931,Z1931⟩,⟨(R u117 Z2745 117),Z6542,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z500,Z3878,Z7670,Z500⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R (R Z5158 u48 48) u86 86) u112 112),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2083,(R Z6040 u77 77),Z2083,Z2083⟩,⟨(R (R u121 Z2945 121) u123 123),Z6723,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z706,Z4258,Z706,Z706⟩,⟨(R u78 Z1545 78),(R (R Z5383 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2310,Z6210,Z2310,Z2310⟩,⟨(R u64 Z3221 64),Z6952,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3531,Z7199,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z958 91),Z4609,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5645,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2634,Z6418,Z2634,Z2634⟩⟩,⟨⟨Z329,Z3735,Z7449,Z329⟩,⟨(R u57 Z1253 57),Z4989,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1966,(R (R Z5845 u48 48) u112 112),Z1966,Z1966⟩,⟨(R u117 Z2784 117),Z6578,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u91 Z538 91),Z4072,Z7738,(R u91 Z538 91)⟩,⟨(R u91 Z1426 91),(R Z5222 u87 87),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2157,Z6076,Z2157,Z2157⟩,⟨(R u121 Z2979 121),Z6844,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z722,Z4380,Z722,Z722⟩,⟨(R u91 Z1585 91),Z5417,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2354,(R Z6258 u77 77),Z2354,Z2354⟩,⟨Z3321,Z6992,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3583,Z7267,(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),(R (R Z4663 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1814 u100 100),Z5707,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2691 u56 56),Z6464,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u68 Z365 68),Z3787,Z7486,(R u68 Z365 68)⟩,⟨Z1309,(R (R Z5037 u48 48) u112 112),Z1309,Z1309⟩,⟨Z1995,Z5958,Z1995,Z1995⟩,⟨(R u120 Z2891 120),Z6618,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4142 u86 86),Z7784,(R u68 Z581 68)⟩,⟨Z1470,(R (R (R Z5285 u48 48) u87 87) u112 112),Z1470,Z1470⟩,⟨Z2217,Z6122,Z2217,Z2217⟩,⟨Z3092,Z6905,Z3092,Z3092⟩⟩,⟨⟨Z751,(R (R Z4441 u48 48) u112 112),Z751,Z751⟩,⟨(R u64 Z1616 64),(R (R Z5552 u48 48) u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2418,Z6302,Z2418,Z2418⟩,⟨Z3375,Z7028,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3639,(R Z7302 u77 77),(R (R u68 Z174 68) u100 100)⟩,⟨Z1087,Z4704,Z1087,Z1087⟩,⟨(R u53 Z1877 53),(R Z5755 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2725 53),Z6506,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3835,Z7594,(R u65 Z421 65)⟩,⟨Z1336,(R (R (R Z5108 u48 48) u86 86) u112 112),Z1336,Z1336⟩,⟨Z2026,Z6000,Z2026,Z2026⟩,⟨(R u57 Z2920 57),Z6666,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4188 u86 86),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1505,Z5340,Z1505,Z1505⟩,⟨Z2258,Z6162,Z2258,Z2258⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6925 u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4487 u48 48) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1643,(R (R Z5591 u48 48) u112 112),Z1643,Z1643⟩,⟨(R Z2449 u112 112),Z6332,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3424,Z7087,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3441,Z7134,(R u1 Z14 1)⟩,⟨Z811,Z4508,Z811,Z811⟩,⟨(R Z1654 u128 128),Z5599,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2507,Z6342,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z182 1),Z3647,(R Z7334 u77 77),(R u1 Z182 1)⟩,⟨Z1098,Z4730,Z1098,Z1098⟩,⟨(R u117 Z1900 117),(R (R (R Z5771 u48 48) u106 106) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2732 53),Z6518,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z440,Z3854,Z7644,Z440⟩,⟨(R u91 Z1368 91),(R (R (R Z5120 u48 48) u86 86) u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2031,Z6009,Z2031,Z2031⟩,⟨(R u57 Z2929 57),Z6678,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4212 u87 87),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1515,Z5350,Z1515,Z1515⟩,⟨(R Z2268 u48 48),Z6178,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u64 Z3173 64),Z6934,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R Z7184 u77 77),(R u65 Z31 65)⟩,⟨(R Z911 u86 86),(R (R (R Z4563 u48 48) u106 106) u112 112),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1723,(R (R Z5625 u48 48) u112 112),Z1723,Z1723⟩,⟨Z2600,Z6390,Z2600,Z2600⟩⟩,⟨⟨(R u78 Z269 78),Z3712,Z7401,(R u78 Z269 78)⟩,⟨Z1184,(R (R Z4945 u48 48) u112 112),Z1184,Z1184⟩,⟨Z1942,(R (R Z5818 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u117 Z2752 117),Z6549,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z518 u27 27),Z3883,Z7693,(R Z518 u27 27)⟩,⟨Z1407,(R (R (R Z5175 u48 48) u86 86) u112 112),Z1407,Z1407⟩,⟨(R u121 Z2121 121),Z6052,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2950 57),Z6756,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z711,(R Z4275 u106 106),Z711,Z711⟩,⟨Z1557,(R (R Z5398 u48 48) u112 112),Z1557,Z1557⟩,⟨Z2321,Z6220,Z2321,Z2321⟩,⟨(R (R Z3259 u123 123) u128 128),Z6972,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3542,Z7229,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),Z4628,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1773,(R (R (R Z5665 u48 48) u106 106) u112 112),Z1773,Z1773⟩,⟨(R Z2660 u123 123),Z6434,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z335 4),Z3749,Z7461,(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),Z5001,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1973,Z5854,Z1973,Z1973⟩,⟨(R u53 Z2818 53),Z6592,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4098,Z7751,(R u4 Z554 4)⟩,⟨Z1433,(R Z5238 u87 87),Z1433,Z1433⟩,⟨Z2189,Z6084,Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z6878,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z729,Z4398,Z729,Z729⟩,⟨Z1595,Z5515,Z1595,Z1595⟩,⟨(R u78 Z2383 78),(R Z6272 u77 77),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3337,Z7002,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3591,Z7283,(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),(R (R Z4668 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),Z5730,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2697 120),Z6478,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u68 Z373 68),Z3799,Z7525,(R u68 Z373 68)⟩,⟨Z1317,Z5046,Z1317,Z1317⟩,⟨Z2008,Z5974,Z2008,Z2008⟩,⟨(R u120 Z2901 120),Z6636,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4160 u86 86),Z7800,(R u68 Z590 68)⟩,⟨Z1475,(R (R (R Z5297 u48 48) u87 87) u112 112),Z1475,Z1475⟩,⟨Z2226,Z6134,Z2226,Z2226⟩,⟨(R (R Z3100 u123 123) u128 128),Z6910,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z756,Z4448,Z756,Z756⟩,⟨(R u64 Z1621 64),(R (R Z5569 u48 48) u112 112),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2438,Z6310,Z2438,Z2438⟩,⟨Z3385,Z7045,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,Z7155,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4512,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1658 u128 128),Z5605,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6361,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3675,(R Z7353 u77 77),(R u65 Z207 65)⟩,⟨Z1102,(R Z4913 u86 86),Z1102,Z1102⟩,⟨(R u117 Z1909 117),(R Z5788 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2738 117),Z6526,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3866,Z7648,(R Z462 u14 14)⟩,⟨(R u91 Z1375 91),(R (R Z5128 u86 86) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6018,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z2934 121),Z6692,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),(R (R (R Z4228 u48 48) u87 87) u112 112),(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨Z1530,(R (R Z5366 u48 48) u112 112),Z1530,Z1530⟩,⟨(R (R Z2292 u100 100) u106 106),Z6190,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3204,Z6938,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z7191,Z35⟩,⟨(R Z916 u86 86),(R Z4578 u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1734,(R (R Z5633 u48 48) u112 112),Z1734,Z1734⟩,⟨Z2607,Z6404,Z2607,Z2607⟩⟩,⟨⟨Z302,Z3722,Z7424,Z302⟩,⟨(R Z1207 u56 56),(R (R Z4972 u48 48) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z1951,Z5823,Z1951,Z1951⟩,⟨(R u53 Z2760 53),Z6554,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z523,Z3887,Z7712,Z523⟩,⟨(R Z1418 u27 27),(R Z5185 u86 86),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u121 Z2128 121),Z6061,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2954 57),Z6787,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z715,(R (R Z4286 u48 48) u112 112),Z715,Z715⟩,⟨Z1567,Z5403,Z1567,Z1567⟩,⟨Z2342,(R Z6234 u77 77),Z2342,Z2342⟩,⟨(R u64 Z3268 64),Z6977,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3548,Z7251,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4649 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1788,(R (R Z5688 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2666,Z6450,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z345 4),Z3775,Z7468,(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5014 u48 48) u106 106) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1977,Z5862,Z1977,Z1977⟩,⟨(R u53 Z2822 53),Z6606,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4122 u86 86) u87 87),Z7761,(R u4 Z561 4)⟩,⟨Z1439,(R Z5245 u87 87),Z1439,Z1439⟩,⟨Z2198,Z6092,Z2198,Z2198⟩,⟨(R u64 Z3057 64),Z6893,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z738,Z4420,Z738,Z738⟩,⟨Z1609,Z5530,Z1609,Z1609⟩,⟨Z2401,(R Z6278 u77 77),Z2401,Z2401⟩,⟨Z3352,Z7010,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3596,(R Z7295 u77 77),(R u68 Z162 68)⟩,⟨(R u53 Z1030 53),(R (R Z4672 u48 48) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1833 4),(R (R Z5736 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2707,Z6486,Z2707,Z2707⟩⟩,⟨⟨Z384,Z3805,Z7531,Z384⟩,⟨Z1326,(R (R Z5072 u86 86) u87 87),Z1326,Z1326⟩,⟨Z2016,Z5986,Z2016,Z2016⟩,⟨(R u120 Z2908 120),Z6644,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z618,(R (R (R Z4164 u48 48) u86 86) u112 112),Z7824,Z618⟩,⟨(R Z1497 u77 77),(R Z5312 u87 87),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R Z2236 u123 123),Z6144,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3105,Z6915,Z3105,Z3105⟩⟩,⟨⟨(R Z779 u14 14),Z4464,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u64 Z1625 64),Z5575,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2442,Z6318,Z2442,Z2442⟩,⟨Z3412,(R Z7064 u77 77),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R Z7173 u77 77),(R u65 Z23 65)⟩,⟨Z869,(R (R Z4528 u48 48) u112 112),Z869,Z869⟩,⟨(R u65 Z1692 65),(R Z5611 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6370,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z225 u77 77),Z3689,(R Z7366 u77 77),(R Z225 u77 77)⟩,⟨Z1137,(R Z4923 u87 87),Z1137,Z1137⟩,⟨(R u117 Z1917 117),(R (R Z5797 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2742 117),Z6537,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3875,Z7662,(R u78 Z478 78)⟩,⟨(R u91 Z1384 91),(R Z5147 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u120 Z2066 120),Z6034,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2942 121),Z6716,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 (R Z703 u77 77) 78),(R Z4248 u87 87),(R u78 (R Z703 u77 77) 78),(R u78 (R Z703 u77 77) 78)⟩,⟨(R u78 Z1538 78),(R (R (R Z5375 u48 48) u106 106) u112 112),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2299,Z6200,Z2299,Z2299⟩,⟨(R Z3208 u128 128),Z6942,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3527,Z7195,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z941 u27 27),(R (R Z4593 u48 48) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1744,Z5638,Z1744,Z1744⟩,⟨Z2613,Z6410,Z2613,Z2613⟩⟩,⟨⟨Z316,Z3729,Z7440,Z316⟩,⟨(R (R Z1229 u86 86) u87 87),(R Z4981 u106 106),(R (R Z1229 u86 86) u87 87),(R (R Z1229 u86 86) u87 87)⟩,⟨Z1963,(R (R Z5841 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6562,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u91 Z531 91),Z3954,Z7733,(R u91 Z531 91)⟩,⟨(R u91 Z1423 91),(R Z5194 u87 87),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2149,Z6070,Z2149,Z2149⟩,⟨(R u121 Z2974 121),Z6803,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z719,Z4312,Z719,Z719⟩,⟨(R u91 Z1580 91),Z5410,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2347 u77 77),(R Z6246 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u64 (R (R Z3290 u48 48) u56 56) 64),Z6986,(R u64 (R (R Z3290 u48 48) u56 56) 64),(R u64 (R (R Z3290 u48 48) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3568,Z7259,(R u4 Z149 4)⟩,⟨(R u68 Z999 68),(R (R Z4656 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1802,Z5696,Z1802,Z1802⟩,⟨Z2681,Z6456,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z352 4),Z3783,Z7480,(R u4 Z352 4)⟩,⟨Z1300,Z5027,Z1300,Z1300⟩,⟨Z1984,Z5914,Z1984,Z1984⟩,⟨(R u117 Z2843 117),Z6612,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4136 u86 86),Z7773,(R u68 Z574 68)⟩,⟨Z1461,(R Z5262 u87 87),Z1461,Z1461⟩,⟨Z2212,Z6112,Z2212,Z2212⟩,⟨(R u64 Z3071 64),Z6898,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z748,(R Z4432 u106 106),Z748,Z748⟩,⟨(R u64 Z1613 64),(R Z5542 u106 106),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2415,Z6294,Z2415,Z2415⟩,⟨Z3359,Z7017,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3632,(R Z7299 u77 77),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),Z4688,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1838 4),Z5742,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),Z6500,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3823,Z7561,(R u1 Z395 1)⟩,⟨Z1331,(R Z5082 u86 86),Z1331,Z1331⟩,⟨Z2023,Z5994,Z2023,Z2023⟩,⟨(R u57 Z2916 57),Z6658,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z622 u14 14),(R Z4182 u86 86),Z7843,(R Z622 u14 14)⟩,⟨Z1501,Z5334,Z1501,Z1501⟩,⟨(R Z2241 u123 123),Z6154,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6922 u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z783 u48 48),(R Z4476 u106 106),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1637,Z5586,Z1637,Z1637⟩,⟨Z2446,Z6328,Z2446,Z2446⟩,⟨Z3418,Z7078,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3477,(R Z7179 u77 77),(R u65 Z27 65)⟩,⟨Z887,(R Z4558 u106 106),Z887,Z887⟩,⟨(R u65 Z1703 65),(R Z5616 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z6378,Z2582,Z2582⟩⟩,⟨⟨(R Z250 u14 14),Z3694,(R Z7388 u77 77),(R Z250 u14 14)⟩,⟨Z1153,(R (R (R Z4930 u48 48) u87 87) u112 112),Z1153,Z1153⟩,⟨Z1933,Z5802,Z1933,Z1933⟩,⟨(R u117 Z2747 117),Z6544,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z506,Z3879,Z7675,Z506⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R (R Z5165 u48 48) u86 86) u112 112),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u57 Z2086 57),Z6042,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,Z6724,Z2946,Z2946⟩⟩,⟨⟨Z707,Z4262,Z707,Z707⟩,⟨(R Z1548 u86 86),Z5384,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2316,Z6212,Z2316,Z2316⟩,⟨Z3231,Z6953,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3534,Z7200,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z966 u87 87),Z4616,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1763 u106 106),Z5646,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2635,Z6422,Z2635,Z2635⟩⟩,⟨⟨(R Z330 u87 87),Z3737,Z7450,(R Z330 u87 87)⟩,⟨(R u57 Z1254 57),Z4990,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1968,(R (R Z5846 u48 48) u112 112),Z1968,Z1968⟩,⟨(R u117 Z2785 117),Z6580,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z541,Z4080,Z7739,Z541⟩,⟨(R u91 Z1427 91),(R (R (R Z5228 u48 48) u87 87) u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2159,Z6078,Z2159,Z2159⟩,⟨(R u121 Z2981 121),Z6845,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z723,(R Z4382 u106 106),Z723,Z723⟩,⟨(R u91 Z1586 91),(R Z5511 u106 106),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2356,(R Z6260 u77 77),Z2356,Z2356⟩,⟨Z3323,Z6995,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3585,Z7268,(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),(R (R Z4664 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1815 u100 100),(R (R (R Z5710 u48 48) u106 106) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2692 u56 56),Z6466,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z366 68),Z3789,Z7502,(R u68 Z366 68)⟩,⟨Z1310,(R (R Z5039 u48 48) u112 112),Z1310,Z1310⟩,⟨Z2001,Z5962,Z2001,Z2001⟩,⟨(R u120 Z2892 120),Z6620,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4143 u86 86),Z7788,(R u68 Z583 68)⟩,⟨Z1471,(R (R (R Z5292 u48 48) u87 87) u112 112),Z1471,Z1471⟩,⟨Z2219,Z6126,Z2219,Z2219⟩,⟨Z3093,Z6906,Z3093,Z3093⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z4442 u48 48) u112 112),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1617,(R (R Z5559 u48 48) u112 112),Z1617,Z1617⟩,⟨Z2419,Z6304,Z2419,Z2419⟩,⟨Z3376,Z7031,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z175,Z3641,(R Z7303 u77 77),Z175⟩,⟨Z1088,Z4706,Z1088,Z1088⟩,⟨(R u53 Z1879 53),(R (R (R Z5761 u48 48) u106 106) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),Z6508,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3837,Z7602,(R u65 Z422 65)⟩,⟨Z1337,(R Z5109 u86 86),Z1337,Z1337⟩,⟨Z2027,Z6002,Z2027,Z2027⟩,⟨(R u57 Z2922 57),Z6673,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4200 u87 87),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1507,(R Z5342 u106 106),Z1507,Z1507⟩,⟨(R Z2264 u48 48),(R Z6170 u77 77),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6926 u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z787 78),(R (R Z4488 u48 48) u112 112),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1644,Z5595,Z1644,Z1644⟩,⟨(R Z2450 u112 112),Z6334,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3425,Z7108,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3443,Z7142,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4509,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1655 u128 128),Z5600,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6350,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3649,(R Z7340 u77 77),(R u1 Z186 1)⟩,⟨Z1099,Z4732,Z1099,Z1099⟩,⟨(R u117 Z1903 117),(R (R (R Z5772 u48 48) u106 106) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),Z6520,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z450,Z3859,Z7645,Z450⟩,⟨(R u91 Z1370 91),(R Z5121 u86 86),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2034,Z6010,Z2034,Z2034⟩,⟨(R u121 Z2931 121),Z6682,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4214 u87 87) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1518,Z5351,Z1518,Z1518⟩,⟨Z2278,Z6180,Z2278,Z2278⟩,⟨(R u64 Z3174 64),Z6935,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R Z7185 u77 77),(R u65 Z32 65)⟩,⟨(R Z913 u86 86),(R (R (R Z4564 u48 48) u106 106) u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1724,Z5630,Z1724,Z1724⟩,⟨Z2601,Z6392,Z2601,Z2601⟩⟩,⟨⟨(R Z277 u86 86),Z3713,Z7408,(R Z277 u86 86)⟩,⟨Z1185,Z4946,Z1185,Z1185⟩,⟨Z1945,(R (R Z5820 u48 48) u112 112),Z1945,Z1945⟩,⟨Z2753,Z6550,Z2753,Z2753⟩⟩,⟨⟨(R Z519 u27 27),Z3884,Z7694,(R Z519 u27 27)⟩,⟨Z1409,(R (R (R Z5176 u48 48) u86 86) u112 112),Z1409,Z1409⟩,⟨(R u121 Z2123 121),Z6054,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),Z6757,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z712,(R Z4276 u106 106),Z712,Z712⟩,⟨Z1561,(R (R Z5400 u48 48) u112 112),Z1561,Z1561⟩,⟨Z2322,Z6222,Z2322,Z2322⟩,⟨(R (R Z3260 u123 123) u128 128),Z6973,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3543,Z7235,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),Z4632,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1776,(R (R Z5673 u48 48) u112 112),Z1776,Z1776⟩,⟨(R Z2661 u123 123),Z6438,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u4 Z339 4),Z3756,Z7462,(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5005 u48 48) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z1974,Z5855,Z1974,Z1974⟩,⟨(R u53 Z2819 53),Z6594,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4116,Z7756,(R u4 Z555 4)⟩,⟨Z1435,(R (R (R Z5240 u48 48) u87 87) u112 112),Z1435,Z1435⟩,⟨Z2194,Z6086,Z2194,Z2194⟩,⟨(R u57 Z3011 57),Z6884,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z731,Z4400,Z731,Z731⟩,⟨(R u91 Z1598 91),Z5519,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u78 Z2384 78),(R Z6273 u77 77),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3339,Z7003,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3593,Z7284,(R u68 Z159 68)⟩,⟨(R u68 Z1016 68),(R (R Z4669 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),(R (R Z5732 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2699 120),Z6480,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3800,Z7527,(R u68 Z377 68)⟩,⟨Z1319,Z5049,Z1319,Z1319⟩,⟨Z2010,Z5978,Z2010,Z2010⟩,⟨(R u120 Z2904 120),Z6638,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4161 u48 48) u86 86) u112 112),Z7804,(R u68 Z592 68)⟩,⟨Z1484,(R Z5298 u87 87),Z1484,Z1484⟩,⟨Z2228,Z6138,Z2228,Z2228⟩,⟨(R (R Z3101 u123 123) u128 128),Z6911,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R Z757 u77 77),Z4452,(R Z757 u77 77),(R Z757 u77 77)⟩,⟨(R u64 Z1622 64),(R (R Z5570 u48 48) u112 112),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2439,Z6312,Z2439,Z2439⟩,⟨Z3386,Z7049,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z7158,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z4516 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5606,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6362,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3677,(R Z7356 u77 77),(R u65 Z208 65)⟩,⟨Z1132,(R (R (R Z4914 u48 48) u86 86) u112 112),Z1132,Z1132⟩,⟨(R u117 Z1911 117),(R (R Z5789 u48 48) u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2739 117),Z6533,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z464,Z3868,Z7649,Z464⟩,⟨(R u91 Z1378 91),(R (R (R Z5131 u48 48) u86 86) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6020,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z2939 121),Z6694,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 (R Z700 u77 77) 78),(R Z4230 u87 87),(R u78 (R Z700 u77 77) 78),(R u78 (R Z700 u77 77) 78)⟩,⟨(R u78 Z1532 78),Z5367,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2293 u100 100) u112 112),Z6193,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R Z3205 u128 128),Z6939,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3503,Z7192,(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R Z4584 u106 106),Z917,Z917⟩,⟨Z1735,(R (R Z5635 u48 48) u112 112),Z1735,Z1735⟩,⟨Z2608,Z6406,Z2608,Z2608⟩⟩,⟨⟨Z303,Z3725,Z7431,Z303⟩,⟨(R Z1208 u56 56),Z4977,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z1952,Z5837,Z1952,Z1952⟩,⟨(R u53 Z2761 53),Z6557,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u91 Z525 91),Z3889,Z7715,(R u91 Z525 91)⟩,⟨(R Z1419 u27 27),(R Z5186 u86 86),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R Z2131 u106 106),Z6062,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2955 57),Z6796,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z716,(R (R Z4287 u48 48) u112 112),Z716,Z716⟩,⟨Z1568,Z5406,Z1568,Z1568⟩,⟨(R Z2344 u77 77),(R Z6236 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u64 Z3271 64),Z6979,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3550,Z7253,(R u4 Z144 4)⟩,⟨(R u4 Z987 4),(R (R Z4650 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1789,(R (R Z5690 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2668,Z6452,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z346 4),Z3778,Z7471,(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R Z5015 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1978,Z5867,Z1978,Z1978⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6608,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4126 u86 86),Z7763,(R u4 Z563 4)⟩,⟨Z1446,(R Z5246 u87 87),Z1446,Z1446⟩,⟨Z2199,Z6094,Z2199,Z2199⟩,⟨Z3061,Z6895,Z3061,Z3061⟩⟩,⟨⟨Z739,Z4422,Z739,Z739⟩,⟨(R u64 Z1610 64),Z5531,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2412,(R Z6282 u77 77),Z2412,Z2412⟩,⟨Z3353,Z7011,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3613,(R Z7296 u77 77),(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),Z4674,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1834 4),(R (R Z5737 u48 48) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2710 120),Z6493,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z387,Z3806,Z7542,Z387⟩,⟨Z1328,(R Z5074 u86 86),Z1328,Z1328⟩,⟨Z2020,Z5988,Z2020,Z2020⟩,⟨(R (R u120 Z2909 120) u128 128),Z6646,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨Z619,(R Z4166 u86 86),Z7827,Z619⟩,⟨(R Z1498 u77 77),Z5327,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2238 u123 123),Z6146,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6917 u77 77),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4466,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u64 Z1626 64),Z5576,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2443,Z6322,Z2443,Z2443⟩,⟨Z3413,(R Z7065 u77 77),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3471,(R Z7176 u77 77),(R u65 Z24 65)⟩,⟨Z877,Z4530,Z877,Z877⟩,⟨(R u65 Z1694 65),(R Z5612 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6372,Z2560,Z2560⟩⟩,⟨⟨Z228,Z3690,(R Z7367 u77 77),Z228⟩,⟨Z1139,(R Z4924 u87 87),Z1139,Z1139⟩,⟨Z1924,(R (R Z5799 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u117 Z2743 117),Z6538,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3876,Z7663,(R Z490 u106 106)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5148 u86 86) u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u120 Z2072 120),Z6036,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2943 121),Z6719,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4250 u87 87),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1539,(R Z5376 u106 106),Z1539,Z1539⟩,⟨Z2304,Z6202,Z2304,Z2304⟩,⟨Z3209,Z6943,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3528,Z7196,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z942 u27 27),(R (R Z4596 u48 48) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5641,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2622,Z6412,Z2622,Z2622⟩⟩,⟨⟨Z322,Z3732,Z7441,Z322⟩,⟨Z1235,Z4983,Z1235,Z1235⟩,⟨Z1964,(R (R Z5842 u48 48) u112 112),Z1964,Z1964⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6564,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z532,(R Z4056 u87 87),Z7736,Z532⟩,⟨(R u91 Z1424 91),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2151,Z6072,Z2151,Z2151⟩,⟨(R u121 Z2976 121),Z6819,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z720,Z4372,Z720,Z720⟩,⟨Z1582,Z5411,Z1582,Z1582⟩,⟨Z2348,(R Z6253 u77 77),Z2348,Z2348⟩,⟨Z3317,Z6987,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3570,Z7262,(R u4 Z150 4)⟩,⟨(R u68 Z1002 68),(R (R Z4661 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1808,Z5701,Z1808,Z1808⟩,⟨(R Z2689 u56 56),Z6460,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u4 Z353 4),Z3784,Z7481,(R u4 Z353 4)⟩,⟨Z1302,(R (R Z5029 u48 48) u112 112),Z1302,Z1302⟩,⟨Z1985,Z5954,Z1985,Z1985⟩,⟨(R u117 Z2844 117),Z6614,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4138 u86 86),Z7779,(R u68 Z577 68)⟩,⟨Z1464,(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112),Z1464,Z1464⟩,⟨Z2215,Z6114,Z2215,Z2215⟩,⟨Z3072,(R Z6901 u77 77),Z3072,Z3072⟩⟩,⟨⟨Z749,Z4436,Z749,Z749⟩,⟨Z1614,(R (R (R Z5544 u48 48) u106 106) u112 112),Z1614,Z1614⟩,⟨Z2416,Z6296,Z2416,Z2416⟩,⟨Z3372,Z7019,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3633,(R Z7300 u77 77),(R u68 Z169 68)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4690,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z1871,Z5752,Z1871,Z1871⟩,⟨(R u53 Z2723 53),Z6502,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3830,Z7568,(R u1 Z398 1)⟩,⟨Z1334,(R Z5087 u86 86),Z1334,Z1334⟩,⟨Z2024,Z5996,Z2024,Z2024⟩,⟨(R u57 Z2917 57),Z6660,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4184 u86 86),Z7849,(R Z623 u14 14)⟩,⟨Z1502,Z5338,Z1502,Z1502⟩,⟨Z2242,Z6158,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6923 u77 77),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z4485 u48 48) u112 112),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1638,Z5587,Z1638,Z1638⟩,⟨Z2447,Z6329,Z2447,Z2447⟩,⟨Z3420,Z7079,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3481,(R Z7180 u77 77),(R u65 Z28 65)⟩,⟨Z888,(R Z4560 u106 106),Z888,Z888⟩,⟨Z1706,Z5617,Z1706,Z1706⟩,⟨Z2585,Z6380,Z2585,Z2585⟩⟩,⟨⟨(R Z253 u14 14),Z3696,(R Z7389 u77 77),(R Z253 u14 14)⟩,⟨Z1155,(R Z4935 u87 87),Z1155,Z1155⟩,⟨Z1935,Z5809,Z1935,Z1935⟩,⟨(R u117 Z2748 117),Z6545,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z514 u27 27),Z3880,Z7682,(R Z514 u27 27)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5171 u86 86),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u57 Z2089 57),Z6044,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z6725,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z708,Z4264,Z708,Z708⟩,⟨Z1553,(R (R Z5390 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2318,Z6214,Z2318,Z2318⟩,⟨Z3237,Z6954,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3538,Z7212,(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,Z4620,Z970,Z970⟩,⟨(R (R Z1764 u100 100) u106 106),Z5652,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2639,Z6426,Z2639,Z2639⟩⟩,⟨⟨(R Z332 u87 87),Z3738,Z7453,(R Z332 u87 87)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4991,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1969,(R (R Z5850 u48 48) u112 112),Z1969,Z1969⟩,⟨(R u117 Z2787 117),Z6581,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z546,(R Z4084 u106 106),Z7744,Z546⟩,⟨(R u91 Z1429 91),(R Z5233 u87 87),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2160,Z6080,Z2160,Z2160⟩,⟨(R u57 Z3000 57),Z6852,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z724,(R (R Z4393 u48 48) u112 112),Z724,Z724⟩,⟨Z1589,Z5512,Z1589,Z1589⟩,⟨Z2365,(R Z6262 u77 77),Z2365,Z2365⟩,⟨Z3325,Z6996,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3586,Z7269,(R u4 Z155 4)⟩,⟨(R u68 Z1010 68),(R (R Z4665 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1816 u100 100),(R (R Z5718 u48 48) u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 Z2693 120),Z6468,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z367 68),Z3793,Z7509,(R u68 Z367 68)⟩,⟨Z1311,(R (R Z5040 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2003,(R Z5966 u77 77),Z2003,Z2003⟩,⟨(R u120 Z2895 120),Z6622,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4144 u86 86),Z7791,(R u68 Z586 68)⟩,⟨Z1472,(R (R (R Z5293 u48 48) u87 87) u112 112),Z1472,Z1472⟩,⟨Z2220,Z6129,Z2220,Z2220⟩,⟨Z3094,Z6907,Z3094,Z3094⟩⟩,⟨⟨(R Z753 u77 77),(R (R Z4443 u48 48) u112 112),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨Z1618,Z5564,Z1618,Z1618⟩,⟨Z2420,Z6306,Z2420,Z2420⟩,⟨Z3380,Z7034,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3642,(R Z7304 u77 77),(R u1 Z176 1)⟩,⟨Z1090,Z4708,Z1090,Z1090⟩,⟨(R u53 Z1885 53),(R Z5762 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2728 53),Z6510,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3839,Z7608,(R u65 Z427 65)⟩,⟨Z1338,(R Z5113 u86 86),Z1338,Z1338⟩,⟨Z2028,Z6004,Z2028,Z2028⟩,⟨(R u57 Z2926 57),Z6674,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4204 u87 87),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1509,Z5344,Z1509,Z1509⟩,⟨(R Z2265 u48 48),(R Z6172 u77 77),(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3158,(R Z6927 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z796 78),Z4490,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1646,Z5596,Z1646,Z1646⟩,⟨(R Z2451 u112 112),Z6336,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3427,Z7118,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40651 ok40651)
