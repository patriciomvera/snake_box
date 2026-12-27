import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s17605 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 125358956118106) (lf 155659) (lf 155659)) (node (lf 1450033) (lf 7969849215037097885734) (lf 1450033) (lf 1450033)) (lf 12691760790363645214744) (lf 3326229)) (node (node (lf 11879456909) (lf 82470016352278) (lf 11879456909) (lf 11879456909)) (lf 105565532881048) (lf 1859779) (lf 3473749)) (node (node (lf 14698111123) (lf 1022421581366280248) (lf 14698111123) (lf 14698111123)) (lf 5704851525) (lf 16175177957) (lf 125358553464916)) (node (node (lf 7046832169) (lf 7010591491709087449108) (lf 7046832169) (lf 7046832169)) (lf 925777) (lf 1135041811574325428) (lf 9298239972726016966702))) (node (node (node (lf 1188989886728962064) (lf 1022408384273760268) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 132504104607913) (lf 8191327250706466537534) (lf 132504104607913) (lf 132504104607913)) (lf 9224362949183415074970) (lf 3260709)) (node (node (lf 14161207443) (lf 1022408385615937568) (lf 14161207443) (lf 14161207443)) (lf 33539064504365) (lf 108203214782563847118798886) (lf 3424615)) (node (node (lf 87971266199692) (lf 124809065988156) (lf 87971266199692) (lf 87971266199692)) (lf 126458200121538) (lf 17114718439) (lf 1884262)) (node (node (lf 11611234467) (lf 8117315072439892623382) (lf 11611234467) (lf 11611234467)) (lf 14698569923) (lf 8389500989) (lf 9298185932829023305780))) (node (node (node (lf 11476885643) (lf 1022408384407977998) (lf 11476885643) (lf 11476885643)) (lf 33538930286613) (lf 6376087639) (lf 3473717)) (node (node (lf 954862087250813074) (lf 90166597746724) (lf 954862087250813074) (lf 954862087250813074)) (lf 140200551866543) (lf 132506789404901) (lf 3252619)) (node (node (lf 1351717) (lf 1022439174357893188) (lf 1351717) (lf 1351717)) (lf 14698537163) (lf 132506789224625) (lf 9297969755648862617644)) (node (node (lf 97318390292645) (lf 7969741125347505913888) (lf 97318390292645) (lf 97318390292645)) (lf 121510330671253) (lf 9408965512754617893054) (lf 138550948364346))) (node (node (node (lf 1187857) (lf 1022413882368851988) (lf 1187857) (lf 1187857)) (lf 1098979476296204436) (lf 6376005665) (lf 3350935)) (node (node (lf 5972959257) (lf 1022431475763118118) (lf 5972959257) (lf 5972959257)) (lf 106115691389089) (lf 1941675) (lf 98967723868206)) (node (node (lf 6912598055) (lf 6789068429939049660430) (lf 6912598055) (lf 6912598055)) (lf 114912858300615) (lf 1859763) (lf 117659287601196)) (node (node (lf 34637770711055) (lf 8191291205416773091360) (lf 34637770711055) (lf 34637770711055)) (lf 122610110881991) (lf 3260681) (lf 8043744303011894837332)))) (node (node (node (node (lf 1204363) (lf 139653278580836) (lf 1204363) (lf 1204363)) (node (lf 91882494582086001678942224) (lf 8117540261217354580006) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119311374647448) (lf 3277079)) (node (node (lf 14027202705) (lf 1022431474689376278) (lf 14027202705) (lf 14027202705)) (lf 34638710399003) (lf 107598678076773038304280644) (lf 3211609)) (node (node (lf 120409073868939) (lf 1022438074040942648) (lf 120409073868939) (lf 120409073868939)) (lf 15302435010) (lf 15906676909) (lf 119861129461846)) (node (node (lf 12416524455) (lf 855765297222090772) (lf 12416524455) (lf 12416524455)) (lf 131955422773392) (lf 974935) (lf 7084387492795500675124))) (node (node (node (lf 11275534480) (lf 124803965485068) (lf 11275534480) (lf 11275534480)) (lf 8855301943827363070096) (lf 761947) (lf 3326247)) (node (node (lf 1220629) (lf 124805307662368) (lf 1220629) (lf 1220629)) (lf 68723839311925) (lf 9076870068535266394310) (lf 3211625)) (node (node (lf 1318945) (lf 127550328954940) (lf 1318945) (lf 1318945)) (lf 7047028807) (lf 7584211049) (lf 138554572243056)) (node (node (lf 12550791339) (lf 8117396137233185439766) (lf 12550791339) (lf 12550791339)) (lf 48933972369429) (lf 139105000128748) (lf 9372026952319524274228))) (node (node (node (lf 3020038157) (lf 124804099702798) (lf 3020038157) (lf 3020038157)) (lf 93091568025196665124454420) (lf 140202699612375) (lf 3522871)) (node (node (lf 117657945956498) (lf 1022425978070679588) (lf 117657945956498) (lf 117657945956498)) (lf 4362592305) (lf 1080992019110461608) (lf 3375485)) (node (node (lf 10773348927599102173218) (lf 1044959921408114758) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 5033730061) (lf 1085498367650955440) (lf 9297996777246626889772)) (node (node (lf 130304007577765) (lf 7010591498306157215776) (lf 130304007577765) (lf 130304007577765)) (lf 9002984002601856041108) (lf 1024113) (lf 8855392024062220468288))) (node (node (node (lf 5435957263) (lf 1022424877485293588) (lf 5435957263) (lf 5435957263)) (lf 7986421799) (lf 761937) (lf 3260741)) (node (node (lf 14563877015) (lf 1044959919260631078) (lf 14563877015) (lf 14563877015)) (lf 106115624272032) (lf 1958059) (lf 139649654702126)) (node (node (lf 126455112851618) (lf 6789077440436839301140) (lf 126455112851618) (lf 126455112851618)) (lf 131405666967751) (lf 8389566565) (lf 126455380754476)) (node (node (lf 97318524510375) (lf 8191345248612301635616) (lf 97318524510375) (lf 97318524510375)) (lf 119311441649815) (lf 3195149) (lf 8412697198885266473044)))) (node (node (node (node (lf 1597587) (lf 139654889193596) (lf 1597587) (lf 1597587)) (node (lf 132503030849709) (lf 7674701319752812838968) (lf 132503030849709) (lf 132503030849709)) (lf 104576584825608357357961290) (lf 3244315)) (node (node (lf 1812111379) (lf 1022413882771505178) (lf 1812111379) (lf 1812111379)) (lf 1126004372998078634) (lf 128108474179749) (lf 3473755)) (node (node (lf 14832378011) (lf 138001460478012) (lf 14832378011) (lf 14832378011)) (lf 56630687948871) (lf 7584210991) (lf 125358956118106)) (node (node (lf 15637749925) (lf 6789122477532624715798) (lf 15637749925) (lf 15637749925)) (lf 6107619411) (lf 1024123) (lf 8412580087702768582708))) (node (node (node (lf 1812062219) (lf 1022435872064864268) (lf 1812062219) (lf 1812062219)) (lf 12550840499) (lf 761941) (lf 3440943)) (node (node (lf 10268876947) (lf 1022431475360464928) (lf 10268876947) (lf 10268876947)) (lf 1564735) (lf 9076870067985174806694) (lf 3457387)) (node (node (lf 105563922038928) (lf 1022435875420307518) (lf 105563922038928) (lf 105563922038928)) (lf 5973352521) (lf 62129454063665) (lf 139654889193596)) (node (node (lf 1417261) (lf 8117423158830949711894) (lf 1417261) (lf 1417261)) (lf 64327403610133) (lf 2089087) (lf 9298023806540972556346))) (node (node (node (lf 94567664820362) (lf 1022435872199081998) (lf 94567664820362) (lf 94567664820362)) (lf 101716973625493) (lf 139652943790294) (lf 3309881)) (node (node (lf 1677910037) (lf 1022439172210409508) (lf 1677910037) (lf 1677910037)) (lf 35738221944865) (lf 909411) (lf 3539325)) (node (node (lf 810742502202319010) (lf 1044959922079203408) (lf 810742502202319010) (lf 810742502202319010)) (lf 6241689613) (lf 2007267) (lf 105564659515436)) (node (node (lf 1062946280693907620) (lf 972865486348320800) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 52232775720983) (lf 3195139) (lf 125357211287616))) (node (node (node (lf 3288604689) (lf 1022438071625023508) (lf 3288604689) (lf 3288604689)) (lf 1515577) (lf 729121) (lf 3211591)) (node (node (lf 12416458905) (lf 1022425978875985968) (lf 12416458905) (lf 12416458905)) (lf 4765294659) (lf 9224444023323630321834) (lf 138550545711156)) (node (node (lf 2751782949) (lf 6789095454835348815892) (lf 2751782949) (lf 2751782949)) (lf 122609439694991) (lf 7852564533) (lf 9372080991117006307372)) (node (node (lf 105015240155279) (lf 972867685371576356) (lf 105015240155279) (lf 105015240155279)) (lf 135804116066455) (lf 3162383) (lf 9298185950421209350228)))) (node (node (node (node (lf 335889) (lf 1022399588180606988) (lf 335889) (lf 335889)) (node (lf 132503030833321) (lf 972881979022753852) (lf 132503030833321) (lf 132503030833321)) (lf 122610379350171) (lf 3277089)) (node (node (lf 12013707411) (lf 1022431474957811738) (lf 12013707411) (lf 12013707411)) (lf 9224227823600260169882) (lf 9003074085041039229092) (lf 3514795)) (node (node (lf 10805747853) (lf 124807857881148) (lf 10805747853) (lf 10805747853)) (lf 12027736550504854519879) (lf 16175194343) (lf 126459138850916)) (node (node (lf 3154485291) (lf 738672806287671318) (lf 3154485291) (lf 3154485291)) (lf 14295916691) (lf 2089211) (lf 116560312827956))) (node (node (node (lf 13624254603) (lf 1022398488803180558) (lf 13624254603) (lf 13624254603)) (lf 12550824083) (lf 16980353243) (lf 3244337)) (node (node (lf 12147957909) (lf 1044959918857977888) (lf 12147957909) (lf 12147957909)) (lf 8523341871) (lf 108807456308923179341512744) (lf 3391859)) (node (node (lf 12013838499) (lf 1022425980218163268) (lf 12013838499) (lf 12013838499)) (lf 647243) (lf 132507191877809) (lf 6862999537914772619308)) (node (node (lf 33538124849165) (lf 855768595756974106) (lf 33538124849165) (lf 33538124849165)) (lf 121510599237781) (lf 1148555360443678942) (lf 119859250413626))) (node (node (node (lf 95667176464522) (lf 1022399588717477908) (lf 95667176464522) (lf 95667176464522)) (lf 1098979476296319140) (lf 6376071249) (lf 3473723)) (node (node (lf 2214797333) (lf 124805710315558) (lf 2214797333) (lf 2214797333)) (lf 4362543153) (lf 109412288176133264657432618) (lf 131952938975276)) (node (node (lf 1026919682631073957) (lf 1022439175968505948) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 52232238784583) (lf 2023635) (lf 7896161321232462676012)) (node (node (lf 1062946280693858444) (lf 8191210140623480274976) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 103367511432038939215151174) (lf 3547567) (lf 138551351017536))) (node (node (node (lf 10805715087) (lf 1022407285433204758) (lf 10805715087) (lf 10805715087)) (lf 106115288703145) (lf 811075) (lf 3375437)) (node (node (lf 1269787) (lf 1022439173015715888) (lf 1269787) (lf 1269787)) (lf 13624729795) (lf 893029) (lf 138550948364346)) (node (node (lf 3288670245) (lf 6789149498030877360148) (lf 3288670245) (lf 3288670245)) (lf 8781587041621250719886) (lf 16980549813) (lf 116559910174766)) (node (node (lf 8781505959783715651750) (lf 8117396146029278461990) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076770979996205891734) (lf 3178773) (lf 139652204838996))))) (node (node (node (node (node (lf 286739) (lf 139652607492186) (lf 286739) (lf 286739)) (node (lf 26941189365801) (lf 8117423167627042734118) (lf 26941189365801) (lf 26941189365801)) (lf 119311441764505) (lf 3162391)) (node (node (lf 14026940557) (lf 124804636573718) (lf 14026940557) (lf 14026940557)) (lf 101716906541208) (lf 1859747) (lf 3490133)) (node (node (lf 12550627467) (lf 1022424879901212728) (lf 12550627467) (lf 12550627467)) (lf 6778691653) (lf 16980517101) (lf 126458065109076)) (node (node (lf 7046897705) (lf 7674674278363839266836) (lf 7046897705) (lf 7046897705)) (lf 132505178595473) (lf 2023543) (lf 9372026949020989390894))) (node (node (node (lf 1253521) (lf 1022413881831981068) (lf 1253521) (lf 1253521)) (node (lf 132504104607889) (lf 8117540284307098763344) (lf 132504104607889) (lf 132504104607889)) (lf 9224371956382669815962) (lf 3309861)) (node (node (lf 12013756563) (lf 1022413883174158368) (lf 12013756563) (lf 12013756563)) (lf 68723570860085) (lf 108203214782563297027211302) (lf 3457383)) (node (node (lf 120957017735316) (lf 120952923586620) (lf 120957017735316) (lf 120957017735316)) (lf 4899528773) (lf 17114718415) (lf 138553901154406)) (node (node (lf 12550774955) (lf 828744798835245078) (lf 12550774955) (lf 12550774955)) (lf 14698569875) (lf 8389369917) (lf 126455917625396))) (node (node (node (lf 13624369291) (lf 1022413881966198798) (lf 13624369291) (lf 13624369291)) (lf 31339638464533) (lf 6376087631) (lf 3522869)) (node (node (lf 1237015) (lf 124805576097828) (lf 1237015) (lf 1237015)) (lf 105565935583406) (lf 132506789404841) (lf 3449251)) (node (node (lf 55528894341157) (lf 1044959921273897028) (lf 55528894341157) (lf 55528894341157)) (lf 14698504387) (lf 1085498367919587536) (lf 9371756731943835041836)) (node (node (lf 97318390292621) (lf 6789194540624220913696) (lf 97318390292621) (lf 97318390292621)) (lf 9003002018649834406084) (lf 1040509) (lf 139650460008506))) (node (node (node (lf 1140973581) (lf 1022418280415428628) (lf 1140973581) (lf 1140973581)) (lf 4228325415) (lf 778273) (lf 3547567)) (node (node (lf 10268893333) (lf 1022435873809694758) (lf 10268893333) (lf 10268893333)) (lf 106115691323553) (lf 1958115) (lf 131953073193006)) (node (node (lf 10847144907794660253730) (lf 855761998687207438) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 122609573945547) (lf 1728691) (lf 119858310889516)) (node (node (lf 91277957943850287122169894) (lf 8117540257918819696672) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 135804653084887) (lf 3293449) (lf 8412679184486756958292)))) (node (node (node (node (lf 1335435) (lf 138553901154406) (lf 1335435) (lf 1335435)) (node (lf 91882494649641645491159056) (lf 828759092486406192) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 14564376728) (lf 3293463)) (node (node (lf 7674638256168252850316) (lf 1022435872735952918) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 94905178124558541550665770) (lf 107598678076773038304280612) (lf 3359067)) (node (node (lf 981886983751221386) (lf 1044959920468590648) (lf 981886983751221386) (lf 981886983751221386)) (lf 15302557893) (lf 16980484269) (lf 1753174)) (node (node (lf 15637749927) (lf 972858889278554132) (lf 15637749927) (lf 15637749927)) (lf 16107839632) (lf 17114783975) (lf 9297996781644673400884))) (node (node (node (lf 1138699) (lf 1022424876948422668) (lf 1138699) (lf 1138699)) (lf 434227) (lf 8389369947) (lf 3440941)) (node (node (lf 1243022086067363858) (lf 1022421579755667488) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 68723839311917) (lf 9076870068535266394278) (lf 3260777)) (node (node (lf 1297071879269580816) (lf 127558583386172) (lf 1297071879269580816) (lf 1297071879269580816)) (lf 5436416069) (lf 7584210993) (lf 139654083887216)) (node (node (lf 12550758563) (lf 855766396733718550) (lf 12550758563) (lf 12550758563)) (lf 51133264076869) (lf 139105000128732) (lf 138550545711156))) (node (node (node (lf 1206988890464952330) (lf 1022424877082640398) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 101716973740197) (lf 140202699612367) (lf 3211577)) (node (node (lf 14362542231) (lf 1022431475628900388) (lf 14362542231) (lf 14362542231)) (lf 35738222010417) (lf 128108541542568) (lf 3391869)) (node (node (lf 99517413499043) (lf 1022435876628267088) (lf 99517413499043) (lf 99517413499043)) (lf 6241787973) (lf 1085497268139327664) (lf 9371783753541599313964)) (node (node (lf 130304007577741) (lf 7674674284960909033504) (lf 130304007577741) (lf 130304007577741)) (lf 9003002017000365523092) (lf 1024065) (lf 116561118134336))) (node (node (node (lf 2214731789) (lf 1022425976996937748) (lf 2214731789) (lf 2214731789)) (lf 4228177943) (lf 761889) (lf 3293509)) (node (node (lf 10805780629) (lf 96763667513392) (lf 10805780629) (lf 10805780629)) (lf 106115624206496) (lf 1859787) (lf 102266661453876)) (node (node (lf 126455515512999) (lf 675621311992741908) (lf 126455515512999) (lf 126455515512999)) (lf 114912858267791) (lf 8389566549) (lf 9298239971626505338924)) (node (node (lf 97318524510351) (lf 747687702123823140) (lf 97318524510351) (lf 97318524510351)) (lf 135804250415255) (lf 3244301) (lf 119860995244116)))) (node (node (node (node (lf 1597603) (lf 16845135932) (lf 1597603) (lf 1597603)) (node (lf 106114751783081) (lf 8117423177522647384120) (lf 106114751783081) (lf 106114751783081)) (lf 104576584825608357357961242) (lf 3178785)) (node (node (lf 1812127763) (lf 84669039607834) (lf 1812127763) (lf 1812127763)) (lf 1126004372998078618) (lf 130307497435301) (lf 3490139)) (node (node (lf 10403094669) (lf 107758783856700) (lf 10403094669) (lf 10403094669)) (lf 12027664488512367419458) (lf 7449927759) (lf 1785946)) (node (node (lf 12416589993) (lf 7010483406417541988374) (lf 12416589993) (lf 12416589993)) (lf 14430150867) (lf 1007707) (lf 9298023803242437673012))) (node (node (node (lf 9597722763) (lf 1022438071088152588) (lf 9597722763) (lf 9597722763)) (lf 12148170915) (lf 8389369941) (lf 3457327)) (node (node (lf 12147925139) (lf 1022435873407041568) (lf 12147925139) (lf 12147925139)) (lf 4362592315) (lf 1908841) (lf 3539307)) (node (node (lf 2617548835) (lf 1022438074443595838) (lf 2617548835) (lf 2617548835)) (lf 7047094345) (lf 7583965233) (lf 6641611587432091074604)) (node (node (lf 33538393350181) (lf 8560145016600784257046) (lf 33538393350181) (lf 33538393350181)) (lf 51132995510293) (lf 8523604031) (lf 8412643141396086767674))) (node (node (node (lf 1215997189231337482) (lf 1022438071222370318) (lf 1215997189231337482) (lf 1215997189231337482)) (lf 134702591025317) (lf 139652943757518) (lf 3359035)) (node (node (lf 2214797335) (lf 1044959919126413348) (lf 2214797335) (lf 2214797335)) (lf 4362575921) (lf 1007727) (lf 3383707)) (node (node (lf 1026915284316102818) (lf 1022438076188426328) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 12249124504285802479684) (lf 2007251) (lf 9298023798844391161900)) (node (node (lf 8707655931444491223180) (lf 990879885126238240) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 48934106488855) (lf 3260675) (lf 126456722931776))) (node (node (node (lf 5436088337) (lf 1022439171136667668) (lf 5436088337) (lf 5436088337)) (lf 4362543157) (lf 663585) (lf 3260743)) (node (node (lf 14563942553) (lf 1022431476434206768) (lf 14563942553) (lf 14563942553)) (lf 5570617411) (lf 1941613) (lf 139650057355316)) (node (node (lf 3288670247) (lf 7674566191972782178324) (lf 3288670247) (lf 3288670247)) (lf 122609439662223) (lf 7852433461) (lf 8855247898978539700270)) (node (node (lf 131403519221903) (lf 828753594928267302) (lf 131403519221903) (lf 131403519221903)) (lf 9076798002144061571270) (lf 3211535) (lf 126458065109076)))) (node (node (node (node (lf 598033) (lf 1022401787203895308) (lf 598033) (lf 598033)) (node (lf 106114751766673) (lf 972891874627551292) (lf 106114751766673) (lf 106114751766673)) (lf 122610245066907) (lf 3178789)) (node (node (lf 14161191059) (lf 1022438072027676698) (lf 14161191059) (lf 14161191059)) (lf 35738222026805) (lf 8707908163813707907236) (lf 3424613)) (node (node (lf 14832378005) (lf 114355853721660) (lf 14832378005) (lf 14832378005)) (lf 12027736550504854511682) (lf 17114734831) (lf 131956697071716)) (node (node (lf 3959791659) (lf 747680005542428694) (lf 3959791659) (lf 3959791659)) (lf 14698602707) (lf 2056411) (lf 9298113875234985246772))) (node (node (node (lf 10403045515) (lf 1022399588314824718) (lf 10403045515) (lf 10403045515)) (lf 1482805) (lf 16980353237) (lf 3260721)) (node (node (lf 14295441557) (lf 1022408385884373028) (lf 14295441557) (lf 14295441557)) (lf 106115691405487) (lf 13282128667113555558440) (lf 3424627)) (node (node (lf 11476983971) (lf 1022431477776384068) (lf 11476983971) (lf 11476983971)) (lf 745547) (lf 132507057856721) (lf 7084360466799689891884)) (node (node (lf 90673421238059478307651620) (lf 7969930273233320935450) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 134704738771141) (lf 1148555360443678910) (lf 125356808634426))) (node (node (node (lf 113259362508938) (lf 1022405086275698708) (lf 113259362508938) (lf 113259362508938)) (lf 1098979476296319124) (lf 778329) (lf 3506491)) (node (node (lf 3825410069) (lf 1022421580158320678) (lf 3825410069) (lf 3825410069)) (lf 4362543137) (lf 1958125) (lf 1409068)) (node (node (lf 1368103) (lf 1044959922884509788) (lf 1368103) (lf 1368103)) (lf 44535523106831) (lf 2023603) (lf 8043735273822407524396)) (node (node (lf 1433647) (lf 7969885240535582031904) (lf 1433647) (lf 1433647)) (lf 122610110882003) (lf 3178761) (lf 139650862661696))) (node (node (node (lf 11879456911) (lf 1022408384944848918) (lf 11879456911) (lf 11879456911)) (lf 106115288703129) (lf 811043) (lf 3457357)) (node (node (lf 1270046982567772170) (lf 1044959919931719728) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 14161600707) (lf 7315693613) (lf 139650460008506)) (node (node (lf 3825541157) (lf 747678906030800916) (lf 3825541157) (lf 3825541157)) (lf 8781650092566125297806) (lf 16443547861) (lf 119858445107246)) (node (node (lf 8781442908838841073806) (lf 855775192826740774) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9076798002144061472918) (lf 3195157) (lf 8486529212276024311894))))) (node (node (node (node (node (lf 548899) (lf 126459138850916) (lf 548899) (lf 548899)) (node (lf 35737416622125) (lf 8560145025396877279270) (lf 35737416622125) (lf 35737416622125)) (lf 14564376788) (lf 3211543)) (node (node (lf 11879587985) (lf 1022424877619511318) (lf 11879587985) (lf 11879587985)) (lf 105565532782744) (lf 59930430971973) (lf 3408215)) (node (node (lf 14698111115) (lf 1022431476971077688) (lf 14698111115) (lf 14698111115)) (lf 11953940565910847266882) (lf 16175177901) (lf 131955623329876)) (node (node (lf 11342766245) (lf 7969822183543728963604) (lf 11342766245) (lf 11342766245)) (lf 16107839694) (lf 7986798679) (lf 138550143057966))) (node (node (node (lf 1384593) (lf 1022418279878557708) (lf 1384593) (lf 1384593)) (node (lf 7084346957107568115856) (lf 8191327260602071187536) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1810525) (lf 3162407)) (node (node (lf 14161240211) (lf 1022418281220735008) (lf 14161240211) (lf 14161240211)) (lf 68723570860077) (lf 135805324288167) (lf 3539303)) (node (node (lf 120957017735308) (lf 124809334456380) (lf 120957017735308) (lf 120957017735308)) (lf 5436416071) (lf 17114718383) (lf 139653412798566)) (node (node (lf 11611234443) (lf 7010591492808599076886) (lf 11611234443) (lf 11611234443)) (lf 8043744303020015894674) (lf 114852565098911132447113276) (lf 131953475846196))) (node (node (node (lf 7453250302387237781643) (lf 1022418280012775438) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 33538661720085) (lf 8523604059) (lf 3424567)) (node (node (lf 1252047977019793426) (lf 1022421580024102948) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 139650796044462) (lf 132506789388457) (lf 3187075)) (node (node (lf 10773132750418941878306) (lf 1022438074980466758) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 14698504331) (lf 1085498367919587504) (lf 7084387488397454164012)) (node (node (lf 95119232770189) (lf 792721499374354464) (lf 95119232770189) (lf 95119232770189)) (lf 8117540287063797563540) (lf 1040497) (lf 9372080998813587701818))) (node (node (node (lf 2214731791) (lf 81370504724500) (lf 2214731791) (lf 2214731791)) (lf 4228325399) (lf 761945) (lf 3178821)) (node (node (lf 10805780631) (lf 1022438072832983078) (lf 10805780631) (lf 10805780631)) (lf 106115288670369) (lf 2056431) (lf 1425454)) (node (node (lf 95668787273890) (lf 6051207677487115059220) (lf 95668787273890) (lf 95668787273890)) (lf 114912858300559) (lf 9224480056518695862450) (lf 9298140892434703007788)) (node (node (lf 91277957943850287122169870) (lf 8191327234213792120864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 122610110881943) (lf 3326217) (lf 9298122900026426048596)))) (node (node (node (node (lf 1597579) (lf 139653412798566) (lf 1597579) (lf 1597579)) (node (lf 91882494649641645356941328) (lf 855785088431390776) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 14564360344) (lf 3326231)) (node (node (lf 1204243) (lf 1022438071759241238) (lf 1204243) (lf 1204243)) (lf 94905178115550791936065562) (lf 107598678076771388835266596) (lf 3391835)) (node (node (lf 10805797013) (lf 104460248924220) (lf 10805797013) (lf 10805797013)) (lf 1630279) (lf 7584211047) (lf 138552827412566)) (node (node (lf 11879653541) (lf 7969930269934786052116) (lf 11879653541) (lf 11879653541)) (lf 5839167571) (lf 17114783959) (lf 9371783757939645825076))) (node (node (node (lf 1006739467) (lf 1022425976460066828) (lf 1006739467) (lf 1006739467)) (lf 3959857203) (lf 6241869909) (lf 3457325)) (node (node (lf 1243039678253408274) (lf 1022424878290599968) (lf 1243039678253408274) (lf 1243039678253408274)) (lf 68723570810925) (lf 8781695141208057757862) (lf 3309929)) (node (node (lf 12953329817) (lf 1022424880303865918) (lf 12953329817) (lf 12953329817)) (lf 5973286981) (lf 7584161873) (lf 2064508)) (node (node (lf 12550758539) (lf 7674701301061115166742) (lf 12550758539) (lf 12550758539)) (lf 51133264076821) (lf 139105000063196) (lf 139650057355316))) (node (node (node (lf 11610988683) (lf 1022425976594284558) (lf 11610988683) (lf 11610988683)) (lf 101716973740181) (lf 140202699579599) (lf 3227961)) (node (node (lf 14362534034) (lf 1022435873675477028) (lf 14362534034) (lf 14362534034)) (lf 35738222010401) (lf 131957033582760) (lf 3416479)) (node (node (lf 125906229436579) (lf 1022438075651555408) (lf 125906229436579) (lf 125906229436579)) (lf 5436383245) (lf 111830139851395718072385586) (lf 8412580083304722071596)) (node (node (lf 130303739076749) (lf 7969822190140798730272) (lf 130303739076749) (lf 130303739076749)) (lf 9003002018649834291348) (lf 925761) (lf 117660629778496))) (node (node (node (lf 3288473613) (lf 1022431474555158548) (lf 3288473613) (lf 3288473613)) (lf 11437512784544570687526) (lf 729169) (lf 3342661)) (node (node (lf 12416393365) (lf 124806381404208) (lf 12416393365) (lf 12416393365)) (lf 869299194036617376) (lf 1859755) (lf 131953475846196)) (node (node (lf 126455515504802) (lf 7010438369321756573716) (lf 126455515504802) (lf 126455515504802)) (lf 122609573945487) (lf 8389566517) (lf 138550008840236)) (node (node (lf 105015240155303) (lf 7010591500505180471332) (lf 105015240155303) (lf 105015240155303)) (lf 118211661586583) (lf 3260685) (lf 9298140914424935563348)))) (node (node (node (node (lf 106663500726410) (lf 1022395190134030348) (lf 106663500726410) (lf 106663500726410)) (node (lf 132504104607919) (lf 7969930289725995352120) (lf 132504104607919) (lf 132504104607919)) (lf 122610379350227) (lf 3211553)) (node (node (lf 10134659219) (lf 124804905009178) (lf 10134659219) (lf 10134659219)) (lf 1126004372998013082) (lf 134705543946405) (lf 3539291)) (node (node (lf 14832328853) (lf 124807723647036) (lf 14832328853) (lf 14832328853)) (lf 12027736546106405347394) (lf 7449927727) (lf 138553095848026)) (node (node (lf 15637815465) (lf 7969714098252183502870) (lf 15637815465) (lf 15637815465)) (lf 14698586323) (lf 1007675) (lf 8043735278220454035508))) (node (node (node (lf 10403029131) (lf 1022439170599796748) (lf 10403029131) (lf 10403029131)) (lf 12148170899) (lf 1024093) (lf 3522863)) (node (node (lf 14295408787) (lf 1022438072430329888) (lf 14295408787) (lf 14295408787)) (lf 4228341807) (lf 62129454243941) (lf 3285391)) (node (node (lf 11208532131) (lf 1022439173955239998) (lf 11208532131) (lf 11208532131)) (lf 7047159881) (lf 132507192074449) (lf 95669054717996)) (node (node (lf 26941055082509) (lf 7674566195271317061658) (lf 26941055082509) (lf 26941055082509)) (lf 102762974726248130400632900) (lf 140204310257855) (lf 113262180548666))) (node (node (node (lf 1216014781417381898) (lf 1022439170734014478) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 134702591025301) (lf 778333) (lf 3391803)) (node (node (lf 3825410071) (lf 1022418281623388198) (lf 3825410071) (lf 3825410071)) (lf 4362575905) (lf 909387) (lf 98967589650476)) (node (node (lf 1026919682362613922) (lf 1022439175700070488) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 12249124504285802479628) (lf 2007219) (lf 8412643133699505373228)) (node (node (lf 1062946280693907596) (lf 7674701306558673305632) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 47834326425623) (lf 3416479) (lf 131954281152576))) (node (node (node (lf 5436219409) (lf 1044959918052671508) (lf 5436219409) (lf 5436219409)) (lf 3825639465) (lf 827491) (lf 3293511)) (node (node (lf 14564139161) (lf 1022435874480783408) (lf 14564139161) (lf 14564139161)) (lf 13356277955) (lf 7584194661) (lf 131953878499386)) (node (node (lf 3825541159) (lf 7969714097152671875092) (lf 3825541159) (lf 3825541159)) (lf 131406606491791) (lf 16980549861) (lf 9297969756748374245422)) (node (node (lf 105015105904783) (lf 7010591501604692099110) (lf 105015105904783) (lf 105015105904783)) (lf 8191327264458147414166) (lf 3244303) (lf 131955623329876)))) (node (node (node (node (lf 335897) (lf 1022405085738827788) (lf 335897) (lf 335897)) (node (lf 132504104607917) (lf 990910671452045372) (lf 132504104607917) (lf 132504104607917)) (lf 122610245001371) (lf 3195173)) (node (node (lf 10403111059) (lf 1044959918455324698) (lf 10403111059) (lf 10403111059)) (lf 35738222026797) (lf 9003074083391570215076) (lf 3457381)) (node (node (lf 14832377997) (lf 124808529051708) (lf 14832377997) (lf 14832377997)) (lf 117661570228418) (lf 16175194319) (lf 1867876)) (node (node (lf 3959808043) (lf 7010510428015306260502) (lf 3959808043) (lf 3959808043)) (lf 14430134467) (lf 2056379) (lf 119858847760436))) (node (node (node (lf 11476787339) (lf 1022405085873045518) (lf 11476787339) (lf 11476787339)) (lf 29140480991253) (lf 138553297944788) (lf 3309873)) (node (node (lf 117110136316053) (lf 1022413883442593828) (lf 117110136316053) (lf 117110136316053)) (lf 140200686117051) (lf 13282160193960348811304) (lf 3506547)) (node (node (lf 12013854883) (lf 1022435875822960708) (lf 12013854883) (lf 12013854883)) (lf 614411) (lf 132507057856689) (lf 7822230229749414133804)) (node (node (lf 90673421238059478307651596) (lf 6789149504627947126816) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 119311307415701) (lf 1148555360443547838) (lf 126456320278586))) (node (node (node (lf 113261375783055) (lf 1022407285298987028) (lf 113261375783055) (lf 113261375783055)) (lf 9002839869819446395028) (lf 6376071201) (lf 3522875)) (node (node (lf 5972893717) (lf 1022424878693253158) (lf 5972893717) (lf 5972893717)) (lf 4362477601) (lf 1941731) (lf 138550008840236)) (node (node (lf 3154452519) (lf 1044959923018727518) (lf 3154452519) (lf 3154452519)) (lf 52232238784527) (lf 2056419) (lf 116559775957036)) (node (node (lf 34637904994343) (lf 7969930276531855818784) (lf 34637904994343) (lf 34637904994343)) (lf 119311441748167) (lf 3211529) (lf 125358150811726))) (node (node (node (lf 14026940559) (lf 1022413882503069718) (lf 14026940559) (lf 14026940559)) (lf 864792845361676440) (lf 1876195) (lf 3490125)) (node (node (lf 1270064574753816586) (lf 101161714024504) (lf 1270064574753816586) (lf 1270064574753816586)) (lf 14161633475) (lf 1024109) (lf 1572928)) (node (node (lf 7046766629) (lf 7010510426915794632724) (lf 7046766629) (lf 7046766629)) (lf 1712209) (lf 16443547829) (lf 125356003328046)) (node (node (lf 8781505959783715651726) (lf 1044926379994873894) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9076798001593970114710) (lf 3277077) (lf 125358687682646))))) (node (node (node (node (node (lf 1161964990027153418) (lf 138553766936676) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 91880723694654925561987088) (lf 7969930279830390702118) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119311374647448) (lf 3227927)) (node (node (lf 14027071633) (lf 1022425977131155478) (lf 14027071633) (lf 14027071633)) (lf 1531963) (lf 57731139018789) (lf 3473751)) (node (node (lf 14698373275) (lf 1022435875017654328) (lf 14698373275) (lf 14698373275)) (lf 14228693186) (lf 16980484325) (lf 1736788)) (node (node (lf 11879653543) (lf 8117396136133673811988) (lf 11879653543) (lf 11879653543)) (lf 14027440272) (lf 974951) (lf 139649654702126))) (node (node (node (lf 1384601) (lf 76972458213388) (lf 1384601) (lf 1384601)) (node (lf 8855234388183685070992) (lf 8191345279398627213400) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6241869909) (lf 3211559)) (node (node (lf 7748434236364146507923) (lf 87967574491168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738221977645) (lf 128108608413863) (lf 3178857)) (node (node (lf 120957017686156) (lf 122052435230780) (lf 120957017686156) (lf 120957017686156)) (lf 5973286983) (lf 1974385) (lf 1966192)) (node (node (lf 11745452195) (lf 7674674279463350894614) (lf 11745452195) (lf 11745452195)) (lf 1744981) (lf 1139548161054703836) (lf 9298239976024551850036))) (node (node (node (lf 1155085) (lf 78071969841166) (lf 1155085) (lf 1155085)) (lf 93091568025198314593337380) (lf 8523604055) (lf 3473719)) (node (node (lf 10201784466) (lf 1022424878559035428) (lf 10201784466) (lf 10201784466)) (lf 1581121) (lf 131957033582820) (lf 3219847)) (node (node (lf 10773348923201055662114) (lf 1022439174492110918) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 981897982089117834) (lf 1085498367919390896) (lf 102266124582956)) (node (node (lf 97318390243469) (lf 828750296393383968) (lf 97318390243469) (lf 97318390243469)) (lf 9003002018649834406036) (lf 1040449) (lf 113262583201856))) (node (node (node (lf 3288473615) (lf 124804502355988) (lf 3288473615) (lf 3288473615)) (lf 3825524759) (lf 6241853473) (lf 3195205)) (node (node (lf 12416393367) (lf 1022439172344627238) (lf 12416393367) (lf 12416393367)) (lf 106115624272048) (lf 1958091) (lf 138550143057966)) (node (node (lf 1035923583082487970) (lf 6124994653782087483412) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 122609573945543) (lf 2007157) (lf 125355869110316)) (node (node (lf 91277957943849737030778894) (lf 8560262115688654241824) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 135804250415303) (lf 3178765) (lf 9371909876321398472788)))) (node (node (node (node (lf 1335443) (lf 139654083887216) (lf 1335443) (lf 1335443)) (node (lf 106114751783085) (lf 972878680487854136) (lf 106114751783085) (lf 106114751783085)) (lf 52233044189211) (lf 3162395)) (node (node (lf 1543675923) (lf 1044959918186889238) (lf 1543675923) (lf 1543675923)) (lf 94905178124557991190806554) (lf 134705812644005) (lf 3440987)) (node (node (lf 10805797005) (lf 104461859536956) (lf 10805797005) (lf 10805797005)) (lf 47834058006599) (lf 7584211023) (lf 139652339056726)) (node (node (lf 12416524453) (lf 6125039690877872898070) (lf 12416524453) (lf 12416524453)) (lf 6107603027) (lf 16577781975) (lf 7822284277342989189172))) (node (node (node (lf 1812045835) (lf 1022431474018287628) (lf 1812045835) (lf 1812045835)) (lf 483379) (lf 8389369947) (lf 3408175)) (node (node (lf 1243039680132481045) (lf 1022425977802244128) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 11658900736126696767540) (lf 9076843046387410583718) (lf 3342697)) (node (node (lf 12953329809) (lf 1022431477373730878) (lf 12953329809) (lf 12953329809)) (lf 7047028805) (lf 7584161841) (lf 2080894)) (node (node (lf 6862972516324592599178) (lf 7969849206241004863510) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 48933972254741) (lf 1139548161054703836) (lf 9372080995515052818484))) (node (node (node (lf 11611021453) (lf 1022431474152505358) (lf 11611021453) (lf 11611021453)) (lf 99517816152213) (lf 122610177982670) (lf 3277113)) (node (node (lf 1253401) (lf 1022438072698765348) (lf 1253401) (lf 1253401)) (lf 4362575929) (lf 131957033566376) (lf 3441021)) (node (node (lf 125906229502117) (lf 1022439175163199568) (lf 125906229502117) (lf 125906229502117)) (lf 6241787917) (lf 2023669) (lf 8486367059599694495788)) (node (node (lf 792728653582860428) (lf 936836688792485920) (lf 792728653582860428) (lf 792728653582860428)) (lf 1761367) (lf 3162371) (lf 119859653066816))) (node (node (node (lf 5435957261) (lf 1022435872601735188) (lf 5435957261) (lf 5435957261)) (lf 11437512784544167936022) (lf 5973352481) (lf 3162439)) (node (node (lf 14563877013) (lf 1022424879364341808) (lf 14563877013) (lf 14563877013)) (lf 106115221553312) (lf 1663147) (lf 1474612)) (node (node (lf 1384489) (lf 6125012668180596998164) (lf 1384489) (lf 1384489)) (lf 122609439695047) (lf 7852564565) (lf 139649520484396)) (node (node (lf 97318524477583) (lf 855774093315112996) (lf 97318524477583) (lf 97318524477583)) (lf 122609976533143) (lf 3293453) (lf 125358553464916)))) (node (node (node (node (lf 204817) (lf 1022398488668962828) (lf 204817) (lf 204817)) (node (lf 106114751766697) (lf 891817184522125372) (lf 106114751766697) (lf 106114751766697)) (lf 122610379350219) (lf 3244321)) (node (node (lf 10403094675) (lf 1022424877887946778) (lf 10403094675) (lf 10403094675)) (lf 1126002723126591642) (lf 9003074085041039229124) (lf 3318163)) (node (node (lf 14832328845) (lf 108858295500860) (lf 14832328845) (lf 14832328845)) (lf 12027736550504451858498) (lf 7449731119) (lf 139652607492186)) (node (node (lf 15637881001) (lf 6789140491931134230550) (lf 15637881001) (lf 15637881001)) (lf 14295916739) (lf 2072827) (lf 8412670159695316156468))) (node (node (node (lf 11476770955) (lf 1044959917515800588) (lf 11476770955) (lf 11476770955)) (lf 12550824099) (lf 14832853205) (lf 3211569)) (node (node (lf 117110136283283) (lf 1022439171941974048) (lf 117110136283283) (lf 117110136283283)) (lf 8523341883) (lf 57731273498697) (lf 3482023)) (node (node (lf 11476967587) (lf 1044959920871243838) (lf 11476967587) (lf 11476967587)) (lf 1663051) (lf 132507192074417) (lf 9297942734051098345516)) (node (node (lf 33538393350157) (lf 7969714100451206758426) (lf 33538393350157) (lf 33538393350157)) (lf 102762974726248130400632852) (lf 140203773386943) (lf 116560715481146))) (node (node (node (lf 113811198713999) (lf 1044959917650018318) (lf 113811198713999) (lf 113811198713999)) (lf 828761849185206420) (lf 6376103969) (lf 3440955)) (node (node (lf 5972893719) (lf 91266109374502) (lf 5972893719) (lf 5972893719)) (lf 35737953509409) (lf 811083) (lf 119858310889516)) (node (node (lf 1026919682631049378) (lf 1044959922616074328) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1695823) (lf 2023651) (lf 113261241024556)) (node (node (lf 1062944631225090188) (lf 7969849211738563002400) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 52232641372183) (lf 3514795) (lf 9298239982621621616704))) (node (node (node (lf 9731956877) (lf 1022405086409916438) (lf 9731956877) (lf 9731956877)) (lf 11511056563710483300376) (lf 843875) (lf 3342663)) (node (node (lf 7969822190145161576596) (lf 1022438073504071728) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 13624713411) (lf 8389501029) (lf 1523770)) (node (node (lf 7046766631) (lf 7010501419716539875348) (lf 7046766631) (lf 7046766631)) (lf 8781650092566125297862) (lf 16980549845) (lf 102266258800686)) (node (node (lf 7010555477762724118670) (lf 7674674288259443916838) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9076798002144061571222) (lf 3326223) (lf 138552693194836)))) (node (node (node (node (lf 598041) (lf 1022407284762116108) (lf 598041) (lf 598041)) (node (lf 132503030833297) (lf 7969930293024530235454) (lf 132503030833297) (lf 132503030833297)) (lf 9224371956933029675210) (lf 3227941)) (node (node (lf 12013723795) (lf 1022407286104293408) (lf 12013723795) (lf 12013723795)) (lf 68723839311931) (lf 57731273252903) (lf 3506533)) (node (node (lf 14832279693) (lf 118753900298300) (lf 14832279693) (lf 14832279693)) (lf 126457663250626) (lf 16175194287) (lf 138553766936676)) (node (node (lf 11745468587) (lf 7674593214670058078230) (lf 11745468587) (lf 11745468587)) (lf 14430134419) (lf 2072701) (lf 125356405981236))) (node (node (node (lf 13624270987) (lf 1022407284896333838) (lf 13624270987) (lf 13624270987)) (lf 33538930286629) (lf 1826911) (lf 3375413)) (node (node (lf 14295670933) (lf 1022418281489170468) (lf 14295670933) (lf 14295670933)) (lf 140200686117039) (lf 13282160193960214593576) (lf 3539315)) (node (node (lf 8338730055520019054755) (lf 1022438074846249028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6107553867) (lf 132507057660081) (lf 8043591158634331406380)) (node (node (lf 90673421238057828838834188) (lf 7010510433512864399392) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 134705007206597) (lf 1148555359906676926) (lf 9298239979323086733370))) (node (node (node (lf 113261375774858) (lf 1022408384810631188) (lf 113261375774858) (lf 113261375774858)) (lf 1098977826827436180) (lf 778321) (lf 3309885)) (node (node (lf 3825475609) (lf 1022425978204897318) (lf 3825475609) (lf 3825475609)) (lf 106115691389105) (lf 1941707) (lf 139649520484396)) (node (node (lf 3154436131) (lf 639588116927201292) (lf 3154436131) (lf 3154436131)) (lf 52232104501263) (lf 1859795) (lf 9298113870836938735660)) (node (node (lf 26941189316623) (lf 8117504229121800667168) (lf 26941189316623) (lf 26941189316623)) (lf 119311441748119) (lf 3227913) (lf 9298185947122674466894))) (node (node (node (lf 10805715085) (lf 1022418280549646358) (lf 10805715085) (lf 10805715085)) (lf 105565532881064) (lf 1892579) (lf 3424597)) (node (node (lf 12550627475) (lf 124806918275128) (lf 12550627475) (lf 12550627475)) (lf 1613893) (lf 8389500973) (lf 1687630)) (node (node (lf 3825606697) (lf 828743699323617300) (lf 3825606697) (lf 3825606697)) (lf 663631) (lf 16443416757) (lf 131953073193006)) (node (node (lf 8781505959783715618958) (lf 7674701309857208188966) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5973401685) (lf 3293461) (lf 139652339056726))))))
set_option maxRecDepth 524288 in
private def p17605 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15da356c42906761ab2564c2bf158f14942df4ac5876a1a0c34f405d80fa0172561c52314e92ade1f0840a952f0e44217833b08212a2e0c68158950706542644a7b871e29de19f841094e3086c10b802894cf0ed4336868e947700440634a35813a031a516c5dd0c7a08323a5c3f507e60e7c06346cd8606122227bc4f70b491b1e29185b88d8b01ec02e46c3833219fa360c03f0ba51a6619d86988d7f166c54b43558b260d5235ec59d14751ade2cd8a2c8d6b166454142ab85561d2a359c59514691ac62828ab68d5f064c36646ad8b262a2a13ec0e704f91aae15a8a668d33164c538448988ea1222250c4770941001e35a80068cd31ad433446218d6a18822f6c6b50bd919ce35a86aa8c771ad431d46638d6a19ca303c6c10c0d192633186488c87198c32146838d321a0a33ec6990cf919fe35b86b08cdb1b0c33f46618cc219b234bc6610d5d19de33086768ccf1a5c356465f8d2e197a31ec6970c79188e34b86228ba31b1c2e846258d8e199a01fc6c5007d179636286248a9b1afc2a645e38d7a153226cc6b309b100862f280208bbb178c01045db8bba00822e9c5db0041001e2e980068ba31744003428b8b2a0a2a147c595051d0a362ca828c8b4b16442d244118b261042209c5930825122e23a848a891b11d4246421f8a0a087a3c4c5990f110f360cf83cc87f716641fd4a318b2e28c2365c5990d9529d62cc8a769467165c5194a5d8b2e29ea52cc59d14b929260c28a58947b062c5244a1b8b3228f22dec5990b7916ee2cc85ba8b7f16642df45b98b3216e22e0c5990b810a662ce82988847166c211441f8b36107a210c59b084116ae2cb85aa827f120c09f44b188fe12c224cc47d093112be23f84ae895b11fc25644ab88fe12aa254c47f09510a462ce82908527167414942958b3a0a5214bc59d052d126e23e849a893b11f424e45ad8b2e16b22d4c5970b51169e2cb85a68b9f166c53a403f8b9e001a01ec059007a00fc27842fb8642120417d8564941715940538044939f0e741cf8014938f271c4e7846d13a1271e23984711435011627684eb008a29ca4e2ca0b138e0b644e24a0b85b60b745054ac1824e048c01a8050957f01f41b2803f00b506ee27d81430375087e10f8aba957b03d413e4abb8a3a0e0c2a34ab988ee14542c3816109412ade10e81d8956b29b40f146418c8218b635b862c946b067451a4ab38a3215121eec3dd0ac91a6e2ca819d056a0a2a159c19b053a0aca315c69b0d8618aa558c4e90a8d27564ea846d13ad2abe3198658954b05c44744a4b955e00823c4c51b0b7519e633c83528e8b147c10a85448d3b1adc34e45df8d82177c01041ed81ce00a20b3c1ed02cd180e36286028d9b03c455246b98d9a1ae42a6473b8e961d14151873a8e970a9415687888bf71b1c2fd45e98bd2292c10647438e860a8c3a54aaf95521772556c08f01891fb621484310fd92aae07480c68c8b1b0c32246bb8d861aec2a645f18d8a17c2554c6c70bd12a9e0798aa5810a00a2551c08700512a8630280c48c3f1b0430f4a9f80fa00a254ec0f500512a6e10a82ec9533088c1108028879b084428f81fc878b0f142a983cc952f29d421084f107460e840d281a100292a562cc858b0a4216ea2bbc5970aee10ec2d34a93810a04c2541ca830b752a4604480288cbb198c32e4a8f841e07f2546c6470d471adc3514a698ca61b22159c595056629a2545c39108821042544c08907150c4623b8310950f01ec02d4a7589d6157c2104a318a0616a2517c59d145e0a5c5188237047229d251bc59d0b5616b42aa8a368c1f1b143074a858c3217862f08020945f167427781ab035a28ba326c6c10c99194634b86509507156c1484a818a3e151a358c6b109b11b2e28d85b8868716742b1823704720d0c21145d58baa1b2a53fc59d03520aec14a46d3835213c2345c6d30d1529f62ce81ad02120a5a53dc577087616aa2d7c59d0b5d0fee28d85be873302740664397872e0e6400a43f587f615641fa4a798a3a13c2251c477094529de2c685b88d2711fc24181668baf175c349468d8d9a1a3253ac34506870d0c00a42fd80860bf4052801494e7120424180148cf71adc33d4a71871e10b42084a6f88fa15d428384988c6b170c3d545d98bb218d2536c6310d431b0c3504a6b833a078a188c311094529a6117828a94cf0674117828e86ab10441aa86798d161b4c33c4a658b8a1e92531c68b0da61b22319c6b70c65178635a85e094c30bd418f4261830a04d40aa425784ae15541304a5f830e07b40b24099813602642b24a5d84620a421f1c55b0ac60fca1edc3db07c6159252dc0ed005129262538a4894b304d40a94a5788fa12041844a5586de0be617c831c94a716740d184f094a303d4527c1890051293620e84f094971b1c31b4a4982d2004c1904a4786ce0e22522c47f0b32162c2b24a438232097a30ec6c70c3929060c2813502d128fe0f6816b830e05aa337c6c50cdd28f629282bf0b7528ee0d181d7022e0a5a51cc5970a0e15d42d446538da6194a516ca2d08450a0623a857109f60a0251bc4e10521125e23e84968b5f0a4c14a855509c216ba32ac6cd0ca928d6116828a8503050c246427f8502009c13f4a338aee16ba518c4210ac60a5a517c421145b0e841d180149457008c01382289453067439ac19b0e69) (q (ReplayFast.packedGroup 6 0x65c265424d8182093412a856485ef020c5c5800d05ee01440e28534807303645a94037806e00e42784bf787ca2cd25c5c49106110d761ae8054830b06145c54bf585e2127c18a4b3581d22cd25f9c39307f92fc603f802897df18943384ac38a4617023f6c44d158507ce21a87ec83d707ac0f984f097db0f4c0624beb810600e40284be98122090c055448f891e09825f3c09d15552f960b8813302912f8e0cb818f09312f860688bdf811e2d3a5eec3c1060d2f662858bc58aa216a249ac03b14e517d603285f4926313b45ec48ff926a117449848bf978a22fc47f824510c52f6e032884e97b3075c5a081d497af090406d80aa978711f43cf4bc19782250c1958950954b2f0c55288d297ab091439c4bd38bfa02b25e8c03300b12f3e0358bcd805e012a5a0c47d09062d025e5c0ef077210325e4c07500ce213a3c8c7910f452f1e1228796978b2f14433823f10b92f16120824311852cfe13f8b3f05092f0e0be817711752f06199832f12752efe1ab8b98977b01ac039882e8bbf177c2ed85eb16b317ec5ac494f84a2194a104c5310411252e4a588b3116e1164458494b977a252c22e894e977b11bc230895495bb150456e4bbb90d60f4c42c47f38a4e2b723d2c7ef096a1fca3c8c4b50f491e3e3c783030f212e5e19285da8ca711f42418b968c7f194c31f4bb9890e22b25dbc0d301892ed62ab855f08fe12041fc83f706ce0c7a5d9c3b30f2d2ec623e8483032205525d7cbab11592eb61b68b48882711041c88412975711cc49d4ba988e625425d3c47f09020f84190420983be08225d2c219032e15125d1c26710ed2e8645f848712052e7e45a890905ae23da5cec08307152e6e4a8853311f52e660418386972f063c0aa4b95812e2e4e01a8a72972315442d34b8f8a822d8a5abc105020200520fec4db09c207f21f8c0e916ad0dee1a0837a87db0fb41f88564971b06240b44b8b826a054211bc187032a12ba0d5c23703560a42574c4b115d212a258ac49d0322125a084c10916292cc6043808905d5158e29f853909e10d0e2b18342835b13bc0d581ad0d6d153623f858f0a992a5e2818b2c8a9b0e4c59844fd952e10bc27e454b828615322a4c54b09b615222dec58d0b790d1607380ca8687108c1a2834297130e6c1f94b8786a60df42a147938a3629d22a6c793045615325c2c69d0d2112262448353170719f434f4b81832205625bfc55b04b12df60438130961308d4059825a834b07640ea814b034a00523afc395086e2c223adcb7d0eb610ac3af4b7d884e10cc3b24b7b84860512050c0a1013e15922fbc6770bed2de611b81ab052d2dde24f81628c53127c0b183190cee18a229dc06f0ba514d61c5853b0a6a13c25bac6770c192dce0548243075e0f2412e8796968f14842e042098bba18f4104461b968e186a5b8c02708152dbe011840a96d32da40564b6d8a9e15641e34b6b8eba0ffc3b04b698cc218025b3c02507112d9619485de96c702241c44b618af2169a5a3c5e502c501de03b8b468147028c2b24b5f811e02b25aec48f02a92d6e0c2816496b302ac000804a96af0fa40644b5585b209da5a9c09101592d461b383ef06392d3e5568605169b17ec0564b4b8c4617fa59cc0ab16720312308c023070d181e04980fd018a181c3084b49806601dc02d4b41831a05523d8c18f02a51e4e1158273048d17d60698b41012617d430380c48ea71e4c3a982a10f610a763c5829d0e811d26153829b0e912d1e0198050968b0ffc3f74b438ade15c43cc4b418062015259fc0ed04bd0eb61d680ac897f177433384be8e77039c142473982660512155c1c702a50aa643a824511a50a7e39d82ab053e0aa439c4b3d83462cbc2aa8296876f0e341db4b3b81ca032a59cc5fb0c092cde15e8b3695a715ac5694b3785260a542ad84e90b75123627c848c8bdb17b42fe4b0f85822c3a59ac09d01912cce2368352966315fc2b24b2f8a1616a2245c1430ae2122a359c2a30d652c4615e86b596221ad42d44b2d8af216a2595c19f03a92ca60cf81fc964f050c123448d86061232592c14f04bd2c1e05f8b06964718e4326827695ab15f456a4b218afa125a58fc4d708212c662b684ff16312c762598ab894c700cc00a42bb94c20f220d4c2bb035113f627e8a629637038c0634a8d8b0e058455c8a8d04d92c6615685a4962f08c4149480f8b86203a361c5170d852c560d68294835306a452c4a85950a04aa589c0270819190e07480ca8a9b190c2a646b589b6138435a4b118a9e15542dd84e905212c3e29281a90d692c360b089fa961703cc2064b098afe02fc1e343c5878e0f142bd8308960f15fc12d4b0580460e2a581c23104b52c0607280c695ff0ea435d4afd8046103257dc0f308152be60d1829095ef052c0e84af58b1614842dc4af38ae61aea578c13902a128be0838a2e95df0bd418e4aed89f20ffc2b7838d08621a0618183b506a619ec3404aeb822e022a574c18b02c92b9e28385750b4d2b962eb85e294cf0c0c5334ae380760162570c09d01ce031a56fc0f508192b760cb84c895b7068c14b41a783fa07fc0d3816895b306a4148405f8076017a4f3c9c1093e279a56bc5dd0c7a082a366c4f90d99299e2168a670d312b560a7825894c7298c2d24ad389fe1692568c5d10be52b3e2bd8496959b00ec02d4acb8a0e) (ReplayFast.packedGroup 6 0xdfe2bf87071952112428d8c6506fe15e42c8857d0ace10cc38583ff071a08bc2c483b4889332c4389437f996232a42a9854f195a1bdc65587cf06fe32cc3e3437f8a9e32a437b8cab195a32c43e784490a9e32a437b8cad195615fc3e5857d06fe1f32659c44b0682041c2114cb18afe1c1c2bc842b195215f42a786cb087e19ea657c5cb0df932b62e585789667172c3e5444988922cca655c2bd0f1115e62bc872c8d33132c2a44679896a1c8227ac4f5084e0c0c19d8699070219e2654c579194f1cb4652c5c90e4d203e40788108afb15f438e4ca3857e1e22650c53d09e12cce2aa8553020e0a5c277842295db12d4403437f86fe0ce4576467b8d321a4433d833b060613e45998a66970b1a645c2848c993f0d04225841e98b3087463745ad8786046c1e4457b8086316224cc4390b5907a62bd84988277061c09d81e902c9014e0168052944311c4510454b854e152a537c0c1024112ae5378185095512b610c84ac8c3705c430d46d38b3a1b4a246c56f0919122e27d848a96e709c45b940a582ee029264bc279192d07fe27c81fe993b1ac412a811d05dd081628182050d95326e26d85a88953162c2544c998a5e23aa569c2a515a5325e0c882568ee30a843b846e3856a1b8a0ffc30306fe07fa1f1c5990b1a15941fe83e301d20284063469b845e1a6a59cc08f167132560ce828a9927142c2bb4c9185ea0c2224bc519092d323e17f83ca991b0f3c303461b8266186c0a44c8b8a0615da644c0b918a107260cf81fa838307040e484f0990f0bbc52f82e8990b087417743b588ea0c0c1da439b8736319262ac44b068231546334c83813e0332640c5050a8929a61458a690b4931ce28c8c72951f14945474c7f820e2cda616c19314b52e960118226962b153c58a44978a02130424b4b1f8b1a286a364c43918891a2e2818b2d043a0bac17380f1050612b60c78c2d1749125e24b84ac83ef1b3c36486bb0d162c7a0d3c1f70316069a639c50118e531f652081f88d0711243414c7b8c5606ea124c22d0336050c146863f04912a0610a8a8098f3142c2d64c778d761a3c2084c758af216aa639c4c10a8931c610e82ea98df14140ea4b29841e07545a48b288cff13d433f405b80f2016a636c439188131ae2bc8b2e8737139c1cd4c6988921e4a623c5030b4d2e1e21c85ab0aa615545c3439b873611242114b87820e10e414b84ef08411b3627c83030676146c28186cb087e1a64348869d0cf61b342598b868da7147c36943f58a3e311a1cec3f707ea0e7418f4b17820e2c5a633c44b0d8d31962248a7495b30b0456c4c63884e318a254c52109512a862e880d115410fce2c683f298c7110c53d4a67871e299a630c0ed01810fb64e783ed014d125e561849698bf13ac2b24b89871a178a0dec121008e06f2536c231052d1a0e2c68b888bc711dc53643b5876a1a0c2f14be38afa053c5928ad517c6073c0278a5a94db161435d44a183c629b4250413f846604fa62ec5210b1612aa09fc1a1027d316e008810a98b3028c0854b258afa2c92112c0270046089262bc08100a10d0e0c98224835b06b41a1829698ab15642114c5383260a12628c12701022b0258ac185094a1262266cb15099a125a627c1ad06860a62626c21d189714142a34647833a08bc0b0826d03c618cc3234b7f8a9e2dfa57bc1a115ed0d161a280cb01c6096a09fc14b027d310e1188ada956b058455a8c429893140c3c482058a9e16a20ccc2a7040a06640dd4c47833e14142784c458b5a16ac26d854f0b75310e25a8ab886030364180440181ba1002126c0ed04990d5619d835494cf15bc5334c3b8a4230ea620c5030b592fa606d8be886bb01a41ae4bf5865e2fd25f6c0d717d92f560b88bd4974b14145d24c3f81b202b25bbc17716ed2dee0bd8b7a901f17244074c3581d230d2605c191181501761b6805c985f06446174b5d83222d725c5c0e3171530f60cb8c088e7305c439c493189ba24c2155c18d05552ab60688aac82cf061c0b346ab8b2a1aaa5a3c58b168d30ee2c58ae8984b08d46124b2b84222caa54ec193153930e6184800d00a105460c68150986f15046114c3587d60322257c58f095d2c860a88b2102a530ce0998146986301f41b68acc985f12440aa43ad812203741d64c2d89b613a40e84c2b81060142614c1951521010e021804109e1309e04481950a82089a612c2330029308e0ca84ce8927124c1844c2181120e1a5adc13516b52f7617a8bdc983f039455141eb8b1a1e2207fc10301fe29ca01ec1eb00f600f20ffc33906a507de0ff84e903ed30762d585790ddd301628c84a896bf03445af47e38a021262314c4870fc5029602d805906ae076c31440a3814a028a0e2c1c509e10d661ac8c0498370db41c34c19879e102a60bc0ef08150dce1b98b48982b19dc01041d980fa0762609c3a708193046121827683b30dac02d41cf839e13840ec43018bf60c040564c0f879e1012606cb75062d02c6058802897e303cc5f84c0b8922132a604c0f505052fbe18b8bef06092d361b3831c8d1303d4204440188022d343444c07862e0f3c0654ac385ea0c1a226c58d089a2b0a602c3250625300e0cb802898030e542104bff805a018c02a4bfd86da2fee03e838697f303d41424b8b812a0322129c253049615925accaa916b114d6043838684ab))) (q (q (ReplayFast.packedGroup 6 0x2d922d9c08300fa20ac425827d005a012a000c07104fa012c000802d19da212c4638ae302f2076c1034533807623bc02b8047000a2aa405484eb0abe13742a8810f02222454415893f0796169c0db806d009600b44258c31083e07ca01dc057000a17ec23e8483007620ac01a82ab118e2454122810f0b6500ee0028aa90a6600ec425802d009606c465d88c703bb06e448a403b83ba015c00285fb00761abc2d9c8ad01b202ac0468a728a6701ac67c429183e22b8a02bc291115a0014554889700ae20ac29986af11dd14ce036827d17990a4644b80d90b65015e44b829100ae23bc29985b3922a024400285fb015608ec1228653118d14ce07880470106001430e80d1110a293c60f88dd031e231c48a81b317a9015e0238091000a17ec0c980570156034460f888480af120c23e82ab00ad0a4644b8091000a17ec45680d90156077611d865300af231c1228914808f2ebc02b88ef171a237427184ed008e24b40fc81dd11de24ec2ab84e309ba15442a385bb0b5214cc3c185c30f01011e170805711de001430e8b8d11ba082c49d8aa909c61374023882b197e047448a893f0a8e0b4c29985a30fad011e023827d179a225c1a78111127d09f623e8483036206d43d888c680af001430e8b8d11ba082c5548057109609f4415802d009606c465d8291118d09f6241847d0556231c0c98b8d11ba001430e85fb015215842a8891504be09145ea81b118ae00d444b80910156036406888ad110a0b9413e42c9812233aa02bc0050c3a2e3446e820b0592015a17dc24501550b260c98005155211f4241865302a60aac11d81b110562d645e680d1112e24d44424057800a18745c688dd118e015c4158291922a06e45ea405780ee015c48a420b927611f4241807500d201bc477884b10560aac03b8915118e015e0d88bd4800b2e3430288dd000a22140688cfb00ae176c105893b00ea01cc67c88ee841700144428605011e155c2b0855d08fe1544105893d176a0bec5f6893884170014442860501ea30645564057910a11fc2408cd312860ca449c8321079e2ab2002c005125a015c10588ee80af001449680e711ba138c276847f090208040b9829103f616cc164805700f201f418f88ad127624e406c8b968593039c002892d0b6623740b9847d08fe189c45680d90591189e073800519fe24b22d9c06100e233fc456429185220184036806710562f44425429191ba05cc002892d08fa11fc14882c98bb6337412a8942852313b406c80dd115a24f41708be7058629b413f420b85be1cea002c2b1000a082c15c872e8417155c27185ba800b237431b829111de05cc002893b00ea0b24299820a800b237414888ef02e6138c27682b103f2039c31b855708fa11fc2dd82c90e5e16cc4a0805d000a212c4a180670fe6082a002ccdd0c4e19c42408b511272127c5bb8005180d0a46158855709c60a442dd872e85230ac446e84ed0ac211fc24085b312821cec17288ad05222eac56e8b511a06250a39dc1930e75340e49c8d01893e0adc3de4cfb82e605dc477894315ba33ea67fc2e1026133f61e7847f09020f5c190893899f72eac67cc6af1159314e1728c5299ef02141338263110a24b407282e3026133d60f8803300c2016266eccdd065233ce663893899e315842a8825b168133be0728a9299db253c3298869047633ae06c80aa99d311fc241816902da29045c68ba302de076c463890311de06d416b8206896f16cc39744b58e9a12d425b8a2c99cf0194038884299cb14bc3934ce3856a1bea670c26b10fd2e8e23f8483030e05a2534cba31149025e24184810076025c00a4887833629a23b8c47f0906062c0b446138be2184c09547438e861f143b887ae90f721ec447849f110d2e8e5d188a08c8f161c28a82b50c8d337e45788a1093e22e266ec32f066a24f25c6c47f09062e3266dc939090e232266cc8cd075e217266bc82b10620ebc40b4cd5977222e2660ccc111e903fe276856101fd2b7623e847f15b9334e0cb8be299a306545f14cbb88fa120c65d434f90560d3c49d4ccf914606cc45447438e860ab4152878c81ff03fc14b4ccd804a2f8a665c8f7119e06d44194cc985fe0f22663c47f09020fa419048bb9176121c46e4bb99772227a662c119021a01125e2c4dd1789330e2b0855104b532f624184811979330643083af11dd32fe26e8551023a169a65ecb570b9d32ee0c68152848f08b42b8819b028606ec32082469973233c243893e94472ea445c4935813a24d24efc9df08e611c45114aed8e4e1724576880a996f173439349df93c611b44ef44e989c213a42a24cb580d632ce06c812a901f203c658c5c50e4d32b665685c70b962042656c7d90b861f6a1a1c085068506260c4816495a32b4402a4ca989020c7a58dc0951635317e2e285cd0fb5313e38984450e5d2cae0838c4e83ff10c40ff4a9b8a2a2caa2c2c2bf15350c462c283108847166c62f842298430a8460e441b8ab2106c2dc4af3871e2bca33fc4750cfd2f8e23f847d09950be617c84b096570ad434d8161155e078a574c19705051ffe0c881528a2709640c48b3e8623144c18847c787fe1ffa361c50917c515fe28c8ae8889311d4224457d8a0a2caa2bcc543184215121bbc51d06ed112627d86c286ff15e42e1837e876f0ffc1db437f86fe1cba1dac2b70eed) (ReplayFast.packedGroup 6 0x14b2001c53317460194001841f109a0004299820710ae120c23e82ab107e121c23f85eb1081170600d80190cce12ea061c0170036030a20fc53300ca000c030803b096e0d9c20f8065000612dc1b38855198e1174428441f8aae157c41d83f7153a0a664228ba304ce2102001c003000b0dac25b400389ba14cc14c8551022e169c00082ff172a157c1e584eb1862107c00180f9006629cc046827d040e120c23e82ab00ca005c2ab847f07fa17041ab85cf000a181c42c887310ba217c4358487093e0f5c3fd4005800a2232303c017000211f41d980ad0bf219bc30387e9085e1fc2303c00105fe336c5fa88ba8b9f223c46985cf10ea24ac4a483d70bdf091459c45c18a6600cc5434299806614cc14c8a86896f11fc6544299806614cc103848308fa0aac030855709c60db41b585ef053216942e084b7126d0a66241853308fa0aac103803306da0dac2f785610aa2155c2af842304fa018400082ff09c613b423f85a50b820a6439786071176121c66d8d011189181e23e84450e2117be299827d000211f423f88e711a2251c4ae84870bd7127c38c40c38bd60312002c0c3002e006c000835706da0dac0028945018a0bc42f5c6090cc60c4a299c0710a66339c03988f3175a118c47c448989c6137424445cf913a215c618895c8b6724bc2d2c1f100b10a4603d82908a6701c403588228a5b01cc5ed44c991aa338448044b5915609f4450826b10ed12262a28ce488af22d423288b2869f065c52d433d8a5a2e6a16ec47f0f222f0a168ca9902610b362ab84e305c616ea14dc7df0eaa0a943d9420b81ca28d2103c47d08fe1504541400194ae00020f7c2a50b4903ee2a384c6808f138c23e84dd08fe131c6688546800b25644a283d71119000e04e8b92800300044348003127a001408d8471115900160008869000a025407180030abe154449f83c3197a082a002c8850006001449f80fb03dd000e103804707ca2214002893f000221a414d80b5000622b408c8cc517fa0d3a001c00110d20a6c05a8a73005602fc103804707ca221407d8005127e0f3c0698003112e10a43034003927e000443484dd0aa2044c48a85a7105624c400186dd08561b5a14dc00110d20986077840c83bb13742a881dc841713740608b6103e5082623e847f15d9081e104800110d22e2c4428005127e24f410385cf021a119c4564209800221a45c58885000a24fc2358afb1159081e000886917162214002893f03df157c26e8551078607762d381f2800b00044348115000903ee00088690906120465e8b57000b046c44b88ad01a6024c0008869023e2454415802f00d600145e785eb0bde179c554861f0c7a183c30a80fb02560a6c1668ce9120623744a78739118d051604a8a7280af13745c84047808e13742a885a709d6011c02b882b128224fc0a28897081e157c20f800110d211f424181f3017e07740ab88c7122a06e421a876483bb000443480bf1262015e4a08047127e0004434811900ad05160008869008e24fc4a0810d00af115c456404792820004434811b08c622b201dc47f09020c82002c1b1000706e40db88c7197623ba000c0030002240c054817f02f623bc67888c68007001449d80011206036c0018885011e00ec05585fd008e188410540478002240c06d85fd0bc22f04133877111b9000e002893b0002240c06d8047040e17f40f785db0c3a015c463824317d202ac44b808d000605145c981dd1055015e002893b03de011c0008057109602a42b0855104b600040548cf111de240c06d847d090609845d8815711ba250c0d8820880af081c2fe80011206036c49a88970122015c05541ef8002240c030807500d201bc03988ef109620ac4568cf7006623740f78058840f001449d8621040e082e03a8069041623bc42588dd04fb061c0f78692840f001449d80470002240c06d85e0808f0cc41928cf31279001610388ad0002240c16d8001000a225c048890301b600ec05585ff0ca2011c13b42078002240c1038cf717462372103c8ef000a225c04880011206036c01d80ab0bfe194402380011206036c5aa404b805e01b4025403b8002015c48140058002240c02b8005115a0004054855f0ac2120c2408551040e20ac01d88c704ba245449881b902222d5c49f83cb0e7e10b439e403b840e000405484ed08fa13742418cf1007607540ab4207800a043c45640058002240c06d80a9000a01c403288ef109633c46188935117e25044428cfd16710016000890305b6001202bc2411229011e23e847f02de060c0bf894311de150426440058002240c06d8005025500ee00080a919850016000890301b602a430b86190c9a18ec00288c719e223bc0bf803b047609da01dc001120602a467888ef02fe036c23e847f090612045d8815704c2250c0d888dd16ca081c49c81df063e0dac42540058c2e193406d817b182100060028aa90bf6011c02b803b11de14cc456862704fa0b1c03885b3000220ac08b84b484fb00ec4778533115a01c406c8057008e0df40028aa909da11f426e82dd096a109408b82d11056075413e874d00962d642b8833d09f2122225ac46b127d0b46477818100e213b423e84dd08fe045c415891503aa09f416884b50e9d18de1ab83128c4f00ec4778533115a036431c807108e2118c49e894119a62e9c4a189390302)) (q (ReplayFast.packedGroup 6 0x24942f788ce81fb000417f85510abe0f2c0f940978002224447b886101260ecc5a740498abe13ac08e842100020bfc2a883cb197e030c0f98852807700cc00082ff09d6157c2b0847d090615441e480490556018407e8145023a32fc52184210076214441c8853109220fc1d782450f2a10bc3cd403b8ac200cc024806101fa05142af811d0aa2120c23e82ab148632fc00082ff079201a404b82070076255c43788cd1242254c24382451765025e2af84eb084207cc4a6403b890600cc23e82ab0abe000417f855107922ed401d8207012e21c442e8bbb10ea0eac314409780020bfc23e83af012e252448c88c919b62f1a04bc08f012d05160018017000222cc42d883d075e023c03480ad116217e45da803b0c062fb445740fd890611f4155855f00020bfc2a883c90006158408788b310b6227c41e88a904be0ebc058c24500d21e5c458820719a90186019800300c2157c2b080c3014e043c57181f1096901260018049114622cc42d806700ea023c41e88b1000a22bc04bc3d30161012601984eb0abe158408e810f197e108405380c3009203f442883d3012d03f61e7806711ea00ec1e988f0809303f404b806900ce23cc5da8048812f210c4268097179103f62af8557061a0fe402480671072023c05888508187120c2408a628163006c00083af080101262af800105fe15441e48cc111ee1f9421587e08067000c00082ff0abe13b426e8551006601b405880c3176a00ec07e88f1114621f447a83d30b5a051408d8cc103aa01243ac414580020d4447b40fd818602c45da803b0066018c001806100020bfc23e847f040e03f45d186af10ee20f445988b91142337c457826b07a622ac3fd81f117722b8c4a7812081fb030c05880031746081c5da803b14d2051414c81471976077407e826704ca237c46c88db07a60b3c17187cc83bb2f6423e847f111e21ec4418aed059e08743e9414788fa11fc0ee888f10f6051c40241dd83ba03f214ccba3099209f61718a9283bb000417f847d04ce237c47488bb07a61ff20a2cba3040e03ac5da8cf10076051400082ff0abe158423e85511116223c42c887910fe051c5b941458abe000417f8551079203f40a281dd11d2099c48541dd88fa051c3804145800211f466c83af10ea2eec24387fc81fb241c13388e2818700cc036806300de000c03088b11112213c479827d11c2030c07880fc816300cc036806f000602c445888f301e6314c019806f016201b44798063109e09f447088890187099c48240b1816214d400080c3006601b40318843000a23c4178887d016203cc00d85570abe0d5c1b683fd11f2101c1eb83a7062619c41a885fb11ee2d7c1dc8860818702c4019806300c2030c002883b053203cc03080fc81872e8c35781450185051e00082ff090e22ec5d0826710f1051607985570abe2a9c57d83fd05a20db45b340c3907621041338844816300cc03680630006018441e88a304fa228454e887704ce229204bcbb5007500ce019882d1032000c40e801700020bfc275855f08fe12042a88097023604344198421103607741e180b5174e29cc41a83210056103c6464097806620b401d800105fe00cc4168097106a2e9c66b881710320f3c0478017169d025e019882d1032000c40e80170aae157c21f803b079e0fdc0798c1317be205a019c8190002155c2af830d05e200cc40b808f012e10fc1eb83fd0162051440a835f018505161eb800105e201845668357018502c61eb843f00020bc42ab855f0ac2154421180c308861c2204bc8190006207404b8815016220bc03a882304fa20840a3881901e205120a3c003103a018409882e5028b099c41240b1906a000c40e8097102a0db429a40978066206404b80b081fb0b9409840b180ce208c40b801710522ce411d82451682207a04bc069105e019c4118207106e000c40e8817011e0004178801b05fe157c2a883cf07a60f5441880f3080e0e9c1e584250222206c0188b5f0bf217f4307866901fa0c1424283548067206401983cf07a6305c4184033806620bc001881d023611a441940338006207400082f11032005c00d8033102a019c4118207106e043440d8093018a18243318317093e2e8c41040338006207400082f11032025c40d809301860d5c29a400380360184000806b00ca14cc0018bbd102a081c13e88371042001441682f1093e00cc40c80b11036024c0a2831716ea2eda0a2c005105a0f5c60d883481630004002882d05e2025c6188817106a0f5c6068aac806701ac0018065102a24d4001806b0a66019440a827d10422ef41038837000a20b424f800108fa11fc01980e3153e063438c8487103d00ce00181290241000e299807300c213b42b0847d0906154415580030a5a232c019827d123a238417d814711320a5c05881450b4a097c436892f048a0a243754147890611f415588cb172a21b42e78bd4816301cc00185330002120c23e82ab1196051c2438951032a14b40198a7300c2157c2b080b1014d0bee0398003090614cc23e82ab119614b413e88e1006629cc046801700c218842fe82fb111209ac2d942fb85f624720a3c073090614cc23e82ab0006232c296827d11c200cc539808d123a005c20f892f028e18842fe826b11120bee0a282fb10d9051e099801900c2051c2e7c1b100a1107e299800319ea) (ReplayFast.packedGroup 6 0x1f5e30a8cb48f8b024c5db460f856a183a286c0e10a1905c60b88c3287db003c1f641fb83f60b12253c5c90f8905b6253816c8f9b099413189a08f670ed467183b50f0d07e626d84e103f11d4e032806b12bd05660c6823302b11bc614f875285a7101452e84e4859f0b4c16789c48dab1bc436a82a50dd50b560ba89fc859f0b5416789c2845308a415f82268a5f05fc542433d97360cf429788f28f630d0421e4419883210f2314ca410c520972119c25b0466095a053c5610abe029a3d4cc2504b51e7e6118c5c83af065430f41cb89ba13b40eb41c38386072c278479789ba13b40ea4795968e149463e41cd9346283413589f2838b07340e247918eda0a8c3a347838dde1bdc15086da8f0303645424765801a316a3adc001039e208c47688fb037222f233cc6790e390f861f084b08887154422147598eb228444d6826713fd1d663ac89a704c6267a3acc26504d627da3aac26504d627e23a7c26504d626f2085c10b035d1d3621484350e2901560188054814f029c539473f84c6263a39ec1b30ecd02be0bd8243015d1cee0c38028848b1ce44cb824513451ce6120824313311c7e13c80288c33118c30c47198b921e1238bc12d005113962e4872c893b0dfc26d84e504a61272388c00b0217003c085435d805a0d72387c32b06091c2613d80288dd3168c39646dd831a064c12b46d7817e2b0230bc0bf0c2e2c1a366c5c90b9a1f62361c5c50edd0b4e16989c48d3f1664290804380860052349c6291482097a30bc18f04bd184e0da861680ab184c02a467d973a049a33dc3ef019919a60728407018d02be06d80af0bfe194413b4663881610341e783a717c1142613c8508892b0e9c56143bf8b861f02127c37f049e1592185c495077e0c2a329c1c718ad193609a8a5e8c7b090412289ec883b13c420e857a86330f4c5f68b75063118ee0c381648c73156c2aa8c9b0b7513362638a61099918de29285ba8c570b0c54a40f181e2021c60144eb95aa1b0c13d8a7086f313ac2718378891b009c5d241bb828606ec315848c8c5304f40b44627937611cc4db461f80f600a224fc49f139a11b44e5449f88e611c450a418b831600a20ffc1ff0606127a30cc47308e228920dcc1b90c2f121c3b34447888e1c5c220870e888f111c22287088c1f0adc374460988c6116c4eb4607801a004c0d745ef93aa11c42398a1e897f121c19784be83eb07d455f84f08bd727bc5068243131108ce11981528787159452b83c28bbb28e45c38b1114ba173e40487f91006313c1be45b3931225fc131897a86a70e3c19d8303091a2e142d9869f08b219f41a945b386062b1424641978322065c12e45ad8b921ea2028c0510e5d16962828c71043a15140968c0305cd16065a1879f0ae61fba04dcc010842026c06045698326063c0e7453384b208cc0b244d189aa134463b452d81b201c42e9450d81260f44062450985ce13de0c6825889930dac5fd40518876170c3964037806e0142261cc43034608c45928509029e044c0eb44a5894a290225bc5010a8d12d60408226893f2e0c140448f80da05cc525804a82db05b4009831e891314140d24485836e28b2106c0d5164608321dac2b90769110e2af8c8f000110be2b484f6816315bc058442d8b262bca1bec4270cf501260cd8048848f0a84123433d86fa0cf20f7c4ff03dd0be627382f884930a84124437581a20dd220fc09117ad0d0e172834280a7018c02943d5857e0f52207c37f1605101e1bf8b0884b30dfc12c425f86fe097a12dc37f04b510061bf858087fb0dfc5ae43f9833e2ca2052c329014907de2c981f687ef143455a434586fe0d12124c57104910bde52b82f687ab067c54743cb832a2a9a1bac08f015504ce1bf848e807704cc01d435f86ea0dc4278425d86fe09721aac3e50c850c8638383ff0e150c4e2618ab2862306dc02542fb85e20c8c18242d180de177214cc0630ba508d61de826083e71674118854c83e30dfc11a825e83bb035c062413986fe0b7c12b825b031a04e40a94147828e11b42388972828f26342398974828b067454d40fd8ae22c9a059c161062102c621686cc812f153c2ac83ca80c313fc443404989160a8463d403b96f600ce5a58be8800b000c00082ff0abe158423e84830aa200cc0028877023a0464087888d10b20f2c05388830766030c41d8067007621f444782ab10f2290c2438bc68077001403480671112081c43e401786ce12da002c033000600040028119023e22d400b834b1161005e0018033000a0464241847d002e0aac45484dd0aa2047c2d388b500020bfc1038cd50b4611f438f40178066001408980030232157c275811f0842228c033883d018602d405980171762122445c401789ba15442d388b509da074444f8ccf0eb500160198003002e006c00082ff0abe154401d810f022e216c45a83cb011e0ecc05685f90cde0124451806700ea20f44588005186222bc45b8b4905e20f5c31b4049800622a442d803300020bfc2b0847d090615441558061113e097c058883c807700cc001801700020bfc2af856108fa120c05380c30076216c41e808f00d2019c45888a30556081c5d1889f19aa2284454824501562d2c5f2403b8abe1584053803b0066005c00082ff09d611f4241855101e6047465f83cb084201240338407079e025c15580fd10e2)))) (q (q (ReplayFast.packedGroup 6 0x13b426e81d100020bfc23e848e831f2f14170855709c6157c2b0855d09ba15440c78111023a06dc1aa87a4836f13b426e811d03aa158423e847f098e07f412f875b0c2606dc23f847d098e082465282a90e8107f62b0847d09061e6c0ab418f8f0a138c26e8545031e06ce177849a831f1e1426e84e30a8a03fc17081b3031e1e5c027838b0412288a0d9c4dd09c615145d387d509da11f40e881fd02420fbc3a4875b17ee1eb4104861310ea234c41b82a902f206cc2ef41fd89ba138c2a284ed03a207f45ce833c83fb158412f81fc8f0b0b8423e847f098e2f8c12a802516e20bbc3c287ed19591e965058bfd0a8d0e8e00187aa85c3155c27184dd0aa216a43d285450412126c407895710ea23ec49585bb08e222e4088811d05c2227441b83a312151e9626e85510b520f0c271856108fa11fc263854706e22f8c12d8025032222fc2ab843d070e319c30c40fb89c611f426e847f01f51e8623e847f0f4a1fd23cdc18f04b507f623f847d098e0a0c0fe871a808f011c5154061854a018201dc92511ee242447288cf10e2226c0d9803a8597249448482cb11ed0c0e000847d0f360c0c3d047c792a61f06236894c83a713b423e84dd03a6332c3b3448791ee23940ef885283fb00044618487125505de0fe818302ee23520fec90b02ea23a2053c0ff19e222fc2b0825d000a07f40538ba3009a2a9414e85e11152219c44a85fd05911cf627684dd03a2000417f847d124a23dc4ad88cf19721cf20dbc1b3036e207a3d7c483090210f45ab81208f5b036406988588f572a143c8c0d901be218a247c89f19aa333c3b341b58002248444a87ab1052230c47688d9065a06d424747498396000423e87908c27000423e88291186184c495445788ae11ac40b46f188e224821f7c003114601b440e429f87de032a0c7c00105fe1374241818f16410a76378829f0e920a723d5c8a901c224823cec959129a118445a4799832209623c8c89f115220740dc88b88f0f101404d478589c613741c3854686e3138c26e8cd30a8907f60fe88a501aa21da0fec0d301be21fa0d3c1fd034d00f61b8851d06da00f42a345378a6e328225bc51b096d1b8e37186f48edb166c5264227810a089a3afc51d09e20d8c2a347558b76203a313c75513910ab615686268eab099c4df473f880603da39ac72d0dab170c39745698a9e15a20e6c6d5039a26ac13389fa89c31384558472b8f0a170c3c342d583060b5236ac1cd04ca098c4cd46bf8eaa1f344d444fb92d225e4135898087cf13ec3cc43dd87ce0f721c4c07d06d60e2233ec73f13210fce31e8977047e260215dc39305760fca27dc2730f950f1e4c5824313e10e561ca83c6837f050c27d81be8ca709fc50746358d1a1ab20fbc391088207da30cc6350f5917b640a880f0bba1f0a2d6c5ad0f5d17a63e782730f3915a62ac83c88ac70804640431380522a64189410b8aae042a29cc503146513163f58546895b147c1088c4a89371b3439a41898312321a09bc13707f9121610e8c80878715442af8cc90001093e3cb824f039d042e2a885610abe0f0a011c02307110106020810a86830d0424242ad88e20ab21a0c6190681121630c89e508be2772228c17f0909111e036817f0621107e2628028862306dc2f483108747107c2f6831085070a0c36a4385995a317c3f84383811215041c5434188da116c4f042ad88da26d20e3c653038e002c0a842498a7209220e1c081038600da141c79105420ab437c409b81360a0c223845112b222dc2338954850732f404d42498a7e087440c41fb8706296a095c0d3025506be4f389da8137026c22884548247087428286b103aa15a40d08154820b1ff43fd410182021caa04dc09b097d040615b86f481db0a9437d409b81da0e141a08b050202048c0fd809a820303b40828101035e07ee1bf85ab101d06be58280c10cf904160768a5d101d03b651784bf020a07ec3f380ed17320492076c1250106166c1a0851d08420e8c0d780370a7e03b417741af8a3a0d0428286be820b12fc141810103f61f9c08284ad01db0e0c56080ed14b609e40604105895a0a0c0fd87e71882041412485c3035d09261c18ac101722a6417741af8f8e10d43a18a1c820b0a0c1c18ac101520d043f384e9020a03e40fd8c410b360bbc10a853f0ac62a640d781371912004c183849b0f82201c3d582490ed913a62a082ee85071f9c256859b06820fd41628c7083f70a0c3f384e908aa12fc0fd8c0117d604920fdc2ef05d630c40fd845289d31f9c11082230506314405d8028895b114c22a41fb8706147456080bb069e293c27481fa85071f9c10e875f05d612fc17784ad10361844141481b8b360d041fa82c4902f11c44a947e78fce205662f87268fcf310465647c78f8e1f9c1ff87f8897f20544ef445588aa205c22d846313c505f60be84be902b11a4235846513b9115622a881480ab019402a4819810600da40bca2708e227a240ac46508d627923fec46508d627423fdca1d08e2274a3f9c50514f11fc662387268fd7146434c47e98ff2170c3fb4431886210a43f5404789c613740238542813b32bc39640438e221d9404e8042834f147c0d385448fab0004197832312911cd665b87d48517325439a828a89cf137c27385468fcb173437e47e185e20c8c18b47df8cde0c5a3ecc5c50e5d) (q (ReplayFast.packedGroup 6 0x1cfa103c2bd0ded07f65358aaf0d6507d605080cc83330a9c0cc864101f9073e64b81910232073a091c21d189a0bbc5cc812283ab146426084aa83a72d6c29941cb83462b6c08b8c6e838b0a9436f406d8a0a01b2061c4ad01862afc1e641c38e960c7c51d839c800300043b6403d800200f20e0c0010a6d06e6000875e836f00041ee41b58002070a0c7c001049105f600087f2808700040214177800207120b4c0010939059e000869e82af000420e4153800207d201bc001006d04c6000835e821f00040e0410b800215ea07fc00107c503ee00086d281ef00041f640c380020fd2051c001014502de0008252814f000412640a18002028204cc001013101de00083da80db0004529405d800213c202bc0010ac900ee01d8044808f0bc418b4045817a03da002c427000900ee6418344802f134c26840058ade0d4a001c3270631000600284dd0aa2169c0028cbd0e9a000401d8017000603cc27184dd0a86151454c8b7c8077001400b895b000a015c1044017800603cc002847d08fe131c668840d0a4e23dc12a84431212043408c89250596226c22388328003001400184dd0aa200ec000810d01d6169c49280ff113600144ad80030aae138c26e82090a8a09f449985bb05120efc3974001807600144a9800110e20ebc00b855d0216000c27184dd00ae15143f487f7059a2cca01dc00512a6000c01d810d0232226c41987c1000a249423f847d098e149c1038cd317c623dc165816f00da0c4201dc00512a621c406e803b106611fc23e84c70a4e00040028953065a011201dc003021e011c002820719a62f8c3b881910075011e00287c6808b0d344a6820719a62f8c3b888f7121205bc0c8806d05b2017200ac7df0ba5000e0028003197a13742a885a70e99000e0028045008e110c077807708fa120c24080a7182e02dc00180b5017e005439e804d02ad02de00284e309ba15445448a990af21fb41c24003800a20cc0538001008a011c22180ef00ee256c19788b5000623dc061894f12122e7c06f80b7004a0e2c2938451124902de002844308fa1374241848102aa054c05b81a48187001400082ff1972074a053c001000a0114023844301de01dc4ad82ff08fa137424184810aa2253405a80bf002a1e745d38945069a20cc061804d0b4e249407f837910a6055c1ad8cb9053501de00288b5000611f423f8cd1098e33345f1852704aa062c0b7819112122e7c47280df00ba00140008323128a331c133888c80bb001447b8a2d15ae06c46658077090d011e0228afd162600a4002847f090603d40748909111a099c0b488e4808b001422b401788fe11f4263855d000a042c000895312b621c41d787a0800b13742a885a9000a011c08d811f002e029c5e582070aae138c27685b9008a01740b340a7808e046c053405d997631646564017978a011c08d805d002d029e2b085510abe00142ab8047022a108c21e83b91295017602e84ed09ba011c0ea848308fa1ffc23f84c701fe04542b0837105de09643b88bcb0369005e002801680bb047c023c4dd0aa216a402e8047000a1abc67888bf0ac2096c2ab84e30b72186202ec4dd0aa216a400280170ac213b426e805d03aa120c23e87ff04be11fc26380050aae138c2dc8371014d017608e804789ba15442d48005008e03fc2ab84e30ac216e402e8cf104b6029e45f861880bb138c2ab85b919a21374656880f05be08542a187b3036623fc4554047800a155c27184dd0aa216e402385a900ba13742a885a908fa11fc2638cd309d232b200bc4dd09c6151400b405d8a8a203a023c4e309ba15442a385a9008b138c00bc5570b72203a002c0fb008e005c08d811d0d5e33c40e588bf0ac2097407f84dd0aa216a400282cd0c31001626e85510b520224103800119de04c414e86cd000a033c0be401781f6011c0c780a7002e2f2c08f8115040e059c5a08cbb080e083c02e804482cf000423e81cb0e921bc42388957106206e44664017831e03ec0538047040e120c23f82e902ce05dc67888bf19860b1c00b87d50f460e8c66f40a7831e03ec02382070ac213742a880a71796047c08a80ff0b5206dc65d82590e920a7437841b789ba15442d48931080e011424d821100b9029e0c780fb19e2158412e8047040e000426e855101fe16a424d8527014e072c3a4829d00061e440bec8c302fa24aa053c18f01f613742a885a9008e081c00b87d5022e029c1aa8cf109ba15442d488bf0ac20974000847d07861e3c2e58302831f03ec2ab84e3031e0b7c5e285bb0e69063e07d8bc5036e253c0c741b781f6011c0d983c30f5e03ec23e84830556063a023c0fb036e046c3578047059a13742a885a919e222fc2b0825b0c31011e0db811d023603ec3578cf1039602140238130836f13742a885a901f607f40db82a905ba2d0465d80b914e10b7607d81fd0552047c668874909c613742a1820917510aa66688cf1198622fc27184dd0a860b7451141fd81f6155c27184dd19a206dc16f81fc836f06dc07d41fd8a861d520dbccd109c613742a1849a8367022454e418f832615842a88b3e81f72f140c7811b031e2f2c0c780ff01f606dc27184dd0a8a06ca0dbc18f01fe03ec4a781b706e20824238895681f713b426e811f03aa04542b0847d08fe120c26387ff01f6334c3b884e904b206d614e81b4836f) (ReplayFast.packedGroup 6 0x2e142f44137833e08442be84ad0372013c1c340a78a3602f410e8485189a029c1b381b9034204dc2bf8c9c82a7142c2cb87db043a28c434585dd01ff0b1428f819f0e8a2a040e883fd02a603fa0a3c72718da0b1c3938c930a160624624851b18d631045188a39040a09fc2aa81af05862cf403686bd0396040c088811504321bbc0aa8013068e1fb41b18405028e127c12089c6835f08442be811d059d062651c8c930b9d056e65b87c882af03a4548413d85ae14ba09cc09918c104c6098874f0c4d04c633e8992818313e406040b3845e191c0598a8c825f10ac0fb41258f7e1e9c150876a824715cc5c440ff8a0a08440e4813503a103061c7833b0d0102f62cc8525057e0f540cf820f07f204c43ca81d081432c0459d858d014102d60e183eb0c8502ce2598562814f31341c3812f024500ee04a80c9186a00ea02ecb9d0a3a2e62021cb750f8900ee1ef80a680470d9c5774017806e140461c4001804608740008207057e0ac400b803b0fda0b4c393403b8dca087416382010dfe00ec390858b0086056c104840480871b9428b819d0402078c317868d0caa1aac07c87070e4e0b4c1cd8c630e2500ee28b819d045e11dc2c381610c8e03040f181830c6218bc32286a10caa09bc05986ab01aa024c38580c501f20e6c30587130ca21c1c2168276802f081c00082bf0dca067401182e304020ac401d8017147e1c842c3851502c203040f184b30c6218bc350868d09460c341a084bf008610fc21283210fda1a0c38386ff14f61c4a00bc2bf0dca008c10382df05c6166410082b115ea148405a815b190e04ec0b380130016005c37f851700ba1cb40fe86ee80bb31e4285805d082e0d1a00bc0b505c60b7c643813d001e004c15f815b15ea10fc15882070002008c01d86e5033a08bc10087ed04fa1c2c1d287130b12291425f83910ace109400b81e30c6a18ba05ac023042e087462e84cf008328e405a403b843a2a22011c001040e0b7c15f82bd05c6080415880230dca00ec21280bd0082309c07f816b190e2bd42c58c0500262d3207fc19d18ba1c840a2851502c2078c3c1862f152e175438386db15a61cb2020c0010046101419082bf057a1b9416f82e3138e1e0c0b38043040e00041588201057e0af437280230e1616240ce84b301821c8417180bd080a0d042da843f05be127c11082230a3600ec2128321045e16541638599031212c41ab827d06de0c3401487130382033c1c8804107b20ab434386850c661a3420884d509ae078c0f286b904ce01542b381f51329030628a8161094102f601d80010046101419082bf057a1b9416f82e31512271c05e8043032a133c51c8ca6817b12340c38c8702ce12d40078283018210e40e9404398ba1c840b08a0708e6270201dc0010046101419082bf057a1b9410382e308aa12fc2db85b50112309c01d848d0452291c39d82370e4205840d7846b141100ee20284bf184e14fc54c8c410af232240de40238002081c15f82b10fda008c3c98c69087e1c4c38386e5045e1654213838f0dfe1b6c53b833f0d221a54224865d0e3a0a2c51c82a50e59008e15f848d0fda000410382df057a0b8c10082b116c600ec51c86db0dca1034011819b0682319421f8713008602f4382870307ee1c0205ec72709ea1c72021cc23091a055c62e800b001e1c440b38c5714dd00ee3f682bf16c61234000820705c610344e3872d054a172436c4023881a008a000c207057e0af417182010076000457a8043017a03fc0928a7509b615dc16640ff95ea080464582cc817b324c05ac21d194d010e0008af500760dfc02180b5072629d407f84db14c2133456781390436085c014837f080602f415d4139817e04e205ac043000200ec15f82e3016a04962468b6308160d02021c00105be094a000c2bd0b3216dc2da829d0002010c634824c8087000414e8223043a00ec171844f086e1b5a000c29d19160b7c10e85b70076081c15f82bd05c60804141829b0596080410e82230086062409d859900ba113c0008417006e0492021cc8b0506166463482cb062602ec39f804304910a6e15e829d043a322c14182df00760b8c29f829b05522a6405d873e85530d544e3429b840e0afc15e85b505be0b8c100821d05061b940a2853d053605ac6438c0500260c7214dc1890e4100ee15582bf0076123405acc93194d00ee15582bf05be081c3f682bd05c6087405a803b191606f61418201138e0b2c1c18af506ce12a205ac2e3043a0aac15882bf05be081c29187ed057a166410080ef05b216d4225829b05520874117828b0cb6175c3218201059602d40de870d0d5a1c520dec22f05161b940ce86590c5a1b6c27f81bc8553087415442d995ea1b1c2a7855b1462096c166c28305971c840a286e485572a6414e42a9849a0a0a13ec52304fa112c1bd429d94ba329a011c7ed0b1a16dc290851b00460d0214dca5d080909f615f829118aa1b1212ec52318aa106c64f425985460a9439941c381422aaa011c0230385094e365855b160d06ee15081ba849b088c10e82e306fe02fc09c85010216092601b812084132bd429083e083a71c4409041898b16146c2cc8c5d09620be418e86070381059e0c381d282af06243cf40b58442088c10e852115ea16643888765008230ec0c48c5d098214f40e0802902ae059c52a8401016a))) (q (q (ReplayFast.packedGroup 6 0x224c164803904ea0e9c34488fc80f701ec008888104ca09ac05ac8fd14a2235a052c81302fe05cc0c0817911fa235c49488c1187a04d40998689094a092c1cb8056803f005445386610c020044440801f10ca023c1d78c3e81230f4c3f0401f8cca0054453801f11260054453811508ce248a00fc6030022220423d84790f8a024c28683d3007e249c48b8031005e211c1b98826802b199400f8091123e0ebc00a886480eb1984335801d08ee11d4014816f004201a403a884711d6075c2e08928812303cc609801e808f0044440832d06560cbc48f891b125203cc043818b01e200ee46b803384ce23f200fc6610c020044440801f16be219200fc665002b0044440847b08f204640868827112600bc049803e802303a400a820b112602440088913003a11dc59d83cf003e19c43f0891707d2247c1d78b6901c1007e00a820b11260244008891308f611e431280e1123e007c1d989230ba200bc08e8826802b229c58d88650022244c23b8015123e0cb422e83af01ae249c33286610cde180401c8c3f112602341cc867b079e011c48b401586aa009a008c01512360044453846f08c2062448f40118076224c58d8865006623ac40980e516762c04008800f0012032449480a5018e23f43d48621185e17f405a40c996760f3c072803311d6005448d807508f211dc23a8181066614c406784b9123e1a9c22c866f124e0c5c14f8916818f0024007801110ca204c05288fd0f5205fc06f8c2f118102d65f488c0814b0e7c57481f1016e163c605403b802a246c1058be701aa229a00ac015123e204c55580b500220eec183402788c6249a00ac03311d6007406488a7004e2c6c43280a501ce23f401d817f00e20c9c00a85e1079e17f41ff80cd011a30fa00ac47908ee0c9c00a40a5963600a451a8083024100ee48b82f516a21174493402782de009c01280c9114e00cc475847b08f228d406380cb1636224c004808d013e0f3c432803b11fa300c527892911ae0cd4052852d108e00c401f40c9806623ac00e847b08f2039460f820b010e05bc4498b3b16022c6c1e78009011a027c01d88fd1806293c49488d7066a0294423806700621b02052c47b03b2029448b403b90ca00240b7847708ea00ec49481910316230446b82430c36076c0ef8059108d00ee4328009079e224c409847908ee0cd406c86a70d5219bc2fd861d062e0eb406f89171246230418580f68067032406988fd0066229c0728c1f185205bc0c68929118200ec48f80d90d52187406f80e99636219201dc03b15f500ce06480d311fa03a45c5886508e2247c0ab8b3502de06344498033118103a6064803b08e2247a01dc0e902ae30a40b7803b1251034e0c981488193034c453891b01920356237891e8193034c45380d511fa246c00e847b08f203a40b18929032a075c01488470102209c016819901922e2c0468865000e0e9c204419988f20f3c1f283e9124e245c1ae85f706b1058e0748073003a11ec23c81830666058c460818d0052187c0408847104e14ec01680cf007e023406441638306033c59a8b8b11262194019c03301bd034e06a88fd02c6247c1e580d312520b54321803b88ee11d401d80cf0b8219d20b1c08501ca035447e891b003a11ec23b83310e7600a446b816f032a24a406c86a70d2e199c01085e505a201a40b18827108e076c5e840d5832607b448d8085114e066406a891e833311840c4c355124d052604481ec81c30cb406b40df88f611d4121814881bb119c45340d988ee11d40c183350975035e23c8475075e0c1206ac91b010a11bc45340d3830e2a9a067c3e9122e007401d8329182902560398071123623ac0c38a9080ff11cc48d403b88f211dc1e783e9122e0ca418b401f88ea0bec48b83e915f5007600e88a701a6220406c8865012a037c47e80e1123e007c067881308f211dc23a8b8b00760fc41e783a7077a245c5f78912803b0074105888101a20434432401d803a23f406d80d510ca2c6c440401d81ae2194068888101ba247c409801d06fe02d200ec89301ae2194068888101ba247c048801d08f611e40dc882700fe069435385e5007e00c442381890332235a0d2cc3d1252007c00e847708ea06920dcc89301ae219406e891f187a24a4048801f003a11ec23c847708ea00bc2e886a9034b12e40d28c0881af046c08c8923104e2c6c44080d7123e0d440d7c235122506960c98c98833f0434449419988f611dc0b181db00b20024555418980f229420adc969047e25920a1c80915ce2042003c00717a500160a184f90009028e051845f06f9054e0fa864316362db20a0c153152e050409b815a82a7054c09b87cb0b8e1fe20a9c137002628e43e583e7161e1bbc115875d0fde06643bc4147845606620a0c1370b9a1f2a09bc1370e2628e42ee844506fa1c7209bca5d0e0d040e15f8c4481ff10e412e40c1801a002402681a48027142c5968012814f0904377401398f2324c38386ef0ae610e4212801314721c4c1c0871d01470df422d80c081330264051812080271c9c2858597002616c4053821d146231043458555039603fa053c0130b8e1bf2009c7271926142c2cb814702a6312428d8c6b18da31045188a39040a16d42aa843f014e09fc09b82c3167a01b435e81cb020604440a0821902aa004c1a387ed06c6101424f87d10f96) (ReplayFast.packedGroup 6 0xb8c00d801f0042009c00e813b0dde11940ad8265130e0444016c29512e200ae14486f6804f0b94171801f0042008e00886ee80432d6c1078184803f061c17282e302ce095c3148215041e292454a8a39101d00764bf898904ca25aa00dc4fb003625f4133896c803709941318966801b1afc0064019965e28c41134015852608e4580401187e617aa006ca030d7e26c41338a1280170634553400388f211ec008888100322194047800b123e008c0ee86050ba200ac00a8913003e204c23b800d06ae000c48b82f506d60d8442380210062209c4498c2b173a2b0c08b83c502fa06841cb400d88f211ec00888810032219404785d1003e2e64413802d17f6211a005c00d0016211c5fd801e801b007c0058847004e245c00888810032219423c847706ae0db449383d7063619dc3068aac801711e423d801111020064432808f001a209c01685d10c0a17cc01f8027122e007c00e801b155a014c1e7830f03b60a640b7815d11ae05945ad800b118202940bd88eb036623f200dc01111020064432808f001a006c4134027801a209c0088881003221940478015122611ec23c82f500420c741e78027108e00b45504027801a209c00f8bfb00430044440801910ca023c00f835706d6211c00dc063005a006a006c01111020064432808f002a244c00f801d1026020c00683a7005e0f3c5cc8b9d00ba0d5c00b804d0a0a02b401085f9125219bc01989171922009c0f4403388f211dc1948314805f00341d38011110200645f08864801b006443280111102003433b860d181e2ab2006c0151226007c5618917060e00340108929065211e423b8bbf0629008600f8015122630ac0d8808300322194008888110260bdc46080210c4217f41ba824311fa03d460140218032219423d847502e22dec05a4019803200540d74019802a244c0088881123e008c0198827005e248c5ee8917064e006408d8677114e18343e28020806700cc0118015122600444408ac30232044c48b88a711260c9c0218018805f119c01788a68067005448983c1124603740198827005f067c0118011110211ec23c8093005e174430281dc8067005448983c11246119c08c88a680470f3c011402781060bd4577849306d20d840bb80368047007c00a8913002222041e883d3124e008c48b401f803e01fc453401f802a244c013891f12360044440801d08f611e407980391126024c01d882700de00bc2e8803f0bf2007c4238079005205bc01985db10ca0c945a98495122d007e00888810126007a019c47908f6004444080391126024c01d8827005e174448d806f004e247c00e802502de176c0198333125100ee01d811910c900ee013891f00760e9c02383cf16e22fc2023c01117c2220201dc0271616247a01cc111123611a4491402788da246a00fc069002a244c0088881003a11ec23c85d1003618141ab835b018a245c1e78aee803711ec23c8ad0803311e423b83d3062d005600a8019123e0384432801f0032247c23a8479002a0cb418283ab124603844328011110211dc08a88930126009c00d8916804f2fb45ba80908037006c00a8019123e0384432847908ea0cb418283ab1246046c4538011110204544498093003a11ec2648b99108e0e1c4138753006202242e8803f11d617cc2ed85e70096080c029401b802a006448f80e110ca11e423a832d060a0eac491811b114e004444081151126024c23b83570006245c2648367108e249c1e885f48033005423c84750032229c07980270036006600c88650022220401c88fd01ea198a01cc01910ca0054008888108f211d401c892307660c1417d8be1065e245c13383cf125228f446b4039808e209c035803912360044440801910ca023c01d832f12520e0c47582d706021f5a023c2710032219401c891b0252007408b8b9d1732224c1ab804700760cbc1918929122e13241c18847059e015201dc01d027a00ec4758183070624a2023c51d102601c403288eb108e14fc1b281b480770b6c3c040398032219400a847908ea1c3c1d9834d1246209c08e8473114d0066077801508f211d400c802798260c12010c1151125007e48d834d0696209c08f892280330c8c48b80190037011c453401981de2adc01340158cca189433085f10c2a180400a88a70032006c196832b065e0c8c48f891b1252245c00f88eb00422194019807d0106211c413805317fe076c0ef835702da235a019c011110203bc1a7818b00750086008888106ea32cc11d8273187a23f200fc0190646245c19789290656246c33285f10a822e3c5ce838906ae209c5ff88468033005445380111102007c48f801910ca03bc010807100e60254475891b11ae06cc0194021803221943308015114e007c48f86250c2a0044440801d004205bc01c88eb02fe05e447e88c104a22af4163812a80730074330802102de007c48f801910ca03bc548891b003e247c00c886501de01d4040834d104d00663308015114e007c48f86650c060044440801d08f611e4047803f00562ab41e78019004200e4052884711d600b4413808100f62a7447e407b802222040bd817504ca230446b864d1219006600a88a70cc2180433586230022220400c807100d601cc4758827123606cc1ba88fd0476037c0e388c0807300444408aad079e180400e8021014a23ac03d890d0522)) (q (ReplayFast.packedGroup 6 0x6c2708297152e009c25f40258042008c25f80230042006c2708231052e009454b802788320d02012c0230042009c118801b0a920094014802d03e6014404d402d8046006c34c4029804208c4011801b09c20a5c2a484e70a02107c2a38abb01f6017c0458035017e096c12f814d09220e5c2b48168804f08c4011801b0a920094270802714b100960128029032d009e11882bd050a2c1a010c027017e0082014c029069e1e62013c021003608c401184e1052e1524273837f0b3a096c12f819701ea2b840148b6f00ee06dc5f9854d17f20ddc60581a900be2bac04b40218462098456f825a8037006c0178a9704620dfc2ce802100ee1e4c65640218042305c00dc023097e008454b802d004e04541188a7d06fe1674149829716f206b4277801b0b6a015a016c02d005f008405c8a98804308c412d802104f62a62010c23104b60084011837f005a146c56c8039050a08942618505005e150c52284ca807308c412d802118860894142403784f61c7a011c023046200c415e80110a122cc4384403186fe28c404e402f84620dfc03682fd0296144c09f402386fe008a016ca97195900ae118829715c2038c2074027817e10f2011ca310e6900860c984f6803f03bc54c401d80020fea00dc4150d6d00660128087010a131200ac51b09090046173800705d1003e0908419024d002e5c381368013203c51c801314ba1bbc39385c50bda1dbc40487f9033606ea003c009000e03ac171811b021a002c2d78a99101d002e003811b001631043ec872680170b8c1728085000e2c6c08d80eb00161cec006400b802a002c110800e80170b8c17280071636004400a81cd0016085c0074015810a001c075873a80230b94008800f02ce085440740118442203a004c00705ca0b8c08d8b1b188a00240e686e90019003e171800716360b94075846915221d62004c2e3152a31140b58215194d001e171800703560b942078019001e0a54004863b042a2c3c4078111146d002600382e305ca006c00c840f002a003c14a81ab001200440c6815500822bc2004c2e300120b940e680a7134a023c0688287058e0444055800d0bfe168c32f82ae801f06ac0d1800e802b0b8c00381ab05ca103c00c8af9001f0544011400984160052003c019000e084c10a820f0012329a005c7430b861714092400985ca0b8c51c81590466008a003c02b001e006417282e3000e28340048a9502d627d40b0802105c62a54652880a8013009c4074007801e006400d82e505c60b1c100800b003e00741178c95028a195c003800916b6004430c4009810a07344fd80e5167609a40048a1907960fa425787230b861c92004c90f000600241d88afe801302bc4f7818d0051001e48789110006036c54a816b039a27ec072820b16762c04050826902be26e422685bd001202342b3805b07ca0a7c35d89631432285c1d4803105e6001a00ec01d152a05ac58687bc803b02140168011031a2d6c00e402d8f16170c3c6401d839a0394014400b801e002c053801a8017006400d82e505c60b1c0b3866904ae00b44ce817502c2002c4d983cb135e11b400e89ac8017090406d82770c9e19cc017800b135d00be19a84e5097900b612080db011e099c0168a05030609dc32585fb17ad00b61e58a0108da1d6400ecc37029e309a007c01b006e00ac007802f048200b43bb400f80320b94171801f0dde00445ad81cd1602003c00e81508057006417282e3147200ac00f801302b2008a015c019005500de00c82e505c62834015877700320b941718a0d005e00b415082a30e6e007610e801c805f0b94171825b0ab61cac3c4801c805b1dd412c85c9043a1dca015c01b05ca0b8c0098a3902b2095c31e86ee803b1c643bf401980320074013c221010a1c5a00eccb10bba329a00cc0190039008617282e3043a1e24624855b04b60a0a00ec6f7056a1b9200cc01905c6080410a820f003a007c6538cb11472177401086ef0fb22a5438e86f70db619e4024402180421bb200fc2e505c619a400f81cc803b083c10a821305ca0b8c00e825b081e08cc2ad8a390c6e009c0158100803b00741078215194e17743c140218dea1b64123871a803b0854658401980360b9400c8215003a0904010840f161e29942ee85ac80430b9400c801b003a09040108a1b0ab6096c377402185ca006400d801d0482083c10a8213020200841198a39004e00ae2e284a6804f0adc0e2873080431bac15b86f2803b006410a801d04162cec53f8b1f0fb2040200ec01b04ca0b9417181cd003e008412286ee8033098c132801b05ca0b8c00c823b0482090c00e873916b6073200ecb01001e18ec01389ea80330b9400c840f0ddd006617282e300560ad430786e106fe096c36e80190ab60074373402b85ca0b8c3bb82b90dd61bec12d86390ab61be400ec7890b921b8a00dc02b05c6006c1058b01013e0a4c0048b3b005a0b9400e85b3010a098c4b88289006e01640178776806f085458f8101006717143e1402b85c6006c1058b01013e0a4c172802d003a16cc015896e805f098c0f08960805b0b94171801b160219a400786ef0022009e0a8821d0026329a00ec01b010a039439d401b85ca0b8c00d801f00420074013815b0ddd009e01782e505c6006c013801d0276061c132898501e62a444c1802d08d204444c3402f85ca) (ReplayFast.packedGroup 6 0x1580290002001400180070f061bbc2b6800b00460afc5638b1f089610fc38584fd0e25001e01485c9005600140018007017a002a000c0050056008400180010b160024005c0290dee00543724001804200ac0018599000200a437b80150dca008c15f8009163e2b24006855b0e16003c00581f90e0e02fc30b869280030004393400f807a1c9a006c1a70e4d00266518726800f141439340038012009a000c003003a0034000859d002e0874003801300362c5c084829318ae15542ad812102720042006c2150006005c0068001000e00441da8adf0bdd000e54c80190002001c1748017001a16c410a82230c22003c009859b0006007a006c02f0019007e01a8b2b0f650076003821d18a2007c25f400d801a00740024003802e088400381fb031e000a00ec01704460004003801d0022112c009800e801b0004012851b001900960168017000e1e1c009821d0002114c5958024805b00b400b8223000e10141c389c6805b147400b82210002001c0088405020a271c009802d0a7e07ec2cd81b500060074397402f800200ba00bc001002e00be0f580048033000400381b305d1005e00082210032005c6048010802f006410e822104460004003802f086e00142cc87890a360024008854f0ab2296c1e4801702421d94388830902a21f8c2a08783138d00be0008007005e02ec54c402f96da1e2404d401984460064000c0010009009636f80ed0051008e15f85250019006e083801280130024655400d804e16ec004858d001a1c2c014870700161bda006c5bf0b761634227843700562a540068011000e14d42a484b704a900362dd854f0b3216340a985bf0056113c00682eb0442088c00d8a9d097d006e0d98a5b0729003654a858505da05ac098846b001900260108009194a0092004c02b18fe1c4c015855b005e006c01480230722164c2ad802f0b16160c21586ef045615b40978b190ed22cdc23b80f9001100be15e8af880471634385401b857a29640d4802309c2006c1a18010801f30b410e8ac08007000c007402d80061ec2015c003013900a6001872c804b000c3944013800610f2005c0050b3200843938433002a002c1588a950ad60e342c886e50e4208bc06185e30db61b3c0f7400b802a172c21980050b320084393856b045e018400586e501861b6a005c6fd057e1b92002c73500070094001858d000a004c01b8a5d005200fc3b180b1001500a600280130eb9000e002801300061d82012c0310b8e0014009876e800b00c4002843b0a7232da002c707000a00a40128a97196d00a63778037005500160028a97004d0016377800514721c72001c031006600a401d803f0006322c22083cf002600b43ae8b6b14cd00b601880330052164c1c8803b007e00e4001c0130006002e51c8766800700a4153802d147210a4356868f0cda000c1e78c8b080a146c281823b0b26004c00587ef0b022d1440283b7024608f44f84003879e322c202851b0a0608ec0098003005e002c3f78581168a0edc05483c70ca500b601486ad0b2608ec02088090d2a19743478037101a08ac1598123005a1f0a020c01310122974017403988ea00e201fccb7006100ee01d8030805300a401dccb7152e1bba014ca39006e08ec01440398b1200e2012c037004900e62b8854a805f15d4283802e806f00c46368cb6806b182451089d88067171c0184015995e005436a80330d36197436886590d46329436a851b086a10bc38e850118e6151458e8720806708040008145152a1c8200cc0370021005636a8ca5050e0a8c15280330dde006400086db0a36313400a8039190a09e401b821f009e1ac40a780350b16132a01ac37f0b321b2c01a844f013212241d080b6807304b40e78aa2806b14140608af706fe146c2cc87ed18d2273c1c38b990216021c12781208033146c3c48a950022156c1388019006a1da200cc50518e216942758018806b0ad405986da806700cc36a85cb03b60a1c31587d280670a9415185a1194a1b5428d85c90b9606742c884770a2a0ad40b0858700721a9426c8ab9006a12cc0194039856a08bc0ce85d90c92079c535826d04de019c0bf820c806b02cc3a84033866e146c2cc81db050e09c416187890dde1d445bf810f190100c600186fc805f075458a8496805b2b2c0a0402b947200a601487b9004a171c01280030bd2200c00986b5058220043b181470ef500a600187cf0052000c40082a1045a17a407e863f056500a60098762804f0084393402580061f3a010c5c90fca000c396400b97022a2c2a240098b122b94209400394ba1c1c51c80030e3a297421887130ade028a001c00b18da1c9c00480030f6a03fc01940038006002663687270b8a10e460e8a3914ba002c00980090f6e1d1c0ff87ba801331b4393850f0872307452e80130b3e0ce400481430ff207fc3b740098872307411685950932137c2d58553084203e463687271472004c3648103056228a414786590cfe1c72001cc6d0e4e004c001875701fe1b0a001c49909be10e42d58553084203e460e822d09e631b439385951472066c6108003051a171432c865d0d3a18b400484d900420a041a481be80431f7407f8808801310e460e8c7518da1c9c51c85110a5214ac245800902061df200dc0230042009400d84e10056009c022827b0061009e01082310046)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17605 : (runProg 6 (evenMask 217) (s17605,get4 s17605 0) p17605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h48 h60 h64 h78 h79 h91 h94 h100 h102 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z4109 u15 15) u60 60) u79 79) u124 124)
  have u66 := (R (R (R (R Z4110 u15 15) u60 60) u79 79) u124 124)
  have u3 := (R (R (R (R Z4111 u15 15) u60 60) u79 79) u124 124)
  have u67 := (R (R (R (R Z4112 u15 15) u60 60) u79 79) u124 124)
  have u27 := (R (R (R (R (R Z4963 u15 15) u60 60) u79 79) u91 91) u124 124)
  have u38 := (R (R (R (R (R Z4999 u15 15) u60 60) u79 79) u102 102) u124 124)
  have good : Claims4 f s17605 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5825 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1182,Z7600,Z1182,Z1182⟩,(R Z2266 u60 60),Z3420⟩,⟨⟨(R u68 Z372 68),(R Z6193 u94 94),(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R Z1443 u91 91) u124 124),(R u121 (R u117 Z2550 117) 121),Z3712⟩,⟨⟨(R u78 Z632 78),Z6498,(R u78 Z632 78),(R u78 Z632 78)⟩,(R u38 Z1723 38),(R u117 Z2780 117),(R (R Z5015 u15 15) u79 79)⟩,⟨⟨(R u4 Z989 4),Z7119,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u48 (R u38 Z2044 38) 48),(R Z2998 u124 124),Z5308⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5978,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1226,Z7788,Z1226,Z1226⟩,Z2346,Z3493⟩,⟨⟨(R u65 Z428 65),Z6298,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1505,Z2635,Z3787⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z6550 u94 94),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,(R (R Z1815 u67 67) u100 100),(R u117 Z2843 117),(R (R (R (R Z5048 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u117 Z1056 117),Z7223,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u121 Z2126 121),(R u64 Z3173 64),Z5406⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6050,(R u65 Z218 65),(R u65 Z218 65)⟩,Z1300,(R u48 Z2402 48),Z3568⟩,⟨⟨(R Z490 u66 66),(R Z6361 u94 94),(R Z490 u66 66),(R Z490 u66 66)⟩,Z1594,Z2693,Z3854⟩,⟨⟨Z864,Z6618,Z864,Z864⟩,(R u117 Z1911 117),Z2904,Z5086⟩,⟨⟨Z1103,Z7418,Z1103,Z1103⟩,Z2180,Z3263,(R (R Z5584 u60 60) u124 124)⟩⟩,⟨⟨⟨Z334,Z6122,Z334,Z334⟩,(R Z1340 u94 94),(R u48 Z2463 48),Z3613⟩,⟨⟨(R u4 Z564 4),Z6426,(R u4 Z564 4),(R u4 Z564 4)⟩,Z1638,(R u117 Z2741 117),(R (R Z4921 u15 15) u79 79)⟩,⟨⟨(R u27 Z935 27),Z6890,(R u27 Z935 27),(R u27 Z935 27)⟩,Z2004,(R u121 Z2943 121),(R (R Z5162 u60 60) u124 124)⟩,⟨⟨Z1146,Z7476,Z1146,Z1146⟩,Z2220,Z3355,Z5753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5861 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1205,Z7623,Z1205,Z1205⟩,(R (R Z2292 u100 100) u124 124),Z3427⟩,⟨⟨(R u68 Z379 68),Z6210,(R u68 Z379 68),(R u68 Z379 68)⟩,Z1450,Z2581,Z3726⟩,⟨⟨Z645,Z6518,Z645,Z645⟩,(R (R (R Z1761 u66 66) u100 100) u102 102),(R u117 Z2786 117),(R (R Z5021 u15 15) u79 79)⟩,⟨⟨(R u68 Z1004 68),(R Z7128 u94 94),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R Z2081 u100 100) u112 112),(R u57 (R u27 Z3015 27) 57),Z5327⟩⟩,⟨⟨⟨(R (R u68 (R (R Z174 u66 66) u67 67) 68) u100 100),(R Z5990 u94 94),(R (R u68 (R (R Z174 u66 66) u67 67) 68) u100 100),(R (R u68 (R (R Z174 u66 66) u67 67) 68) u100 100)⟩,Z1234,(R u48 (R u38 Z2350 38) 48),Z3506⟩,⟨⟨Z440,(R Z6310 u94 94),Z440,Z440⟩,Z1513,Z2660,Z3794⟩,⟨⟨Z758,(R Z6561 u94 94),Z758,Z758⟩,(R u4 Z1828 4),(R u64 Z2864 64),(R (R Z5052 u15 15) u79 79)⟩,⟨⟨(R u117 Z1064 117),Z7244,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2140,(R (R Z3206 u94 94) u128 128),Z5414⟩⟩,⟨⟨⟨(R u38 Z244 38),(R Z6062 u94 94),(R u38 Z244 38),(R u38 Z244 38)⟩,Z1313,Z2439,Z3579⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z6374,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,(R u64 Z1615 64),(R Z2715 u100 100),Z3873⟩,⟨⟨(R Z888 u2 2),Z6646,(R Z888 u2 2),(R Z888 u2 2)⟩,(R u38 Z1931 38),(R Z2910 u128 128),Z5113⟩,⟨⟨Z1115,Z7435,Z1115,Z1115⟩,Z2186,(R u64 (R u48 Z3278 48) 64),Z5613⟩⟩,⟨⟨⟨(R u4 Z341 4),Z6138,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u27 Z1350 27),(R u64 (R u48 Z2468 48) 64),Z3637⟩,⟨⟨(R u68 Z581 68),Z6442,(R u68 Z581 68),(R u68 Z581 68)⟩,(R (R Z1655 u94 94) u128 128),(R u117 Z2745 117),(R (R Z4936 u15 15) u79 79)⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z7042,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,Z2009,(R u57 Z2951 57),(R (R Z5184 u60 60) u124 124)⟩,⟨⟨Z1156,Z7483,Z1156,Z1156⟩,Z2224,Z3373,Z5762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5872 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1212,Z7699,Z1212,Z1212⟩,Z2316,Z3445⟩,⟨⟨(R u1 Z392 1),Z6246,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1495 u94 94),Z2602,Z3738⟩,⟨⟨(R u78 Z682 78),(R Z6536 u94 94),(R u78 Z682 78),(R u78 Z682 78)⟩,Z1782,(R u53 Z2810 53),(R (R Z5030 u15 15) u79 79)⟩,⟨⟨(R u68 Z1012 68),Z7191,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u57 Z2095 57),(R u57 (R u53 Z3110 53) 57),Z5346⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6010,(R u1 Z186 1),(R u1 Z186 1)⟩,(R u121 Z1268 121),(R u48 (R u38 Z2359 38) 48),Z3539⟩,⟨⟨(R u78 Z467 78),Z6326,(R u78 Z467 78),(R u78 Z467 78)⟩,Z1553,Z2665,Z3806⟩,⟨⟨(R (R Z809 u79 79) u112 112),Z6582,(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,(R u4 Z1836 4),Z2878,(R (R Z5056 u15 15) u79 79)⟩,⟨⟨Z1076,Z7261,Z1076,Z1076⟩,Z2152,Z3211,Z5519⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u102 102),Z6082,(R (R Z277 u66 66) u102 102),(R (R Z277 u66 66) u102 102)⟩,Z1328,(R (R Z2450 u79 79) u112 112),Z3586⟩,⟨⟨(R u4 Z548 4),Z6390,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1620,(R u53 Z2726 53),Z3879⟩,⟨⟨(R Z911 u66 66),Z6666,(R Z911 u66 66),(R Z911 u66 66)⟩,(R u38 Z1942 38),(R u121 Z2932 121),(R (R Z5124 u60 60) u124 124)⟩,⟨⟨(R Z1124 u94 94),(R Z7448 u94 94),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2196,Z3319,(R (R Z5640 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z351 4),Z6154,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1394,(R u64 (R u48 Z2473 48) 64),Z3644⟩,⟨⟨(R u68 Z589 68),Z6466,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u1 Z1663 1),(R u117 Z2752 117),(R (R Z4950 u15 15) u79 79)⟩,⟨⟨(R u4 Z973 4),Z7057,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2018,(R u57 Z2955 57),Z5192⟩,⟨⟨Z1163,(R Z7526 u94 94),Z1163,Z1163⟩,Z2235,Z3382,Z5777⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z5962,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1221,(R Z7736 u94 94),Z1221,Z1221⟩,Z2325,Z3472⟩,⟨⟨(R u65 Z421 65),Z6270,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1499,Z2608,Z3763⟩,⟨⟨(R u78 Z689 78),(R Z6542 u94 94),(R u78 Z689 78),(R u78 Z689 78)⟩,(R Z1790 u3 3),(R u117 Z2833 117),(R (R Z5042 u15 15) u79 79)⟩,⟨⟨(R u53 Z1027 53),(R Z7205 u94 94),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u121 Z2119 121),(R u121 (R u117 Z3142 117) 121),(R (R Z5379 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6030,(R u65 Z208 65),(R u65 Z208 65)⟩,(R u121 Z1280 121),(R u78 Z2384 78),Z3547⟩,⟨⟨(R u78 Z478 78),Z6342,(R u78 Z478 78),(R u78 Z478 78)⟩,(R u27 Z1571 27),Z2689,Z3835⟩,⟨⟨(R u65 Z845 65),Z6602,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u53 (R u38 Z1874 38) 53),Z2895,Z5074⟩,⟨⟨Z1093,(R Z7353 u94 94),Z1093,Z1093⟩,Z2175,(R Z3258 u128 128),(R (R Z5563 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z6102,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,(R Z1336 u94 94),(R u48 Z2459 48),Z3594⟩,⟨⟨(R u4 Z557 4),(R Z6410 u94 94),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u64 Z1624 64),(R u53 Z2736 53),(R (R Z4917 u15 15) u79 79)⟩,⟨⟨(R Z916 u66 66),Z6690,(R Z916 u66 66),(R Z916 u66 66)⟩,Z1982,(R u121 Z2937 121),Z5148⟩,⟨⟨(R Z1128 u94 94),Z7458,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2210,Z3339,(R (R Z5650 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z365 68),Z6178,(R u68 Z365 68),(R u68 Z365 68)⟩,Z1431,(R u57 (R u53 Z2524 53) 57),Z3671⟩,⟨⟨Z599,Z6482,Z599,Z599⟩,(R u65 Z1698 65),(R u53 (R u38 Z2759 38) 53),(R (R Z4977 u15 15) u79 79)⟩,⟨⟨(R u4 Z982 4),Z7096,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2026,(R u121 Z2979 121),(R (R Z5274 u60 60) u124 124)⟩,⟨⟨Z1177,Z7584,Z1177,Z1177⟩,Z2239,Z3412,(R (R Z5787 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5836 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1183,Z7601,Z1183,Z1183⟩,Z2272,Z3422⟩,⟨⟨(R u68 Z373 68),(R Z6194 u94 94),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1444 u91 91) u124 124),(R u121 (R u117 Z2551 117) 121),Z3713⟩,⟨⟨(R u78 Z633 78),Z6502,(R u78 Z633 78),(R u78 Z633 78)⟩,(R u38 Z1729 38),(R u117 Z2781 117),(R (R Z5016 u15 15) u79 79)⟩,⟨⟨(R u4 Z990 4),Z7122,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2066,Z2999,Z5309⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5982,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1228,Z7833,Z1228,Z1228⟩,Z2347,Z3495⟩,⟨⟨(R u65 Z430 65),Z6302,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1507,Z2639,Z3789⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z6553 u94 94),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,(R u4 Z1822 4),(R u117 Z2846 117),(R (R Z5049 u15 15) u79 79)⟩,⟨⟨(R u117 Z1058 117),(R Z7238 u94 94),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u121 Z2128 121),(R u64 Z3174 64),(R (R Z5409 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6054,(R u65 Z219 65),(R u65 Z219 65)⟩,Z1302,(R u48 Z2403 48),Z3570⟩,⟨⟨Z493,(R Z6362 u94 94),Z493,Z493⟩,(R (R Z1600 u79 79) u91 91),Z2699,Z3861⟩,⟨⟨Z882,Z6622,Z882,Z882⟩,(R u117 Z1914 117),(R Z2906 u128 128),Z5087⟩,⟨⟨Z1105,Z7423,Z1105,Z1105⟩,Z2183,(R u64 (R u48 Z3267 48) 64),(R (R Z5585 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6126,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u27 Z1346 27),(R u64 (R u48 Z2464 48) 64),Z3620⟩,⟨⟨(R u68 Z574 68),Z6430,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1640,(R u117 Z2742 117),(R (R Z4933 u15 15) u79 79)⟩,⟨⟨(R Z940 u3 3),(R Z6992 u94 94),(R Z940 u3 3),(R Z940 u3 3)⟩,Z2005,(R u121 Z2944 121),(R (R Z5169 u60 60) u124 124)⟩,⟨⟨Z1151,Z7479,Z1151,Z1151⟩,Z2221,Z3357,Z5755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5866 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1207,(R Z7633 u94 94),Z1207,Z1207⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3428⟩,⟨⟨Z384,Z6214,Z384,Z384⟩,Z1469,Z2582,Z3733⟩,⟨⟨(R Z651 u79 79),Z6526,(R Z651 u79 79),(R Z651 u79 79)⟩,(R (R (R Z1764 u66 66) u100 100) u102 102),(R u117 Z2788 117),(R (R (R (R Z5026 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u68 Z1006 68),(R Z7132 u94 94),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R (R Z2082 u100 100) u102 102) u112 112),(R u121 Z3036 121),Z5338⟩⟩,⟨⟨⟨Z175,Z5998,Z175,Z175⟩,(R u57 (R u27 Z1239 27) 57),(R u48 Z2351 48),Z3530⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z6314,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,Z1515,Z2661,Z3797⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R Z6562 u94 94),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,(R u4 Z1831 4),(R u64 Z2868 64),(R (R Z5053 u15 15) u79 79)⟩,⟨⟨(R u117 Z1067 117),(R Z7248 u94 94),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2147,(R (R Z3207 u94 94) u128 128),(R (R Z5415 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z6070,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,Z1316,Z2441,Z3582⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z6378,(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,Z1617,(R (R Z2716 u100 100) u124 124),Z3874⟩,⟨⟨Z895,Z6654,Z895,Z895⟩,(R u38 Z1935 38),(R Z2911 u128 128),Z5114⟩,⟨⟨Z1118,Z7438,Z1118,Z1118⟩,Z2187,(R u64 (R u48 Z3280 48) 64),(R (R Z5614 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6142,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u27 Z1358 27),(R u64 (R u48 Z2470 48) 64),Z3639⟩,⟨⟨(R u68 Z583 68),(R Z6453 u94 94),(R u68 Z583 68),(R u68 Z583 68)⟩,(R (R Z1656 u94 94) u128 128),(R u117 Z2747 117),(R (R Z4938 u15 15) u79 79)⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R Z7043 u94 94),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,Z2010,(R u57 Z2952 57),Z5188⟩,⟨⟨Z1158,(R Z7491 u94 94),Z1158,Z1158⟩,Z2225,Z3375,(R (R Z5765 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5914 u94 94),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1213,Z7701,Z1213,Z1213⟩,Z2318,Z3469⟩,⟨⟨(R u1 Z398 1),(R Z6253 u94 94),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1496 u94 94),Z2605,Z3739⟩,⟨⟨(R u78 Z683 78),(R Z6537 u94 94),(R u78 Z683 78),(R u78 Z683 78)⟩,(R Z1787 u3 3),(R u53 Z2818 53),(R (R (R (R Z5033 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u68 Z1013 68),Z7193,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u121 Z2112 121),(R u57 (R u53 Z3122 53) 57),Z5350⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6014,(R u65 Z202 65),(R u65 Z202 65)⟩,(R u121 Z1270 121),(R u48 Z2360 48),Z3540⟩,⟨⟨(R u78 Z472 78),Z6330,(R u78 Z472 78),(R u78 Z472 78)⟩,(R u27 Z1554 27),Z2666,Z3809⟩,⟨⟨(R u1 Z814 1),Z6586,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u4 Z1837 4),(R u64 Z2879 64),Z5057⟩,⟨⟨Z1087,Z7263,Z1087,Z1087⟩,Z2154,(R u64 Z3221 64),Z5536⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z6086,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,Z1329,(R (R Z2452 u79 79) u112 112),Z3589⟩,⟨⟨(R u4 Z551 4),Z6394,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u64 Z1621 64),(R u53 Z2727 53),Z3881⟩,⟨⟨(R Z913 u66 66),Z6674,(R Z913 u66 66),(R Z913 u66 66)⟩,(R u38 Z1945 38),(R u121 Z2933 121),Z5125⟩,⟨⟨Z1125,(R Z7449 u94 94),Z1125,Z1125⟩,Z2198,Z3323,(R (R Z5644 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z352 4),Z6158,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u27 Z1395 27),(R u64 (R u48 Z2474 48) 64),Z3647⟩,⟨⟨(R u68 Z590 68),Z6470,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u1 Z1674 1),Z2753,(R (R Z4951 u15 15) u79 79)⟩,⟨⟨(R u4 Z976 4),Z7076,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2021,(R u57 Z2956 57),Z5204⟩,⟨⟨Z1165,(R Z7578 u94 94),Z1165,Z1165⟩,Z2236,Z3384,(R (R Z5780 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z5966,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1222,(R Z7754 u94 94),Z1222,Z1222⟩,Z2334,Z3488⟩,⟨⟨(R u65 Z422 65),Z6278,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1501,Z2609,Z3778⟩,⟨⟨(R u78 Z691 78),(R Z6545 u94 94),(R u78 Z691 78),(R u78 Z691 78)⟩,(R Z1791 u3 3),(R u117 Z2834 117),(R (R Z5043 u15 15) u79 79)⟩,⟨⟨(R u53 Z1032 53),(R Z7217 u94 94),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u121 Z2121 121),(R u121 (R u117 Z3148 117) 121),Z5380⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6034,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1288,(R u78 Z2393 78),Z3548⟩,⟨⟨(R u78 Z479 78),Z6350,(R u78 Z479 78),(R u78 Z479 78)⟩,Z1581,(R Z2690 u60 60),Z3837⟩,⟨⟨(R u65 Z849 65),Z6606,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u53 (R u38 Z1879 38) 53),Z2897,Z5075⟩,⟨⟨Z1098,Z7383,Z1098,Z1098⟩,Z2176,(R Z3259 u128 128),(R (R Z5574 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z6110,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,(R Z1337 u94 94),(R u64 (R u48 Z2460 48) 64),Z3595⟩,⟨⟨(R u4 Z560 4),Z6414,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u64 Z1625 64),(R u117 Z2737 117),(R (R (R (R Z4918 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨Z917,Z6694,Z917,Z917⟩,Z1984,(R u121 Z2938 121),Z5149⟩,⟨⟨Z1129,Z7469,Z1129,Z1129⟩,Z2216,Z3351,(R (R Z5651 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z366 68),Z6182,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1432,(R u57 (R u53 Z2525 53) 57),Z3675⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z6486,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,(R u65 Z1700 65),(R u53 Z2760 53),(R (R Z4978 u15 15) u79 79)⟩,⟨⟨(R u4 Z984 4),(R Z7097 u94 94),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2027,(R u121 Z2980 121),(R (R Z5289 u60 60) u124 124)⟩,⟨⟨Z1178,(R Z7588 u94 94),Z1178,Z1178⟩,Z2240,Z3413,Z5802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5854 u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1184,Z7603,Z1184,Z1184⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),Z3424⟩,⟨⟨(R u68 Z377 68),Z6202,(R u68 Z377 68),(R u68 Z377 68)⟩,(R (R Z1445 u91 91) u124 124),Z2572,Z3718⟩,⟨⟨(R u78 Z634 78),Z6510,(R u78 Z634 78),(R u78 Z634 78)⟩,(R Z1736 u2 2),(R u117 Z2783 117),(R (R Z5017 u15 15) u79 79)⟩,⟨⟨(R u68 Z999 68),Z7123,(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R (R Z2077 u100 100) u102 102) u112 112),(R u57 Z3013 57),(R (R Z5310 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5986,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1229,Z7834,Z1229,Z1229⟩,Z2348,Z3498⟩,⟨⟨(R u65 Z431 65),Z6306,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1509,Z2648,Z3792⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z6554 u94 94),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,(R u4 Z1825 4),(R u117 Z2847 117),(R (R Z5050 u15 15) u79 79)⟩,⟨⟨(R u117 Z1059 117),Z7239,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2131,Z3183,(R (R Z5412 u60 60) u124 124)⟩⟩,⟨⟨⟨Z225,Z6058,Z225,Z225⟩,Z1305,(R u48 Z2404 48),Z3575⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z6366,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,(R (R Z1605 u79 79) u91 91),Z2705,Z3866⟩,⟨⟨(R Z885 u2 2),Z6638,(R Z885 u2 2),(R Z885 u2 2)⟩,(R u117 Z1917 117),(R Z2907 u128 128),Z5102⟩,⟨⟨Z1108,(R Z7424 u94 94),Z1108,Z1108⟩,Z2184,(R u64 (R u48 Z3272 48) 64),Z5586⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z6129 u94 94),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u27 Z1347 27),(R u64 (R u48 Z2466 48) 64),Z3632⟩,⟨⟨(R u68 Z577 68),Z6434,(R u68 Z577 68),(R u68 Z577 68)⟩,Z1649,(R u117 Z2743 117),(R (R (R (R Z4934 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z7039,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,Z2007,(R u121 Z2945 121),Z5170⟩,⟨⟨Z1153,Z7480,Z1153,Z1153⟩,Z2222,Z3359,Z5759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5867 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1208,(R Z7688 u94 94),Z1208,Z1208⟩,(R (R (R Z2294 u100 100) u112 112) u124 124),Z3430⟩,⟨⟨Z387,Z6218,Z387,Z387⟩,Z1472,Z2585,Z3735⟩,⟨⟨(R u78 Z679 78),(R Z6533 u94 94),(R u78 Z679 78),(R u78 Z679 78)⟩,Z1765,(R u53 Z2807 53),(R (R Z5027 u15 15) u79 79)⟩,⟨⟨(R u68 Z1008 68),Z7158,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u57 Z2086 57),(R u121 Z3037 121),Z5339⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6002,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u57 Z1242 57),(R u38 Z2353 38),Z3531⟩,⟨⟨(R (R Z462 u2 2) u14 14),Z6318,(R (R Z462 u2 2) u14 14),(R (R Z462 u2 2) u14 14)⟩,Z1518,Z2662,Z3799⟩,⟨⟨(R u78 Z796 78),Z6570,(R u78 Z796 78),(R u78 Z796 78)⟩,(R u4 Z1833 4),(R u64 Z2876 64),(R (R (R (R Z5054 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u117 Z1069 117),Z7259,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2149,(R (R Z3208 u94 94) u128 128),(R (R Z5416 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u78 Z262 78),Z6074,(R u78 Z262 78),(R u78 Z262 78)⟩,Z1317,Z2444,Z3583⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),Z6382,(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,Z1618,(R (R Z2717 u100 100) u124 124),Z3875⟩,⟨⟨Z899,Z6658,Z899,Z899⟩,(R u38 Z1937 38),(R u57 Z2929 57),Z5121⟩,⟨⟨Z1121,Z7439,Z1121,Z1121⟩,Z2188,(R u64 (R u48 Z3284 48) 64),(R (R Z5622 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z6146,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u27 Z1363 27),(R u64 (R u48 Z2471 48) 64),Z3641⟩,⟨⟨(R u68 Z586 68),(R Z6454 u94 94),(R u68 Z586 68),(R u68 Z586 68)⟩,(R Z1657 u128 128),(R u117 Z2748 117),(R (R Z4948 u15 15) u79 79)⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z7044,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z2012,(R u57 Z2953 57),(R (R Z5190 u60 60) u124 124)⟩,⟨⟨Z1160,Z7513,Z1160,Z1160⟩,Z2230,Z3376,Z5766⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5954,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1217,Z7718,Z1217,Z1217⟩,Z2322,Z3470⟩,⟨⟨(R u65 Z415 65),(R Z6254 u94 94),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1497 u94 94),Z2606,Z3741⟩,⟨⟨(R u78 Z685 78),(R Z6538 u94 94),(R u78 Z685 78),(R u78 Z685 78)⟩,(R Z1788 u3 3),(R u53 Z2819 53),(R (R Z5034 u15 15) u79 79)⟩,⟨⟨(R u68 Z1015 68),Z7197,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u121 Z2115 121),(R u57 (R u53 Z3123 53) 57),Z5374⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6018,(R u65 Z206 65),(R u65 Z206 65)⟩,(R u121 Z1271 121),(R u48 (R u38 Z2362 38) 48),Z3543⟩,⟨⟨(R u78 Z473 78),Z6334,(R u78 Z473 78),(R u78 Z473 78)⟩,(R u27 Z1564 27),Z2667,Z3823⟩,⟨⟨(R u65 Z840 65),Z6590,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u4 Z1838 4),Z2891,(R (R Z5070 u60 60) u124 124)⟩,⟨⟨Z1088,Z7301,Z1088,Z1088⟩,Z2157,Z3256,(R (R Z5539 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z6090,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,Z1330,(R u64 (R u48 Z2457 48) 64),Z3591⟩,⟨⟨(R u4 Z554 4),Z6406,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u64 Z1622 64),(R u53 Z2728 53),(R (R Z4905 u15 15) u79 79)⟩,⟨⟨(R Z914 u66 66),Z6678,(R Z914 u66 66),(R Z914 u66 66)⟩,(R u38 Z1948 38),(R u121 Z2934 121),Z5142⟩,⟨⟨(R Z1126 u94 94),Z7455,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2204,Z3331,(R (R Z5647 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z353 4),Z6162,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u27 Z1396 27),(R u57 (R u53 Z2512 53) 57),Z3649⟩,⟨⟨(R u68 Z592 68),Z6474,(R u68 Z592 68),(R u68 Z592 68)⟩,(R u65 Z1689 65),(R u53 Z2754 53),(R (R Z4975 u15 15) u79 79)⟩,⟨⟨(R u4 Z978 4),Z7077,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2023,(R u121 Z2977 121),Z5206⟩,⟨⟨Z1169,Z7579,Z1169,Z1169⟩,Z2237,Z3385,(R (R Z5783 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z5970,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1223,(R Z7759 u94 94),Z1223,Z1223⟩,Z2336,Z3489⟩,⟨⟨(R u65 Z424 65),Z6286,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1502,Z2611,Z3780⟩,⟨⟨(R u78 Z693 78),(R Z6546 u94 94),(R u78 Z693 78),(R u78 Z693 78)⟩,(R (R Z1813 u67 67) u100 100),(R u117 Z2835 117),(R (R (R (R Z5044 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u53 Z1038 53),Z7218,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u121 Z2123 121),(R u121 (R u117 Z3149 117) 121),(R (R Z5394 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6042,(R u65 Z213 65),(R u65 Z213 65)⟩,Z1296,(R (R Z2395 u102 102) u112 112),Z3550⟩,⟨⟨Z482,Z6354,Z482,Z482⟩,Z1583,(R Z2691 u60 60),Z3840⟩,⟨⟨(R u65 Z851 65),Z6610,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u53 (R u38 Z1881 38) 53),Z2898,Z5078⟩,⟨⟨Z1100,Z7412,Z1100,Z1100⟩,Z2177,(R Z3260 u128 128),(R (R Z5578 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),Z6114,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,Z1338,(R u48 Z2461 48),Z3596⟩,⟨⟨(R u4 Z561 4),Z6418,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u64 Z1626 64),(R u117 Z2738 117),(R (R Z4919 u15 15) u79 79)⟩,⟨⟨(R u27 Z922 27),Z6702,(R u27 Z922 27),(R u27 Z922 27)⟩,Z1986,(R u121 Z2939 121),(R (R Z5154 u60 60) u124 124)⟩,⟨⟨Z1134,Z7474,Z1134,Z1134⟩,Z2217,Z3352,(R (R Z5740 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z367 68),Z6186,(R u68 Z367 68),(R u68 Z367 68)⟩,(R Z1441 u91 91),(R u121 (R u117 Z2538 117) 121),Z3677⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z6493 u94 94),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,(R u65 Z1703 65),(R u53 (R u38 Z2761 38) 53),(R (R (R (R Z4988 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u4 Z986 4),Z7098,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2030,(R u121 Z2981 121),(R (R Z5300 u60 60) u124 124)⟩,⟨⟨Z1179,(R Z7595 u94 94),Z1179,Z1179⟩,Z2241,Z3417,(R (R Z5804 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z5860 u60 60) u124 124),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1203,Z7618,Z1203,Z1203⟩,(R (R Z2290 u100 100) u112 112),Z3425⟩,⟨⟨(R u68 Z378 68),Z6206,(R u68 Z378 68),(R u68 Z378 68)⟩,Z1447,Z2576,Z3721⟩,⟨⟨(R u78 Z635 78),Z6514,(R u78 Z635 78),(R u78 Z635 78)⟩,(R (R (R Z1760 u66 66) u100 100) u102 102),(R u117 Z2784 117),(R (R (R (R Z5018 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u68 Z1002 68),Z7124,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R (R Z2078 u100 100) u102 102) u112 112),(R u57 (R u27 Z3014 27) 57),(R (R Z5311 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5989 u94 94),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1231,Z7843,Z1231,Z1231⟩,(R u48 Z2349 48),Z3500⟩,⟨⟨Z436,(R Z6309 u94 94),Z436,Z436⟩,Z1511,Z2649,Z3793⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z6557 u94 94),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,(R u4 Z1827 4),Z2859,(R (R (R (R Z5051 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u117 Z1062 117),Z7242,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2136,(R Z3205 u128 128),Z5413⟩⟩,⟨⟨⟨Z228,(R Z6061 u94 94),Z228,Z228⟩,Z1310,(R u48 Z2407 48),Z3577⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z6370,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,Z1606,(R (R Z2713 u100 100) u124 124),Z3868⟩,⟨⟨(R Z887 u2 2),Z6642,(R Z887 u2 2),(R Z887 u2 2)⟩,(R Z1919 u102 102),(R Z2909 u128 128),(R (R Z5112 u60 60) u124 124)⟩,⟨⟨Z1114,(R Z7434 u94 94),Z1114,Z1114⟩,Z2185,(R u64 (R u48 Z3274 48) 64),(R (R Z5605 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z6130 u94 94),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u27 Z1349 27),(R u48 Z2467 48),Z3633⟩,⟨⟨(R u68 Z580 68),Z6438,(R u68 Z580 68),(R u68 Z580 68)⟩,(R (R Z1654 u94 94) u128 128),(R u117 Z2744 117),(R (R Z4935 u15 15) u79 79)⟩,⟨⟨(R Z966 u67 67),Z7040,(R Z966 u67 67),(R Z966 u67 67)⟩,Z2008,Z2946,(R (R Z5180 u60 60) u124 124)⟩,⟨⟨Z1155,Z7481,Z1155,Z1155⟩,Z2223,Z3372,Z5760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5870 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1210,(R Z7692 u94 94),Z1210,Z1210⟩,Z2299,Z3441⟩,⟨⟨(R u1 Z389 1),Z6226,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1473,Z2601,Z3737⟩,⟨⟨(R u78 Z680 78),(R Z6535 u94 94),(R u78 Z680 78),(R u78 Z680 78)⟩,Z1770,(R u53 Z2809 53),(R (R Z5028 u15 15) u79 79)⟩,⟨⟨(R u68 Z1010 68),Z7189,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u57 Z2089 57),(R u121 Z3039 121),Z5342⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6006,(R u1 Z180 1),(R u1 Z180 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u38 Z2356 38),Z3538⟩,⟨⟨(R (R Z466 u2 2) u14 14),Z6322,(R (R Z466 u2 2) u14 14),(R (R Z466 u2 2) u14 14)⟩,(R Z1523 u14 14),Z2663,Z3800⟩,⟨⟨(R u78 Z798 78),Z6578,(R u78 Z798 78),(R u78 Z798 78)⟩,(R u4 Z1834 4),(R u64 Z2877 64),(R (R (R (R Z5055 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨Z1070,Z7260,Z1070,Z1070⟩,Z2151,(R Z3209 u94 94),Z5417⟩⟩,⟨⟨⟨(R u78 Z268 78),Z6078,(R u78 Z268 78),(R u78 Z268 78)⟩,Z1322,(R (R Z2449 u79 79) u112 112),Z3585⟩,⟨⟨Z546,Z6386,Z546,Z546⟩,(R u64 Z1619 64),(R (R Z2718 u100 100) u124 124),Z3876⟩,⟨⟨Z908,Z6662,Z908,Z908⟩,(R u38 Z1939 38),(R u121 Z2930 121),Z5122⟩,⟨⟨(R Z1123 u94 94),(R Z7447 u94 94),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2189,Z3317,(R (R Z5629 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z347 4),Z6150,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u27 Z1367 27),(R u48 Z2472 48),Z3642⟩,⟨⟨(R u68 Z587 68),Z6462,(R u68 Z587 68),(R u68 Z587 68)⟩,(R (R Z1658 u94 94) u128 128),(R u117 Z2751 117),(R (R (R (R Z4949 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨Z970,Z7055,Z970,Z970⟩,Z2014,(R u57 Z2954 57),(R (R Z5191 u60 60) u124 124)⟩,⟨⟨Z1161,(R Z7522 u94 94),Z1161,Z1161⟩,Z2233,Z3378,(R (R Z5776 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z5958,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1219,(R Z7734 u94 94),Z1219,Z1219⟩,Z2323,Z3471⟩,⟨⟨(R u65 Z418 65),Z6262,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1498 u94 94),Z2607,Z3756⟩,⟨⟨(R u78 Z687 78),(R Z6541 u94 94),(R u78 Z687 78),(R u78 Z687 78)⟩,(R Z1789 u3 3),(R u53 Z2822 53),(R (R Z5035 u15 15) u79 79)⟩,⟨⟨(R u68 Z1016 68),Z7204,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u121 Z2117 121),(R u121 (R u117 Z3136 117) 121),Z5376⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6022,(R u65 Z207 65),(R u65 Z207 65)⟩,(R u121 Z1279 121),(R u78 Z2381 78),Z3546⟩,⟨⟨Z476,Z6338,Z476,Z476⟩,(R u27 Z1566 27),Z2669,Z3830⟩,⟨⟨(R u65 Z843 65),Z6594,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1871,Z2892,Z5071⟩,⟨⟨Z1090,Z7302,Z1090,Z1090⟩,Z2159,Z3257,(R (R Z5548 u60 60) u124 124)⟩⟩,⟨⟨⟨Z317,Z6094,Z317,Z317⟩,(R Z1335 u94 94),(R u48 Z2458 48),Z3593⟩,⟨⟨(R u4 Z555 4),(R Z6409 u94 94),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1623,(R u53 Z2731 53),(R (R Z4913 u15 15) u79 79)⟩,⟨⟨(R Z915 u66 66),Z6682,(R Z915 u66 66),(R Z915 u66 66)⟩,Z1977,(R u121 Z2936 121),(R (R Z5145 u60 60) u124 124)⟩,⟨⟨(R Z1127 u94 94),Z7456,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2207,Z3337,Z5648⟩⟩,⟨⟨⟨(R u68 Z361 68),Z6174,(R u68 Z361 68),(R u68 Z361 68)⟩,(R Z1420 u60 60),(R u57 (R u53 Z2518 53) 57),Z3651⟩,⟨⟨Z595,Z6478,Z595,Z595⟩,(R u65 Z1692 65),(R u53 Z2758 53),(R (R (R (R Z4976 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u4 Z980 4),Z7086,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2024,(R u121 Z2978 121),(R (R Z5232 u60 60) u124 124)⟩,⟨⟨Z1176,Z7582,Z1176,Z1176⟩,Z2238,Z3390,(R (R Z5786 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),Z5974,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1224,Z7782,Z1224,Z1224⟩,Z2342,Z3491⟩,⟨⟨(R u65 Z427 65),Z6294,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1504,Z2623,Z3782⟩,⟨⟨(R u78 Z696 78),(R Z6549 u94 94),(R u78 Z696 78),(R u78 Z696 78)⟩,(R (R Z1814 u67 67) u100 100),(R u117 Z2836 117),(R (R Z5045 u15 15) u79 79)⟩,⟨⟨(R u117 Z1053 117),Z7221,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u121 Z2125 121),Z3158,(R (R Z5405 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6046,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1299,Z2401,Z3563⟩,⟨⟨(R u78 Z485 78),Z6358,(R u78 Z485 78),(R u78 Z485 78)⟩,Z1588,(R Z2692 u60 60),Z3841⟩,⟨⟨Z859,Z6614,Z859,Z859⟩,(R u53 Z1885 53),Z2901,Z5080⟩,⟨⟨Z1101,Z7414,Z1101,Z1101⟩,Z2179,(R Z3261 u128 128),Z5582⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),Z6118,(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,(R Z1339 u94 94),(R u64 (R u48 Z2462 48) 64),Z3603⟩,⟨⟨(R u4 Z563 4),Z6422,(R u4 Z563 4),(R u4 Z563 4)⟩,Z1637,(R u117 Z2740 117),(R (R Z4920 u15 15) u79 79)⟩,⟨⟨(R u27 Z928 27),(R Z6721 u94 94),(R u27 Z928 27),(R u27 Z928 27)⟩,Z1995,(R u121 Z2942 121),Z5155⟩,⟨⟨Z1135,Z7475,Z1135,Z1135⟩,Z2219,Z3353,Z5741⟩⟩,⟨⟨⟨(R u68 Z371 68),Z6190,(R u68 Z371 68),(R u68 Z371 68)⟩,(R (R Z1442 u91 91) u124 124),(R u121 (R u117 Z2544 117) 121),Z3710⟩,⟨⟨(R u78 Z631 78),(R Z6494 u94 94),(R u78 Z631 78),(R u78 Z631 78)⟩,Z1712,(R u53 Z2762 53),(R (R (R (R Z5009 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u4 Z987 4),(R Z7118 u94 94),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u48 (R u38 Z2032 38) 48),(R u121 Z2982 121),(R (R Z5307 u60 60) u124 124)⟩,⟨⟨Z1180,Z7599,Z1180,Z1180⟩,(R u48 Z2243 48),Z3418,(R (R Z5815 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17605 ok17605)
