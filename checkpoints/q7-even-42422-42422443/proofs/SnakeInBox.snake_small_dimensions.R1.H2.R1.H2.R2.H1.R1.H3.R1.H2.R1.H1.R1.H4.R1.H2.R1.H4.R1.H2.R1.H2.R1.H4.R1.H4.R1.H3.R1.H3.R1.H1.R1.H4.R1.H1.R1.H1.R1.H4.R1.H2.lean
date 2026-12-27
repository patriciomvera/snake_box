import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s36954 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539301) (lf 6789077437138304417806) (lf 90117)) (node (lf 10847144904496058220550) (lf 15034171525) (lf 127556637229126) (lf 10847144904496058220550)) (node (lf 118211393167559) (lf 963882482120884270) (lf 118211393167559) (lf 118211393167559)) (node (lf 909355) (lf 125358957052004) (lf 909355) (lf 909355))) (node (node (lf 1138699) (lf 9060384796) (lf 6936714443421567451156) (lf 1138699)) (node (lf 105015240155303) (lf 837765192095219740) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 113261777944628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367919390896) (lf 1044959917515800588) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013707411) (lf 1116988374025961518) (lf 990895282449776666) (lf 12013707411)) (node (lf 134702322458773) (lf 126458199326748) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 1116994970223018042) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 15235055652) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537051025421) (lf 1035940073541779532) (lf 8560118003799113007142) (lf 33537051025421)) (node (lf 68723570860077) (lf 1135019264605519916) (lf 68723570860077) (lf 68723570860077)) (node (lf 134706081112293) (lf 9298194953222417596492) (lf 134706081112293) (lf 134706081112293)) (node (lf 3309861) (lf 6936642381429482881036) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3457393) (lf 6936696425724523053070) (lf 1597575)) (node (lf 3825541157) (lf 126458870669414) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 123156979941422) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 125359359737956) (lf 1663147) (lf 1663147))) (node (node (lf 42334217707533) (lf 136347495137285) (lf 7010609506107596963860) (lf 42334217707533)) (node (lf 62125695688749) (lf 117659824193564) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418129) (lf 1026938374865059892) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007219) (lf 1130511268542185492) (lf 2007219) (lf 2007219))) (node (node (lf 810731505810817156) (lf 123157382332421) (lf 7010609512704666730528) (lf 810731505810817156)) (node (lf 16577257623) (lf 1080989262411497500) (lf 16577257623) (lf 16577257623)) (node (lf 136903762043081) (lf 1035951072080609338) (lf 136903762043081) (lf 136903762043081)) (node (lf 208915598770236) (lf 1044959920468590648) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 4228128783) (lf 125358151082084) (lf 108863462883376) (lf 4228128783)) (node (lf 1564859) (lf 14631485484) (lf 1564859) (lf 1564859)) (node (lf 108203214782563847118798886) (lf 138552828084348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 7010456379322219577356) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1613957) (lf 3416479) (lf 990896381156114446) (lf 1613957)) (node (lf 3154485291) (lf 1135032458745249797) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1117012566033236014) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 1080989269927788644) (lf 16980484325) (lf 16980484325))) (node (node (lf 783705509597364358) (lf 14630821932) (lf 6936669408524805292054) (lf 783705509597364358)) (node (lf 3959857203) (lf 1116994970222805020) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556881) (lf 9150611980239078457396) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121131061) (lf 1022405086678351898) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797333) (lf 918836587491065914) (lf 14765260832) (lf 2214797333)) (node (lf 16711622837) (lf 1035923578652311596) (lf 16711622837) (lf 16711622837)) (node (lf 123709890977997) (lf 123159128408140) (lf 123709890977997) (lf 123709890977997)) (node (lf 3449251) (lf 15235317828) (lf 3449251) (lf 3449251))) (node (node (lf 15100813465) (lf 15033073669) (lf 7231979464182001549372) (lf 15100813465)) (node (lf 104466222612640) (lf 138553498501164) (lf 104466222612640) (lf 104466222612640)) (node (lf 66528037642341) (lf 1135033563760001126) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342661) (lf 7010555458514021908492) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1106053) (lf 2953019399) (lf 5903651739295679725588) (lf 1106053)) (node (lf 33538393350157) (lf 1135043454465704056) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 7527109350565335220276) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317645164718) (lf 9298276032309361573990) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10805715087) (lf 918829990421299246) (lf 990896381692985366) (lf 10805715087)) (node (lf 33538930286629) (lf 125358150811676) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569875) (lf 9150503897146556252218) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 1022418281220735008) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969822190145161576596) (lf 1116994971095728186) (lf 103365099356196) (lf 7969822190145161576596)) (node (lf 11584834533905444192282) (lf 102260219002924) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709823778976) (lf 1035945575730430028) (lf 123709823778976) (lf 123709823778976)) (node (lf 3227925) (lf 2056412) (lf 3227925) (lf 3227925))) (node (node (lf 55528894308389) (lf 14631485575) (lf 114361960628286) (lf 55528894308389)) (node (lf 55530505183301) (lf 8486313017503677579310) (lf 55530505183301) (lf 55530505183301)) (node (lf 132506789388489) (lf 125359358771284) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424597) (lf 990899679556829196) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286727) (lf 3457383) (lf 7305586271203111387150) (lf 286727)) (node (lf 15503532199) (lf 125358956404836) (lf 127557308317776) (lf 15503532199)) (node (lf 127008023044291) (lf 8486421103894734667822) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941731) (lf 138553096585340) (lf 1941731) (lf 1941731))) (node (node (lf 9597722763) (lf 14629961733) (lf 7674584206371291693076) (lf 9597722763)) (node (lf 131403519221903) (lf 117659421491228) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300615) (lf 1080977172347093044) (lf 114912858300615) (lf 114912858300615)) (node (lf 958547) (lf 1022425976594284558) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 837768490630152197) (lf 114359544709146) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 15034171420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068054) (lf 1026938375267713082) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1121531563521933496) (lf 1022425978204897318) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537050976269) (lf 1117004866700378188) (lf 104464745218086) (lf 33537050976269)) (node (lf 68723570810909) (lf 15034073132) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108474179749) (lf 14362984532) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375405) (lf 8559955859918876213260) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3473779) (lf 7969714093854136991758) (lf 1335443)) (node (lf 7046897705) (lf 131956428824688) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 1116988373153251374) (lf 7047094345) (lf 7047094345)) (node (lf 8389533805) (lf 138553499271292) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000834017453136398098436) (lf 95666437472300) (lf 103364025614356) (lf 81000834017453136398098436)) (node (lf 11215841098488869093392) (lf 1035926877187244060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1513271052884049936) (lf 123159933517876) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 2023603) (lf 124809334915092) (lf 2023603) (lf 2023603))) (node (node (lf 98966248267908) (lf 1026919680013271092) (lf 7231979448788838760480) (lf 98966248267908)) (node (lf 1107986675349635222) (lf 1117019159478976540) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1117015867454570696) (lf 8486529196882861523002) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104127525053) (lf 1022431477239513148) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4228079639) (lf 131955220865136) (lf 127555160834096) (lf 4228079639)) (node (lf 12819341497) (lf 131955757547564) (lf 12819341497) (lf 12819341497)) (node (lf 135805324288199) (lf 131956026753136) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277113) (lf 6493974566855176880140) (lf 3277113) (lf 3277113)))) (node (node (node (lf 581639) (lf 3539325) (lf 107761669537806) (lf 581639)) (node (lf 11745452195) (lf 1117019159478976517) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 1080987067549089838) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 1117019166458445926) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 125351036813317) (lf 6789122477532624715798) (lf 1187857)) (node (lf 12550840499) (lf 117661435002908) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966728) (lf 9298194940028278063156) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7852564565) (lf 1022420479841370138) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972959257) (lf 117660227510330) (lf 6936768495413189017636) (lf 5972959257)) (node (lf 16711622825) (lf 918833285130780716) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520908) (lf 1135020369486250060) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3178761) (lf 1044959921408114758) (lf 3178761) (lf 3178761))) (node (node (lf 3422855203) (lf 125353251864660) (lf 990899682778054716) (lf 3422855203)) (node (lf 1597507) (lf 1080990361923141676) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 14631485524) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260743) (lf 6936804511016068513804) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646727) (lf 98964972404764) (lf 990876590349172756) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 112155286667292) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124496039062568972) (lf 8412553066105004310580) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488510992432) (lf 1022399588180606988) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 95666437783598) (lf 14765178902) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 138552290541596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 123159128260666) (lf 64327403610181) (lf 64327403610181)) (node (lf 2040055) (lf 1022431475360464928) (lf 2040055) (lf 2040055))) (node (node (lf 120409073868939) (lf 113263388975180) (lf 8560145024297365651492) (lf 120409073868939)) (node (lf 105015911276699) (lf 1026922976333217836) (lf 105015911276699) (lf 105015911276699)) (node (lf 843875) (lf 1026940575498928204) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 5903597691702104670220) (lf 3162391) (lf 3162391))) (node (node (lf 125905424130211) (lf 126458199580774) (lf 108864805060676) (lf 125905424130211)) (node (lf 97926681079912863791333380) (lf 927843789497122862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803273) (lf 138553498501204) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211609) (lf 14765096972) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 5903651735997144842254) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 136354072559621) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 119860593279022) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 136354475982968) (lf 1958115) (lf 1958115))) (node (node (lf 10403045515) (lf 125351036682245) (lf 6936723450620822208532) (lf 10403045515)) (node (lf 131403384938639) (lf 1035923578652311580) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 119858847711284) (lf 131405666967695) (lf 131405666967695)) (node (lf 974899) (lf 15234875406) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 113261778346036) (lf 6789140497428692369440) (lf 1220629)) (node (lf 12819308711) (lf 136354072559644) (lf 12819308711) (lf 12819308711)) (node (lf 1777753) (lf 1135024766324801594) (lf 1777753) (lf 1777753)) (node (lf 1121530463204868280) (lf 846773493613166640) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10478020867438799912972) (lf 13825515604) (lf 101166881374256) (lf 10478020867438799912972)) (node (lf 139100906021045) (lf 138552290541612) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229124) (lf 131955220676692) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359023) (lf 7010438364923710062604) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3408249) (lf 90169483231246) (lf 1089541)) (node (lf 15637749927) (lf 138553498574972) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 1026938374462406702) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 1135032465053679716) (lf 7315693645) (lf 7315693645))) (node (node (lf 112159649513604) (lf 102263507337260) (lf 104463537258516) (lf 112159649513604)) (node (lf 132503030849705) (lf 918836583665713180) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912858316945) (lf 1117012566435889204) (lf 114912858316945) (lf 114912858316945)) (node (lf 1859795) (lf 1022407285433204758) (lf 1859795) (lf 1859795))) (node (node (lf 118207768879251) (lf 1080962874132037637) (lf 7674728328156437577760) (lf 118207768879251)) (node (lf 66524279119897) (lf 1135043453861691420) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117015867454455960) (lf 8855473085556978401338) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1139548160517701820) (lf 15235252284) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 516123) (lf 136353267376248) (lf 7674701319752812838968) (lf 516123)) (node (lf 12819308705) (lf 125358956118060) (lf 12819308705) (lf 12819308705)) (node (lf 9076870068535266394310) (lf 126458871267430) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440955) (lf 7674566187574735667212) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1630343) (lf 3441023) (lf 14765113358) (lf 1630343)) (node (lf 12550758539) (lf 1135033558861054054) (lf 12550758539) (lf 12550758539)) (node (lf 14698537163) (lf 8855464071760653877294) (lf 14698537163) (lf 14698537163)) (node (lf 909415) (lf 1135043460572610680) (lf 909415) (lf 909415))) (node (node (lf 5435957263) (lf 126452763508780) (lf 7674566193072293806102) (lf 5435957263)) (node (lf 1466531) (lf 1035940071326973980) (lf 1466531) (lf 1466531)) (node (lf 8855446076609772716176) (lf 927853685907226682) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712114405) (lf 1022431474957811738) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416393367) (lf 123157785649210) (lf 96768029491236) (lf 12416393367)) (node (lf 136901614280857) (lf 119858847449132) (lf 136901614280857) (lf 136901614280857)) (node (lf 138553499295948) (lf 1026932871938080844) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293449) (lf 1044959922079203408) (lf 3293449) (lf 3293449))) (node (node (lf 12013838499) (lf 136347495596037) (lf 990906279847919676) (lf 12013838499)) (node (lf 14161584323) (lf 1135039055815114796) (lf 14161584323) (lf 14161584323)) (node (lf 136904835916005) (lf 136353804124244) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457357) (lf 7231970430594467725324) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646725) (lf 102263507337244) (lf 6789122476433113088020) (lf 1646725)) (node (lf 26941189316623) (lf 14630092828) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849541) (lf 927853685504573492) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507191877809) (lf 1022408384273760268) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 119858445459502) (lf 990879889286758426) (lf 14027202705)) (node (lf 103915996995749) (lf 125351037141020) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308436063486623764) (lf 1117005969768775738) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2039929) (lf 16845635616) (lf 2039929) (lf 2039929))) (node (node (lf 119859250946186) (lf 119860458258437) (lf 114360215797796) (lf 119859250946186)) (node (lf 9224227824150619963546) (lf 1135009369000722476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859747) (lf 1080987069562355788) (lf 1859747) (lf 1859747)) (node (lf 3375389) (lf 7674485122781442850828) (lf 3375389) (lf 3375389))) (node (node (lf 1026913085091496068) (lf 131955757736048) (lf 8560262135479863541828) (lf 1026913085091496068)) (node (lf 8412634141899923931268) (lf 1008908582789791790) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855486620552901755048) (lf 1135032458745249876) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342681) (lf 7010429358823966933006) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 990876589946519566) (lf 1597573)) (node (lf 3288670247) (lf 138553095921788) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 1117005968963469358) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 1117019165787357286) (lf 1859787) (lf 1859787))) (node (node (lf 13624369291) (lf 126452763508764) (lf 6936804515414115024916) (lf 13624369291)) (node (lf 8781505959783715651726) (lf 837768490630152220) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074416656526) (lf 1116991671688134708) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023669) (lf 1022407285298987028) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 117659824857140) (lf 7674638256163890004000) (lf 46732801187861)) (node (lf 12819259543) (lf 131956428636188) (lf 12819259543) (lf 12819259543)) (node (lf 1549304248486395928) (lf 1080983769819512890) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2072701) (lf 1022420481854636088) (lf 2072701) (lf 2072701))) (node (node (lf 270363) (lf 14631420037) (lf 8560136023695180660784) (lf 270363)) (node (lf 4228341807) (lf 125351037141036) (lf 4228341807) (lf 4228341807)) (node (lf 9003074083391570215076) (lf 125358688551012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375413) (lf 5903651734897633214476) (lf 3375413) (lf 3375413)))) (node (node (node (lf 565253) (lf 3187075) (lf 8560117990604973473806) (lf 565253)) (node (lf 12416589993) (lf 1080989263820882020) (lf 12416589993) (lf 12416589993)) (node (lf 15638012101) (lf 123159933468718) (lf 15638012101) (lf 15638012101)) (node (lf 7315497005) (lf 1117024663613931632) (lf 7315497005) (lf 7315497005))) (node (node (lf 96216999387275) (lf 13824786439) (lf 118757188632596) (lf 96216999387275)) (node (lf 16174686377) (lf 119859250151452) (lf 16174686377) (lf 16174686377)) (node (lf 123709085573265) (lf 1117015864970772532) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007157) (lf 124809334931478) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 1116991671687872519) (lf 8560181050895361425440) (lf 1253401)) (node (lf 11511308765289616048152) (lf 117659421491244) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126020867820241050) (lf 9298239979323086733370) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 210014640652350) (lf 1044959920871243838) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 516111) (lf 14362386516) (lf 114361557975096) (lf 516111)) (node (lf 12685025441) (lf 138553095847980) (lf 12685025441) (lf 12685025441)) (node (lf 1908841) (lf 1080989268719829092) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 7010501415318493364236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598021) (lf 14362402821) (lf 7010438369321756573716) (lf 598021)) (node (lf 24741897609229) (lf 1135039056419192944) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 9150620984139798331438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194287) (lf 9298240002412830916708) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288604689) (lf 138547391594540) (lf 96767089967126) (lf 3288604689)) (node (lf 1482805) (lf 13825114140) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1008918479199895610) (lf 14698602707) (lf 14698602707)) (node (lf 16443547829) (lf 15234973722) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563877013) (lf 1035930177802911802) (lf 8560118002699601379364) (lf 14563877013)) (node (lf 11584834534455804051498) (lf 1116991671687872556) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123709622460577) (lf 1135019264605585484) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260685) (lf 15235481688) (lf 3260685) (lf 3260685))) (node (node (lf 29140078338083) (lf 138547391594580) (lf 14765490236) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 927840490962190382) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404841) (lf 126458467762260) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260753) (lf 7674701295563557027852) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384601) (lf 13825515548) (lf 7674566191972782178324) (lf 1384601)) (node (lf 91277957880799342247591950) (lf 131948911886364) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510062301325) (lf 1008918478797242420) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789224625) (lf 1022425976460066828) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812111379) (lf 1035923578652311557) (lf 6936804518712649908250) (lf 1812111379)) (node (lf 134702859493557) (lf 138546787287068) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748119) (lf 123157785247802) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466033208) (lf 1022421580024102948) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18143888236557) (lf 1026932871938015237) (lf 127554355527716) (lf 18143888236557)) (node (lf 33539064504365) (lf 123158993141804) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280612) (lf 8855464088253328293964) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522851) (lf 5903624713299868942348) (lf 3522851) (lf 3522851))) (node (node (lf 1368103) (lf 138552827412485) (lf 127556503011396) (lf 1368103)) (node (lf 1630279) (lf 9150422825756193669166) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 1117024657037197396) (lf 909421) (lf 909421)) (node (lf 3391845) (lf 81373390077966) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 6936651389728249266190) (lf 286725)) (node (lf 11342766243) (lf 15034171527) (lf 8560262142076933308496) (lf 11342766243)) (node (lf 127008023060679) (lf 981896880630366254) (lf 127008023060679) (lf 127008023060679)) (node (lf 614443) (lf 126458468679782) (lf 614443) (lf 614443))) (node (node (lf 1006739467) (lf 14362386460) (lf 7010501419716539875348) (lf 1006739467)) (node (lf 97318524477583) (lf 918829986595848220) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 119860593328180) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085498367650955440) (lf 15234859020) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161191059) (lf 1116988373152940039) (lf 103364428267546) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 131955757547548) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 1135009369000935482) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641107641) (lf 16845668388) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 18143888187405) (lf 1080976068271767557) (lf 101166210285606) (lf 18143888187405)) (node (lf 68723570860061) (lf 13825114156) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132901) (lf 9150666036628746534988) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260711) (lf 7010429357724455305228) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3482023) (lf 7010483402019495477262) (lf 1204363)) (node (lf 7046766629) (lf 131956428636165) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 1026916379263664174) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 126458871365734) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 42334217805837) (lf 136348368306204) (lf 7231970434992514236436) (lf 42334217805837)) (node (lf 62125695688745) (lf 119858847449116) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513271052884082760) (lf 1080981570393604148) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 2056439) (lf 1022425976996937748) (lf 2056439) (lf 2056439))) (node (node (lf 83572884127876) (lf 123157382996020) (lf 7231970441589584003104) (lf 83572884127876)) (node (lf 855785096216887446) (lf 1117018059967332380) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 136903762043033) (lf 1080987068354396218) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436585663037500) (lf 15235219512) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 270351) (lf 126457662709862) (lf 114361021104176) (lf 270351)) (node (lf 12819325103) (lf 15034138668) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563297027211302) (lf 15034171598) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178809) (lf 990876589812301836) (lf 3178809) (lf 3178809)))) (node (node (node (lf 122887) (lf 3441021) (lf 104463134605326) (lf 122887)) (node (lf 3959791659) (lf 1135032459349426276) (lf 3959791659) (lf 3959791659)) (node (lf 5167996995) (lf 1135026964542750766) (lf 5167996995) (lf 5167996995)) (node (lf 15906676941) (lf 1117018066946818148) (lf 15906676941) (lf 15906676941))) (node (node (lf 927820697673220230) (lf 14630838316) (lf 7010456384819777716246) (lf 927820697673220230)) (node (lf 3557187619) (lf 1135009369000722460) (lf 3557187619) (lf 3557187619)) (node (lf 132505178579089) (lf 9298185932829023305780) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389566565) (lf 1022407285701640218) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 113262180999226) (lf 127554087092256) (lf 3825410069)) (node (lf 1515689) (lf 1116988373152940076) (lf 1515689) (lf 1515689)) (node (lf 139103322218715) (lf 1035941177683918924) (lf 139103322218715) (lf 139103322218715)) (node (lf 3482023) (lf 16845930564) (lf 3482023) (lf 3482023))) (node (node (lf 15100813457) (lf 15033475156) (lf 990896384243122236) (lf 15100813457)) (node (lf 104466222547104) (lf 1035953265466703916) (lf 104466222547104) (lf 104466222547104)) (node (lf 62129454227529) (lf 1117024662808625264) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162439) (lf 7674638245168773726220) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1187975) (lf 95666437472284) (lf 6789095454835348815892) (lf 1187975)) (node (lf 59926672416781) (lf 95660598984732) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 837768492375031860) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 9298276037806919712880) (lf 1974385) (lf 1974385))) (node (node (lf 11879456911) (lf 113261375692846) (lf 104463671476246) (lf 11879456911)) (node (lf 33538930286613) (lf 126457662455836) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972369477) (lf 9298077849736501100602) (lf 48933972369477) (lf 48933972369477)) (node (lf 974951) (lf 1022420480244023328) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 1135009369605242938) (lf 7231979450987862016036) (lf 1269787)) (node (lf 105016045559963) (lf 117660226895916) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709555343520) (lf 1080981572004216908) (lf 123709555343520) (lf 123709555343520)) (node (lf 3277077) (lf 15571116136) (lf 3277077) (lf 3277077))) (node (node (lf 55528894341157) (lf 15034138757) (lf 118760007204926) (lf 55528894341157)) (node (lf 55531042054213) (lf 9150395804158429397038) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789388457) (lf 126458870415444) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473749) (lf 107761535320076) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548871) (lf 3178857) (lf 7969669057857863204878) (lf 548871)) (node (lf 11745419427) (lf 126458467762181) (lf 14765719640) (lf 11745419427)) (node (lf 127008023109831) (lf 9150503890549486485550) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056429) (lf 125359359705188) (lf 2056429) (lf 2056429))) (node (node (lf 10403029131) (lf 14630838300) (lf 990882087907393556) (lf 10403029131)) (node (lf 96218744414351) (lf 119858444746780) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300559) (lf 1117005969366122548) (lf 114912858300559) (lf 114912858300559)) (node (lf 958515) (lf 1022431474152505358) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 837768495663366196) (lf 118757591285786) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 125358956118044) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 1035945574522470458) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531563521802424) (lf 1044959919260631078) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10478020867438799962132) (lf 1135019264605519877) (lf 14765309990) (lf 10478020867438799962132)) (node (lf 68723570745373) (lf 125358150811692) (lf 68723570745373) (lf 68723570745373)) (node (lf 134706081079493) (lf 14631419988) (lf 134706081079493) (lf 134706081079493)) (node (lf 3440941) (lf 81373255860236) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3539315) (lf 990879888481452046) (lf 1597587)) (node (lf 11342766245) (lf 136354475319416) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 1135002771931168814) (lf 7047159881) (lf 7047159881)) (node (lf 7584194637) (lf 1035953273251348580) (lf 7584194637) (lf 7584194637))) (node (node (lf 112709673787531) (lf 98959536521221) (lf 7231979442191768993812) (lf 112709673787531)) (node (lf 11216124826914795094032) (lf 1080962874132037660) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396716465226405969936) (lf 1026940573888315444) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056419) (lf 1044959918052671508) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 1026919677798285319) (lf 990896382364074016) (lf 1237015)) (node (lf 1107989974287171734) (lf 1135033558256893980) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1008925627905540248) (lf 8855464078357723643962) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703836) (lf 124809335242812) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 221207) (lf 136353267253253) (lf 7010609525898806263864) (lf 221207)) (node (lf 12819341489) (lf 136353804124204) (lf 12819341489) (lf 12819341489)) (node (lf 135805324288167) (lf 136354073264248) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309881) (lf 6936696424625011425292) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1171591) (lf 3359103) (lf 108861181181966) (lf 1171591)) (node (lf 12550791339) (lf 1117019160351539302) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 1117015864568119342) (lf 14698520779) (lf 14698520779)) (node (lf 7584211047) (lf 1135033564967960678) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 125353251864620) (lf 6936696430122569564182) (lf 1140973581)) (node (lf 12148170915) (lf 119860458258460) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 9150666023434607001652) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7852564533) (lf 1022421579353014298) (lf 7852564533) (lf 7852564533))) (node (node (lf 5973155865) (lf 119859250151429) (lf 7010555471708161441828) (lf 5973155865)) (node (lf 12416622761) (lf 113261777682476) (lf 12416622761) (lf 12416622761)) (node (lf 123160135155916) (lf 117661435068492) (lf 123160135155916) (lf 123160135155916)) (node (lf 3211529) (lf 15235334214) (lf 3211529) (lf 3211529))) (node (node (lf 87650737709102135901454371) (lf 126450682986501) (lf 107764756545596) (lf 87650737709102135901454371)) (node (lf 4765294659) (lf 1117019159478976556) (lf 4765294659) (lf 4765294659)) (node (lf 108807751456828358694338600) (lf 15034138708) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293511) (lf 7010591487311040937996) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1187973) (lf 98959536390151) (lf 8559982885914686996500) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 13824786460) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531337228) (lf 8855274923874838855732) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312605488510795824) (lf 1022401787203895308) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940557) (lf 117659422203950) (lf 127553416003606) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 14361985052) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 1026933977221201978) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 1022435873407041568) (lf 16577781975) (lf 16577781975))) (node (node (lf 102264984453258) (lf 112159112200268) (lf 104464611000356) (lf 102264984453258)) (node (lf 105015911211163) (lf 1035930175722176556) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 1117012568046501964) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 6493893502061884063756) (lf 3211543) (lf 3211543))) (node (node (lf 125906229436579) (lf 126458199597158) (lf 7969930296323065118788) (lf 125906229436579)) (node (lf 125907840311491) (lf 837765193840148526) (lf 125907840311491) (lf 125907840311491)) (node (lf 136905372803241) (lf 1035953265466703956) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227993) (lf 127552744914956) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 6493947546356924235790) (lf 1138821)) (node (lf 8486285992611741450374) (lf 136354072666232) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093574) (lf 123159128162350) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056431) (lf 138553499238524) (lf 2056431) (lf 2056431))) (node (node (lf 11476787339) (lf 125353251864604) (lf 6936768486617095995412) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 1080959575597105180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074416656582) (lf 123157382594612) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 811059) (lf 16845488142) (lf 811059) (lf 811059))) (node (node (lf 46731190509587) (lf 98961684070405) (lf 6936714450018637217824) (lf 46731190509587)) (node (lf 12819308695) (lf 138553095847964) (lf 12819308695) (lf 12819308695)) (node (lf 66526426865737) (lf 123159933567034) (lf 66526426865737) (lf 66526426865737)) (node (lf 2072827) (lf 1044959919931719728) (lf 2072827) (lf 2072827))) (node (node (lf 2214813719) (lf 14362984453) (lf 7010609521500759752752) (lf 2214813719)) (node (lf 16980091061) (lf 14361985068) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041039229092) (lf 138552290541652) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440943) (lf 7674521151578461880332) (lf 3440943) (lf 3440943)))) (node (node (node (lf 106501) (lf 3424633) (lf 91268994875406) (lf 106501)) (node (lf 11879653541) (lf 138553498591356) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 1080981569990950958) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 1080990369036763238) (lf 7315693613) (lf 7315693613))) (node (node (lf 112159850864772) (lf 112159112134700) (lf 990899680093700116) (lf 112159850864772)) (node (lf 11879702673) (lf 113262180384796) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573321) (lf 1026943872423198772) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859763) (lf 1022408384944848918) (lf 1859763) (lf 1859763))) (node (node (lf 14429659287) (lf 1080962875541815348) (lf 8560172043696106668064) (lf 14429659287)) (node (lf 1405154423310975000) (lf 837765192095219756) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 121510733439131) (lf 9150620990736868098106) (lf 121510733439131) (lf 121510733439131)) (node (lf 9335178535360133824700) (lf 16845865020) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4228046863) (lf 138552290615420) (lf 990896383974686776) (lf 4228046863)) (node (lf 12819243169) (lf 126458467762220) (lf 12819243169) (lf 12819243169)) (node (lf 9076870068535266394278) (lf 131956429406320) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473723) (lf 990879888347234316) (lf 3473723) (lf 3473723)))) (node (node (node (lf 139269) (lf 3473791) (lf 127552879132686) (lf 139269)) (node (lf 837765199679471754) (lf 1117024657909678192) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893197963) (lf 9150611976940543574062) (lf 13893197963) (lf 13893197963)) (node (lf 909359) (lf 8855473108646722584676) (lf 909359) (lf 909359))) (node (node (lf 2214731789) (lf 131950321729580) (lf 7969714098252183502870) (lf 2214731789)) (node (lf 1466515) (lf 1080976068271767580) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 918836584202731578) (lf 1728595) (lf 1728595)) (node (lf 16712114357) (lf 1022435873004388378) (lf 16712114357) (lf 16712114357))) (node (node (lf 14563877015) (lf 1026922976333217797) (lf 7010591500505180471332) (lf 14563877015)) (node (lf 16711622825) (lf 123157382332460) (lf 16711622825) (lf 16711622825)) (node (lf 123709890961617) (lf 1035940071327039564) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326217) (lf 15235416144) (lf 3326217) (lf 3326217))) (node (node (lf 11476983971) (lf 136348368306260) (lf 114361826410556) (lf 11476983971)) (node (lf 13624729795) (lf 1135043453861691436) (lf 13624729795) (lf 13624729795)) (node (lf 128108608659657) (lf 138552827412564) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490125) (lf 990895281510252556) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253521) (lf 102263641554972) (lf 6936696429023057936404) (lf 1253521)) (node (lf 34637904994319) (lf 15032746012) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301381) (lf 918833285667848244) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057856721) (lf 1022418279878557708) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7674638256168252850316) (lf 119858445475886) (lf 87971265249306) (lf 7674638256168252850316)) (node (lf 103915996995733) (lf 126450682986524) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544308434414017740820) (lf 1135020368278290490) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 66527500640313) (lf 1022408385884373028) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 981886983751221386) (lf 119860458725452) (lf 118758262374436) (lf 981886983751221386)) (node (lf 9224218816401005428890) (lf 112155823800364) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 1117015866581385292) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 990869992742436876) (lf 3490077) (lf 3490077))) (node (node (lf 8412526037914533249156) (lf 136353804124165) (lf 118760409858116) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 8412553062806469427246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150634525732254580904) (lf 1080990361923141716) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3318163) (lf 7231790287708884205582) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 84671925010446) (lf 1138823)) (node (lf 3825541159) (lf 125359359041636) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 1135020367472984110) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 1117024663345496176) (lf 1859755) (lf 1859755))) (node (node (lf 7453250302387237781643) (lf 126450682527751) (lf 7010591491709087449108) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 918833285130780700) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074416623758) (lf 1135006070466052148) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2056437) (lf 1022418280415428628) (lf 2056437) (lf 2056437))) (node (node (lf 83417800140907063963435012) (lf 119858847449093) (lf 96767761055776) (lf 83417800140907063963435012)) (node (lf 12013854871) (lf 136354475212828) (lf 12013854871) (lf 12013854871)) (node (lf 123709622509769) (lf 1117012566838542394) (lf 123709622509769) (lf 123709622509769)) (node (lf 208915598835820) (lf 1130507972423172152) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 2214780943) (lf 14631420039) (lf 103365904662576) (lf 2214780943)) (node (lf 4228341807) (lf 131948912214060) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 126458200178790) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 6125012663782550487052) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155205) (lf 3219847) (lf 101164599672846) (lf 1155205)) (node (lf 15637815465) (lf 1117018059967332357) (lf 15637815465) (lf 15637815465)) (node (lf 14564335817) (lf 1026940573485662254) (lf 14564335817) (lf 14564335817)) (node (lf 16175177957) (lf 1135039062123446384) (lf 16175177957) (lf 16175177957))) (node (node (lf 113809185431691) (lf 8926167084) (lf 14765162516) (lf 113809185431691)) (node (lf 16174686353) (lf 123157785034780) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595473) (lf 1135030263480287284) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389599349) (lf 1044959918186889238) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910037) (lf 1116991672695062580) (lf 108862389141536) (lf 1677910037)) (node (lf 1515701) (lf 119858444746796) (lf 1515701) (lf 1515701)) (node (lf 1126020867820175514) (lf 9298276008120105762874) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3162371) (lf 16845881406) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 14362402900) (lf 118759604551736) (lf 1318945)) (node (lf 12416589985) (lf 125359358771244) (lf 12416589985) (lf 12416589985)) (node (lf 62129454243941) (lf 1135032464248373348) (lf 62129454243941) (lf 62129454243941)) (node (lf 3547567) (lf 7969732107153134878732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 131950321729543) (lf 7674521155976508391444) (lf 598033)) (node (lf 33538124898317) (lf 1135039055815114759) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 9150666020136072118318) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 9298276031209849946212) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 138547525812268) (lf 101165136543766) (lf 5436088337)) (node (lf 31339638579237) (lf 14362984476) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134467) (lf 8412634134196832010298) (lf 14430134467) (lf 14430134467)) (node (lf 1135043461982748852) (lf 16845586458) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12416458905) (lf 1035930177937129530) (lf 101166076067876) (lf 12416458905)) (node (lf 11584834534455804051482) (lf 1135006070465789996) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709823844560) (lf 119861130395724) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162383) (lf 16846094424) (lf 3162383) (lf 3162383))) (node (node (lf 55528894275619) (lf 14631485445) (lf 127555966140476) (lf 55528894275619)) (node (lf 1613893) (lf 963869287981154350) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 131956025983060) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293521) (lf 7969849200743446724620) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1646745) (lf 13824655367) (lf 990879888884105236) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 136347495268380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 8412634130898297126964) (lf 121509793800333) (lf 121509793800333)) (node (lf 1085498367919587536) (lf 1022431474018287628) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5570207763) (lf 1035923580733145134) (lf 101165404979226) (lf 5570207763)) (node (lf 101716973625493) (lf 14631485468) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 1026922976333430842) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643491687329514818043960) (lf 1130511269615927332) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 33537319477275) (lf 1026932874152804428) (lf 6789194543922755797030) (lf 33537319477275)) (node (lf 33539064504349) (lf 1026932871938015276) (lf 33539064504349) (lf 33539064504349)) (node (lf 107598382910851810972958756) (lf 9150611993433217990732) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195173) (lf 6051198665889813790732) (lf 3195173) (lf 3195173))) (node (node (lf 56628003266595) (lf 138552827486332) (lf 114362497499206) (lf 56628003266595)) (node (lf 1468213065706651654) (lf 9297996778346138517550) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 893003) (lf 1135039055815114836) (lf 893003) (lf 893003)) (node (lf 3424613) (lf 5682272792713718054926) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 7010438366023221690382) (lf 548869)) (node (lf 11745435815) (lf 125358956118021) (lf 118761215164496) (lf 11745435815)) (node (lf 118211393151171) (lf 1008918478394589230) (lf 118211393151171) (lf 118211393151171)) (node (lf 13355938164704931299370) (lf 131956026818672) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1812045835) (lf 14361526279) (lf 7231862348601457147924) (lf 1812045835)) (node (lf 131403519221927) (lf 113261374980124) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 123159128211508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085497268139327664) (lf 16845471756) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403111059) (lf 1135002772535476270) (lf 990896381961420826) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 136353804124188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270019068102) (lf 119861130248250) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136904835801273) (lf 1022413883576811558) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537319477269) (lf 1080976069681348684) (lf 990895283255083046) (lf 33537319477269)) (node (lf 33538661785629) (lf 14362984492) (lf 33538661785629) (lf 33538661785629)) (node (lf 134705812644037) (lf 9298239989218691383372) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309863) (lf 7231790286609372577804) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3359091) (lf 7231844330904412749838) (lf 1335435)) (node (lf 3825606697) (lf 131956428808304) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 1035923578652622894) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 131956429504624) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 136347495137287) (lf 7674692292762348781588) (lf 80999653353768227677749252)) (node (lf 62125695688721) (lf 123157382332444) (lf 62125695688721) (lf 62125695688721)) (node (lf 1513254010118275088) (lf 1117010367412633652) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023651) (lf 1022431474555158548) (lf 2023651) (lf 2023651))) (node (node (lf 810731505810817156) (lf 123157383012404) (lf 990895282852429856) (lf 810731505810817156)) (node (lf 1107989974287270054) (lf 1135032458745249820) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 136904298930377) (lf 1117015865373425722) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104664527037) (lf 16845832248) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 516129) (lf 126457662455815) (lf 118759067680816) (lf 516129)) (node (lf 1564847) (lf 125358687682604) (lf 1564847) (lf 1564847)) (node (lf 131407277777095) (lf 125358956986468) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211577) (lf 8559982881516640485388) (lf 3211577) (lf 3211577)))) (node (node (node (lf 188423) (lf 3473789) (lf 7305793436785970806798) (lf 188423)) (node (lf 3154468899) (lf 1135032459483644004) (lf 3154468899) (lf 3154468899)) (node (lf 5167996939) (lf 1026943872020545582) (lf 5167996939) (lf 5167996939)) (node (lf 16980484301) (lf 1135032465456332900) (lf 16980484301) (lf 16980484301))) (node (node (lf 927837190414786694) (lf 15032745989) (lf 990876590483390486) (lf 927837190414786694)) (node (lf 3557187603) (lf 113263388491804) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353737) (lf 8855473082258443518004) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566549) (lf 1022408385213284378) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972893717) (lf 102260219002885) (lf 6936723459416915230756) (lf 5972893717)) (node (lf 1515673) (lf 1135002771930857516) (lf 1515673) (lf 1515673)) (node (lf 139103053766861) (lf 1080977173957705804) (lf 139103053766861) (lf 139103053766861)) (node (lf 3514795) (lf 1022431477910601798) (lf 3514795) (lf 3514795))) (node (node (lf 123156108083344) (lf 15033073671) (lf 8560145037491505184828) (lf 123156108083344)) (node (lf 104465954111648) (lf 1080989262411497516) (lf 104465954111648) (lf 104465954111648)) (node (lf 62129454227497) (lf 1135039061318140016) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211591) (lf 8560081960708442816524) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253511) (lf 95666571690012) (lf 6936669407425293664276) (lf 1253511)) (node (lf 33538124849165) (lf 98959536521244) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688531386436) (lf 981886985428222004) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129454063665) (lf 1022395190134030348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 113261374980103) (lf 7305793441184017317910) (lf 14026940559)) (node (lf 31339638464533) (lf 131955220676636) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369429) (lf 113262180597818) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 1022421579755667488) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959660571) (lf 1135009369739460666) (lf 7674701308757696561188) (lf 3959660571)) (node (lf 103916399648923) (lf 119859250151468) (lf 103916399648923) (lf 103916399648923)) (node (lf 1013430876934635680) (lf 1117010369023246412) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293461) (lf 16846225512) (lf 3293461) (lf 3293461))) (node (node (lf 88253503491431971867082756) (lf 125358687682565) (lf 14765506622) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 9297969756748374245422) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835899593) (lf 131956428636244) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490133) (lf 114358605185036) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3211625) (lf 990874390923231246) (lf 155659)) (node (lf 127005338427555) (lf 126458468016230) (lf 127557845188696) (lf 127005338427555)) (node (lf 7896134315035445444742) (lf 9298077843139431333934) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941707) (lf 126458871332966) (lf 1941707) (lf 1941707))) (node (node (lf 11476770955) (lf 15033475100) (lf 8560027921910960783380) (lf 11476770955)) (node (lf 105015105904783) (lf 123156979630108) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967751) (lf 1135020367875637300) (lf 131405666967751) (lf 131405666967751)) (node (lf 974947) (lf 1022435872199081998) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 918833285130780677) (lf 14765211674) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 126458467762204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270018969750) (lf 1080981570796257338) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9187586568371679461560) (lf 15235072038) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10478020867438799962124) (lf 1135019265209892940) (lf 990893084902883376) (lf 10478020867438799962124)) (node (lf 12685107381) (lf 131955220676652) (lf 12685107381) (lf 12685107381)) (node (lf 134706081079461) (lf 15034073172) (lf 134706081079461) (lf 134706081079461)) (node (lf 3457325) (lf 5682272791614206427148) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3252619) (lf 87970459942926) (lf 1597603)) (node (lf 11879653543) (lf 136354475335800) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 119861130149934) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 1080989269525135460) (lf 7584194605) (lf 7584194605))) (node (node (lf 79174300680324) (lf 98964972404780) (lf 7674701299961603538964) (lf 79174300680324)) (node (lf 11216124826914660876304) (lf 1116991671687872540) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573325) (lf 1035947773143072820) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056403) (lf 15234924564) (lf 2056403) (lf 2056403))) (node (node (lf 1252013892092182534) (lf 1026919680147488820) (lf 104464342564896) (lf 1252013892092182534)) (node (lf 1107989973884518550) (lf 1117024657037197340) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1117015867454570648) (lf 9150611983537613340730) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1139548161054703804) (lf 1044959920737026108) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 4228079631) (lf 136353267359864) (lf 7674692312553558081592) (lf 4228079631)) (node (lf 12819341473) (lf 138552827412524) (lf 12819341473) (lf 12819341473)) (node (lf 128108608413863) (lf 138553096519804) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359035) (lf 7010483400919983849484) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3383707) (lf 114358739402766) (lf 1237127)) (node (lf 11745452171) (lf 1117019159478976519) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1135030263077634094) (lf 13758980235) (lf 13758980235)) (node (lf 925807) (lf 1117024664016584816) (lf 925807) (lf 925807))) (node (node (lf 2214731791) (lf 125353386082348) (lf 7010483406417541988374) (lf 2214731791)) (node (lf 12148170899) (lf 123158993141788) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 9298239976024551850036) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7852433461) (lf 1130507970409906202) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893333) (lf 119859250765882) (lf 990888686051000356) (lf 10268893333)) (node (lf 16711622837) (lf 98961684070444) (lf 16711622837) (lf 16711622837)) (node (lf 138553499295962) (lf 119860458324044) (lf 138553499295962) (lf 138553499295962)) (node (lf 3227913) (lf 16845946950) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 126452763508820) (lf 990900782289698876) (lf 11208532131)) (node (lf 13356277955) (lf 1135033558256893996) (lf 13356277955) (lf 13356277955)) (node (lf 108807751488355205487591464) (lf 125358687682644) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3342663) (lf 101164465455116) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253509) (lf 98965106622492) (lf 84672327663636) (lf 1253509)) (node (lf 1433647) (lf 5637505052) (lf 1433647) (lf 1433647)) (node (lf 121510062301387) (lf 9150422829054728552500) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507192074449) (lf 1022405085738827788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879587985) (lf 117659421491207) (lf 6936696432321592819738) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 14630420508) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486623812) (lf 1035941176475959354) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023655) (lf 124809335013408) (lf 2023655) (lf 2023655))) (node (node (lf 119857170497674) (lf 117661435469900) (lf 990899681167441956) (lf 119857170497674)) (node (lf 9224227824150620029098) (lf 1080966172666970156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892579) (lf 1026943874033811532) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 6936615359831718608908) (lf 3227927) (lf 3227927))) (node (node (lf 125906229469349) (lf 131955757547525) (lf 8560226106682844512324) (lf 125906229469349)) (node (lf 125907840344261) (lf 963872586516086830) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052579048063176) (lf 1080989262411497556) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277145) (lf 5903624714399380570126) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 6936669404126758780942) (lf 1204357)) (node (lf 1384489) (lf 136354072682616) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 1026933976415895598) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958091) (lf 1080989269256700004) (lf 1958091) (lf 1958091))) (node (node (lf 13624270987) (lf 125353386082332) (lf 7010555462912068419604) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 1116988373152940060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936862535504150670) (lf 1026919677798547508) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 679987) (lf 1022401787740766228) (lf 679987) (lf 679987))) (node (node (lf 46731190542357) (lf 98964972666932) (lf 90170691190816) (lf 46731190542357)) (node (lf 12416508055) (lf 125359358771228) (lf 12416508055) (lf 12416508055)) (node (lf 66526426865689) (lf 1026940574290968634) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056411) (lf 15235153968) (lf 2056411) (lf 2056411))) (node (node (lf 2214813711) (lf 14362984581) (lf 7231970450385677025328) (lf 2214813711)) (node (lf 138551150198964) (lf 14630420524) (lf 138551150198964) (lf 138551150198964)) (node (lf 8707908163813707907236) (lf 14631485646) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457327) (lf 990874390789013516) (lf 3457327) (lf 3457327)))) (node (node (node (lf 172037) (lf 3449251) (lf 7010555459613533536270) (lf 172037)) (node (lf 12416524453) (lf 1035953265466703877) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 1117010367009980462) (lf 14027399365) (lf 14027399365)) (node (lf 8389501005) (lf 1117019166055792742) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 112159246352428) (lf 107762072190996) (lf 1171471)) (node (lf 16174686383) (lf 102260219002908) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595529) (lf 1035951071677956148) (lf 132505178595529) (lf 132505178595529)) (node (lf 1728691) (lf 1022425977131155478) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 1116991671687872517) (lf 107762877497376) (lf 14429642899)) (node (lf 11511308765289616048152) (lf 113261374980140) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 121510733373595) (lf 9298194943326812946490) (lf 121510733373595) (lf 121510733373595)) (node (lf 974911) (lf 1022431477373730878) (lf 974911) (lf 974911))) (node (node (lf 188431) (lf 138552290631804) (lf 104465953177656) (lf 188431)) (node (lf 12685090993) (lf 131956025983020) (lf 12685090993) (lf 12685090993)) (node (lf 9076843046387410583718) (lf 136354475917432) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506491) (lf 87970325725196) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204805) (lf 3539327) (lf 5903633724897170210836) (lf 204805)) (node (lf 26941055131685) (lf 1117024658043895920) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504387) (lf 9298185929530488422446) (lf 14698504387) (lf 14698504387)) (node (lf 16175194343) (lf 9150621013826612281444) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473613) (lf 136347495268357) (lf 990879889018322966) (lf 3288473613)) (node (lf 12550824099) (lf 1117004865827602460) (lf 12550824099) (lf 12550824099)) (node (lf 5704933443) (lf 963882482926190650) (lf 5704933443) (lf 5704933443)) (node (lf 16980549861) (lf 124809334964250) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780629) (lf 1026922978548154426) (lf 7674674287159932289060) (lf 10805780629)) (node (lf 16711622809) (lf 1026919677798285356) (lf 16711622809) (lf 16711622809)) (node (lf 123709890961569) (lf 1080976068271833164) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195149) (lf 16846028880) (lf 3195149) (lf 3195149))) (node (node (lf 8338730055520019054755) (lf 136347495596039) (lf 990910677894496316) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 6862999539014284247086) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803303) (lf 15034171476) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211601) (lf 103363488743436) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384593) (lf 112159112134684) (lf 7010483405318030360596) (lf 1384593)) (node (lf 34637770711055) (lf 125351036813340) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 963882482523537460) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057856689) (lf 1022420478901846028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1204243) (lf 1026916381478387758) (lf 6936714446720102334490) (lf 1204243)) (node (lf 103916265447589) (lf 131948912214044) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486509076) (lf 117660227108922) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13872496543863466164312) (lf 1022418281489170468) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 981886983751221386) (lf 123158993608780) (lf 1044956070835716132) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 117661435002924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139018789) (lf 1135030265090900044) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522845) (lf 78074720927756) (lf 3522845) (lf 3522845))) (node (node (lf 1026919682161262724) (lf 136353804230776) (lf 1044956072983199812) (lf 1026919682161262724)) (node (lf 1026932878448541828) (lf 8486340039101441851438) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9150666052579047833768) (lf 1117019159478976596) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3514795) (lf 7674512145478718750734) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 6493974567954688507918) (lf 1204359)) (node (lf 7046766631) (lf 125359359058020) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 117659421802542) (lf 5973286983) (lf 5973286983)) (node (lf 2056395) (lf 1135039061855010928) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 131948911755269) (lf 7674674278363839266836) (lf 1155085)) (node (lf 8781505959233624260750) (lf 113261777682460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071970524325265550) (lf 119861130199092) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007267) (lf 1022420479438716948) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 119858848112692) (lf 6936804522011184791584) (lf 83418980732527781374738436)) (node (lf 12819161239) (lf 138553498501148) (lf 12819161239) (lf 12819161239)) (node (lf 136904298930391) (lf 1135026965348057146) (lf 136904298930391) (lf 136904298930391)) (node (lf 1711436585663037500) (lf 1022425979412856888) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 4228128791) (lf 15034073221) (lf 104465416306736) (lf 4228128791)) (node (lf 516155) (lf 136347495596076) (lf 516155) (lf 516155)) (node (lf 57731273252903) (lf 131955758317680) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473717) (lf 6789095450437302304780) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1220741) (lf 3375485) (lf 990895281644470286) (lf 1220741)) (node (lf 15637881001) (lf 1117018060839911524) (lf 15637881001) (lf 15637881001)) (node (lf 15638077641) (lf 1035947772740419630) (lf 15638077641) (lf 15638077641)) (node (lf 16980517101) (lf 1135043460169957496) (lf 16980517101) (lf 16980517101))) (node (node (lf 113811198713999) (lf 14362386476) (lf 127553281785876) (lf 113811198713999)) (node (lf 1080961229026295952) (lf 1026922976333217820) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556937) (lf 8486529193584326639668) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121131109) (lf 15234940950) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797335) (lf 1135006071070359604) (lf 114359947362336) (lf 2214797335)) (node (lf 12416622761) (lf 123156979630124) (lf 12416622761) (lf 12416622761)) (node (lf 9224362949183415074970) (lf 113263388557388) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293443) (lf 1022431477776384068) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 14630420485) (lf 1044956072177893432) (lf 2214830105)) (node (lf 855787295642878112) (lf 131956428636204) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 66527500755045) (lf 1080990368231456870) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195205) (lf 90169349013516) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598057) (lf 2953019397) (lf 990874391325884436) (lf 598057)) (node (lf 33538393350181) (lf 1135039056553410672) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388921925) (lf 9298239972726016966702) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 9150666050922397696102) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 810743599364210734) (lf 7010609507207108591638) (lf 5436219409)) (node (lf 31339638579221) (lf 14631419932) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 8486421110491804434490) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 1022407286104293408) (lf 2023543) (lf 2023543))) (node (node (lf 14563942553) (lf 1080966174076698682) (lf 7010609514903689986084) (lf 14563942553)) (node (lf 11584834534455803985946) (lf 918836583665713196) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1013430876934635680) (lf 123159665279052) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178773) (lf 1802339) (lf 3178773) (lf 3178773))) (node (node (lf 29140078370853) (lf 14631485573) (lf 990899682912272446) (lf 29140078370853)) (node (lf 55531042021443) (lf 981883686490636334) (lf 55531042021443) (lf 55531042021443)) (node (lf 136904835915945) (lf 136354072559700) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342673) (lf 990896381021896716) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646761) (lf 13825531932) (lf 87970862596116) (lf 1646761)) (node (lf 97318524510375) (lf 138546786959388) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 8855355988668131672116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085498367919587504) (lf 1022435872064864268) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10134659219) (lf 1035923578652311559) (lf 7010609509406131847194) (lf 10134659219)) (node (lf 103915996881045) (lf 15034138652) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 1035930175722389562) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456473) (lf 1022435873675477028) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15944730714125) (lf 1035940071326973957) (lf 8560081975002093977638) (lf 15944730714125)) (node (lf 68723570860085) (lf 1080976068271767596) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678058756990325784612) (lf 8855473095452583051340) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227941) (lf 6493920523659648335884) (lf 3227941) (lf 3227941))) (node (node (lf 10846892702916925472774) (lf 138552827502716) (lf 118760544075846) (lf 10846892702916925472774)) (node (lf 12027736542807803314182) (lf 927853685101920302) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 892971) (lf 1135043453861691476) (lf 892971) (lf 892971)) (node (lf 3457381) (lf 5903633721598635327502) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 90119) (lf 3424615) (lf 7231799294908138962958) (lf 90119)) (node (lf 127005338443943) (lf 125358956388452) (lf 14765654096) (lf 127005338443943)) (node (lf 127007486173379) (lf 8412634127599762243630) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958125) (lf 136354073329784) (lf 1958125) (lf 1958125))) (node (node (lf 5033271307) (lf 14362402844) (lf 7305649324896429572116) (lf 5033271307)) (node (lf 105015240155279) (lf 95663149137948) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 1026933976818548788) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974965) (lf 1022408384407977998) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 1135002772669693998) (lf 104463939911706) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 138552827412508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 972895731106496662) (lf 123159665131578) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1121531563521933528) (lf 1022421580158320678) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 33537319477261) (lf 1117004865827602437) (lf 103365233573926) (lf 33537319477261)) (node (lf 68723570810925) (lf 14631419948) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705812644005) (lf 9298276018015710412876) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326247) (lf 990873291277369356) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3424627) (lf 7674566188674247294990) (lf 1597579)) (node (lf 7046832169) (lf 131956428636167) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 1080959575597416494) (lf 5973352521) (lf 5973352521)) (node (lf 7584194661) (lf 136354476015736) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000833945388945089052676) (lf 138547391594524) (lf 990895282047123476) (lf 81000833945388945089052676)) (node (lf 62125695672361) (lf 1026919677798285340) (lf 62125695672361) (lf 62125695672361)) (node (lf 1513271052884082704) (lf 1135024765922148404) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 2023635) (lf 1022435872601735188) (lf 2023635) (lf 2023635))) (node (node (lf 98966046916740) (lf 1026919677798285317) (lf 103364830920736) (lf 98966046916740)) (node (lf 1107989974287270038) (lf 1080990361923141660) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136904298930329) (lf 1135030263882940474) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104664395965) (lf 1022424880169648188) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1812127759) (lf 131955220848752) (lf 14765391920) (lf 1812127759)) (node (lf 12819325103) (lf 126458199326764) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777063) (lf 126458468614246) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227961) (lf 84671790792716) (lf 3227961) (lf 3227961)))) (node (node (node (lf 319495) (lf 3506557) (lf 990899679691046926) (lf 319495)) (node (lf 3959808043) (lf 1080990361923141637) (lf 3959808043) (lf 3959808043)) (node (lf 13893214411) (lf 1035951071275302958) (lf 13893214411) (lf 13893214411)) (node (lf 1135039063399366860) (lf 1080990369439416422) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 927837190347636870) (lf 15033475116) (lf 84672461881366) (lf 927837190347636870)) (node (lf 1482931) (lf 112155823800348) (lf 1482931) (lf 1482931)) (node (lf 132506252353681) (lf 9150620987438333214772) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389566517) (lf 1022418280818081818) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825475609) (lf 102263507550266) (lf 6789194542823244169252) (lf 3825475609)) (node (lf 2039993) (lf 837768490630152236) (lf 2039993) (lf 2039993)) (node (lf 139103322218701) (lf 1117005970976735308) (lf 139103322218701) (lf 139103322218701)) (node (lf 3383707) (lf 1022435875957178438) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 15033491540) (lf 104466221613116) (lf 2617548835)) (node (lf 103366442483872) (lf 1135032458745249836) (lf 103366442483872) (lf 103366442483872)) (node (lf 66527500738633) (lf 1135043459364651128) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227975) (lf 96766418878476) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384583) (lf 98959536390149) (lf 7010456383720266088468) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 102258474057756) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12248998395249496195084) (lf 1008908583192444980) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13577312605488510992464) (lf 1022398488668962828) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715085) (lf 113261375709230) (lf 114359276273686) (lf 10805715085)) (node (lf 33538661720085) (lf 136353267253276) (lf 33538661720085) (lf 33538661720085)) (node (lf 46734814781461) (lf 119860593377338) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 1022424878290599968) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073868947) (lf 113263388958796) (lf 990896382632509476) (lf 120409073868947)) (node (lf 103916399583387) (lf 123157785034796) (lf 103916399583387) (lf 103916399583387)) (node (lf 827491) (lf 1135024767532761164) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 5682236762817187397644) (lf 3326229) (lf 3326229))) (node (node (lf 88255274414891845003001860) (lf 125358687969380) (lf 127556100358206) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 7527109347266800336942) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835899561) (lf 136354475212884) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178841) (lf 118756651761676) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548875) (lf 3309929) (lf 82472901722126) (lf 548875)) (node (lf 15503515811) (lf 131956026171504) (lf 15571058792) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 113261375291438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941675) (lf 131956429471856) (lf 1941675) (lf 1941675))) (node (node (lf 13624254603) (lf 15033491484) (lf 90169885884436) (lf 13624254603)) (node (lf 105015105872015) (lf 1026916379263352860) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 117659824455732) (lf 114912858267791) (lf 114912858267791)) (node (lf 974931) (lf 124809334865934) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 918833288956182580) (lf 127553684439066) (lf 7748434236364146507923)) (node (lf 12416606359) (lf 131956025983004) (lf 12416606359) (lf 12416606359)) (node (lf 1108003719927611542) (lf 1117010367815286842) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1121531562716496056) (lf 16845684774) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10478020865789331144716) (lf 1135019265344110668) (lf 8560118009296671146032) (lf 10478020865789331144716)) (node (lf 16980091067) (lf 136353267253292) (lf 16980091067) (lf 16980091067)) (node (lf 134705543946405) (lf 126457662455892) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522861) (lf 5903633720499123699724) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 6936714440123032567822) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 138553498501125) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 123159665033262) (lf 14027399367) (lf 14027399367)) (node (lf 8389501029) (lf 1117018066544164964) (lf 8389501029) (lf 8389501029))) (node (node (lf 918813498284261508) (lf 102258474057733) (lf 990896381558767636) (lf 918813498284261508)) (node (lf 11879702697) (lf 1135006070465789980) (lf 11879702697) (lf 11879702697)) (node (lf 132505178595533) (lf 1080983769416859700) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056371) (lf 16845537300) (lf 2056371) (lf 2056371))) (node (node (lf 10268893331) (lf 1035926879268028468) (lf 7305793446681575456800) (lf 10268893331)) (node (lf 1515577) (lf 1135039055815114780) (lf 1515577) (lf 1515577)) (node (lf 1117012018962432152) (lf 9298185936127558189114) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1139548161054572732) (lf 12617277500) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 221199) (lf 136353267253255) (lf 103366441533496) (lf 221199)) (node (lf 12819308721) (lf 15034171436) (lf 12819308721) (lf 12819308721)) (node (lf 135805189808295) (lf 125359359639652) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391803) (lf 7231844329804901122060) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1368199) (lf 3408255) (lf 118756785979406) (lf 1368199)) (node (lf 12550758563) (lf 1135033558256893957) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 8486529190285791756334) (lf 13893198019) (lf 13893198019)) (node (lf 7584210991) (lf 1135039062526099568) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473615) (lf 126450682658821) (lf 7231844335302459260950) (lf 3288473615)) (node (lf 1532083) (lf 1026932871938015260) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906933904) (lf 9298276004821570879540) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16980582645) (lf 1022425977399590938) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805780631) (lf 123157785034757) (lf 8560081973902582349860) (lf 10805780631)) (node (lf 136901614280873) (lf 117659824193580) (lf 136901614280873) (lf 136901614280873)) (node (lf 138553297944780) (lf 123158993207372) (lf 138553297944780) (lf 138553297944780)) (node (lf 3260681) (lf 1022435876628267088) (lf 3260681) (lf 3260681))) (node (node (lf 11476967587) (lf 131950321729620) (lf 108864268189756) (lf 11476967587)) (node (lf 13624713411) (lf 1117024657037197356) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404901) (lf 131955757547604) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440973) (lf 7010609501709550452748) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384581) (lf 102258473926661) (lf 6051252713483388846100) (lf 1384581)) (node (lf 34637904994343) (lf 14361657372) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082829) (lf 9297996781644673400884) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192074417) (lf 1022407284762116108) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027071633) (lf 117659422220334) (lf 7010483408616565243930) (lf 14027071633)) (node (lf 93091568025198314593222676) (lf 15033073692) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544182333624451366932) (lf 1080977172749746234) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023639) (lf 15235022880) (lf 2023639) (lf 2023639))) (node (node (lf 119859250946194) (lf 117661435486284) (lf 107763145932836) (lf 119859250946194)) (node (lf 9224227824150620029082) (lf 1116994970222805036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859779) (lf 1035951073288568908) (lf 1859779) (lf 1859779)) (node (lf 3293463) (lf 7010402336126691033100) (lf 3293463) (lf 3293463))) (node (node (lf 810740302977712260) (lf 131955757719664) (lf 114362363281476) (lf 810740302977712260)) (node (lf 918844288368394372) (lf 981886985025568814) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9150666052579048063144) (lf 1117018059967332436) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293529) (lf 6936642382528994508814) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 7010456380421731205134) (lf 1335429)) (node (lf 2751782949) (lf 138553095847941) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 1080977171944439854) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 1080990368768327782) (lf 1958059) (lf 1958059))) (node (node (lf 11476885643) (lf 126450682527749) (lf 96766955749396) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 1135002771930857500) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781587041621250719886) (lf 1080962874132299828) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13651122103079349665842) (lf 1022405086275698708) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 46732801155093) (lf 98961684070407) (lf 6936723457217891975200) (lf 46732801155093)) (node (lf 16577405079) (lf 126458870415388) (lf 16577405079) (lf 16577405079)) (node (lf 1549287205720621080) (lf 1035947773545726010) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 2056379) (lf 16845766704) (lf 2056379) (lf 2056379))) (node (node (lf 4228128795) (lf 14362984583) (lf 990895283926171696) (lf 4228128795)) (node (lf 1564735) (lf 15033073708) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 15034138830) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309873) (lf 82472767504396) (lf 3309873) (lf 3309873)))) (node (node (node (lf 303109) (lf 3473785) (lf 96766553096206) (lf 303109)) (node (lf 15637749925) (lf 1035953267547095140) (lf 15637749925) (lf 15637749925)) (node (lf 14564270277) (lf 1135024765519495214) (lf 14564270277) (lf 14564270277)) (node (lf 8389500973) (lf 1135033564565307494) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961448974183116652550) (lf 13825515564) (lf 114359142055956) (lf 9961448974183116652550)) (node (lf 132503030849681) (lf 117660226895900) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353743) (lf 1080987067951743028) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224480056518695862450) (lf 1022435872735952918) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963853893275631750) (lf 1116991672560844852) (lf 7674737335355692335136) (lf 963853893275631750)) (node (lf 1405189058262794264) (lf 95663149137964) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1126020867820241098) (lf 9150666026733141884986) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 909375) (lf 1130522266477199422) (lf 909375) (lf 909375))) (node (node (lf 516119) (lf 14361985029) (lf 107764488110136) (lf 516119)) (node (lf 12685090977) (lf 136354072559660) (lf 12685090977) (lf 12685090977)) (node (lf 9076870067985174806694) (lf 138553499172988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 6936714439023520940044) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335877) (lf 13825531909) (lf 6789077440436839301140) (lf 335877)) (node (lf 26941055131661) (lf 1135039055815114757) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504331) (lf 8855473078959908634670) (lf 14698504331) (lf 14698504331)) (node (lf 16175194319) (lf 9298194966416557129828) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957261) (lf 136348368306220) (lf 87970996813846) (lf 5435957261)) (node (lf 12550824083) (lf 1135019264605519900) (lf 12550824083) (lf 12550824083)) (node (lf 5704933395) (lf 981896881435672634) (lf 5704933395) (lf 5704933395)) (node (lf 16980549813) (lf 1044959918455324698) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393365) (lf 1026922978682372154) (lf 990893084097576996) (lf 12416393365)) (node (lf 1531963) (lf 1080962874132037676) (lf 1531963) (lf 1531963)) (node (lf 123709890896033) (lf 1117004865827668044) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244301) (lf 1044959922616074328) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 138546787287045) (lf 118759872987196) (lf 1351717)) (node (lf 14161633475) (lf 7527082325669036064814) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404873) (lf 125358956118100) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244369) (lf 7231979437793722482700) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646737) (lf 112159246352412) (lf 7231844334202947633172) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 126450682658844) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960662733) (lf 981896881033019444) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057660081) (lf 1130511268005314572) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 1026916381612605486) (lf 96767358402586) (lf 1543675923)) (node (lf 103916265447573) (lf 136347495596060) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 119859250364474) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466164280) (lf 1022420480512458788) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18143888236565) (lf 123158993625164) (lf 14765293604) (lf 18143888236565)) (node (lf 1548349) (lf 119860458258476) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280644) (lf 8486529206778466173004) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244321) (lf 5682263784414951669772) (lf 3244321) (lf 3244321))) (node (node (lf 1026919682362613892) (lf 136353804247160) (lf 14765555780) (lf 1026919682362613892)) (node (lf 1026932878649892996) (lf 8855274920576303972398) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9150666052578913616040) (lf 1135033558256894036) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375461) (lf 990873291411587086) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 6789122473134578204686) (lf 1335431)) (node (lf 3288670245) (lf 126458870415365) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 119858445058094) (lf 7047028807) (lf 7047028807)) (node (lf 2056363) (lf 1135043459901522040) (lf 2056363) (lf 2056363))) (node (node (lf 42333143965709) (lf 131950321729564) (lf 101165002326036) (lf 42333143965709)) (node (lf 1450033) (lf 98961684070428) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 123159665082420) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 1022421578950361108) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840614172431630340) (lf 119858848129076) (lf 101165807632416) (lf 83418980840614172431630340)) (node (lf 16577454231) (lf 1035953265466703900) (lf 16577454231) (lf 16577454231)) (node (lf 123709622509721) (lf 1026943872825851962) (lf 123709622509721) (lf 123709622509721)) (node (lf 208915598835772) (lf 1022435875017654328) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 270359) (lf 125358150811653) (lf 107763951239216) (lf 270359)) (node (lf 516143) (lf 138546787287084) (lf 516143) (lf 516143)) (node (lf 108203214782563847118798918) (lf 136353804828792) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506485) (lf 6936669403027247153164) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1351813) (lf 3391869) (lf 103363622961166) (lf 1351813)) (node (lf 1400875) (lf 1117018059967332359) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 1080983769014206510) (lf 15638143177) (lf 15638143177)) (node (lf 16175177933) (lf 1035953273654001764) (lf 16175177933) (lf 16175177933))) (node (node (lf 113811198697611) (lf 14630092805) (lf 5903651740395191353366) (lf 113811198697611)) (node (lf 1466419) (lf 1080966172666970140) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 8855464075059188760628) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121131093) (lf 16845553686) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825410071) (lf 918836583665713157) (lf 118757993938976) (lf 3825410071)) (node (lf 12416622745) (lf 1026916379263352876) (lf 12416622745) (lf 12416622745)) (node (lf 1126020317460381850) (lf 117661570269260) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3416479) (lf 1044959921273897028) (lf 3416479) (lf 3416479))) (node (node (lf 1297054836503805968) (lf 14630821972) (lf 14765457464) (lf 1297054836503805968)) (node (lf 104466222612656) (lf 136354475212844) (lf 104466222612656) (lf 104466222612656)) (node (lf 66528037642343) (lf 1117019165250486374) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227973) (lf 6936723446222775697420) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605869320014184452) (lf 8925839388) (lf 82473304375316) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 1135043453861691397) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 9298276001523035996206) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040714415) (lf 9298240003512342544486) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 837765197128482862) (lf 103364159832086) (lf 9731956877)) (node (lf 29140480991253) (lf 15034073116) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 8855355991966666555450) (lf 14698569923) (lf 14698569923)) (node (lf 991351) (lf 1022413883174158368) (lf 991351) (lf 991351))) (node (node (lf 14564139161) (lf 1116994970222804997) (lf 7674692301558441803812) (lf 14564139161)) (node (lf 11584825526706189451290) (lf 113262180384812) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709823844512) (lf 1026938376475672652) (lf 123709823844512) (lf 123709823844512)) (node (lf 3195157) (lf 1859804) (lf 3195157) (lf 3195157))) (node (node (lf 55528357437477) (lf 14631485447) (lf 108864402407486) (lf 55528357437477)) (node (lf 46734412161093) (lf 1008905284254859310) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803301) (lf 138553095848020) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375445) (lf 104463000387596) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7379454317793767374980) (lf 8926167068) (lf 6125057704176870785044) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 810743593928343580) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 9150503893848021368884) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8892402629997261095088) (lf 124809334849548) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403094675) (lf 1080959577006932014) (lf 7231970438291049119770) (lf 10403094675)) (node (lf 134702859460773) (lf 125358687682588) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415255) (lf 1080966172667183162) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641238745) (lf 1044959919126413348) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537051025429) (lf 1035940073407561804) (lf 96768163708966) (lf 33537051025429)) (node (lf 33539064438813) (lf 1117004865827602476) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076771388835266596) (lf 9150621000632472748108) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260709) (lf 6789068428839538032652) (lf 3260709) (lf 3260709))) (node (node (lf 88859811084653856798556166) (lf 15034171397) (lf 14765572166) (lf 88859811084653856798556166)) (node (lf 118210990497987) (lf 918829987132964910) (lf 118210990497987) (lf 118210990497987)) (node (lf 909387) (lf 15034171606) (lf 909387) (lf 909387)) (node (lf 3506533) (lf 6124994650483552600078) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p36954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec0e2452d881617ba294c717243d1436294807b0a5909e665c827904a2093c12586210c2e1c5c49d89372432322c6588ca502ce00bc202849d092612e406042798e2e3294645850d04f2196c32f8cc717c60e7c6588cb909b214dc2a185411932333c63f86c50c6a4b3a13cc50d25861c5c1678375191632941b68377127624dc6588cb902d2059c26c8537251a150c64c8623199e1b143128723107e1cfc40e8743093a124c24f84b70972332c060864d04f20a5414f866a8e8724dc49d928d0e2e101401792cb247d14363a18c8a8a0f14343538506a5874b1496152c988a6113c01752c5994a322c1cb8717127624dc6588cb908a205a40b384d919324a3429b85430a82333c63f86c50c6a4b149648cc7259f1c6c966d297258d4b2e36d863b0b1a332c13c81d4a593102c37585b7093a124c14780e501814b1e37186510e714b1632d8657198e332c37192990f29168e2b485a2a5871c5c90ccc8b1962486465252c18ada196c20586eb0b6d4afe3628c98a57b08c41158592a57715b42b88212a57307041a283c090271d1c4098604a56f181441e884d10254ad604c81672567115401752358e2e0b3c91a52b1889a112401752af805605b21ebc09907ae043401752ad8b76168294ad2a310a14a362b78571005d1f461d087938e2e0b3c1ba479190461f423a0c5470c8a1cc213cc3a1191609e4663856d0f261d041258b590f224a3436e85b108163292946c1f925191e465f182a10c9a07e42dc839f0e891d0691487930e2e15b49568377071e333c5ac8721107a1d1c3c8874104224a523a0c64d03f21d02956c6250c56188c2238c7ea55719a4954c83f10822072403d21310351d16316929b0cd21e44426881a8e834a6c1088be284f31b8c3a283970f2a21443a0880704f11e56326873884f31d1437185690c9a07e42d183f904f21d0e2288cb084f32d6431683970c9a1ce442588530e8e1d0c40d879504f20e8c5f14745859e1b8c38b81f9251a0db41ba816306ee07e4371928d0ad2193438b8793071e333c5ac8aad0c521c8441e88470e8e1d14401884b0ee6168439c85bb034a33040c68cb10ad6028c2288c7f0c86188a946c64d047e092c5ac8be305420e7c9468738a54f15ac36a86410b254a7e896929da162060c7ef521b84960a6213cc79303f22d6412082a10cd609e424f80b5092d1e4e3c9921b252b0e7c5f1521b840a486a3c9c793199e4a5431b8b58a52f4a4442552958c0e184490d823104561e4c6679297252a192439c884b0e8e20f438e8b5907162ab294bc6b90d86164c6604793a4361e4c94ac6e30412331a3c9d21b045608c494b8cc10ace19240fc929d1996322c32d865f198e2f8c94a92a50b4231b4403883507361e4c94f52a5859e0e3c94952a3906a201a94fc64903f22d6494dc241054209da94ac5b90b764a5c660521ba43632c2946d28d04ed4a4e30b86132469486e949921b041e331a90dc6e3253e4a6c667859b25260734331929525461ae4361921b19814a56324883d0e8e212c39c839f252a2f8a951d29b2542333a90dc6110c0e486a950c6290e354a6e2b49293039a19240fc929b0b4216e494b8cc10b764a7a94bc6110c0e4a5a94dc8030e8e326494d929f99964a7632b8c8aa537198c2cd86110c0e4a7494d8cc12437164c90d8598a537206c3fb85690c92185430386c925354a7640d87f70ad2192430a86070d721b54660929b8b76189c2bb83db07ca31fc2a2847d093e199a94cc84b0e8e20f438d52978daa164a949d293252b197c64552939276084c32d8c8aa523213441e528f90461e52946c7951046214a945c33700be1ea43a7c8190e9d4a2616986b702120c9a943c3cd081d0c3601f822b039a07ca181c3030d420c32942c4d90a714a0e08181010d6d4a06164836ca4ff1bbc09b527d858e0c9a93dc03d0da604a22f7c6ed0bdd49e601e815700fd49de0e681f103de44e636c8306a26f07340f8513180a20f4c223840ca25f44bc20d8419226144be89b8421225d44ce93b9139083244ca93bc41f084a44ba93ac1d304a549ce2238622824303fc090527181fe055c090526f8896188a936c051086601fa935d1430cca44f2934c36302d502b601d80aca4cf0ec41dd919c8ef720ec3bd4001801e001c000926580be0fec3a487c390721f0a931c4bd00fd49863a3883d0e45497e0f1838524a5497638986410daa1cb292dc35324b30d5403f5257887a01fa92ac0fd024d48be38a922ea4a70f9436480a30ace15fc3fd87410f9f1e2c3e792230c0611a2928c0730a55493e32f849ca49b136438a92190a7e1154207524b909a1eb2266c2d10686080c19244c9899201dc2665211a42214fa924c0a31fbd488e31c9222a43b159c36586332439491e08c84f0a48b183c1b6524385920c2a920c56b0b2148fe37786b6a47b0e740b2837f04860d7291dc38503c604648405239886e1c1a91bc2cf0d6d48d61d0836ca4671c4c39752318e2a1364917c4510a6d48b638a9218a4571b1c31b83870e3948a638b9227859e0db2912c84f0f5f21043d75223814609aa910c2c106b1487e167824b06d948760f1857ea43710e42fa521988a2136429f48158c0a213c4208814a42f1aec31a871ca42b0f3421686d107e5484e426884aa423137c270802e8bdf15b432e82110b6d17b62f6807d0bdd) (ReplayFast.packedGroup 6 0x22de93087ac8ffb22dc2ea8a510b7201043918a431d7e196446c82b51e064c5432886e30c66159c36585790fee1fec3fe884d106a208c3d688030f161e741d285a103f20a5411f824b12c60b041bc91449d7f3afc98a83470dd224140378061116e175400b821320fe16e402087231486159c365902f064a0afc1678963048e236431983790af21fdc3fd87fd109a20d441187ad0f161e748a2c35f04d60bb40be88a6a05f2414035801300c200fc1d983a1075a258c06088d906f245148a48271205d41fe020872314861ba41a3932d064a0b1c83f532d807a00fc1d6830320fd4cae42a92c69d7f3afc994c2b5074a0d1c1e2532785d24c963fe88230f393c0e0f193149d7f2414781931500821c8c52186cb116e16e42b38347264a0f1c1e288d906ee0e5c1d086330482258c2bc82c11d7e2002992c6cb0ace0a7c46c8633048215e43fd88350f16099c1bb837907820e844b1532384ce4c7e3fd88350f153c0e7819315927a39de3698e76a5ff185c3404e77807a00fc1638e76a5eb085c7854f558cae12dc33d4f0f868e0e841924f0380821c8c7aa8a42916f3c3c7818a5112ae1b4c49e89d900821c8c521803d00c2006401f8071114e046483f9085116e0f94207898d0cae421e257867aa0ff24f47aac1e311b13c3e7818061002e01bc50c82129e07195433d89b3096e28c275fd21906b13a8632a85b298d31b9c28e87069433196415a867c92af0d1c3748708916f00f401f908d210e167483f47238ad61b442ef85908a93152463489571d4219e439184af1d7e22da391c71512e628642dc87150e4626fa75fc03b007e3afa77dc8230ff93afe78b8f0304be3a12750c5490076010463485b912ae1c5430e8481143226fc38a872312e539de1a383088e471b0c317803d007600fc02085670d5e1a6c1f285771cee3a8477d87fb106a210c391837704ca0b9c18588ac96ab19442cf474d905a1d3402f47eb89524bd402f45498d361a8c5aa8c690bd6184c2a4868112ae4bfc78793130baa16e42b986af0cc61bc47aa8ef101b61fac3828f25028e0aec03f852302a6056475f8eaf008a00d498a8f4d08364c7c0fb8f0304424a2a990c30d06514c7e361862f0ace0c2418381d706ee15e498ec71d26371fec41a8842a62b104401682b50d5e1a8c10983288fd73d5434d86a326263bc406d86f11eb6109c0a484a90fae20b43f5851885030a041095313a5fa4964385476990721da297cc52700fd49660ad92f89e1f184c30e804b00a2125c98a87050d5a013402886a30a16265a2a4cc6916aa1524351869b26261c2c33c85eb24b23c5c35686a30c3e184c026804b009e01447498f0f052e142c13888ee8fd31fa43afc83b0ebd152626384c30a914c663bb81be8a931c542a45317828e4a2a989c7050bd64c4c98a930ea6271c542a484af26254c56027804d0d461abc19453138e2a368a988c41109394c3e293930d898e01fa985c04d009e0cb2984c6cb104f20d44138696a60f20b43f5475b90721d6a97fd2ff0d461a6c982c3470e154c0e40487b2a5ff1c5497f851d1c114c063ea875590761d5297fc7151c514bf60ae92f981da01fa979c04d009e0ca27a1c38106fa22b2634c69b0d460d1c384495796aa1aac35186130d364bcc4ab85df0cfa19ec2c887090b2608e4078804100fe007c11c834d03dd2d5635186130d3617a433d89e788761c1a4abc95713ce1c5c97c8f33069a2d547a18c6896ab0df45aa52f98e2a38c2522c0ef00fd255e97989e70d461a6c38485eb0bd23ccc4ab8a4506f20df45e349578c261c5c4ab895525f24bfc03f4a458d5e184c34d8b55060e00f497e8a4500fe4bbc97fc68101de0f1a97ec381070629d25aacb5519854bce4f386af0d461c5c34d92f30bbe3ccc1aa870b1e4a05641838eaf05c6330c6348b5587022d52979c6a30d361c1c0af87089e870e1c5b449e78d361a8c1a387090bd217ac38592f30c264bfc980868113ce147497e49e79e864c0c4f3807ea6071c5430e861301c612646d253018e2a3d842a9854ca5ff1a6c35183470e16149c97ecf6125f71c542a645498a923d8250eca1b143a01fa97cc95712aa4bba3a7c05f0e9e1fb297ad2f50e994bde3f592f5905a1f5a7a1cf550c3a010401d84811e863a14231897a8efb20b43be52f38d46184c34d85df0cfa0ed438452f181ca01fa0b8c15f00fd05be0b8802302dd4bbe15d82b900fd4bb6121838106b94bae26c83d508194ba61968325020a054409b4b5996b209e46364b59994a32c45ac8ccf0c1a182c26c85370a8632e296fc0f100fd48663dd87b696b348645ac48099046202290cd219109a20f496f521984860e0430587ad073a0d740b19218a5cf102c2d8484b90961eb4972c7390d220d62971d24b10794b86334829f05294b7e312872107022d6296ed28d0c454b6e1c7872ea5b3038c06152d784961f42913c24b0e2e0e8c1c79226a5ab18f439652d381460f942345293859e4a4a968c4af092d4b2e223847ca48b10e403f472f8e2e1cbc39886a124894b163a7805e8f4f1ddc41687a68f571fcc3d552c38b5a17ca3a3c7470f11205e32c86808c0b205c30252b38cb20a5290fc5430e5e1a7c29b4c998e2e1ad416a82d7256614fa41fc4df005d1cfe39f883e98ff1c5c12583a306e12f8e125862292774ac4311474380ee)) (q (ReplayFast.packedGroup 6 0x18dc38e539d8452086c414539b8da60c1a9ccc12d0ed21cf29cbc6d524814e56322872aa727024496c53918122030a9c7c60d0e554e36082816aa71715543875389895a111c249538785660abc03f53858aee13b43f287fea70718d438d53818c8a151439548b7848e22da9bbc38f24b94dd622885430a6d22de1c188b6a6e74b8c1ae53678c8a1cb29a7c0ef03894cfe1fc859ea673150429b530fa05a0674807528b844a4a2a974c6cf0e114a6e11d85f0855b1d2c3cb82aca4ef136429b526987ca15da92cc24706c1494e11d85f4a49b038c06244958c2a125290fc3cd08214846365933e9e1f01249bb4b5580924dd2528c04b26e51c4600d8710909b0b4c9a74841898a4c3a41dd30b25d11d16150874490731c549084835807e49da2c8c56b0b2120ce38a921e905b0144926482b8c72494a414c56926cd209635393389047061452848218ad22d52140c04f0501206611c925890230b3c78748038c9e4a6a3fcc08b24d115de2b38576823700d408d459f8ad2167a0f3c03703cd079601b81e487d300e41f443e780720f9a052c0330149029e01980a6815300cc054412d808a04b208fc035023d02de02180b683ff011c0ff4201808e08020fec04703f9047601a811c87fb01241fe43fb80920fea2d0c5690b411fd642087f88ea321343a847d9909a200a3c1c8190f051dfe40c877e8eb320643ac47c990321f623e3c8190f911efe41687be8edb20b43b64761905a1d823ddc82d0f8d072e3dd81ca8f431eec3d0478f8f761e3a3bac7bb0ee91f963fa87e48fa71fd43e947738fea1dca302c8230c09203e41188208ff720d4419479b906a1e6a3f0c8350fc11f0641a87fa8f731ee43e047f38f7220423f8c7b90fe11f763dc87dc8f9b1ee43e647bd8fe6203a3cbc7f30f2d1e163f987848f031fcc3c0477990761ef239dc8390e751a5e41586968ea720a434b4751904a1a5a0e5c7790395017e3a9805e8e971d4402f47498e96017a39ec74900bd004639e8010a55b192c2b492ac8af3159c2bc457d8ace15f22bdc5670af515fe2b3857ea4bf18e492f43d380a20f4a9b1c04b26c54d662b79358a5b3012c96c4ea18ada3a829a9c4af26a54d1e31f93468a931c4c2a452eb80a24baa96ac71325a949fe026927ea6ff03a405652bd8ad64af2943c051250d1d063898740a50b1c5494252818e2e4a0289bc22b226d49c601e9270824300f4090537d811602b2109c04f042510460288410882b014420a440f80a2103a206c0510819104e028841283e300fc0f8453b8e2a14ea29cc7150a710dd638b83748a7f1c5429f45378e2a14da29ec7150a7902c601d80b083ab15c40ea43d98ade0f62093c03d024d048e01e8122818f012c06345b78ada16da92ac03d24a904de0268136818b012c06240c180960302061c04b018502be01d80ae816700ec0594125807a0492094c03d0251164e2b585928b2f15ac2cb45b58ada16d22d9c56d0b6516c62b685b083df00fc0f741f7807e07da0f9c03f03e507d601f81f487e301041f843ef80820fba1fac04107e90fce02083f287ef01041fb436d8e2e0db21b7c71706dd0dc638b837086e71c5c1b945958ad616522ccc56b0b311cce38987328e631c4c398472d8e261cb2395c7130e55122602584888e4718ec39152bb809e4aea90ac04124294dee130825d1f794de61bb83c68e771cec008537781ba4dd620d87eaa6e703040499371812a188a9b7d053032a443a8d4d1a9234a1bcc8c8536d882215bc1ea86b6a6d7186c128824f0d6e4da626d84dd005d4d9e32885a089130394245936287a712241e9840ea6cb1a743528706a6c70254061536184960e9c14c42978096013c14b53158ada084498a535f8c66078c13352e78dce195c2b685d525cd4d760288506a313410c13891888b231b4491c8590a6a304cc9a853118dce142434f870a8e23009c22993108e1f1c3c34c8710a6b73f74857818322554d66218843707b14be629292f8a6af05dc0c18fa2a6ab054c0a8870aa6a7195c2238498a6a3148c283534fa61600a4082821306590d2637485eb06921c229a6d0f121aa069c815534b803600740b653478cae12bc340532b8cae12ec34047fd8cae17a425a867a803339dc00c47b78f6e1eec9954061a4261fda00cc061002601ac0368019056a196434087fd068e4cce1d293468ffb0ad432c824b07460a641a383c5038a12dc06140199cee1ff400c80410e464d0c99988dd1252242c31786c32693091c9a0c39b26814cce3fe801926864cca9a3c395077d4cce1a3839526654d160f1916aa6873d0c485838711614d06329902e8f5b050c94547478e8e1eb245bc8b706b94ce634f84f90e150066030806f002e01c400c806d26714cfe2b387f70f3215e417485b9065e1c2299ec6c30c5e1c7299dc56d26294ce63748347059e0e8478783272576084c2ea86550cf61c3c2d884fd0a5612dc20653378f3a1e36411878ca66b1a843845333807a00fc998d16121520b948d7532f82fa3b02996c657096e126a910c24724414c562ea86e51d414a468e081f9053e09da930d07d1f6a05f487951c58cae12dc34051c18baa451632a867ca253078c8a8507f828608a4945502f8e3a212e948884a9f3f47142ba91c09e0700f401d8041215644a40c18fd69d7f29447d5817d21d929460bb81831f3d) (q (ReplayFast.packedGroup 6 0x2a2aaacc5670582078c3a98efb0af1555eaa8872aaaab0e4c1c78a7f05822a02aa9d4a50e7145b68b695518a862a2aaa7d3f307de0f34282554d87761c2aaa5c57708ca1f4c3ff523987ee10e491c516da7b21cac919864107262a1c5418a8f07ca298c53f81e30dd245b428e8a88aa9308dc0fb516d8e0e45b4aa3c43907ed45b6383870b047a07dc8b65543a75e1c2aaa0d541151e1b245435541aa86550453f5543aa862a5c320954328962a5aaa2c24306b1550e3628a86aa831b34543553f8c8a512aa9ec5b9053e19a2965c4ad25954efe42988511df61fec2bc86f703ae4efaa9dc6a9060954bea978852aa730b24921830502ae048a59bc6290e421c6c1c586c5166d54de3fa881ca96352c442855358b8215daa99c7f5106154c62dd8576aa5f203c33455278c52549c3908a8707162cdaa96c6e9068249f2a95c6c706fa1c72a94c59d241d50fe38b943eaa4f1b1438d5525aa3e054c09b84f906325472a91c5eb003201faa90c4c909a2039424e551f820e0424a8ec6ff0dfa1ada098c029004604c4a55551ba506541aa8cc411081a44c4a4855178212041c35b55158112037c056551384920834a88c65d0529543e01280e104160302a86c16b283a030208fc0f7023d542e30386150901121e243860d08fd542616a824f06e51d9608d83330f561d92a83c155024507fe2ce81fea4e70fcc1f7864324e5541630786210905540e014802502d5540621e84d10ce619b431154ff8e0a53c4a7ec63b0be5126e2a98680892b125424d54fb839e188aa7cc0f109a153de23c84d0a9eb03ac26744138866104aa79c6070c2a120a1f4c5bb07d153c638285f4a55718a495554ef883e1d32a76c2c7296d53ae376865d042216ca195c6d70e650c8e19586a9064553a60a294e781ee04b2a72c7d729c71db409654e182161adaa6fc0f70239537616386b6a9b707440f954d98b1217daa6bc0ff0245535618b830f0d6d534e18d86b6a9a316241f954cf8dde1422a66c0f902fa0472a65c08b015d532604b816ca98f0b4c01740b7810602daa62c08901be030a972d21324964b92a61c6b30d4a0ca2349c6930c0a1ecc42992e48d271a3434994c18e7252fe9128358a97b03ac05754bb846607ca955d2ab0e3552e611a81f0a96f1ba4192524580824912a5ac58907ed52ce26c8508a9631fec37b54af8bf21ce2253c6f90ea220ba251c035007200dc842405b8946016c25354ad8dda16da3edc4271ea11ef63de87daa9574da428453e18d8e4f8294ac6e3258e4a5441054a98d52529e35a8508a43f10b490f54a58ff62142a51c62f0c6e2e92a50c717059e48faa4fc159025152760ae852b00ee0712a4dc2c303b20bb2a4cc2d706e5525e07380b2a92b038406254938cb6083c2db54918cb6188aa47c08b02d95236048816ca9171bb4108883aa913069c81154878dae0e44164872d290b183c1b95483871e51faa40c6bb0e3d51fe16783a106dd51f61c5947b8d8a4e7aa3cc631288151de3ac8762a8eb092c1ba5473996e39040f18bbca8e3062c08c8c88a8df1ba4a12546d84220cb2a35c105026d21364268213004a05b29cdc341273551a60eb83db0b31519e08c818ea8cb01cc0915463871e51863079234a8bf196c375840b0b61517621f85f6a8b7078c3658578a2730cec1639138a8b30df4910539b858e4e6aa2bc3a106760e341e054558d8a1c7aa29c6d10b31514636b872ca89f0d1c367870aa89b03b40e2544b8dae0e4c396544985a2084aa23c5fd06bd511616383410609510e36c86b696fb18d45be544187ca15faa1fc2c926d64a02a1ec3650d6d50ee9648622a8734dac1b954378a3a509aa1ac6eb0d6d4fee32d93faa8671b649205431811200baa17c6370e3550b636386c5192d50ae3298c56a8531b94a12541d87465072a13c6e728494f3636393cca84b1b4c1a6870a96fb18dc5be54238dd616caa10c25106e1507e2dc85b2a83b092c9fb541b87121b1c38f54198d761b146fc541781ce1202a0ad415199a0dec69c541587120e0c635541380ea01e40e25411a8220e241c28bd0a82333341c58b56a5bb05a40b3836b25b9503e0b2835aa81b0d8c0b753ed87124fb2a05c75f0e91502632183f2a80f197c311540585921adaa01c7e10ff6209c27882dd0df1500631786c30e35031e04980c6a7ff0234056533988964ce29fec8470ee606329fdc40b09254fe632d869f0d32102c2d886ff0a094fde1c69280a7eb1adc9f9c3d107dd4fc61d193aca7df1eec3eb53ed8232062a9f5c5b927d3144437a53e7a52e1c729f2c65d0b614f8e0e881eea7c304641c484f30e3a1f9442353df8c8e188a9eec37d27b71c74971835a916f059445b53d98a8e4e529ebc43f0b614f562db85b1046217da9e9c19321c54f4603d84d9245a100428d85050a0e4f3e082927ea79b0e2438e53cb8d8a4e0a3dcc3e70f72017a9e4c6410daa1caa9e3c43108661c1a9e2ca51092d16462f28590a787190c1f69240a7830ddc38e53bf865e0c129cbc641272d4ef604880c0a7771b3c974843f0e154ee639f8830a76f136429f53b58386496a9d9c23d0be14ec635e85bd0ded1e5e3cb874aa75f055c09253ad84960db29d5c1e324214ea604880c6a74f4a0c09253a5a28644fc379911e85571d2c3cb82aaa74716f4934c63124d14e862a38560a73f) (ReplayFast.packedGroup 6 0x3b2676481791ce9577e0118122aba74b1437995d2abbb021405254bb8ad615c4a5d55db82b214c2aecc123060d575e21b83f2abab0c1c19395b7829a03f40914cc7ab6e331a74ed5d51d3a0b8474c55d585c60b9477b55d38f520cd2779c223043a3bca79ec429084a3cf2ae8d5d1030a05ec74a55d19d3a05dc76455cf81a6036c73d55cd88f60fd2785cf0b1cea060c74e4f0b830a3c2a17dc2fb03f5572e02380431d0d3c2e0c38e669e0b3c1478982191e153c16113821d1e0957260af84310a61571e77481771da157166dc8d4507ca3642a69cf630ad615b4a6955c38aae1caaae0c155025156fe1ad818b2b7b1dcc3da55bb8ad615b46fc8df59bde16ec6fa55ad81fe049aa69d4d32b5a56e62df85c1163d56de2dd8cca83f715ac2b881faab6b56d471f85c11c8d56d62de85bf1c8156ce9258798855b03641564eb58092011475a55b18d4a1ac42844f599ec63d643798f22ab5f10fc2f955ad8ad615b4ad5cb270b7a2c829c2c63107ca4e12ad4cf4109d63d62773cee709d63baaad3c56b0ade0fcaad2c86910da01fa432c86310ca01faa7bc473086a0fc2979c6a50d664bca961c03d2585534e2b5856d278f2c8c59685bb16514db60ab812883b7076c54f4ee1909e1ebc1ad4edd8ad615b403480670be12c5e73f81831d51279e58b85bb16311e5e07594f685531e5c15442c38d4a1a7421e89e6848b1a9434e93c683f708d40f941db9dc23b741728e96839709140fd81db0586072a961c0ff01164a32818c56b0ada28fe03d80790be1275629e8e26927303c4267492b8daa1cca481c64d0dbe1ce23a7c43312550c060228301201d0f563a785168637181c30782988603011c819804920960c6c18a903b07aa1b4c36c8917209e240c219842d20a60c0482449038db21b4c02390330092412c2d790491256414c180c6f31206275481884eb06023fe248bc15309fa163e218852e87ab011c819831520760c6c024904b24aa3fe42c7904f02a613f4218852f242a1b4437f9049061a0f54829458fa4aa3fe40239033062a40ec18d80492096245c2759049085a163a48bc0472066245c1729031061a161c36890530de627522c7d2551ff20c6c024904b242a0f342d785850b1e414a495c2312585240e3798575147d16be1e683f28b1f0c6c0239033062a40ec37989d5127213ac17290492062163c1f943d5a0620b942ba892a8637011c819804920963a4c1ea815309fa10c4297804d06420c6c18a87090b5a4db2281c4510931140628085030d6d0f5602390330092412c7498e9107aa140428194d287ab413c02390330092412c1ea85ad0b5e414c18e83150422410c81d86f3073e240a1eac047206601248258e931d220f5418e8321062a4a2409b43d580f610441ea832129a516be2d685af0e0d568e93f94d2ab4307340f7559f859e1bb4193559d85aa093c1b6559b8b3208dc9205599a1ea3edc0be9080aa6b1af4a9a559781d203c4240541781de505aacac63f09863eae07384829edb3f3c0dc81a51eda3eacac9c0e12779564633b86710c451a0e3418a88907f1884127883f0a6d563e22585410a75326635a8c98ab1b188412782511071562e1d083c4ab0b158c0e081c3152617a4ab7c68507761c3a549d25b00fe17ac38743d38a3a1b9c54984c7098a496c385870f0d3e17541e985049527185430685630d0219ec0e095848d071a0c5454a8f8a9e1582341ca8d151e2a4c54284b70cae48b4228816927f612649e880c101c601d407091c50d0655bc2b1863b0dfe17caac4c447095e4feaac3c44b0a6d50fe375943ea8a319542ea867a872318f41c89450ab0b17a49775583a5de1a1634286070d05560631f84bf0cf555fe0a78136aafb1c6cabdd3b90de955e62cf86f507f21444282557787f2127c24955758fb220f2ab8c845101e199a64cc53f08ae3262547ca8f150a55c4545557389b21412ab8c4512ae214fc0b4956f151155c626c8a88aadf218c43284d9245a059c94694a0aadb102c3758504a6331d3498c516d8dd248da547ca8f0dc61b7c5488a9515124fe45424a8f95162a342be8a970c9a5504314869f0e3620f49098739072e210c3fd8845101e2024350869915122a142288a8f0cce45b424f8a9527f6204454881f910512a3e2dc945f152216fc2dd8a950da22a3a8b6d5410dea1bdc288832f15122a14282832503f245b2ab5c5c10de94a663149298aad3022c1b85567871e48d2ab2c20f005d558e1bb9234aac317544ab52378e2e48daaafc8510ff61bd2aaac213064955462288492aa6754cc2bc54618afa2a5a8b6c3f90816168c5484725aa661bd22bec7250afa2a04aa88a87a8c21cc22bed16d0dae29fcaa8857d06f2298a2bed16d0dae29fc16086d5151e2a1c392874115060f943678a950d3e5504398863d14c62a4c12181e30b82557c3fb857c8e4b45b436a8a8f0d9e2a5436b8a7f0d3e55041bb87270e4a0e3caaa8a63150218cc12181e32abe1fdc3c4857904ce16e42e085bd053e2a4c8a28a90aabf492c1af81630a722a2aaaec7390c020d62aadc6f70ff6207aaabc5cf0caa19ea8b6d16d152618f4aab55598a3e158a8b6d16d2aa248ca8b6d3d9150618ac8b68a950dbe55041bb95570c1a19043948a63151e17041c78a8104860e4c53f82c103c655642bc84d30fee492c1af81630a7a)))) (q (q (ReplayFast.packedGroup 6 0x164ab78c62d04d15bbeac68c9906e920ee2cc959b03dd137e16792d709b205a426f883b041600bab76c63f0cae111c9a984932a2a16bc24054878dae521cb6094b8add73f5488195d9811602c2a5cc2c92bb203fc92194b9060d5766164953903e201e411a95d8add308f421985f6adcf45ac1328fdeaa771a64a9d56e59df6203c2bc825d0cd15b8e10886ed29d60c942dc832f0ded54f632e82952a7a16cab70c5b90cd14a061259280adbf024c1b956dd889618fc96e56db8492082c0ea56d986ba1a443008738adaf0a7c34256d58c5e1b0c2bc56d388ae00bab68c20f03a95b3e26f84550a6d5b363588622a4c7130493156cb8cae1262b64d6c12a115b1e2e094b1a962240aa97c64d0c4e240c2e0952ea5c31974a7582110b724b82b62d3e72d5720f430096aaa5234a4499d56c389b24ce2b60c025005205b2419c7310c1a20caaadd55b0cd155a605183851f6d0236058808d2ad15afea528902ad7b0e1c12082a124564d7cb5dc78f10914f9e9f38738a61b131498656b9aa564b8ca2c540f85820deca07554585820de4aa256b7865e0efa97ac5c125e95a6611d9698a9c704eca7155238bd2548aa1cc71728714b7638b92dc8fab035c3ea483f84a220fa002c04900091d960a18764a6d71c5c9b556b580e6535a098c06d02611d163278744906b08ac41a4a45809a2912af6c1432bd957d621295f4a88715aca21565588aa59520e5c567039507fe10e81fea9ff10fca7f54f1847a53c29d8c6e127615ace21b852eac2b0534b0a54d9846e5362afbc4392bed54d63139534a9db0d04a7655578c76555aa49c6ed292502de06580b6ad2f08cc0f8539d8dc64e725bec62916f920a6371882890431b8c4104281845a0a02408c6e910212a063418a8081bf037cb4b56b182aa535a180c043060116be21685aead5f10dcad345498c161522943c42d250d44de01f9136902b15a440a92c6acf30b34b3c411d828a0472b56c1f906495aae9258358ad535aa46f08b970c6e18e46f48d4f0daa4e046ea56a98c662e5a2fcc5f90bfa5302b53c5df2d4b1b444ab56a3887e14c2b50c6a70a7905c611c8170ad3f08cc0f7569d847617dab20c3ef2c820fcab4dc0eb01655a6697785f4ad2f0224a6296958cbe0302b49d3912d23197c9de45b58dd616d2a19c1ef286607c29b8c6d10b250a46126829126e155960279564ad1f183424c568d8a3a141aa5ac43929690f9eb188122801700e43df874d00160f9ab45c0e926f95a2607193bcad0f185c310849cad0b03ac23c94caac7b0564b1e8122ad070f3c1f756818dce143a92bc23b24ad59fe04c80970c4559f6078823b0cf20af2b3dc0ef09a159e6165802eacef195c223863f0c4559d641c8167005d29160a78a44a80b1c5ca0256738c7e111c9a9967184fe59be0718a50acdb1be434784ecacd74aa433556698d9e4f62b33c69f0d4e1c2ab32c5070dce2094282429b885e103a149c29b0c2e0a4ab31c69f0e6524ae320892aa09f17543875049a0923fe4275904eacc3053c09b84e10a6d5026a04848288ff11fc24186430b5d597e4228efb0afd593e16783a12c9d54c63139530acbb15bc2b5807b07e5596e0709390acb31a9c1935657867649f2b2ac0270056137c0b5853caca71a84193565181ce4df2b27c347064d5936314952aac9702b424354df8276537a3eac7d52c0d592696287ed0a3144c624a921f2c4644c432d8498ac8f0fbcb1183cf0925591631d8592abf71034afd8410a9c30434a7056438106032c05356418c86164a1fdc3cb07f558fe01c8421258958f600e801502b210ec03f563b886201fab1cc049263158de217848f081919ce33985f6ac6b1554b19c15d0a6158c601180acac5f10e41f9562d88661042b15c0e708f602bab14c15f0e0a10fc297562781ce02bab12c0e701590c5e34c8317060d510e1639442ac470f3421683eeac43035c23180a6ac23021405347d58fae1f543dd87552c220fee20d83faac3f08f403f561daa2e04dab0dc319063e1adab0cc4310819585e04480df015d585607e8136ac2708dc9365611801e029ab07c0ff2bcd53be02494eeac1b005400e807eac17004c00d807eac0358040915609a506048ab03c41b0949581603980770a61580e0929601a4f64a0aaffc23d0be557f625c92f8abf7196c2d955f9811a023c31154e381ee538aafbc58907e1534621c94d0ab4308acad055f5879616741fe55f382a651aaaf8c03b01ce01fa245c48b0922188a3e2c41907960fec1f387790f8957be1e883f4851318ec7aa427f84fe0a24311446f81d611bc04780aeabdb03e4172811aabd701e403d85ad0be9536621c94d88e971d2c3d58332abd301e403e83f3005604923f4c02d00520fcc03d8124823b04743f48516abcf0564091525180ee4942af2c213004a03020f3c217038e079a3e3c23d046a164a002c7c7258a00141fd525781e2495a411c8231eee05ec7c041f38dae1b540f94ec99d92061c0bd8e6a8feb1fd44024f1981224a3274ece9d1dea3c641738e9a9d17033474555bb868207ea775ce97028a3baa97ac5bf1bd53d461718143023533062b68cc12b760f946c18f3f8b7635fa660c5c10b7a35f41f28df2997f15ac2b68cbd997a33042df8cbe9e7b3cf479f84211ea13bce77992f51dfd578e0a481411d4d578606f80890181) (ReplayFast.packedGroup 6 0x2f7c1c497d982325dfaac4d22d02ce05a4378852d1b6215ac94688c71246286c5108637301d36c612586ef09b21c5491b975b0c861b6a609c39f0d7e5fb44238773190a2b7c609838902326022623d6c50dbe52bcbd586ef059e4c2c38a86bf2fda20f46d8921308a248c4916873912064b1c2a8816902ce194cbec8c492b12311abecc52d1442391c94697d8afdb1c6c38f863716a60e245394db18dbe210c41e87fb24261ce49638db0af571bbc41a94afad8a136436f87150d7e5fb455d97ab18ce0e24a0d8119107a211c909877319d248b40b1818b034a52bcc0557ab8dde1b7c163833b28860c9468f97ab03f218bc4228843107a20243fd92132f9e602c690839f2dc62fc2bf6c6df0d7e0e74a9597ed154a0e0c0b2871f107a484c92587390c020d72bf6c39d0dde5b1436f86bf058e0cecb2b8325026a5fb4918922d0aa205ac009809126a6600c821883d0346484c896873928261d0c3248a450a055fb61ce86bf2fda2e22c08c38302ca0d72c05d2cf0e7234843298ce9081617bc5f857cf8b7a20a29f5d45f27d655b26d8c6df2f9e5b8c6d857ed8dbe0e0431b93e72fda19441088db0a76f112c9db56c5ad8a0e84c058dfeb01f16f4a2d580bad8a1534c05580d8ca2168ac05c6ef161220d45d78ca928fa0e2c08c88470ee647941cf8c3930134b5c0b1977f834a062a9a0c381048618dc9a056c5aefe0e5c1d296c51a255dfe2a68d1302de2c241ce977ead8b30e436f86530e72213c39f97fd175d54ae1ce837d058217e4b62952ab00f14a4ace8212906b0b3c1c6833b2cae0c94adb8834af1301e41a19788ab931424ae4850eb00b170471f58038e36600c3148d22b0071c6c38f862907062c62c00c3830e3d5ffe2259276affb0e04a3d57018c4e1812b79c1ef2de65c02bfdc3992d715fe607080c2afef03b4bfac22d0579531e16894c6afe7475c8ed86f3235d164e36a8592afe35a6cb918680afdf2b341f28b14a5db18f439552e3a5c64bb2bf6c6df2f9e4f9abf5c2f10d6d5fa621a8492afcf154491857e38e2a136437797e2afcb00fc01e830aafc71b5ca6e57e18d2a0d62030c90300c25d62befc4d30d2a0d646ff92190dde215435b92c70ada388abeed54707ee10d433d57dba176482c27591f6afb318fc5f157d7a21a05dc85d47338a8a1ccabeac6530e715f4e3298c4cafa3484c4814ea18dda3a82bc9c4af2f265ec2be7c65318255f362b586d5246d5f2e326862927cd55763d888512ab95f2608c90baaf8f40fc0d1912697c719645f157c5a3ae472c27590a8af8710cc2835673ace64d1abe0c1332d455efe0828328af7b05a40b3928caf7759fcbb257b9a28242ec0c18fe8af6f1b5c9c057b5a07e06d486f57b386ce188abd8c63f095e5cfabd7c4af088e1202bd6c43507ed5eae69394011a3d5ea60fc977282eb59fc0ba4f9983123e625e2cbc50b7a2f22ba7d6a3087e5d3abd3c43707ed5e9636a97a38c821662bd0c041007e1662bcfc4392a9d5e760708a50af375c1410592b4af33082c14a5797826a137408757958b9e53aa9b5c6ef26d55e4ea8a84968a0301449b48501021d5e4628884ecaf1f57e4058574389065d0c242578d8c321adaa9ec42b2c9152ce28e86e729650836106953caf17190c2405789826e0c9abc3c6d110755e1634f853caf07197c24c52418b720f6c92057818dca16c2271c6f509c654d2bbfc16522095df602780510b6d5cde3259736aef7245c249577995a65b0c581577782c64b5abbac1cd04255dce32585bf0dc21682bb8c0f902355dbe01a803909e55db62df86e10ded2dae5b18b6b28be2d7abb5cbe917da517c5fa5769a506049ab6dc2d12db55d9e228853aaecb53840b557278d9218acb939268a88b1b4ca2257638dc2167a41ac83506055d8626c86b6aebf00b41f5883aaebb058c1af575b8cbe1144311575987ca54d20b9c08b02e55d5e1f98486aeab084419256e9a9d65ba42f75123a246060c85157538cbe124aba8c07b2e9f01e42fb574daa6a54dea9b8666a67f202499f574ba51e203c13b8669283f07e4a0f478183f20cbc19240118f020042ba4c43707dd5cd62239734ae8f117c3355745804e00ac0b55743897a0fcaba0c43907dd5cfe223848282eb53840ba572987ca5ca2937c63f24dd5cf63b9818ea1a7028c31c8268a19f429c7e981832249409681281b5219d40a686981b520515cee0c49124a03f40ac0da90d4a007067c0d19002a003400486481b5203d40060cf81a320015ce60ab94d6ae6f16fc3345735895a126264cd58d19320dcab99ce631cb216f472f57318b823982b97c80f0cd55cb6afc80aeae575b0c0b657298c4e1704a9a9727aa6e19a2b92c7510fed5c8e07480b2ae43181c30a847c879f0f3c1fa571f8c9e19a2b8ec5d10dca16ca294c3a70a515c6e41d96f307dd4abe01392aeae3300ac0935717abf24dfab8ac05f0fba1292b89c051081200ba117c22f04254f5e297858f27ad5c46075937cae1f0a54149865f27214f1630b861b0c424f12b86c153026d5c2e1089510a8db1bb4a3656cdad9a14dab84d623248210ccb7d57078d6a0d9429e5705852a4b6414e570385aa5b041ba57018bea164ab7fc20b05255bf61f796fbab3617d492056f98a5e054c0af8322ade720ec03e84392de55bde95e8212adeb084c19156f383de)) (q (ReplayFast.packedGroup 6 0x559c167936b1bfd1e761bd869689c72c245d7837f0556193436f84e319521a5e1608ee089c70aac316824316120dfc3268a330c821b5438986bf058e0e4c89c81112b6e1a5c61c839b0542240cbef84e28d2f0e94b2b86ef1bfd0aae34b82ab0f391e661cf873885570aac51987991446348c58c8bbd1ae20e84a5c925f196d288e31e944b14460e3c55d8b8918cd288e31e944b0ae64b543508a23144e04645c49567254a0e84a4193f1049e5f74ad681f5185e2de459e83e5073e42aa5c4cb6724be3362513ca2325aa1a8431e944b0ae6319c5a98c79254a0e849f883e501465f74bf88bdf073e3f5a511d2d50d4218f4a258573157629cc55297ef2ace4a941d093f103c6093cbee8a8103ea0e7c8b14799855615cc51987991a462c645de9567074252e41c7824b049e32dca398c4903ea0e141cf915c8f3328cc2a286450ae65f641c7844b19d2195c25797930b5e11f2155ca330d7e1e645138a2316322ef41bf8b89196e0464155925f2b66134c6b881630896151429e4b89858e1b5c19d8393060a075c4158d710e671914399479994665104bec8377302e561cc0a8799174648c45c45815b02a28caac3ca330c7a1cac34f9586ab670b0412181e306be56cc176581795fa48c456f5441946618f4a259441302e0dec1bf8b52b02f28cc2a286bf302e0464160879916f20f941ce940f0f661ec477d87e10f3649a427a86f305d51e6608c82c10d7e078c17687993033492c91e581794661514c0ac63d28961afc5a98c790486604ea60980b8f6648f2a60c0a307ca18cca6054419466151431e944b0d7e2b345398aa50c62078ca2096d78fee492c1ce9544a9833bec3c8878d24d211ac86985b9093e5b5a3cec6970ae628cc7128b090c7a512c65481190f3a344cab39483071e093cad68baf1c4707d4617c1e3070a42023cecb091466389431e944b1952046434b86bf06f62ebc16082430c66078c176879d1df61e342bc980f26be16e4711829f22891a5e519869706ee0e3c1c994c1185e348c58c8bbd196e0464c058d71014656f2c05c5451c1e48c46d94c2f94660e4c1c7863d185e347ca7d8d06902f0ad440b54fb96ce2aec51986d5270233640518c67023215ac38986ef09b21adc16982d1024e5c6c01380b11f1530be5198393071e0ddca7d85450e4e30bc58a8bbb196635b405181192b7b059491e8db7ab7a063a617d80b30261afc64f8ba30232490461782b5074a0b040b28db72479604e519863d2f4215ac38998118dde136435b82d305a25c6c010802708aa05ac41c580b946618f43898afd0ad6602637784d90d6e0b44b8d9745300748b456f54fb946618f49e4872b0d3e14dc2288daea98328cc34b8393071e0ddc3898d131c4a3884654863d0ad61b549e4854b248230e415a86590d0211cc236859929f620ea920c2c10dbe1d4e1cd8653048e530234bca3324821a5c3a985453006390458a8d1f1ada18f495283a1059e52e49f897f1177632cc62280a3070a0e7c7e75803946615ac36a92d51a46383cbf6c4d92941490651986970ea615149208e41162a35b496a86d719660464160837b02ca0e741ad87b50ee6063c0518bbaa4830d5c36f8a330e2615ac36a864125aa2c649208cb702320dec1608e0f0dde136435b82d3024e059477090650c925f9eb3f816a9dc305941ce8ee10e71490651986d525aa15acbf18e0e85d31704313864d10a60b6c4078b5317be0a8433442db8b82189c36f86bf10a621441748efb0ff615e416d86f68ea724acbec8e408d2f389471086d525a90aae1bc82aa89c7214c428880f0fc219a492084f285d317042b386df0d7e214c4288efb0ff6138c41342ab8582090c36f85670c66078c3a986971df61e343d0921928b64d7c13582e906b217242e380d506620e6c15557d98c7a1cc2be9d13706455eae1af96f7a4961fdab69c2c706760c92b62c7812ed951ee42787af2a8938a62e7867c9b6f1ec43da879b0ee60bac0c5832f03760f12609c38125c651ea519cc130dbe5b4c65d8a33072e0e84b628d269b630ad41494a33adee304cb69839d073e349c6268e291c2628cc96b8167146205a494686f11b6e36c4bf356f798265b4c65d8b1d023238a470996f7245a36dab7bd5ad21615b1658e96c5244a503ab62c7392d8a5f4ab69cc130dbe2c74b7b839707420e94b698d26adef304ca5c8d27073a304ca5c8d27163a1b7cb7b96d3989a194cb698738adef304ca5c8d27163a5b14b69c84f0f5e48f45e056c5a58e36dc725852d1c25304e60983a118261b7c1cb83a52dee20f4b6996c515755b4e35f96d2adef484c92587390c02194c546981117e15b4ebfe980114e55b16a3e8b66ab13082c192552b8d6a531c22a853e9827304c35f952b2d8a56241cf97ed108e1dcc61782cf27e24b5c1bb8163193e5f6457e5589ad8a54ac1678c130dbe1afcac497ecad8b54aca5cc2cf106a0e3419d941d27ee1a64376959d06de52e430783072dee56dc191552b98261b7c35f952b18265b141ce8d06ad8b0b1c60986df0d7e562438d871f0c6e2d9c1c18afcab1320f4ac492130e72194c61755898dbe210c41e87fb24265b8c9638e0caa57341ca958c9ea95f0fac1ec4c47ad9e5b4c29b4c138dde5b1435f94af059e4c2cbd58c47073e304c918922d0aa2058cbf68845108e3bec3b995890d06) (q (ReplayFast.packedGroup 6 0x37b499c84510a7e1b6436b91390d3a1a6c34c865f074a595c082816b012259fcb6586469bdb1b5c36c8dba9a6b44e469d4d339bda37e42de8df29a634bd46fa4d218b7e16ec72d4d1780f601e42f8870e84b309642344d0b8a3a513a676ccfd1a6a34846858ced30fe345a67ecd2117eb342c4acd88512b2345a4adc091271925666908d0b19fa4f2c422883d242633b49e89231245a2fd426c8efb299e116cba283ef08a233f44ac895b020a56dc0b580912d9634c482481a3037261dc48181c31a66496c38785b924d234a40e085e72c156256249989388621042c48c09102d5623e0118136ac3f10f4b0f588d868e1ba4385588b815603cac44c3d9086a5482c43c2492eb56216c428cdc97eb14746998cfd0aa6155428d851f0a22621466e8bf50a86345ac42d6c31a2d2fd636f86bf12b2256c69a93cb108620f43fd92130df21bd419785b92b0634c44818397073e0f149c38bf4b1070f948fc588188021252c3fc4d926e961f6367872ab0f71c0c27c86b6b0f3469484b84eb233d61de89a913f09d641f2c3ac155024161ce01380252e351f3e05186390f9d61c605895d904a20dcac37c02300e60492a03c24b280d5b56b6a986da6365002c35c80f0f65617e31f985eb0d34a9cad085b2b01f18ccc0753f18ad64fc25f1c71717c560063629800ae77060cb9d575f8c865d7ab81c24f2e055d6e38a975aa4df1c5493756cb896e5b2a098c065026151e63649478b01b1b8cc0657af8c7e5eba934c6c924d15b4616896d0a8b718cca2d54f1887e53c2a27c6e9289d619e31e944aa8071b04a01586580ea17da993c63328b6078c9935863897e120c24394f3089258bcac05861889619142a29534b0bf12fc340585d895e124ac26c07b3099616e11983c6b0b30a7c869432b8c8a0caac2bc6d7072648cac2ac6412f41614e2e785948e8f1d1c911585189b21144918956d0aa64feac27c3f707b10cae1c9832ab09b01cc265584babb2028c7ee58338dd660cac24c3cd07e1611e3268666b08b122414c4b818c562e02a1dc6572875004601b801103cd610e0b1984188a214fac1fc653048e1812ab5c6bd2ad55b9635e96e4b07b0dfc553583b896e158c1e391c50d0a18349fd94ff847a53fac1cd83916ae0dec53c583986f20dfc55548338a8620cac1bc3f91041609e25f9826b06b18f48e258338816143a843c6570c7e421ac18c63d14314e3e29c853b0d3e4e3ac17c451096e48b4b4496cab05b42a483e817b030e41b4a658f8ab057183430a867cb0530dec5f258278c7e205ac12c1811f69608e25f86848807175c3758655080616c2c10c4bf0ac1607e32192b1005e0fac23e581d8c6e4f9ac0dc2410542434a9b9c383300205949b958178aa214dac0ac5f927cd50d62b69434b023492c9104b8995762e2468f5535aa6a1caac04d29728010bae08c837b05d55fbe32b96729c47195471157e38d7e0f94392574d8b825d32b72c5c12dc916deb8985b6aeff5dfc9635279847249e2befc07305795e4e0ad81c4addb010401d8484a8f751ec481543589b250d2b13c11918711cce22585450e6654d634f8536a973094c014816aa77f028c9d1c1191f054c9626c853f264a4a12106c24904194c9622585509c530e1c9f34e238c7638a2392c5c10e4a54d2706c6bf274528ce2df859e89c70ad49a342e982aa0712155c4af2dd90236519808d05d2138c155857315fa341c64f956729060e3c08c824f2b5a388c5d142ab811a0aac2e082e909c62bf431386bf193e0b0408c837b18722e8a271c2ab0dbe0ba404685c10c4e28cc35f82c70dae0cec1c98307060a4efcadb81d7120615e41cb87f72baa0c8c3ec86ed03f24ab470642e9855602342b984e3146652e4992962705d20b6c4818397073e0464bc994832b5a0e3c2b985292b3a388c59e5793971233a42a2923085d328cc155808d0ae652e49928c672ace092c5ef82e9073e240ab13ca33055602342b994b9264a2aec552956705b6092c4819587873e2a02a5cca33011a0aaca5c8573264a193436f879d16a653ee1ce923d244a240aa5cca33011a15cc99282ab154a0b6ca20c39d12054fc62b685ed1ec54c9637782c70dae0cec1c98307060a56dc98fd13706514a9631382a128b6458e98f935ea157022cb13469785820bb2046ca330d2e023458a8bbb1a3e0e84a4182cf071e4fc489c95ad188a32cc08c8385073e4282046c4e3146642ac8b18afd011a0e3c683408da2c628cc4958545193e2e8c08c8a33070a341c6ae83a12906028c04695ad1f01458e51986d50c8215acbf694faa2730e84a5c4697855644e434b8b15177632cc1bf82c10dbe19347704697a64a28cc38982ab09c61b5432083770dbe458ca2092a50c9a1a5c64f544194661b549c084e2a2c728cc32086d509c61c4ca20916315f95106271938114654c9692e8a32a54b5e842b583573021458e2b58357301144e62718a33058e1b5c19d8393060e0c14adb90ab226e530cbf18e0aa15728cc511c39324b9138e5198b0909c638845118d132ace0e84a4194b9071e093cad68baf195207d491d4a238556138c71085c10c4e2c2451986bf175e0dfc5118ca902320b0461cc1e328b6289e99282ec944738842e08627058e1b5c19d8393060e0c14adb81d7226e15e419187f7072e5f42271ca01140628cc36a84e31a26) (ReplayFast.packedGroup 6 0x96454a84b70f7a11042ff8c590d0a0a7c15a80b48f7b1e44302846508d2194421480d70b9a1ef42544a9591ee1714317879107ca3beca3c8259054a1b4c35c8c5915cd02d694782a50da62a5425b8657073e09ec05a8498971f23dc1528efb24d216e43698b8f096e1a1415a8b43073e33c447b85c50c5e1b4c35c88b714f533c6a678b6e84b3180c12c4c598716530260cc8f70b8a18bc36986b915aa533c67083830e3a20f4925923d16fd293657b838b173927de205983327f6524c09a92c88b8b1b5c3698d350dae1b4c70f86d70da6171471e96c31ca1171636986d70b8926bec1793bd00ea26ae2f98684906b3e7c8ae45c58b8a37f415288f70d72361c5e98b310eff0dfcc0945c58dae1b4c34c8e550dae1b4c1218bd287f71dfc3d442a58da61a6415283fb189e34021fdc3fb0da60a946fc864d11ee1b5c6fe862f0d722bdc2e1c38302ca4f9c34893da87f71b4c152839d073e4b8c61442a58da61a6415283fb072e0e7441a8d1a87f71b4c1528e271c0e36ac47b8dc70c5e1ae4967931d1c690a96369869f054a4ce46da85c30c9a23dc6e3869f054a5004422880f10123bec99c845b0c5e1b4c35c8e11271a39242dd92ab0aee199c41080dd07f64fbcb0345c38d3e0a9499c86d31c990a9636986d70d3e0a946f68db4854b23dc6e3862f0da61ae44fb8d2d149a4f546a38845108620f41f28efb101e1f8490985770b7217142dd85c31b7e0a941ce839f19e2507460c42a5935e26ac32687390d1e13b427994eb028a3064b2482a5094219aa526c9f71a5a193447b8dc70c5e1b4c35c985128022114421883d1df61e443f0921318b21ce4967868f1afe29345248b2907ca49a427684f30b8a170c0a296490942027c2354c5991ee371ca0088451df627dcc2884511a5a1b4c39a8c590cbe397473085bb24d20e74bdf4e61873a33b272ec6d90dae1a7434d824b27bd316647b864d0da61ae472e839f18b13976a00884510123bec2dd92ad255649a41378c0a9a5b23dc6e3862f0da61ae434c8dc330a23974967839d189e34da4fbc6d31c36371c47b86d30d3e1a6473093cb108a3bec93485b90b76367c70c84510cb616cc2d8853f080e2c144fb94eb186927de4fa89f7109634b46874e618da635926e3c6d30dae398c71e8e511b8e1b4c36b869f2672361c47b8e6110a63bec934933f1c3d398699c8d871c3e11443268627267e614493497271cc21fdc3e086e3258e1f6440f92ad1042199c13783f9093e5d4c62f57bf9a1e5b0c67053d591ee1b4c36b94011b8d4e3632d84510db21b4c34f869908164fecab6843b27a94cfe2dc85bb28be398298ec65b0db21b4c34f86992ada102c28d93d4a5c750746804e55989e34ea6f7c0f1099537b62a8922e9a5b05a4107967498a74c749344c23908a500260ad47d02ca4b8a47bc6d311ee1b64611883d24261a646278d2d073a4b1c72a92f5182a314a611c6d311ee1b6434c8c4f1a5a37bc6f698011645305636988f70db21a646278d2d1bde37b44258b2291ef23dc36c8c15299e33ea60acc2311ee1b6460a4c2391ee1b6499f8c23048e4e346f686b915e20e0c38e883d24965ab61cc835ca71b23dc36c938d1bd94ee69dc96e2aafb210c3fd884510121b8435c86a10d3216843c086f6a67f1b646f688f70d724bd46f5933f271b18dc5cc533fa83a33ec36f839d0ca2507467d93e707062bc2618c65924dd30560b28af091ef02349c688430ff64cfc36f88f70db255f460a93eb186155f69c6883d242653ee36f8798a7d71ae434f93ea8f33194c3cc538d9bda4f2c36c938d16f651f4567538d8db237b49c68bb128fa2c2aa67c699189d4e3634f933885f30e9c29482f91a554cfe47b92f586760e94695504990861c6a72dc44b0a7d396624085509a571a8434c97549a5351b448b85ee8ceb19d4311484b8ca6091c1cd838310966002675c049008e6032628c035007213d2627c3a1106923de47b83a111ee1a6441a48f791ee37b436c8c4f1a521b7c329839b0e72213c39f9801163d313e47b8ded0db21ae4628839f189d314647b8ceb1bda1b6434f839b258e213c39f93cb300231440464ceb91ee37b436c8e2b1a2a0e6c963884f16161cfcc004c51a6722b3a603d33f108929d61c6836e91ef23dc1d288f71bda1b646038a75283a1ae46948c4fa59e18dc5b44a759bda1b64627884f0e7e5ff4c008a74989f1b7c35c92c70e7218049b98b1e980f23dc6038ded073a507467e4c0791ee1b64603839d283a33aa603c8f71bda023436c86b90d3e1a641ce8c4f08a214fca0e96d32cae07e40828df502d6301c6954c4fa83a3452603c0912d9523de36c808d189e30ec34f86d91bda23dc47a86b90d324ce4603863527964b3c4228397101239642888c310a1214141fc980d104207e42df8c51182a1a8425b86570a0648b42028091020a05ac017959d049e0bfc0ea4e598d3e4ce460393cb10861fec42288090d7218d496783970dbe1a8434c8e310df231441978c15096e114432b849307f25ab4c064e318dc218a42df957c9beb18a4bb995750e3537c60fc980c9bdb1b6436986d71cb637c404686d70db238c46fa869f1bda114429f86d90da644e435086990676396425b86572d96124cb4480910d0a05ac3a797be9cb31b6436b86d31cb644e46978b251cb253ec5e34df58d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ce42b382d90d421dfc22085ff0a7e1ce40b18397073a06940dc887b11ca11ac04f92c50e921ea43bd83330df2028405181e50392209c272818b06ee4eb45af40a1a83a2aca04fc09f014229aa472c45f0fd60324a6593911ee921eea7589a48eff00dc234846501ae12a43eb877d0fd600240f280a310f5145628a86f9028613d236cc0b50dae23dc317835d0e6e1b7c36c860d08821854228877f07ca4f2c5fa8845107a3bec3c8921324d211943cc85b9093e19ec60b477f8e6e1b6422880b50dae23dc34f835d011a4ce436f8b8f17f91b6605a86d711ee18bc39b869f06ba023499c86df0da61ae4a008843107a484c3cc86d918022ff46c78c091cba4b3a36cc0b50dbe1b5c47b869f0e6e500441e92130f32210c3fd87e1108a1e4477d835d011a14fc31793390da60b6435c83e517ea49a4a3c8e0d0b72171c2e480370db21dfc47288ed08d61194051809f0bfe4b1439c87a9073a0cccbb586f90a222d0459c956d166923b63f580c9013e0344a6593bd1ee9239647688e51b1e23f23bfc515022a13d236cca851512363c54846d78e6e0d7405a88f70dae395489c877f1772114436c8dc100c238de1cf839d17f5370636b88f7016a0d7472a91390efe2ee439b84510db21b4c34f8d391c6e3e7c62e4bb999e637144d7c39d00c11b6636b877f0e6e1a7c05a835d011a4ce436c86470d3e1cdc72f865f016a0d740468537227214fc350869d0d361a64311967f02d6041428485530a060a2c146832c8eff44e472a80b506ba023439b88f70db21b4c36b86b90d3e26bc32c8bb90a7e1dfc25b96cb092602f425b82b5238a1a14307874f074a5c3a3bfccf317222ba4121877e977319643068621056a205c1d29844935f44e447b8e550c6202d436f85670dae26bc6798c1b17721104c1f88530f312ee636b89af016a306c36f8bb9243221543cc4bb98dae26bc89c8cf318363e7c6e080b506ba0234574923d17713e7e34f87370a7e058c1ce8e5f1caa0d7405a88f71c1a3e7c3fb8695249649624d7ce5f016a0d7404687370db21b4c34f84513082363c9e884b7135e5b2a72fd13906ba23dc72a87370d3e02d404686d71b4234442289841073a018470e8657096e5b2c249809102d6041472f4e61a2463f4272fc6d90da61a8434c965706760e9419496890e9e1a1272ac7370d3e02d41ae808d26721b4c36b8d491ace363c6c08cf1073a44e46714e379c3a37146c78e5e9b4f1b7c81e4d8fb0a2517cc1997c12ad933c605a88f70b7a1b7c35c869f0d323952479c39d07024f9a39bd13911e602d471b873711ee2fbc1d292f519da16f43288e6091e702d41ae808d11ee38dc31787370d720e7467883a5185a23c44798c11232e1a7c6c74cf1873a02d41ae808d0e6e1a8434f8699261633c46d38c2d11e2304461e8d8f9b1e4c726d3c39d19e21a64b2b86a126165b4c05a835d011a23dc71b862f0da61b5c35c92f50416369c5068e03026a4b249568e330c9a170c58652ad8cbe609c25b977b0f7938de39b86d7188650741d292f51a3a38dc1ce8cf09b1f12dc4fb47378e6e02d436f86d71b1e1e647048dad10a21fec9f54d8f9b1e02d239bc0b511ee1cdc36f8b8e8e6f02d436f88f70dae1ae434f86991c6e0e7c3cc85bd0e6e38228cbd2cf187940f6b5f956a9f3f23dc05a85bd06ba1ae434f86991c1a4e143fb85110fb260dc2824e35872e55f25fad759173f4c6c9e548058d3e1a64adb81230a3e14221aec0b50dbe23dc35c835d100a18bc5cf8e3517ea30841ce8c1d181e61449678c249c6b0d7434c8e35189e2faa71ac0b5100a363e36f8b8f11ed2fd6329980907361ce25cfc35d183e02d436f8653173e1ce41cd913919ed2e7e402980911ed2e3ec048798900b0d7436b8de90dae377c36b8c2b0ca602d436f88f70d721a7c34c8c4f1a060e6c6e98d9330a237dc2de87390e6f38d494a435d816a23dc36b86a10d320d74a0e8d0306760e941928b8f100a1ebc57c923d173d0d761ae941d074a4bd46ec8cf1073a33da1aec737016a23dc31786df0d721a7ca0e83a525ea33c46f18bf515e60e0c99e93e7107a18049258d8f30860d72678ccf1258d1cdea0e839d0e6e0e5c05a88f719f233d4672985119da16f4730d57d280139761cb87809cab4a549638e3587f2214428287fb27d137f632b84929bdb0e6ca974dc784d603541334dbf81ba035c1344d7f81463fa269acc33283a34325a0d41d168134b6202849299e31e044284c598d3e1a6428247818ff64a8c05a88f70d421a64be7878127611e9e0a381bf0f4e0cca611c4512d95306619d83c697732ee45d6985117212e761c5838115692e3e0fc82112f9e37da526d41d0d050a96a3e8c59108902d605a82a50da629346da86d90555293615286d30d3e293499c8daa949b609c25f863f0db21a7434d86572cee4d1c15d93c50b5e5c5cbd749d587062c6a2e2d197207a09c48c240b5816a29343698bbf1bce23dc6b983e50b8a1b6436b869f163615441c580a31fa64724aec83cf13a9293636980b511ee171431786b9071a4f046928bbf152a2c6a05ac0b514992a56c0c883c949b1b4c5ce88f70b8a18bc35c8af7149a1c7441e924b0da648f4a678d00816b23dc2e280b518451ef62a7855a816b30645c785c51df623dca3c9269044616e41f287910c5e0a9433185670d72) (ReplayFast.packedGroup 6 0x1ada62dc0512c7529d6310860f2dd90b261648a74989709443c94c17a3863f740c490ae855b08941564c09820a52320a8c15128d52ff68e490a709d64752529c2ef14a638e25e7c38104860e6c5dfc6531459205632882430c722052596d44727992c6e31b8e2894ab18dc1c5871c94a72c6c2a18e630a82360c31a9419165a294c69b83830e3a20f4909924b070605941ce96d906b5294e58d8541177e37e46c18b2d14aa294c1d091392dde332cad68bcf2bb24efa5dfcb1b1bf215046c185431cc62cb452a8a53072e5bbc0b1839f18b650742948ccb06ee2f3c43d8b358232028cb9e8846950f0e3c5434b1b9c3648c46e14a2b83063f3a4eac0c1277a50823bec4472f05164e16081191b6e0d7a177c2ef1a4a0e7471389d51ca2164c2a28b348b271df472689d51ca2164cc338cb88b272c6c1778d25177e0dfc12189d51ca21df4726863d1ae655143d992190f1a215491192c703ae078c7248e430b9e164a3becd73177e19344ea8e5116360bbc692824306fe028c97287891b6a5bc491182a103ae312c3be8cb900120e4c1638a2a8efb0bbc69283a513aa3944713954503c6486472188550ad619043ca877d2eb52fd6217841097731c54bc6853e973f083ca564b8f8ace5c022fdc5670c5e4adc99e446b848e5ab2233c46b0bf6119a5a0c56d0ad617ca59acdb524623842515c33b060927564ea8637177d27561778d2513aa28aa548d3cb263651e2515ca2b152236d43288e490ca6312c2968e1095230bbc6928a2d04862efa516d02f145a1a2ca5f4a2d8e721a1c8174a2b85de0e7469249818c521c72476c68b0e3922de11b81f087d70b54127837485df0bbc5168a2b0fa2563471342ef87422c6c45b8bbf05de23f465c8385130249c41f588ed21410fae1c78a9105de23f44c0927107d606ec58d88b72bb215449ad498196362efc17788fd19720e140b188b713020e3c7288b351ae65764051887b1f963ee442382e52e792cd64c08a91871e39441b38e2716362efc17788fd19720e141f58a2b145a059c0b4928d02c622dc6f395ad28fa046442390830ee6078c0c78e4304be068c32190951b6a3fc4bad96889303389c58d8bbf05de23f465c838502ce22dc8ae91ab05ca049c85048fd859e002419d838d06090bbe89c81d716362efc65c88fd065e0d0c0f781cf2ace39446f386c7070a51f408c88430f360bba47ed5a1059e0c943778e1087d70b3c713816713022a441c683b707d656841928323029e49fa1f5c3eb15220e3465c838f1ca21b1c5df863706ce22dcb6892cf1c910fae548838d197226041db8e272ca223f4225874328260b3c5158a2d02ce05a445b8bbf005e07bc1f593451c850faebaf83eb0c861a642408a45064d2a4659a8bbf1c4e2c6c47e8a9113025944a09816702d222dc5168a2b2b3a14a40178db5227232e40f7915d03c6097c721919307d603b4bd782bc966b2efc7138b1b11fa2a444c09651116e3f3c58d8163177e0ddc1c7838d1ca232e44d2d3fd245523f658d8163177e35cc05189a506ee0e3c1c68e5111fa32e24d2cbbf163635cc05195d9116e3f3c1c291391971260658d88b7177e26047138b1b116e2efc4d2912115230e2c1c28e512f6e32e24d2cb1b116e0e3465c8de72b5a046483a49819ae657640518fac91fb4ff443d48f78ee6211a472d6c103e922de4728cb9283a22da472c39f18962c6c96b816311ca39445df83872456211c3b981a5031623b608c8de691cb489c45bc39f1895226e366811905d9221609395ad293121ee31a93cc9007484c3ca4781811600ba3bfc7152ec11df630b86e31c92384436e8a2d14561df462585ef0422092412684092e26531c09a832c8efb1b8c7248e110c9a1b741cd82a10efa07e43a285b928be36d23bec62d2da616cc65c85b92a8a61ac33445f98bf26054b55871c8e6f002401f803d06111b6600482c92fca50fa36bc64f0c521c6c422928f0542200ca0f92aa8da7111cc2e45c98a22156a2e3c433081d13960b2835e88cb1b84abc435d8c5e61b42bb42ff8c7e12fc17cc44b0a8211f20e4cb9f24d102d61cc88b6813f3ebc0c28f84801302d447b86b90d421b7c36b86d900120e5ca0093b90db21b5c47b940110865074004839d072e1e04676400980121b6405a86d711ee18bc39b869f06ba023499c86df0d72027c0e484513082197ca0092cf107a25fc6b0898115a2484c48187391afa1804b6584b726e602442498cdd080a59d4b6d82ff0a51072604f8009016a1cdc34f835d011a4ce469f8cf11a85027e00480b50e6e1a7c1ae808d2672027c562809f00121b6405a86d70e6e1a7c1ae808d26721b7c47b86b9280220f490987390c024dcc17c8cd0813f002436c80b50dae1cdc34f835d011a4ce436f88f70da61ae46c78ac9280220f490987390c024dcc17c8cd4801302d436b88f70c5e0d7439b86df0da60b6435c869f07ca4f2c5fa8845108620f477d87910fc21fec909926928f238342e385c9006e145404f81c90e7217fc234846501ae12a43f587d700121df40f292d31136363c44241c9816a0d7447b86d72796211477d92690b72383436c839d283a0286a758cec813f1ae405a86df06ba1b5c47b83e52796210c3f087fb0a2a211477d9479006e49a42e485c70b7238344238773107a484c3c88bf50db218bc39b869f011a)) (q (ReplayFast.packedGroup 6 0x12ca18538da39a1cb2731c56b0ada56d23c1c13f1cc60cdc3c187a8a6df11e4b4d533f81ce02b4997c0232a0d4ade02592b697eb15b42b78bf4a63b2e8c0518d5ca5eb03840e247818ae215bc01d8780a5e308b414192ba814b021406a80a4a5c715ac2b888b69e3318c4aa543fb850e4ef20f2c33507f60792731c21b03f938c630886091cc63c64718867c9e333c643048a19102e4b4e1188db89e330ad435286110c361acc304869d068e205c1d2832705320f149aa80e51e32570c0e252d18b7a16ec52952a98cd24aa44c052cd8d4a1a74384870b02b2309a70bc6a50ad615b434e8e170e114ade01e85710ade024407f802ea55b15ac2b7869d27b20fd23edc7db085610a47a747db8fb63d5a952c56b0ade53da91fd23f1ec5496631786c32cbe500291fcf0d0b3a3d2a773cee71d2d473617b936ca3873d8c7a085751e01314e3648c52a32f08f4352856b0ada1a749d993131e4d46162a1816ea2e31e3c135513da8b65bdcaa2511581d242ceb0580aca12b10fc8174f9f9f3e3a560c181791d2940f611e8db8a05f08ec5a04f298c2218241da867c9e4f184430486809ceb39d479384631e51314e3178c529fe756a47564fcb8462084a7cfd32f1d2d3c6697986a50d660c9c192814f0c2215ac304856d0d0219f421e80ef0462548c2f94efd8d4a1acc1d583251cc715b42b88e629b6b0ad46da4e6385720ad41094e5f874a0ad41e24e5d8c5e5ae272ac56d0ade13f420842818d4a1acc2b68571064e0a04a614e5185ca1d92726c2e51df9392634e89569c873c0478a825f1d0538e67808f2305ca3ab2718c231257538a62b5856d00ee01d42f845c78ada15bc2e34e278cca3c5270dc56b0ae25a5a70bc70b087e4a6a708c1051e3137e627e84929be710fc2f84de7874a0f126e1d6051b8310ec2674dbd84824a926dcc43d168136de30786170cf936d632c93609b6710ec9784d91a22a3ed412f911a9b0702341774d7d8ee6062a6b9c11903c6423a6a2d1a322e2097c7f24d43805a083c2074d378c0e5a3a69ace831d5a060c7774d25807a00ec01f908f1f7a060c88a4cff870e0e2cad24ccb8872591a644d4c7247d313e31a86bb0b7e55c49c14b5f96be2d949188b62984f17a42f5807e97931a6434f89ee971b12b424a4b578d7638c25aac06900ca14aa59ac65700a2012c22392d094bb1b3c9ca4a55a6de450a4d4c4310876124a402c5d52f011cd61c4898083d700fcb09405b9996016c0f58e1d1c1e0f661c7883283d713640f583d9245a059c0b48a251452393c6f2928d011a294c367916c87b336cc0f5c4d907b207ac39a8dc5074220124d3cff3034641da4d2c1191f012016916816902ce114452e89a52b3a00bc20288050c2e092cb43849301ca27524d2d22d06ce2016b618d85165e2f44aec80a327ee37ec59795ad2746333239ad6c309b24dd42a18ae51a8a4a1493b860d0e620d8cc258b8c87b30e5c26c82cf0dde4c2c0f596ef02ce05a494697ed0012201437796c309b257641ec8bd1165e36146fd8ccd0e3f028c2c5c1191f150f66be693751b7236445728d451912497c5c641eb94b24dd44d3405b99961c6402d81eb2d8626a41cb81b1034a0e7c39a83d9007e261444f88fd1266234ca088515814626921ecd6c30dde13644f787192dde059c0b4928d2fda1c7c95a8c47005e162c00486b92d862df4aec871b1086211c3f087fb0ee60f642028ae519120e2452a43d98d72136462c83d90a2214742a9855507b63144529913d1f6a44ec28a966d0dea035c1148b548b175fb426c8d91184e1014125975b07b2162c323471f80121ae4ace83770e3e211c3b98a5516ae063459a8d5501462e6a5abc24f00122a0426696db2eb616340fb4b358316063408c8c7d01462d5a52acd9128e22b924d4c6ef189e26a24f7c04d00a2143a4d4d6c313de61445728c891b2204646a289a713520e845c696ef014656b4aec8f8293df5b0c4f7977918fa35f4966941a93df50b431a9383259e211c6f98b27198a36f43b98389023248b40b1818f01462f220f5ca25145236cc916816702d22c6494681eb196e3794093808d0232294c6d9922d163232dc1c48a2902d228940b3928d02c65fb43688e410c5e4f344238773074220440c594732b420694841483fa7f25fb20f5c0092fd9016e7078ccb19fe059c5818dcf166a016c0938ca302320e248538363215e06dc0d2905d2afe41ea02dcccb1b3a114459a85370d4e1a7c67f816713de27c40b496cf1a6a20fc6b184ad071a358c0178dcf0d8a2c0ca9c91d103ae07340f58ba900b64614a518e1514aa1f5c42287bb1df615e42bf85b907b657d4b2591cd00ee57ea41fcccb13e227bc67f8b351a6a059c0b496cf005e20fc38c845b1a6e349269acb0307162ea2692cd25073e34d269bcd9d08a21c5436f86e314a6385c32d820f2d9a5c743234d259a6a194c6924b35999633fc0b18541166a358a692c6351b9e1b149f34b358c6a373c3628b030e3244e4a088ba919462cd438e4cff93de27c4ac687d099bf1504256848699bb0f949f04ccb9a46332c69c8cdd0a822afc6868cef30a248b4676816319be0e2c5b64cdf99be18d467f86c50e3a211c3b992cf034a06340518b6c99e320846764cdd99de48c46864ccb99963432668c3e52165332e6918543246233ba65cc6ef05a2) (q (ReplayFast.packedGroup 6 0x21ec1fc8845101237c44084c078ca21b8c4dc96c312d613643778e7b1cee147448a9573180e21ea73dc6511372274c90b957d29422d047b14e79937248b44c8494d940601fcb05960d129939ce31492ce93bb1b54c2a494d93ba26644a6839d0e6e39cc48e4737858e0cec39b4e73918214b450687b78f6e55124a6c94d02da4b5a5e4c39d05820df4c0a4a1580120b1cbf24a0f809e012c31086150539280e5018a09932e014402686ef0a1e13644cd4a0380a217bc027804b009a197c9278451088e5a1c14b860d053a0a7c1cb89e10dde143c9f98bc900a2012c24a804d140612dcb4696fb141e2854a978a089ce30f2c9324e6f81c65fd2734c231086616b42f8442d885a61224acd49f00125822479c63711e521ce11683b3064515f655d8ab30afa2b043678ac310e62afc3688abd156a1a7c4ac93391571256655881c90b7216ec676945f156d21ce2be8ac110e621c455b851d2b0a12dc559457d95722acc2be8abd0daa2b0c55b86b92d8661442288ab112b218d49c18651259e21141cb8809198e2afc732c5bf2af9331e1448657096e16e4c1b84928afb1bc40048a990ae61b6c6638e65157e15f432b8ab29ccb189c2e08a6728b61f0477d881f106e1b7c326956b0cce396e2888e4d893e156a2bec63d0afa4714559457d8daa2af46638a670c66002454c81e30c7a1cc41bb8ab50d3a1a6c14f9717056a618c2be8ab104824c8ca3c4cc7956a1b3c560808d0a862ae25c2c5511cb615323edc36d02dd167674e8ff319210fc601d85710ade4e520ffc6110c12309c33e408981a602240ff819f1cd107fe069808907e2573c1fd8e81019a39949788e710fb639e42ce8b85009638440ff4b85800215ac2b6803f146e15d473741ff81a602240cc8e6a81130fc406d80c903fe331c044968b1da21c340cb8f3483ff03340ff8e908fb7123c3e541ff83fe5a143c0819f1d7107fe04483f103fe4b623e5c56d0ade0a6a0ffc3f107f607fc0cc8ed683ff15c41f8856b2d2e022424780c903324bc4000861b0d6615b47628ec31d9e57d40e3870d0b3a1f2c1ba8ecb19da1e141cd81fe8e1b0a1c06043fb887a4fe21f8c0d91e29046e06c81be80033d04b578f410ad615bcb178000801b15ac2b88f052d2e3bca000c0010236087400683f107f6000408d8223001a085418a831107e21c3477c819d1d611c362b5857103e10fee1fd8f051d66064c762819b033a3a1c0a48f0687f708542b58571062a07c4779411b80020854006856b0ae207c408d414981c60fea08dc3f11de60c4418a8f39033a3aea000c00d07e2000408d815729ae3b4c0c995b71d6d046e00093651e8e0fc47a08f5f254a3d3c06d8f570ad615bcaf18ea7006a53bc3bb83f508f6046c73e40019e8215ac2b78b851ebe3d0495287db001a4d94000411b87e2060c0df40018e1a0fc40a4832f1e824a942b5856f2b4e0fd403d847b2b9e39343a4805f0eaa1f742528f451cf639cc08d81830002029a739c1792c21393601a803700664b44733470d9e120c5475a400d9e823d7c2b5856f1c9a003438695cd1d011c367a08f5f1c9a0034352869d0e1a0fc478f92a50fb615ac2b783f50b5e11ec73c8e7d1cf639cc02486f301b63a34adb8e67006a5922746ce79009239f435286b10a1627ccb244e4d8ad615c410a8e4d0452088c0f88ef49c9b3c8411282211e26386c77f48a5ab6e0a02006c3f11e3e3d047af92a50fb6003445283f101a600cc7a0856b0b5e58e47a448a587e23d040c181791d564efc76b400d87e23d0400688a5030605e474d93bf1d8d22967a08f5f254a00341f880d300663c7c3ed93e92c723c72006c3f101a600cc78f8f411ebe4a943ed856b0ade00344528ea72b4e0fd42d7807b08b63d1ca6b94ef1da61d5c0bc8e8c914b0fc406980331e8215ac37985af2c92012475a95b71d45046e75294d71da100361f880d300661a9434e870d1e3e3d047af92a50fb6060c9f4800d0de6229498c400d9e8e08a41f8818301a600cc7a0804929de1d5c01987490ebe15ac2b8856f2b4e0fd403e845b014e003408d81f11c994d969f48f40a5ef130c7144e8d814e590c0428e8d256e3b4a968ce6f05f639ca95dced502ee3aa2956ced502f63caa61cc6cb18713eae21384a525ee145a784c049008e3c2278fc149028e3c7a745c21525763bca663c0db1d15331635286b30ada15c4109828f064d32fe2b68cbf198e4b442e08cc4970b116c1fa43f19dde3d049b293e107e25abc35286110c321ac42b585af0a0a124c5c243f18ad615bca0d8743255a3eac1f8541bad5e156a713ce271ec53eae30c860901de3eaa9b2cf412d5e4d929e0c3ad296d4d967a093c127c24d92663c56d198e32fa731ce6305dd4f869f08f40a6cb18443049364a80319eca6953fd8c4e5d3291fd23f13d54d9633d936529a54fe62b5856d0cf24a6a9f7cf5914a64fae7b18e271ea54fa62b585aea55b59740e24d99836a3ae21aec6c306b92e167a092a52d5e365c9568da11b320e2c5c24d9b829e51aa6ccc6110ad618242b68d991b36368431786c30e3a211477d85770b7216ec2de867b26ca294a3c0c04d020a1e029f0c4352b4d4f7e07793d582ba07129e2c0e703894f062b5856f2c5d4efe07f95a7277301ec0914e55886239529d8c6a50d624eb602680510a154e8e05f8298a72b) (ReplayFast.packedGroup 6 0x644a393cb107a484c3628629259e240c67e8961129214741a3870f0b7217440e48954822f0e6c1524031803218a44a0839b054a5ae41bb8c0680330f7400c86350062063401f80410e6e045c2fd87230c761654758891513a623a445d85990b7227341c3922b0dbe194c71a93e68bf700c40c688e9006222ec39b8031139201b4035806f00e233fc1208653003201b4035806f00e24cf42fd88451df61e440518461243a56923c8d33d108a1e3400c82410c6a00c413581e312291c7e7a19348803300c400c88ba8b37195440243dd8062273a152c247177d006639b801884b30e045164019803200c40c68915245620f490989d329f623a208bc6c71229006601889cf0e32006431f896a81f7084c40840318e3200f401f80410062045c39180190c7e39dc07d897b1d56243c6b9887481f7045c73b80410e4600f41a380fb115a232c54883e5216a0b948db40fb822e01043918e77068e03ec38f892881f74f2c42187e1108a1e4438c80190c4a1b1401e804115220f940e48df903be096485a91b70b720a943b2870f01f65e4208bc73707ba045c36f86e3126e292c2cd898911ae37e451e85cd8c763ac22cdc03b00825ebc4d643dd909e1cfc9e583dd0b2f1cdc487922b11650f76427873f0e6e00ec020863f28aa0ddc9a192350c42120425f8d82822f045c3cc818d0076010447097af11c50b16471818d11e223ac26c8d8e822f1e6422d818d11d6063438c806b0026030447888e324621144b658550806323f441e924b2426210c3cd88450f1a3bec0c688ff0ca6216c3628031002e01bc39b89331d6a2574469863704820e1c2cb856703c6516c90e935f0c0a09ac6e3822707c60f7404389850de22044109859b0b9a202c3f9805f022e0bb4a4d82c50e7526160c68eb711fd165e39b89330b2e063447f88fd107a484c4c28eb68b2f23f441e924b2426063447f8eb512ba234c6fc8a390b2e3adea7d8a528b2f063400b803f008201bc40882130da217442cb4eb58736516247ec6c511a6063447f803f268248ac4ae88fd12653ace01e803f00120e349214eb1807e0104c294eab8c7e22ca753c3470e1d37e61f28df8930b28e44c286d11d013a8e40798469d3b1b3431996269d1b00241a687089d0f23644ee88ca9d0300fc02086430b3139f632686689cf718f4c3e4e7984960e9cb85471f912600f401d871e9ccb028c7c54df9a4564c6c90e4df183f24cea66fc04114861c8c52c4cc78c8a00ec020844b0a8a1212603ca15121d28c605181191f0d2896915871d0702242a510c0452731286e0f196d494074b5c167852d291527ee2b3930893c7078cab449c38c521c824dcc1ab1ff926ce88882e72239268e8779489219926767c0907302f241924c6c265115925364aa89dd12c50636037806d00d601c40c649438636205a497c56710261e249af49198d924e1244cc40f0a1d095e01f80410c86095a446d4eb04221c141914883a8b60de48b14257af42165436885f4831b2534501807f2c1658344dc888d031a030c4ca96c312ce136443c88831366095c0b589430a7e0e740b28619104e14544884257910626cc31a86c510f213643778715007a4b5c294836506ee1c7442288471df61dcc12b81191222002473b9443286a26b44d08e0d1345220e44680410a86277494289a102d60f941d3904703724772413c2c10d9a18d49ee45158dde0024163877e84af058c0b5818b074e068c0d28ff0831b095c28a894d2c1a582c501807f137204dc0c64515940601fc4a689b9111a145412b896c8a2b00ec0208cde831b114444688830a2a22f4441888d0076028c0c689fb0a8614ec7ee83a702d5063601d947d0716305442389490ee64b5c1d381631f22067c0c64515836206941ce8949283a14a41ec88bd12320ddc28a89fa84af2534b06960b140601fc4dc888d007a00ecb6184d9245a14b49ba816302d6263412b88a7283a236438f893c84af280c03f894d13725834b05888d2d8613642969375245a058c0b5898d0a520ddc1d386c50c6a1c744978899283a217cad2845106ae21144ce86510dc615a44048efb10861364413825700024874a5088930da2331c4518e6500b5209e01d80411fc600ec01f84e709d6209ca0182df114614747dd499d807a00ec4ce82571f15267601e80412169095e3288569101e202422883e508c611844498605198e095c335805a925f14a41bb86c524621bbcb6184d90a5a4dd49168163131a18d438e88470ee60e9c01e892f0316063c0dd81a3034a3c0c7f88463215a154c2479572925f5b0c26c852d26ea48b40b1898d074e14a408c899d071a24ba4cec11906ee1b1431a871d108e1dcc1ab922d02c6114432f803b133a028c0c681bb033e06947818e731f2213ac02d8fdb096e37e24ced41d115926362948377131a25fc43a9455133a04641c6890e933b20f442392130ee65dfa446c03b008226746c189e31cee48b429692311246058c51086cd143628c44e189752f5e289444686291ce604641c493cd034a23dc0c54a1b8a8a27744ba888d1436497c46349c388b615424dcca0300fe270c501807f1322280c03f894d1cf2582cb06845113725b0c26c852d12d64dd44e6816b10fe27641ab8529074e0ddc6038df113a6485c2de85bf108a272402d8809198d37c6b61896b0dde39dc28e89152ae6)))) (q (q (ReplayFast.packedGroup 6 0xc432987370dbe01bc009807113ba1bc42fb838f003201ac0c682bd0b16165c49486c1119600f402085cd21263c4416f91948b9b00f401d826505ce3df22cbc03b007e1af431385c1229e556c7e2919905c226322c5c06b0026063403782bd01f61cdc4ee8031007e28e449988d30742078c1cf914a803303ec253838f00de004c03889dd0de217dc39b8031007600fc0208019147224cc46983a103c60e7c41a82611f71006607d84a7071e01bc009807113ba1bc42fb8737006200641508e87115a0e841cf85c10d7a1b7c01f80412d8e20d41709168894f01bc009807101f6277437885f70dbe1cdc0188019007a00fc2c584a705423a1c45888ad0d7a17041cd84e729620b84171908c8b171b7c009803112ba24cc273837b113d129e39b8013006200640c6806b00de0af42538e871bda22c2253c06f002601c407d89dd0de217dc0188019094e2534494839b28f5129e01f85c12a5e453c1cd81e3121503ee25380fb00260634035803f00de0af48a844a78032004c52c84a7006103ee00c801314b200c407d84a785422362131c17d21ed03ee00c803d007603ec84b8fc711b209948cd8737127a0b948c8859713b103ee009818d00d601bc15e401785ce0b947e440158012490a009c019007a00ec07d801700261cdc49e88a7002a097c2c589d8802b004c00c8737127a229c01e803f211e04644ec4013802e03ec0188019007a00ecc33806d04c6097c7ea8f8b071e004c0f182e5129a3f341cd83a91fbd004e01d8015002621a4485816b02ca3e9a131c0fb002e01b4c338031048200ec01f8fbd22c2098c1c7846110d2242c692839b075a45aa230c03f22c20e3c4ee80310ca6129c449887108c20e6c16092e509ce1b3c36e9210894f0e3c01f803d211e00c469283ad22d60e6c08c894688c300c44389241114501b601d803f26f5005e07d801700da0de41c2887101f6118400b406d802e0ddc50a80fb00da242c230c031007600fc1d0839f2dcd01b600b8377142a03ec036806b00de01c41bf95a4802f00c43318019031a005c01f804100de1cdc230893d094e337c5218a610c7617342ca86df0d82166410985b90d321a84273896307420c9419786f7105e17ee90987988b2f00f44538119076a425a273c2c10ea5129e00c84610e6e24f401880fb007e078c253915107560e7c8b544a7807e4582230c73701f601b401e803f008201c44ee8461054a4b5479791612152472c35c82df03c624541f284eb121e475c3a0853085bf24a451e89c905ca0b7c36f84eb09ce129a230c0310ca603ec120873713ba00641c78461125225341cd954505821ecc3a9928f0dbe1b8c13b8a3d1be228da230c0310ca603ec1208737071e00ec01f80410c6617ec2cb82c503c624bc7de846122dd0b1601882410ca621a448582c521a517ee0c68017002603ec018865304821cdc31e838f04a61c4c01d80412f5e2444319803b007e01040f1892f22a23c0422095910901165e01882410ca6243c4a0935f058b0e6c972878881f7006416288b101f6236450a88ad2fb222ec2cb806d00d600f4663854310be071408c982c8b2f0054009816d29050b1607d8031058a285445688d705821b7c3a9837b10bd0b1607d801911b20a9631e82578d9e1cb207dc01901f623620c8ccc7140103eec33863d06ee00c432988ad071e22c41cd8247058248843a987b30dbe1b8c94788d725222342018c031031a00644828393142a00c60c688e9031a23740c688a9031a006448289dd11ea00f401f8d7310c500660c68017008201bc03880190cc600c40c880fb11d222a475988dd054a23d432182572f0e0b12152c03d007e078c847818d0232218a07dc1911d66165c018804100760064314864d054a0a8407d92a1108a203c335849f2a160634035801301822664b9a8a008b2f0a9400c85fb2d7a18a432682a1006203ec0c8859725422114407866b093e01b4035803b008201bc038844b0a8212043218a1c8bf7006432682a5054200c407d81910b2e24742a089228b2f18a401d8041090e29d424f866b103a1cfcab18980854b22f401888c12d86231a0c8c03101f600643148191054a1cdc38f88b087bb0e7c9f342a5832206344544191803218a4326818d0322237c1c08243073a28b20c8c03101f60064314864d007e01049a082a10e6e242c51296bd108a255440786432dc2165207dc6b90d8a1b0c74089c8806306441cf801900620a9407d89d32532240a07dc0fb0062360c15280190c524f2c41e92cf2426240c52589f5142661444d642a58d761b144e94031806203ee4ba80fb109e4b1c4bf896d12ce61444b940fb8e7e165a018ce770062213c39f93cb122a21ec43f40318dd2064400c8795258e1a3c343803113d2265432d86d7117900c601880fb139a26fc4c8856d107d03ee07d8a0d1332517c2dc85d10392281a07dc031031a005c03780fb006239dc1678717003218a42b6883f286a244436889a119ba21e20c8c031003218a40c688e111d21b149e5883d24260644967890311f624042b688eb11e220fc471419180623acc0c688e111d24f2c46e88470ee601b4035806f00e222a44328cff014604640d281908063063401888e111be1cdc46e839d031a23a49e5883d249655144544031803218a439b80310736045cb5c838310d100c60188951073e) (q (ReplayFast.packedGroup 6 0x285cb6189f88d2f1c141e3457f872e0d1c1df457b806e00e492c432b806e00d41be869683ff00cc01b803903fe15ec51d857f130e151c1958741126a0ddc1c788d5243a257c3198801048645c22bfc1ff0af628ec508854330ae24d446a89d124be22822bdd3c90a8628420ffc037007200d40ff857f0af6222445f8a0524ba288c1bb838f123626f43e7894b0d9a1e6c34b457f83fe22fc2bf81ff111200dc4de882b24be0dfc48d88d1129515fe0ff857bacd225c20ffd6690d9e00d42a193c930ae39ecc3e92330c4a0ddc1c7857f03fe24fc48689790af6260a2bfc037006a22ac46488af0d960b04513857e83ff07fc01a889d10de219c448857b8b760b0447f41ff806e07fc12192230f161e243e0924b0e4a15fc2bd89308e4b249c4cf82c12eba5d9a2bdc037007216ec2bd41ff9212254c92f894483e700dc0ff8a4f1416225c50f854303e62924367966912fa48cc9e48377146a233c41589ca83e707cc523864d0dbe282c0ff8a4f143e150c01c93c9146a1c9472d93fc83e7282c0ff8a4f143e150c01b8039006a18f439593c9001247dc85d917711ba1fa40f94a3982ca22ea2bfc03700721b2c2bf48f985da4cdc13541ff919e18dc44b838b006600dc0ff871d108a1e34135824111f2090c67688470ee600d4bbb818e946f1f843cd976f0d2a0bb2512c03700721b0c2bf41ff8d8a272a009c01303fd285600992cc9427004c6d94a0d80263842503c013232d280e0098c269403004c62d49f7802632224fac0132ddd27a600989f693bb004cac149d9802650ea2dbc0130b6d274e009981e939f004c64c49cd8026531a4e4c013188d26fe009952a935b004c9b545018026140226fc01309bd268600992629333004cb6e499580264c324c8c0131489263600995649313004cb3c4985802659d20b8c01302e125fe009969892f7004cafe4975802656324b9c0132b0925b6009925692d7004c54943d380260f4a4b3c0132871258e00994aa92c3004c9b4495d80264e1a4acc0132769255600992dc87af004c1eb495180264be24a6c0132625252600992fc9033004c40c4841802621024a3c01325dd250600992c8927b004c95a493b80264ac249bc013251920e600988389267004c936402f802600ba03fc01300fd24be009925a92531c5c38a816e92470e840b5491d883239c248acfd504be4582488c01308764b7a487d30f0366068486b490b8dce61ea482c6c526e5240631996e491a7002446948d194462342456c0ff1159006612180188f07086c3c14011808e004205ac6c5016923fe3198c3891fb1ab434448fb8e2e501a441c243110523d61da8efc91e3053c0e248eb8ae232e239ac6c70e6923a635d8df485d71b3417548bb86f222ea458c6bd1161218e07c88628ff303943fc44ef88a613ba386c0e30e19238e1418e6e91c30e9c50142d385a65e5a46fc0092809237600495e8860b0024182430b80120c2a183c009060d1b6e00486da91b30e9415782050525235e36494c091a70b1caea48d18726521a008c1c70021232e31f9862918f0dfcade48c1ab4e49ca45ec6cb264d0bae16082ea8e4b1af439248bb8d9656ca459c6df296122c636f96c6801f3304000400b802610fc11d92fc800f118c0058757014e001c007806e915b0554090941d02d522a6454912d037240b2454c1a50346410a453d2372ec9228e00981690c2a1144bcd489f82ca11aa449d0e9034e414243fc195201921e60c990e890eb181c3068496852f196440b82b50c1e0a5a438c051009a1364b4040df895a4e2424a80df29e521a684384af088e195c2b7856d000258b41ed84972a2a5eba432c013210e4d1c11d84af0cae111c9a984932ce6038c219926d0d3a1ac43528b410a464d54284431986321ada431c17f1ea10c26004830890bf004c944893a90b717648a240a584c20604052483f8026587a41acfcd1fd61bcc7f3480b884200e406d81470e9107b6091802b00ea01f40f683e72ead201601980cb0e791fe624780c28f7304143fc479180ee01d42fa474780260704977473786465124193471f8d761b146ee47118d761b1c95f46d7806a00cc7bc468982b225622fbc0132f7a1dfa2e6c0910e21165e36789568b1742a40c18fd489eb022cb9594ca89df093405f809a894f1b3c2dc85bb0e0e1b946764461a34e5c8c7f442df89ea1a2427742c5874e19640c8c24b05290636009807f02e208ec38440fb8c76177c9b840718bae19ea037c03908c610843dc406d8c421202035c6c72541010631497fa807f55140f1924b242100f68cd8fc704ca454201dc63d0d0100c632b84b72aa100661bf81e30e8e5512009c01901f6004c46b88bd1a16231a009c03100261cdc01d803d01f60104120863303c601b4230403d92660a84456403b802603ec39b801900d6063403782bd007600fc01e8937115a1b3c8a88fc704ca466c1c782c5121e4f640c8403d80d6004c0c6806f057a006401e803f00e2235c8a8909705ca0d1c8c840718062004c07d8737008201ac0c6806f057a00fc894404180d6063403782bd13ba00f401d803f1472232c49482a122a2425c7e385cd05ca466c8c883b71126060c88d4019803203ec253838f00de004c03889dd0de217dc36f87370062194c0c6806b007e0af42c58597119624a40209149070a224a020c4a701f6) (ReplayFast.packedGroup 6 0x2334367863d0f6e32ac9c0980b119a31ec31c80a3125a19442b482430de21e3440486052446434c6438443088a0a7c10f86570ffa4cac33e97f1125e280c2dc81391052079c008877b01ea044c3d2812706723dfa0e5d3d90a8632ac12195451b4a1eccc1a8d690f1a6162043c5970bbe0a941c780871cf6347c2a18d14810f0a941c78e7b30ce021c633854318c9021e2cb85df30ce55242dc8959054a0e3c3928ced0de2000c1bb86cf0e26513c4a28511010e299c5b2811927022d7493483e50ffe1f9416f40878ca21b8c36485b90ad21bc4a2d863303c61fdc3ff88010fb21f943c78ceb105207e416e869509aa135c45e88ff12964e740a1824103960cdc409826b0f46021c39d42dd8a220d1c374875109e20afc16e832506523bd4a924959ad4e1b3c4ab8959128b17ac31e8945289d2566152838f17d616e41528959071e0ddcc338241156a318c67d81e328b620043c7922319a60aac6724959854a0e3c5b0428d851a12243114945874a25124a7c2a5071e0ddcc33863d0e4a1b3c3898397289e1ba41a3895706925a9c21f85b9128a1cdc02693551406251c1e280ef00761844944839d026e2094a8e82bf129e0e7c5f5494f92a6253c1cf8b3292a70e7c5ea494f873e252e5408e9d17e5251621f8347102e4ca4077899102ba0c8c0278a0290d30e5c1e1486590ca21a4bf743d389b20f4c29f491b8cae140a466c8cd177524261bd84e6919b2334427873f121123364668397174a2ec448d8b8a911b0c8c44682310be124feadb8926926f45748d582e5214123364668b6917620e745dd8909107a2e2c5d292131237614448d4935a176527c905493194564282466cbbb12620e3c4668bc6926348a430788cd178e1cc42a18bb0919b23345d24927a9da44dc46a4921859607c248dd2c71785244e0e181c11226280c292855913b9244e0e181c112d6280c262956e921b131c262892f0e1e19e41e248dd896e158a466c2cf0dde2374427873f17622334b618b7b0c6a4e0c39086b906ee17dc4b3490997622eec5d28b8b2d8661fc5bd8b9927962f1a46ec6ef059e1c644668bbb17622e2cb619851245a11445e181690bee1b8c3cc8b3f02ce24dc36d88fb0c8e23345d2851d171612dc4b948d5858e0d0418448cf8b76516a464c1f10696616a462c1851f6922fe1c7854b2fb122be83a81871f051d1e3a383be915748cc39886a12909228e1c786cf1143518c396489d8a86615a44bc38f0e652246b978852853b197412583a704224b5c470970501220a72444c237047a0c2243ac4bb056e02f4437c8750d01216616089fa90af16e40fc882890571944326942a85eb0bd40f747ef81f239423f6c03301aa4b123f4c62b101e5d1c30247d386e6542435982d713b11f3e26c84f28f93092c96b83a7141e228a3d0c56b0da21ada3cfc2c706091e2e37285d10f0b1b4438447478d9e4ba4385800b07811c96152863d0dca17548e083b525d119ce21695ef2f4e1412334c5af01bd17fe1c787408b47052c3a5459fa6a65784bd8457b84565dd2229c2090bb23a82107c6ed0cb65df4960840b28be083c11884f30d5a258422993fb093a10f4072809300fe2944a8093510c8619ca279d45f258208c4107840b0dda196cbbe89e90a0a60cc09a81531282284c24e4469a43e125a0fec2a12e3d07ce05880b300465192001c00303fa07cc1c68039006600dc01a83470dd20b3c40883a12b420c9c92a908b1ef6421423d855083e707f41bb8a2f118a07cc121894e83e718dc019803703e61c820fec37707260e3c23489c1006e00e4279893f10de242445786cd03fa1f3a279c037007200d449086cd05820bb43cf87e505be1444a2744698d9e4e044ff432b81d6132a0ffc08b02d507f601b8035146d07ceb5d826a80a71fd44104003800607cc0ff832b00a6290402a89f880b303a415e405380060cac0f981fd00a6119c02a846913da179c2dc80550da207cc32886e30072000401a89db10b21c544db86c5068e1ba4385852712a2070c02c96090f2a069483e4469800607cc19596a503f9014e42b846913261b9ca1b805288d314744c944678bbe0a220fec6510dc60d1c0fe946f0e1e249c2dc89e5140a1684b6183f912f222442cf957510f507f628e89e480b318a4429884f101e1cfc3348981053e4de202bc5b912ad014e368870b0e0e0d4c1aa85e500fe256402940558a3a1b9c368930480a700e40008033006a158c0758f8b1d0a4a0c9d74003800607ca002c63b096e3d548e285e10e8e55644a3400393a227cc0ff8a5f00061f8442193cb130e5b0c50840038d8a194437189f30006014c02a805900ae2844b61898727063144422883d0a32202490987ef0fda1e1400285a30f3207f2195c1f30af60cac31881ff14be28943ff87e50fa61fdc3ec86c3006600e44e8846908ce17fc279432b8af60cac0f945a18dce55ca279c05300aa016402b8039006a314427985190d1e1fb43e48005095216ec2cf432b8e4a1b0c3188a250ffe1f4c3f288010f421fdc3ec86e3068e1e2c4db86510a3a50dc38789130b720cac2d0894503f220423c5c05300aa016402b8033007211a462885ff0a22146438787ed0b7200142cf472583fe00dc4eb94790fee1f6439283470e1e16e4374870b03fe20841fc8c5913f11c9628e89f88af707cc0ff857b1316))) (q (ReplayFast.packedGroup 6 0x1ad427c8329064e56841cb83a50b320f6c27687df24964884a078a628397072c0084337a7921904373856b013e0e4c3678713066e13643bf88eb2e36008401388a7137d0cde685854a8597027c1c98d0b16a5027e36792330596027c2a18337094e2d4a392d7692169129e92e8337119a1b3c919809f0a861e94165872d0c124d9c3898b9707ca129c4518724894f29cc5cb811906f6129c91c97692145129e3738ba2866f1b3c919809f0a860cdc396862524ba4d9c00184a711461e8c0088725003244f401f86e513cd1e8e45186cf05960cdc396862526ce000c3d18a9b18c231f4121837f0c9a4b948e3881b12ae0e942dc81fd17ad1e8e3679233013e150c1658aa511461b3c919809f05964d9c2a18c6706fe028c0b296ea8b2f10b4bf483f6894f228c3679233013e150c165925d19661b3c919809f0a860cdc92e93670022347c6f08b15088b0464152c0a3118d027e92e87ff1c421ff42228597013e0b2c19b86cf0e5a183c92e936700060a9400c87a3094e34623d1d50906e607d435482d70f46527caa142a58ffa111419b86cf0e5a18940018b0f054a228c55c42a5854a00fc3728b0c8fff342c92e8e010d9e1ff42228597013e0b2c19b872d0c1e49749b38afb0032497c67b9509110a07d43d147fd975e342c5d0445f88be4c42253c38503c6497425387e5a3b655248b044a78d9e1cb4303925d26ce16e425385bb293e33b43d186e5226e16ca222c2cb16a20b2c48f844500060b2c657864d1922497465585970d9e255c1d285b917ba0a84b9345978b2e513a3ecd76926da04a43728d168f470e140f18c2f21ea56640bb94972225165e16586cf26ce31dc6a6949f159604642cb90a88aff046445d409f85961b3c919925d26ce5764a2797a72c1e15fc3ec855518ee2d446558c9115460f94051809f1fa115fe367923326ce152c3fe87e50d9e48cca27960f24ba4d9cbd395d90596155428e8afb0f4615fc46647a3870a028c4d287a28ffb1f94367944f2c1e4d9c92e8d4d159635a491d8b768fcb0b2c92e88e483a307440fa403f85820de401f47d98d9e48cc3dbd3670a951e9616583370d9e4d9c0088b488f4732445768dd713c635322bfcb5116ee2e542bf83e51cc11e3e07183c28ef703949de83a302dd1d4625c84b300fd1d1e30686070096014424e445f8dce141c22f870708164eca2bfc597172a0f942bf473b8e763eb4890818920e91cee4988185115d0b2e1a686cf0e5a182492e923300061c4c39d82cb060e1d1ca14870f116e08dc2f8802927710b2e35482cb116e4ba23a3c73b2bce1a240ac80290dce07c4464807d0aaa14aa39dc34d2a760c0c34494248e4b2e2467c459796ee0e1463b457f82323e140c39076866f1b3c19b89568ae723341bc983c888709942ba88cc866f15fc367872d0c0e0e5c92e800304760cdc2f886e52efa110a19bc57f072e000c19b854580ee01f415e44d7a1ee4424332910e89ab06dc863445f8dce5f0c3834337a4ba000c367944f0dd20d1c4ab93bb0e8e013444642a784860de437881e311064844a2d88ff117a0a9c925880102860d7c3c7833704d61e943af94cc888b1ba4221c3470e8d072e1ce84428023004442787af03965514a078a688397004442887e103961a5434588a3289e144466992471561072e0e5844391462d720e5c01110a21e6c3f088531df61b3ca278957114614442dc945b19b6190492e837719a6072c55843e3868e1e2a152c5bb2279072e08c889b28d20b7a008cd4116f2000c0e582c106f255149258d710c5a00449638d6e80230b6436786e50cb64eac0088d6c83cf18cc9d540118dca00420f0c7cf19d9072e3678cd902270e3c4504087865e075c38585990a220f6c16f40118ba261a2001d44f02260044043894f0b2e16e42f585e9000603240f0913d039622d44a881e68397165c2dc8011129e021c0f0913d0396110c22287b283c3072c2cb85b930ce253c00881e1010d000e2cb801130ce16e44a781cb010e000c0f0c1e1054a072c089986718e10a961218511054a0ddc54e8c8111ae0b7648c87b32fc10786c3381cb1695000e2cb85b90022253c043913d0396044c22187b3088a29a422187b50ee61ec43cd87e10f661c94152894f010e004408981cb0b2e16e416e913d05821444378800306ee11145b9811905be226c17583e303c24c5c0b2818a888b3bec9348b828887165c2dc8011129e021c89e81cb281e29aa16ed13d1171072e1a386cf12ae18f43fe85110022021c4a78e7b054a0ddc2dc85eb0396127c25d855303ce18c422184450d9249a41f289190fee552c34a82dc888b619c64944438b720044043894f054a0ddc89e8b9706731b2c160863124d20f943fb954b05bb492c301835883cf044c0088087129e079c89e88b500fe148c5ba41e78226619c63c41cb8022619c2f5863d054a044c32b97f10ffa527c043894f0e4a205c34082bb07720eac89686fd0ae655242dc81cb2162079c8b291b11fb20b940c195a502a61cda0f3c5732a9245ac8da8fdf05ca060c22f8a65102a2aa20e5d29d153644f45344113802215cc15596691cf615146d140f580fa01e42954011ad4e1c944a78087119a0044c338deb0f6e3252008ce7b00222c2c2a18b148023021c466894f1cf60a941bb98670e4a1b3c0e58e3f30ce0a941bb894f010e) (q (ReplayFast.packedGroup 6 0x32c813491f81a6036c0668f7092331ba47464915836a434209ec147027a415a486c0cd209923fe2df980491db034c0668f6a91cb18a435d92a89193182c30e8482918f41e482d819b1fe9230e05e80f2917b04fc82f48bba75203ca45cc4752bed16ee2e085bb179522d60219008915f033c06a8f68914710acae9480b8ebe202a450ca19056a0c6a446c6090c32120207ec0fd2a0d2216442918d043e455a442c221044a453210ec885043a089c10c9180843b22148bd821d231d221610d8229044a45f2420d1830432464241fc2e305ce454a411c2cf135920563ff81871045204e2e0913c900305fc0c08f788fff3afc4ce47fda18643bc0cd90168fc71f8c0d6819703523ff23f1c9a3032a064c802431989f20c623ecc17902ee3e2a3dfc7bf035e26e23dfd011036a42fa3ddd2071fd2118c8fb40078842001a01ec03d26f62452131c2631f8d0d661c082430c6e23b41ac47a3a6ea150cb3144658b7e11922c8c90d098a131c420892f05720f122c4c51d0ac514f6004856d0dda5372238c15b01de20fa12cc24304b10ff600497ea87eb18dc5e743e98096284a152c3cb0f761efc13ec3e907f9072e0e781ee813f008c060409b8122025c14c40578b1244da01fd5172afd00660ae852a802301e4bef40038006004404f838f003259a468340198006004404f838f007e2d8c00c853d19aa497c68493c91a0a150c6834003803214f401f81cb02320a94367809f0022006429e803f00ae4f640e581190726000c3898d5b0a861cac9e486090c1a1e8c6af88bb08e2058cb50809a83971b3c02b93d90a7a006401f81190022027c1c9838f00062dd45d086cf27b21c4c2a196550e564f241fa8609119a1e8c66840578a7a006401f811900221b3c02b8dff27024c744634057813e015c1a3878b0a7a00441bb8ba70dc6139c13e8b3880af14f400c803f0232004436780570dd2072c9c08ba080af14f41608019007e046404f83770d9e015c0088e0a807f14f42c88011013e0e3c3678ab70fb229bc57f862d0dd20e7401f47d9868e1e2c04f838f002214f43ec8ab706ee2c0437184e704fa2a223ecc011013e0e3c55b801114de00443ec87df8a862bea3ecd3c90a7a1b3c9ec801900222bfc564872583c65b5ca3c453d8a7a004404f8393193e150c64e453d8d9e1cac3228011013e0e4c63a86cf013e0e4c0088019289e4f2439586452f4e18344ab85b90a222a846508b4f12320f9405184d31fc23274aec853c84fb513c1a386e927760044295815302ba1b3c4ab80032062019404f83930e260e9444683c5064619049e495a104fa082c142859910be188c1f784550a950066008809f0726323c00c87248f4b459c8d982e5215d1e8ea4f87d88e4b00445c94019813e00441c78cf50e4a16441a386e90c4e1b3c97485b900311c960088dcd279237242a18dca8d93150c9e445918022000c6e78011013e0e4c0018ca30022000c5d486cf0006164436481190022027c1c9944f293e385470293c92702150c6b19251014602cc7c546c98022000c58145918022000c58185910582004404f837700061b3c4ab85b9023223fc5d445918022027c1c780031a1913962a1938e894f1b243668aa688f7419c87781831f4111c608c81e321150f8e89590af02ee4412153d5d901e504ae095934d0326066c80c41e782fa05e483a408781c601fa00cc2c1054d0046043809f071e00446858cf88023079c2388011010e027c1c9839d247a486442a8d0b192600646f083e3258e378a238c0871a162e5a0f3c011010e1b9c04f8393071e1b3c54f8a6d156a18e41ce803f15e24f24577854315d9004668581e708e2021c04f838f00220e7466944718d9e4e04b3480871ba90d7e07080e307890d4e223865b092d0afe026804f0645079e043809f072631cc043809f07261b3c9c08c908137027c1c981f72a920d4c9744087810e027c1c9838f0d9e1c4c04d8d0b18ce2e2432093c90a961364475971b2e8a48b4674409b9a16027c1c981e71952027c1c981e7010e31e404d847104861b9c1bb86cf06be32cc36483e500021dfc15f8c850f9e48b465a81632f5654c21afc4d9013e0e4c0f38925010e0e3c367871306bd079e04d8087013e0e4c1c783770d9e1c4c23d888f161213640f3835f8c8223acb8d802708aa5d1441c41e78582090c37386cf162a079c925835f02c6600a02bc05711fd11ee08c82c10136090c043809f06ee059427287b50ee6063c051839d002111c6043809b013e0e4c0018cb7163211146b8408780061b3cb3493811c4a027c1c786cf270259a4689809b0c5a11c432286cf270259a4373809f07260ddc654839d058204643669545007e1ec471087e10f360bac04382ec88e31b3c9c0966916110b2e027823100fd072e466809f07261b3c389923903960f9400087248137342c53982cb0d9e026c4668d0b12ae16e423887e31df649a423d447185960464367809b119a342ca27851108e211ee0e59381175d11c61f282de8137027c1c793c9013611c42a18b6688e3027c1c7809b16c90cde27c832881374f2432086e70b2215ac165809f07260e3c1bb86cf0e260cdc9c0975f289e0d1c4ab85110a46179c25388eb2f0e0f6c23d847114e20ddc08c82df11861f7c4fb807f2496026c44f8b3a8137093405c816f0135129e28886cd09a6) (ReplayFast.packedGroup 6 0x21e61d68003032a1b9c52486ff1ec20c64a068878991327341934c879b062bba640c6bb2555001e06b800690eb196443a41fd8c5a07f263ec14f25e921ce1a188728517024c145411f8276047a62dc13b29cd1d6e112875a88931124a5746d38cae1b4a2d0c51d0b410bd611a82f491fb1a9c47e4a0d8096283242fc2bf10bd313e327974a8a0300a428045c3873a170a26fc3a709bd2f260ac960080df035c0374a3b8d8e2f220f2c22103c91dee3258c4e8b6f1bac2db41959ebe148c2908a3b2462316c026819501ca24bc3bd4c7ba21a06c48f24c79a33a06c487b4c719de2066476d477ba69e0f143bd8c63a2820664886419598b613f451d92310a462fcc18781948fdf46fc85d910d0fde45da0cad34f078a50340ca4c5b947648c43738523269e316c247850f09ba318a62dc523269e28ec9188c5a98cf0d8c1e24c5b825605bc1b18c5a98c7523443c4c5ba03e06940cf90e094773d8437386890cc6133c29094f512e5242e51d91e0861f0c3c4854c5182f239fa531c6b729c2298a623cbc702dd30e603f89891111309e02684f913ed1f1689d87c52269301e389868897e7184c30e849c8b5f1b442f38708832b44348a0819520a1136eaeb85af09b6143a5ebd3f32c46143a267c43b01de133a5e7c0e51b812f2e30c861109312f1e38b943c94c347e4530919e91835cfca79860b11812f0e21f86fd0a5d2efe87491e50352443252fd3c9086e297cbd345cb8852172a5ddd5370af10a2e1459274970702b403a81f0936f26dc5c14bb18f2a201c73e4baf8ade15b430c861131292e9e303860f05292e965bb82a1180527ce5d289f320f605ec83449f3974a06144f94ba5a14e44940bb910088d34ffc1ba435386a611a25d1c6270c5a23325cccff71ee605f480c4b93804a02b21b8d3ff06e111a622394f308d2121a48ac91521e606ac86b4b8b81ca4ef248ac19912292e268a08fe902f244325c1cf3f1af52e0621f96fb0bd92dee0d1819f201d2da6350832896cf0e541e34b63a1ae06d48164b33a06e06e48ce45bb8b762332146c28d14a1290606a80d72345162e2c591268fb32ccc50b4785a4c21f64520906c87a30d0446a83fd07a21e125b0cf970306417a476c6290c562b5a3c2d5d729a21e12457c8af11d92d760c381851f152d2680f819f1395107e212841f23d12cfe0a08147213d24560cf90c6918f443485d817d1fd1066e46389150306066a59cd003224d066e7c9819b1ee12cce51a8183143d2a4e06680d31ee92a4616a802e94eb00441e34a6381160d940b54973a2823fa44b990ba94c319948f74a5f890e19149e4848308920fca52cc66520a5293e0bb81852205292e09d814321b529262a68a18948f1534b9048af81b222ba522c17d02fe3f52521d06b03123e92520c1831f4d28f687590d90cca439a51dc66523cd224e449910c93af476488681811fd127464eb89d1224928de074818c945f28bc87990d7035244b251acfc71fd619947f24a2f945e441c0ce90c6945f065c9e94a1fa12e42f433290b685ef002417b87089433481c8d38665241d1efe3df8a19143d28aebeb9140944f10ec2684a258006154250fd01b0336431a50cc1950326403a43fc0e3031921e68a0887922192056ae38ea482572054095887f2699200640091408bbb177403f4a17a4d6446a178c2f127c5284e35a83289183121ca828447086e23041e6849280db183c0364a11ad5e27fa507c487004e1134a0449d793ae3f4c0bc910093af05ec4eb4a0ba6c614fa502d707072926ce4d98ff693ff182430c847c92430c1c490830293f70b1c18349f9ab424f8c19249f382fe43c24b9c18315bd106e20d89732c7e066c82248b5808a22d24f6c4372d05279e03e89e693d301dc039852e93cf01e4297481582564312400d35720d205e47c347ff902a1ffc4008f9920c127967cf8e6d1d2a399c0bb8e6a93af061c7d149d19f66060487849cb9f2a060c82e49bfa736536c99049bdac9602ba4dcc9bd137241ea4ded0cf030e06147c349b9ae763eca4dbc5c10b7e35da498c663136d04f609e8930936f56e49e349b383063dca4d6c0f32c15269616383089347073c0fa499f8c4e1af4a99956a933b1b2c2bb98110fed253e4a7906f20e20b848394979933a25e485282e522bd26764bc82e305c242224c9c7572c85262e314862d1701261e314957112f9260e69097311cad25f6363898092f3455484e82e7235920169cb843f100925ae01a803900663e12492c92512d522d602488b492e7106c21090e4926324c482a813f20e125c64a08492924b0364492496b924a037406a8fb092bf00d401b80331ef51ff64af8221045245d23f1c7fd0fc5245648a902692cf01144b348058bea17b411b97a2889f126424a844f08211f8e4d187e3202206cc85f413d828204f20e8c1d103ea15c435b475b844208a48a740b7900a1d6c05b4967808e010c7ff495fa2ae088c8de4959809e08b403f494f93660b8c17291129297446c81b819b21b125164879043225a066c871490d828605148dd48a38452228a47fc8ff05dd036e06d890c9263050c0a0813b2191021e02580868ffb1f8c3fe81a1033a3fea496c92d2412107c8fd492d8852106c9004925924a034c06d8fc2924b3ea406b911891db23b480e80cb1f51247e48f892501ae03447b449259f62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc0549393298a09f4243430d8152036413992d92726531413e8a0e85ef54b41ca427381520eac1dc88a8835318a4b3589c281b3198c054843b29f203640d4838f30c205ba0d4c1a9015210ec1dc8a630cc653e449c844708ee153438a8b63092259c20d4c0a902a610ec078853102a6256402684ff07560ed40c681958d420c9206cc0d901520ee448a40d9ab6e02a421d80d90772198c49c8a2b245a2c2206cc663015210ec49c83ab077253e4223847701b21c4c00185310022054c13f87e281b3198c054843b127248b42a640bb835e408a054c0a901b2198c05d93eb087606543cb856b0ada15c4001839303ea3d8c72185ba81b3065405486a501764fac21d82730ad615b434e81a901b23d8c17b88ff061a3bba17bc19f1d79036633193eb08761e5cb5786110c3239545069521093a116c2678f151ec63bbc7568f4b02820362139c2f72bb502ee331819501525abc34e86090ada2e04818843f1c523b7403f86a50d66000c05d960f111215342fb839484df4c0c41040bb832a02a4b5786630d3a18242b68449170102ae8c4826f04e640ca054c195015602a40ae96a3091a1b9c37f848b0006153426c8bc728260ff405d44b1836e06e4807448d815202ac0ae96a3000606a218cd0b11fbe05f4883426384c6425a0d4c27d0329069e0d38319035206b48074319a03606cc86341a7a086438c0d39106817723541ca40ab863202ac05d960526f902ee0ca80ab015210fc33196a32e9e01e40a985f50dd612342a5855117ae02ea246c319015202acb51815f078a0d8c331843f00f217d437581532e9e190c494940d09b2112c3e7850f1b86169424085852f75107e06187be863302a40558cb281771364393872907fa166205cc23705e102ae0558a25032902ae05486ff0e0a1b9c21f81950cc602ac05c8477017617c420f8929051a59fc2d385a5091a0c641e2448d8dce284c28740b981521bfc29186e7087e02ec05c841f832a107c48a40bb832a1b9c05486ff091608dc24684f90176311c5e388d527020e5205dc48d09f202ec0ca448d96c61b9c05486ff122a0244146448b9792301c97d43cb888e4d8a05cc28d01160f2a055c6e701521bfc05c85e7087e148c0ca90b301560a3422443fd8e2a1dfc1fe93e28893000c13ed3250a9902e632180a90ba2179c37f87050a461b9c21f81950cc609f402684f909fa01fc22480b907d212c420f8929051a538418c967f2b460a4c330441f89f202ee0018b848173148c026807f09f21b9c1e580f3170a1c4c61380bb017109f605485e70a4609f41f48b6284fb0654054843f0bce1bfc29186e707964edc13e43cb851a02444d6428d925253840b6816b06ca1dfa13ec0030a9904560268b62817313e43738319184e23ac05c80930cc2217a054c195022a198c21d80a92c0a14c40a9815f1b8658d45b1843b09a211dc248828d125209f2146c49108ee48b42a6871304fb0a341e24115822a3284054960526fa25ca08ac115015256dcb0293d50fb2321a08dc17d09ad04560548a3d2c0a4f540cf8a168153148c054934f0152328413e84fd0152045449686e705ee287c3788a3502360c3e1d68b32823729041808035023606e41db83ad236a41fc8f3430d876e1c2213eca3d0152045413e82a5836a40da13ec1b50237296482641158a464bd2054c5230dce14840ca8663091613e427e811b142e0c3417b8663142e1e5c22d8473015222bc89986d71f6a41f48a1911b227644d4816822704fa1f141528115132502a650b83e9042a44cc36b8fb520fa450c88d913b226a1f1406a82a5061e1d5c0a18115223e02a411a8d90861b289c26480e517e6154436794d525d109f6024874900be1de43e6827c843b088c114821d061a451a187c0491239046e3318195091a122c27e86e70236289c26480e517e60c3c97485508237198c2908195091a1e5c24584fd0dce0bdc22d847708e61eb4381811b01b23c5c0d181a5206e0f2c8ce411b9eca068c0d290530796479a06cc41f044e0364024896b29de1cf43a487770f861de413e8fe3216a060c08d47ad9e9a068c0d2904b23be0f2e5e780e509220a3213ec3cb04f91c0e27c8141167e3abc38194d4891b122c27e81950dce0bdc4b98929061e4ba42a8845b091a54543dc88a8891b24b450f8a35124a1f6424687ad23461f548d047ad806a1bc4113866523f646e402487ac891b48243ea9200891706543738663122a12342458a16891b245437381950cc62dec245c48d16c624a423b8bcf0922024424587f906ce143c34f97ba891b1b9c264854b0aa21c5426c86cf0e52143ca708bc7091a5f9a5bdc19f14790bde17b949e832b3d7c0ca8c8f16f610fcb194b7b991e06546548cb52c0a5a8ca65815f2ffe2dea65ac195191e32ceb51815312292deea0683c496c72dec5b14ca9991e0654b5181592f72321a650c0e727a9327e76d81b11e753266adb97b8991f28640ca843b0a6205740af83c502a6198c6e19231281a245262dc105291d298e8a0819f21d11d76a6f875d0ed31da462d4879a8ba17b411892c0832b21e427c81950dfe000c7b0916d2a3a0b1c1ca487990f2065438283c50a4607140708a49a3ca43a40d9905092e7285c0cc84d690f30eb437388790e2a13649188689032a1bfca928a4914c625ca524c7bf2a2a25ca0cac1951431) (ReplayFast.packedGroup 6 0x1b4a502c003190d1de61cd877893971aa438549b3845e0cb24d6c5c128b505d6362817493572e1429c4993811e11f21e8c3d10d0125de89b89a492e70c5414948c58312231249cd2bb1dd924b6ae88ee2924b42a48938177220511ee0ac95de83cf11ec0f38fad02ee3e0a3bcd7d5244a11aa16ac77923b1093e12782d503a91876309861d092502de02180b6923b183430a867a9217184c30e84988eb73f2484c817d21f108763ad821d22b2087c8c748ff9216467208dca1f023628d2475c3750729235e38a860d0c2a112cb9648c1a1da06ac86548af857e3222451c21b044a45fa065ca93019640b2113c4332bd60b2a10ec2270439223600083db1119226e11a8322802f3e0400b8fb69107178c2f0807e90ff122433b86712ce102964319477014921e62ea8fca90eb124cb48849490bf1ba434147e38dd22da438547d588720b2a067c0d5019e3dba3e6c7f9004e58da3e1c2b52d111ee6879902d035a44b2268c67109a111fe3dc847f0f851f161ce947a88ff1ee41c4838b16a50d4e23f83528f872a941c38a728f732f0458e838519751eb6374964e89a319dc268479795862abc1bc8a7c8efb2afc597838114f11de68a0818521751dd6c1c8abe8ee31a64b294749b0722db41c28c6a8e7b18a43168a7c8e4750545558b2f06fa2afa381c0eb29951b5e03b98648d570e745b8469584220c8a341c00929b919b60a588a28cc31b1436186c7192917de29486828beb0cec46945e7873a561a2ddcb9d14d9169e33c83c68b4b0d141a1807e8b0b0e2c5a3456787020e1c54c45458d7a1bda27fca9730522fea278c56705825c9490e4351858e0d04a2286e9263d03661a880d8839f073c119943289b70e7494a44d181d65cb2267c60d0c2a1a02257ce6327e10ff632b84af07fa4d1a264d51501625a6c04784988987272c86a4497936640aa236d0af220a05f47ee40fb873a03ea1efc65700750f4632a82b19356094e21f843b0d0907461028322803f1b0435f8c9a8027000c0e886e7003e1a741e887090c22186430485230a420f7c158868125e6004c97b825287bf007c2a68f5e87a31c1479441d187a2007c35886ab0ad61a7437380a9071a0744a4f8de5163232dca3981191d310f461ca834d003e0f44359869d0dce4c94b07830925c61c2200fc0030a42148c00f82b108da02a41ef848b86ae016a236c0a91c9e379400f85230a42348c514895d18922ef41cf8c1516310f7e00f85230a420f7c1e843fdace2125a1efc3b90756251c026804b26961f8a1e8c0a91c490d3e025805109290b768ff952923150adeb4488a885630ed41d582bf128d0a3615882b700fd094e26c981682eb1b1c64940d9869e01fa00fc28d003e148c1fe83df003f0bc400f85151ba9007e00f85210dce0a3417880d900120d3438485d50b72000c2a8852306ee0b7436283d102ea094c24592312656189438e8845101211b46298e2088db35bc236882107f221d2245cd4118a636ba236cb79180a18dc05a42dd8dce00241a687090b72152434480030a222c746ba8bc11a4e391412188d705ba0e5c49343d18bbe17ac2dc8a03143a314c4bb4253959a314c58a417599b2314c68f401f851a18fc29186e70a420bc4004834d0e1217ac00f881709860fa416583a50525007e245828d0dce0bc4004834d0e1218fc2a486890006148c29083d10bd618fc2a484c30cda280c859960b003e094c311926f08da05d4463448b851a1b9c1788009069a1c2431f93470a92000c291887d1406130c1e840d98a921b4431d80d90f8e16ba1efc6ff07bd0ff6342934f099d0f4634086e70d1214541e88a4687bf1b9cb2784f929410a3600186e701521444146855107fa0f7c38b868909162bd46aa8b9b0146133c246d4971fd1122e5be838d0e2e000c2a886e706ee1b1438e88430fc22c6465b8bbd1ae2046492f8a3109e2390405884d30f42023c5028e2487bf0ff414680030aa202a4178848b292e348c2468af51aaa35fc5cd42df87be0b7a146c0a906ee1444264838d07fa2c6465b8de5177a1b1c915811910861f843cd82df09e20f6c34a889b03ae0a34a3944cf868e562a264c0a907fa348c6f2848d96322ef454a947c89170d346918de5078a0e5c58c8c1517790ff600180a91c9d0bc60018394851b190ca29427f8582062c3b887752496212459640fb873e2fda06cc0fb0da21c8c17893f4815302a406c8663076a385c2b5856d0cc623fc9f8427396c2435a06cc273051a0364054829f0cc6000c1c9838f07fa09fc9e4887928be0bbc04688ff1bc233e46498883172d09fe38987290cbe122c2a5845104fe140a245c44704fe1df217bc6272ab509ce14680a90772000c1c9949f04e60bdc6434273851a000cb02866301520ff4389872904e64d8c13f4449809621fa17bc2f72f710d7e202802e861b16cc44c42f7ad1628aa146c0a907560ee4146855123ca15440d29140851b02a418680d905ee0a342a6951511810a361da83ab06be111c38a922d2d120244157865f04fe124c32184fb14020a3429186da85ef0c3405483ab0772036417b9051228206848f242f78efa02a4331854d0e2a13649168503092a5a2ca8584fd09f6136c17b83650f420ff217bc0a90756198c17b83fd8a8a0044298430d81520ee4186972304e64e4c2a88b8915bd0c3606c8273061a)) (q (ReplayFast.packedGroup 6 0x2f2a4ffcdcd01d627fa12bcdcd01d61c1421f8a1102b214ac6e680eb0d62182412b80131b662e141224a119b9a03ac5088b4b002627fa508cdcd087e03ac35286b10d3a27fc00989ef0a4624b451b808b1b8527fe5d78d968587527c6e64245a55a3bb2075c9ff048a583cadb80eb0aaa3ae40d58ed481d71acc34e86b10d4a27fc122960f177203ac00083db0c32182462885530902371a122c24513fe1a942b5856d0d3a1c1c38582c3047a055c9d98d8f132909164ff86a50d3a158c38582451422182434e938c848b1a74352870b0e0e1ac49d882450a0928462b1869d0d4a1c2ca1283b7159a3cc2503ccc5298527fe7af800301d637342aa86110a3a154c5d7800107b61864304848113ca2d2c2a78997102a27fc33d8d9d03064faa4ffc5250a4e1c1449c89471c2d24e630886b30ad618242b6849b0be222241ca48158c3215c42b78169130909161228a0681d700041ed8dcd0a4e20540918023127203ac0738559137903ae49c8dcd0a4e2054b0789ff142203ac1f349ffab6e585c3df49399b9a2054b0795b71bd5205640a89ff1083210449c49ff902a373428e800107b6039c2ac89ff137a585c0118e8f2e1a366240acdcd0a3a149429386a50c221ac4304869d0aa62ebc40a8dc126724d2c51b849b1b524fac714937c9b83576440ac6a51b9a184428e8553175e155435886b30c121a745dc892d102a370433d8709076a389c6d44dc19b9a147435286110d3a149429386091bda013409b8a370046126c6e04ded9b9a37ae2aa851d0aa62ebca6287be9b9b1a9434e93049b8f000c2a74dc38c2218243408dc19c5202b2496c92d2ba23b040bf8e96929f3b244a78e6d03023b02628cc511dd936ce352869d2c1e5ce43854daf820a07fa6c7c01d00ca048a6bbcfed03123da23cfc33b0f3d35d68e18e43119935be30886091ade19f26b8c06900ce2d020c1ceef1d5a05dc0c18ed92d163a0a628cc511da935be81e868097ab3f9c5ea90b89a4f0b1c93e8d27064535b6960951101265fe26a0cfdf22d6097c8ce4675ac5a1764499466f8cde19d2693c6ed2eea0c22659ccb3227d228e1db927c908300041ed95d92e2227fa3dcc8a3108106868eb90b902fe442a0cbc7b90342065c80d4d25991e28aa690c0ed05792d2e7858e6d1dc6062474b49b393660c9a58bcb171dd92cfe59f838907162d2a663c3232b3e084a527c0272e8124964928a4f198e41f268fd7850e55309e613902092a7254c27f4d178d0a53f43404d138832108c7a34953873638dc1c489529a171a0434286550be516ae2d585ec99b70134b0d813319b5341e2b6871508a252420bccfeb228605e48874cdf87660eac3ff43fdaf5e111c90f83fc94b3337c52c4d01870a0dec5b74cff81ce5e4a67ec1370052041caaa4ca9ac0a4f523adcca90eb533ee35a965897271b7caa986f88ccb19949024b7d9726084a525ccb11bba2df45db48bd949622f2674d71127425762367c035007242d212bc6e70d9e095c009870a98df4954ad6949f025201ec6374ce5ab5a2d7266fccdf304a43ca66fc17b030e3e9a66ed11f21f605e47e64c898dde322266dc8830db53366b428b5c99a35994499870e997f4fc471c8cbe949f293c0bf90f296bb162c549cb5d1f6a062483e40cb9526032c7da4cc782f641b2332c6652419288685d910d02fe476209fc13f144109ee329827a8a171b9cb33850a998314749884cb98c1e4bfa65bc6571a6e1a0265ac41d084647a2659d10b02f23f9a654cca9030206248314ca99efe05fc7ce4a43948605fc0c08f88994332840c3817b1f1932867c78181217d323e094812700e658c2637c4d90a0e1424375882c98d73efc8488183222d314e38b97b2980b060c82c48d78c32235a1afc34f06be12524b1c50700a2258a5e3c4872e425454b9a45ad8d321a7c28445979fa6301488044298de654f2212c42918a6480c21291ea844f089c2d687908853109c21445858b2e2f1c2c24429884210a48f842238442088c81c4c53884610ac8f6420f8ada083a2eec5230a4201fa2edc5db0bb9253e7648ee285c3253c0c281871efe0b847bd483f907e420c170909a83df08dc0f74c47884e0f52613cfef02ee4052098c129024e527c0984c07884e1462602c17d214d2fce0aa960297af2e840518d5a97ab05f48854bcf854206a22c2c3830b092de635d957a89ff13fc1c4838317a92d6e5bc82d4959b2d6c5664597978e165c6374bc7870a0dec1c48b70977757044634b9b928e0efa5c8c6d10bca4f0a5c0c62717752df6717925f1ad52dee05880b32d365c8cbf88027004a01dc03a86850caa5c6c2f94b79816261bc0594703a9961c0c5b4c9e90ac526e6ad689b896c3195ca8a93530991201e2df880703f925c63a8897096b70e241c58b4e968f12fc31f8482967f32341c28b90965b0e2c1c48b50959b329c1c28bac9533197414c4a9781ae5c52462d5ad29962312134c62d05420904134499f8b82267a54ad5ad2bb25ee2349c24707361a4a531c4950866247252cd1271faa05e488148c5b05a23142c54a479fd247640c490ba9307260cb99459786f60dfc5ad43cf879e165a518c6bb0de928a636f8d0e944f1b1435d8d00944b07e4a764a1d8b72246250bc84b1ba1284e36f97d490b701fc4a3885a941f0e541e0493f927e54b2369d7af243e) (q (ReplayFast.packedGroup 6 0x153a02fc0f5021e017a0a3cf531d06003c2318448821f036484a85550c22182433d80fb81b2060ca69405f801a184407a85550c12126c02f408983ea27fa02fcd35021d003630880f50aaa1864359856b0ae2003402f960f293e0224b4b80e9060a49e44d486b30d3a1ac43528bb902f62b72044c5551831017e07a8609001a184406c86b30ad615c402f9697212a0c2c33d8cbf01ea1844006805f01d2155430c817113525a2c35286b10d661a745dc892d15b9017e00680f50aaa1844304849b078e03642b6856b0bda4fac34e872d0c361acc11a830b1e6248d4391400d81ea036435286b10ada15bc00681592b6e54541f38bcb00ee22644f4400d8c361acc0068e1b2e465a2c1d583b50612151c475400d81ea1554359856b0ae202241e2800d19d2022c1b18b8306120e52006c0f50c22182424d81fb27d60224a8a8bcb0aaa00042b5800d0a8e5712006c6b30d3a1ac43528bb92a2a00041ed8f3d0ad6153c22d80fb226e3bbc00695cb028e017a07dc0d90d660c2465f408981ea07ec9f5800107b63cf4308860909361a942aa80d90d62186c2b685710ade0bd41d4951517960a641178e8b2b9602243c0937d00ee0c344f440898c361acc1ba80fb1dca3a7c7658177011106fe06c800107b63fcc0df93f083f70364308856b0c1215b434085ec837f03642b5856d1a6206fa0edc00100723bbc12b81da81eb03d42b186090d3a0fc4396410f81b215ac2b685ed29a503d607a95b70d2e03d4087888d0ac600041ed86a50c22186435886b30c1215b42b8856f0a9e14fc40a8a0d1b362f2cab9840f0b8e01f433d94330aea0c2c0fd40f5821e158c35286b301ea0ecc1dd832681eb184406c856b0c1215b434080f50bda2102087c563267e186c34b86b3021e1e041b986b10ac6053c352800107b618242b685710ade5894a8a8023179604dc282840f0b8e01f4a19830b1e6207ee2c281fa821f1a5c2b1861b0d66043c85592c30a821f6c00083db0d660ec418380f51c361672087c563267e043a34bc56307e30edc1dc80f4821f1ac435285090d66043c1f88bcb00020f6c7f98d888aeb223406c800107b615ac2b68e750aea3cb4224c9b71af105ee7778f3102f63b620fdc0d90c221824a0041bf81b215ac2b68d3281d706fc07540f581b218442b586090ada1a042f693ee80bf03642b6856b0c22182434085ed27d62204000803900be1f742558f5281b31124979844900ca007407a80d9076e0d340fd886d024a24e2224c44901ea1a5c2ac93de8d2f112407a86a50d3a1c1c238870a8893373407a86a50d3a1a5c4a78dcd10ee112434b880b01e9112628e844890ef373407a86a50d3a1a5c43b894f80161c2243bcdcd01ea155434b880b82ba1a9430886090d3a1c243408e2903891a5e07a83bb10ed112606c84488aeb000477b85751e5903d61a392f30d2e0d1c07a894f10163d7a4a7c6b31c360c12405c6970d4a1a741a3870904760fec70b86091b9a036400083db0c3215b42b794bb129e565c2408a150bba624c021968b1015253e4a7869d01ea18243968550929f1a5c352869d068e1c246e6843f1c2e149c4a34443800215ac7988f631d06110c78049399e623ab41738f0090ef03643828f2727d656ec00083db0ad6470c5904841846a27fa34bce4901ea1a5c6e64449975e1864358853715b9050617d89fe8113000401c808902824c6207acf5f1b9a004c352869d01ea05648e6960f0892373430c86b10aa62ebc29f8a068027147400944498a5610fc38440f58d4a1a741a3844910821a9434e83470e124b8c1a38dcd0892154c07a80130d660c2400183c50aa618443588b550aa215345c28999072903d6352869d0e123734009856b0ada03d46f94449868e1a9434e84490e11051e0a081471d3511266e68347087e253c224893900020f6c30c86092d16120443b800300020f6c30c86092d16396243bce171b9a0364000856b0a4e21dc4a349399b9a18442b586090ada1a046f98939002603d249ccdcd0c2218243408edd129e112421f80d90a3a2ebc56e8543102a24e24a7c6110ad618242b68e1b046e1a046f9444981b20d1c6e6894f0ada15bc22480133126010c405c0011dde3d4c7808ead1db23c8c110880b2bd911264a78dcd087e1a9434e852708923bbc0d18e90940f036456e494f9b9a10fc30886090d0240c44a78dcd01b21864358851d0a7e2ebc56e49ff80020f6c2b58d7483b7022498c404380864bc478440eb8d660c2407581da912b022476f80d51cd908d600083db0c1215c411a94329103022477480dd1dbd21de44a888107ca21da161cd130001095e78082171e19010e02480431d110916af18eea81d700041ed8ee681b303ac6e680d902ba4d3c6e680d902ba03aca2686110c121a0406c8dcd01d615ac2b6869d282637cc4ab40d99b9a03644ff82c313fe036412b8dcd26de583c12249ff9b9a03640ac8257087603ac4a7c0130a55036612b80d9169624b4b428f2b1dda0614754484187f61c2206cc0d910822c5a06cc003129e27946e680eb0026095c6ff86110ada15bc6e680eb0026624c21d86a50c321acc34e95f31b2e127402580e5102a0e5406c87091112281a4a7d36f04ad0b0eb07894e84af27fc12b8919058527fe6e680eb0d4a1ac42b6856f13fe004c2908b4b125a1e04287840f2a2a) (ReplayFast.packedGroup 6 0xd9c32383c51a0e4a6a000c00119b519be000866e87fb00041fe48f580025e72475c00118a523a60008bf291bf00049d3487f800221fa42fc00110bd2306000988689a3000426848bd800230c2341c0010d05229e00097e6914b0004b0e489980025cb244ac0012f1d00fe000803e911b00045e44881800223ea43bc00129a921b600088a69083000447e451580021452344c0010d1120a60009670904f00044fb477f80021dfa40ac00113b1202e0008be28a0300042804805800259fa401c0012cdd1fd6000975a8fbb0004937429180020a423edc00111bd1f4e00095f88f970004b044781800258023bbc0012b211cee00095168e470004ad1471f800248da383c0012a351b2e00095188d6f0004a8f46b380025492358c0012a391a960008a508d3b000494446238002188a34bc0010d6d1a4e31498468d1705bc3c2867fab6e245233ec4531329186e26384c50c330b3c1d085a50dde0f14192832702662562308cab3150a2b8472e8a9c8c0304d44b145fd920a1b142fe86010b8518269638829072e28922e8c63f28a1171eb6288e88b3b381438f86290c9a4a842e18dc9107a211c6828e072272484c3b986df193a2cb43ca8591823206940d8818a8b034a8403586c5192115d638d8257283115c694b82568adf18a431a8ad289570004255456d87060e2c5b74455804e00b422a8838846b08d439d44af824e04a401584ae8ad704bc1914567820a4f3cab981368a1b1144ba944f18706137e2e186870d163b82257c07b07dd12ae62c97ec893b1ffcb0b8c2689370f141e1833b0729117e2b38a6706fa2992224cab706fa2a82221c0010a2a323220fcd3b06fe2f4a20dc7f5301d0fee1d183c287e320441a383a125ae1c3c1f5887887d31b841b143a9ab6e04a409395ad00e6008c2709841083d0d8e3258a32861b40a40d1819f20150c2e048950c85f7183ca1942f58c2a115c4c685b285871144bc1422f8c5208ba14cc05b194638746e78d63073a209a140d7230f0909664608199033e430211ac1a5037208d212bd2a10d8a1aec57b42458dbe2c1211acd77204108be95085c3107a28a440140bb82e208bc05d90ee845f06640d1901683f70cec4fd41ed8002586c08286db0b025f9a0edc5b9258e2c042e881bf95922bac58381c915fd065e000961a83070004bf6417b873a2b0a0bbc6a113950036210800c82e30e5c0cb4157857e32220a6c4ad178d051e329869282831b2c278412192261642021c6a70085043e19788bc803f1aec00f40fb80ba106a07ac6e9137d03662d6845e811301e40f6405f8e2e1f4a021c4e109bd00e636a8804801f18dc12c400d88c6035cb109301095500067af80d9000235c4028804f0d4a1ac42b689ef247d000600780390086000400680d901ea4dbc02f808881eb1844304867b01e9003e00783b50072010c00680d901133d6417740398086003c00680d90c2218641fd902f0866124c35286b10a0a365a007c00f01f64dbc01c856b0c1215c404440fb801a03643048611007219fc0a040438002003406c86a50d621434aed84312b6e143a01cc00f01b215b42b585ed0c2218243408db900f2512c000800d0d4a1ac4359869d026204845dc8dfe801f010c006854d01b218442b6856b0bda18243408db900f2000430c86b1021d000607d8001001e00e470d83b90885000600780390ad615c4b4b936f077203ec30886090cf6000207dc00f0072003406c8743205d00e600680fb007105067318f6281f7003c00680d903f6504c6dc400f801a003c0a080fb028e386c22140fb801e00340a388f501f5051e06c86a50d624254817843305de02342828dca828300349b7951517960364177808d1b19003e0a3800d02824dbc0074089a8960222007cd35001d051e06c800d028236e411b86b3111240f49b78e391a6a390c53241418c22182434080f581b212ba000cf6301b200041ed86b30ad615b48e1830b127232f2078c15f07d103ae6768a7707022caa021c00d0073036430886090cfa12ba007c0d90c22182433e94d2801b003400780f1008600e42629279128e0534140405f85f6110a01cc00d0c121a7402f872d0086003c1fd855301d63d642a980d9007215042568daa81d70034304869d00be1cb4021800f0aa6055c11c89a10071017e021800f076a2292021c00f001a0fec304805f1eaa1f2c021855305861844ac085572e46386c1228e3101e9003e06c800d0c12184400780eb0cfa13145a080790282619c094414181b2003400780eb0c12184433e84c5168201e4c2f86190d62153c087d4d70a7d03ae2ab80d90ad615b42f6936f01d605041e340eb81b215b42b585ed26de03ac17e89fe81d703642b6856b0bda15c404440398c22186435895b70a9e56c429f8bf5256e535c24e984c801f00342a9855701b2000401c86110d661824122805f098a19f4c2f91c51ade131c5a092d30f960854444823705863c2405988950e9a1ddc1e3800d0aa6155c122810f0a860e3c00780ea821f1864358854f072a205429f40f59a6a076a02fc553037d003e0b789e4801b036400086110ad618242b680f5001a223402f800f212a19ec0a38f62801f1acc34e86b10d4a583c5dc888d0c22155406c856b0c1215b424d85ed27d6294c087872d1ec62f141e18983001e18dc1cb9419259e394a087d49f0726)))) (q (q (ReplayFast.packedGroup 6 0x277214cc553098e131414c43d38cae113a1c8c6e900122294a96436180a6154c2928527128e277438286fd078a0f1c2a4888d26520e843598361058e23541b3c57b06510d8638c839486732504696802e851318ec14485cf238a17844bf432b980630ec59d8df917b909be2dc81c88353196c9fd956d08162e7c26e8940831f193c5e741798c5618e453c411182221e12029c0530a8605e419c83610a8605bc2a3986704de06a41ce8165065604641bd940f0f6a1dcc0c7809d0f0a2f5c37781308353000cc33863d0a8e150c66b8b6518ca028c08c925f1a2a1b545bd81a88673014c0bc854306720d8646e8adc8673014c0bc854707220e3c96a86a130e2339452c432b8ac612dc641426f8ac612dc6c5422fa55e5b04b8d41ed85820464adf41a983da00a4b608127035107b641d971b095e4abc0d4cf7903323dda0bcc0530a8e150c2b181a902f22b2c0b7800315f62b742598b11161e2ae4576839d00c2245458581330dde190436a87512a9e566a0bcc16f000607b40bc8d6a83db05bc00181791a3637740b281ed045e0e4c6588445176d08be6ee925d2f5a38bc1f290fe83db0dfc5db4179800607b439483930e4e4dbc3c28cb3065604a40938cdd005600a4379971b2ea205e20f6d69b14b106a62b1849f0a8e150c4689377035207b4565800316222c3c5768b0b0c9a0f949fe41ed871e06fe66c892483530e3cad6936d025231fc53a412fafa2206a029c1a90ac6014c589854115d212dc59784b9096604bc5988b070f9e1bbc30c8b2b2ae62b0c2df83f909b504be25c84b709662b5c57c8715093e24bc0bb870f2cce16e4c20816328de1ba455787a10d9a2c941b383e524d22b0c78c87f7073a0b04301924b06c1014e0d4856300a6150411740538352014c097854f0ac606fc2a7984d0dde1454ab98129085e588c26580e51b26110cc3b811903463fe20dfc4c7098a14f2097c56300a6153c0df922c80a706a402985411c11014e0d48da100a606a42b184b3096e12e42d2854f0e2a374c70f8e1d04de0ea465381192172427c83e86f30332067c0d181a5217a41b482f8ff9216204bc299849103d909bea2b8d11073a240c42787af247a2eb2097c47911fa25b400888e124a5014e0d48563093e04bc3739427026215ac38a854109b21684a5983d3068e04cc0bb870f12da1e842dc8e69078e0f144088377072e0e940298d931a92110c67983391b75014e1cb85b92c460fe43e7848f0b02014c6068ce304de3602029c0530aea04641f289a68b0331546978e5704df09bc44f45759a0637dc137940e80a7326c6618cc900a649a22b5c5630352153c117c4ad1b5904be0d48e0928de08bc6d08563068e1c3c21e86e90e161b44b3381770a8251bc38a84b930820d9cad68273120a23eca35812f0cb6229a29ec4c10c3209ca22ad3bd16c509ceba284548353158c0d48273097e153c29e8455098114f62b181a904e612fc2a7861b2e8a130626c84b7098a1bbcab98509081e04cc33e43d3896e1314263892f209e0f4c2d0870f081e19e447e974484e7158c0d48273096e2b6a195c785239a2962139c32b0ac606a425f84b7098a131c2d28273125911e64ba87d084e724e429996850e2a09cc5b188a92b6e065c5ae8009072909ceb42913911fa56b4338867704e50cae2b181a9096e3652139c535127223ac4aa8234845f158c26284c7125e1c3c09082730b4d06a62b1822f0a8212b456e8563035208bc2a08479097a130430c868a853324bc387422f8352158c117856f0a9e0cac2ba883d24261bbcab9842f0532132c0728ae50a7a0e5c454453d92062b9a14cc563035208bc2a7832b09b21bbc28481332ae610bc28a856f0aea20f49098845101e127c25c956d091e1d4414c85a511b20f1c2f3882b053e4b1c3358b26865706a42a784d90e2a08bc2b185a10dce10bc28a832b1bde0d1c1e283a5074205dc1cb87a10c210cae0d4854f2966158c11781330a2a168421786e709b215bc25c956d30821d44497816302ee1c3c2d782cb25360c941cb86e7125e1c2c35c8619078e15f41bb871d107a492c1ad869105825f2c55542998c320e52117c1a90ac608bc2a785150dde31bcab9842f09960cac07288a916ba09ce1d08394845f06a42a784d90ac661040dfc4b90966145430c8395118906a62b181a90a8212b426084bd15f61674497870f0b7236a424f86290c9a199c40e873f28de16020d4c1a90ade158c0df8575108a20f440792131606091424f98470f2a16e456d8b05034a12cc25c85a5274906fe0d4854f0e2a1ba41a381770e1e599c3d085b9037d06a62b1894f0ac612e42598983125a16942a784510e2a127c0b196850a6609ccadb8a930a7a1c4414c864d03520a7c47e83c5072e08ba29ed1392e8a14f2139c45116c61f349de83a50ad609ca4c1c563097212cc24f892f0e1e599c2dc854f3082058cb42946f07522a4c14c89c30c523a8c422490586520584165427387522414139494fb09a253c48a95b7026e1e1401194bc929f24e4a358b62927303949c8436d875e0ed41b6492d922a56dcb4d87848a7b002429e84110ad62e2c454819716c524160db929e8ad716941d2924f078a0a0c185856b12b9229e32388a686cf0e841b383c091fb319c1e348fb82ee599c38a86e90f421c3c2088a3f0ace0b2c3f143678742) (q (ReplayFast.packedGroup 6 0x1fec00182ef0d8216fcbb997372eda611c37a821901ba0cc462341ef972e07bc61082471baa136438a86510ad20e741ab96a92a8a1ecc90c8605109236342208657308248ac6f4863d0c462014a5c41ef9baa0e7416c8357138e0ad432c8b972a8a1ecc90c8efb10923634271922b1bd2000c31e983100760bbc460827303de10f4c0783ef2f4a37822b6c84f0f5e503c577456ba58e378c6c687cf1b95137e32e82110b6652b434a823d086620640ad893301c20a4a090cd3f09be15ac12581212ace359a2b5cac90ad633546ae839d0ada359436f81211ace4f246af857518ea503c3d8885909a64dd46ad45758242615c6b3456b8242359c2b58d5c8adb04840018d6689bf300426f8d630ada31d40908d670006359436f857519aa4ddc6a58d5f05b61e622bac6df12122b222b6cd63180204846b38d5d16ea0a840018a231aca357ca97839b0996335226fcc010242359c26f986718e9137e6ae81211ace137c66a8b75073618f47aa85b9227a357c9e4856b8a86356a26fc1211ace357431e838f0f46356a090c1211591132635d86df2f95048626f8cd50ad613241d0812116ea18dc6ae85751aca1aec38e883d24261e646ad8c011a7e1f2444082b5096e00c431d856c8aeb2dd440887ad2d4e352c89c91372b6e357c6b98c74824335744b786df1aca244c09080010ac115ae1c58b748993358c26f8cd51aba25bc2b586e30dbe35846b28d5b1a7e11e43d6865b0992059cabf970d00a632622b5c4df19aa352c36292a12f96211c0d881a50ee6062c89c811918e9137e1c1856b1ac618a432684de8ad705941c18d5d12de15ac0e089131aca1b7c3bc8d5b180234fc15a83a5096e0a2401891c50adb1a143a78ba68ad735744b780011a7e357425b85608abb36d440b8489101514f6029855c8a6b4f642a384bf30be1b5446597210d0a1954b178439004e17cc03a80ac89372ad424d8af08a470ad440b83a50bde5c2c108824d0ff20a4a290c995128e1a0226dc3a10fbe4b6a265c89d11a1126e54f913d14d911a629080130a462e6a22fca8d08ab2a2454594611502550426c96c3150618d428a8a7f05820df42f393db02c66104542441f8ada107a055c0ab23390ea600486e7069a5094384852314050d1622f8796800303ec0008053054f146c28f89468003014c38c81db01f60d1422a85531972146c37780010a82617c32a82a7059e0e8430c97030fa226cc95793a9020a622c01742a78dde617c309871902de126c48a84f906261a0c5b3413d878e26941ca4001899e1c642a784d90a7e4ea400082a70c31000638c854f0a2a0ea438c854f099e136429f85150e2a1a141ca95d9027a0f0c079800088ab154c267851b268e37f49fd854f08aa20b21a2ce5f056a0d0c1a28995102e0f2c34294ff00a5115632b87cf1846345c03a93bc888b054c48b852f1bfa10fc48e43cb856a205c1d28211174d0e4628184950cb6624a1b0cb8d2d2a4e220cdd37d08d103ee029855303b6066c07d84792be614d42998b6308f20e844f493bd06c24d642d296f9050623f207dc1db00a6066c2a9827301f657cc5b1836193d202449de9391139a0e9469498930a1903ee0ed805301f6066c2a089e9122a054cb0a81370a5e00a401184e1087e20e405798410c2a4d8c05d831f27ae29543c28ae515ce16fc571419b93d2154c38c854f03360d84af992af16c60f2c9de9391053a11121b0c3a10fa24b5c05d82510181066e38c854f13d205bc48a8153122e04dc297819b171a36520cdc0230796027c061865f135103ee029855303b61c644f483910a82066c07d847909b62d8a0cdc15328d604dc2978029004610fc48e883881f709ccba4853d13ce27a438c84550e06136c48d96190ad603ec09e83ab072a0ed4693413d967207ec1b040fb8d0a132c4a59629027a400411280fb05b20e5207dc8b5123e25ac3a58333225e1ea43d380fb033515ae15a83a51285136e9de87c31cbe58a434244558e2a1c643df8a2f074a0314060865708a2610401286a513521ad431d85a503e20c241ca836104b10e464f389e90aa6153cc13856b08aa1efc0b796c107420e44663968b09b511564f48153026e58c422a456bb04e578406282ab2aae1b4a29ec71502b21a24a6b88411786247429f44ed878205241e344db82be1152265c6852c520f1a22ac5532d6614bca85843f2b010e46342962911f90a6622a891483b7014c29285270a3a154c38c81db068e1ba438b83a10f5a20441e288a528d604dc4ac86d113ea1f4401580e92bae01b42a741db8532014c2928527068e12bc28e81db1b922bec3268629099634120edc2990c9a18a402985250a4e0d1c25786e90a3a144438c87150a821a241c8839703b6136c41e92130e721a1c67a85c315d5136e314872100d60ddc5ce81fb1699076e32686290e321b149508843107a1f849098e730e721a3c27684db0996076c544804112322a82265c6c51096132a26dccd519da0f943c58d088997170c5f64391868e0e445074299868e0a6402985270a3a132c1d087ad10220f14a3588e30175132e14c80530a3a38146e7829900a614942938347095e14742a08b031a1a358c6198635016912be4ae8de689231ac43ec448fa25a067c8714445b12621d2221c6350c5e35e21b0c7190b0a117a14cc0530a4e0d842ea82990a4a) (ReplayFast.packedGroup 6 0x4cc3a881a88b1300244c4869684f332c42c48279199e32c42d8c54305dd09e61778cb10e2a09e46368b59191613bc3888a530c5219342e18aac8b1332949188c8a8a170e8495c8947078513be2288c230cae20a48e2446388c62a5a25fc1b10356437225dc0e101da12ec32b807500ee345c205886e893b197c9b043fd854e147c28d89dd3056154c93b43f3a23e066487d43558fa613ba1a8c0e105d10a96389863d10290a3e12c90ed2b6e068c24e42638ada0d42107c8d5284a1524344420d8a5a083a09ac6ef25c208442f7865d041a093420485b7139a04d4a3640bfac0a004c928403d87e6446c01e90d9097e0fcc88d803d21b206d40db9037233a545405f8fc7212e098c0c482a484c70fcc88d803d21b206d481b80bf212e03dc0db919d07624644ac9828f0f720eb41318764865305743a183470a610c3e50085b0854b0eb48cd42758dce1c2c90a966484c70b8c8cd40198026006201ec0fd212e053c01e93c51f8e23c4070903704c646441898315076e499c8bf8293233609d40c4845e84c7053c01e93c51f8e23c407080fd212e2ccc1d6919b03f606241718aa4814f109c1944085887a0b2a01ed1a7007a46942aa850a807b0a9486c804d0a22014c2ab91a3029e00f4b5881051b364f3c1878fc714820214070809127225a4cac985af02d60ce4125950f2e1d021684b8145006a109c28882a521b20c045998313063a1ee4b248c472e2a46a4c3c845b2f3d00f613182a521b2013428880530aae0d54adb90f71f8e021452091a30a22425c0a28c79075a0ec48cd919110c61d8c3b387590fe257740538c07007a0ff48d44355a1ee54540d7903684c70a9486c804d0a22014c1319515206e0c3c0d790f6861f0414855808b2e56366a131c2a521b2013428880530aae053c7e3835523360c3c07095b7075a098c08280911b364e44b4993cf02da4f4419c84cd02e50c3e15290d9009a14440298fc706aa0c3c8cd4355830206241aa90f6854b0a94285c3f322350a9615284bf835643da25ac02713790d56b589096854b469c25a919f06aa15548d282a52d62425c8d195152b26596c7e3865f148212fc22d9623079e14340b793770a9d12fe21380f70276539425244b587b65ac425a98790aaa469a25ad6b1212e04ec1aa91a3096a0a94a8a8fc71482469c2aa8fab234912d622d846321563f1a05fc1b5035640dc87b95932cb602fc45643f387e6067c86c43fd88b6118ca5a919e87e7068c0cc81a5206e43dc8ce8105062602440dd88fd02d50d562ab91a686530b942d142ff847a24ca15fc4b514c50a3612082a1189d08e632c8995051a1a020b9c1c3038201fa05cc51d0dce02e4634869f275a1c3c0b982bf0a3a02e438782390dce31a434f93ad06aa014c4ca85e0857f147405c870f0776147405c870f0d0a13142638523125d05ce34284c5098e24ba05cc00301710586330871c817305cc033854f0a3a0afc05c85e90bd6175448994370ac6131c4ca892f0266058215fc4b70ab505ce2f480b90baa14742d08173081e5b3c489805282e752cc05c84b70b12308c0a780e11405058628581612e32103a05cc51d0a45019e05c80670bbe12fc2e8863f0a920afc2b1851d07fa232c2a08d94817302e41f980b9009e0074010804b009a0afc37480670bbe1474b1495d706520bfc16781730f7d02e60339669097e0afc2f586030ac61474b1480730a921ba43c086ff01d2177c45283c70f5a04f489b80b90651180e4a88562857f244c15f985f00ce177c25f802107e61554b17972087e70d1c1f942bf8dd2019c2f485eb0c062534308851d2c520ecc15f46118dd25534301c0670dfe1c0448983f3809a013c3f14067897e608c48e8603168e019c48983f28c0b009cb12406780ca019c034911487e7608c25f891d0c062d1c2b285270a4a0fcc033911487e7608c25f86030aca149448e8b470c7e11f4074895104664dc41f9802726fd180e30284bf0c05181625f863f0cf6608c293852513ba0ae401091152a165a9c1f94603b046158c1dd938a8bc31c3c1dd85648b9f4bac29c400789d6001a2d9c65f0cba4a1a2d7c3a52b250cde34182c7066d0d162c283448b3b014c2af458185de15d604681748adb4d5445242678c6e4e7cb5d82668ad7002441184e28a4701349ae44e3871a48d20bacaef02ea37520f7c38f2fb105d62718de902ea33e42918de503de30841cf856b109e1cfc39a91391925138e2718175112e33e2291c4e302ea33e438b88651b19138e6c6845109c6195c2b685510a4515b66a78b97014607bc0ba8cf90e2e271c31e9867071e188c44a8c93139e0dac1c28f6c89c736346f28dcb24621f3c2a88de30dc607bc61080030f320bbc4038b9683df363427181ef0aa23754291d2311b9507be6ea84e31bd207bc5778c9302ea33e412588bd1bca1cd44228efb053a378c5cb88cf1bc2363432187f489c705d467c838f02ea14a467c41ef82ea507467c417582ea07bc6494331802651ba0f7cdcb0a2a37520bacdcb03de378c1988de509c605d46f48b970c7a148c610856986f2139a0bac4e3073a0b0416c817506fa17e2271c1ef1bc60cc46f286df05de4b9c6c64331873a193419886df05de000c6f4800f172d0cc61ce856d0f2907be1ce96a91382271432886e303de37943ca8a3b10a621446f48809101e))) (q (ReplayFast.packedGroup 6 0x2bc21e9c0e90a3a2bdc28f851b153e0fc41e98ab487e351ec57a828515b10f4e28883a1227229b454f83d308aa194c1f58af9071e4b6c9bb855515e2142c6d38af487d71b0436f8b1a87a744e454f86c114da1b7c294829d06ee0e3c5798af90ca26072074c51f0a361474288839701d20e7c1ce8af508be2ad4031855d0cb20b1496b87170dde18f431d809b04161b6c08a886c81d32bdc36f839f073a117c55a941d0a520a741bb838f15e62be42df8b7901d10a16031983484a3102c26e4209895e02bc46185a481d31c444c040e58c2e183c07286a480331eb440883470dd20e84167871701d2082400c83c5045a1a1c38796672cfa0a5c33c87a1042228fa00cc0ef029e0214753843b0ab20062104c0e910220d1c1d08529077e59f4116867c81d30d1c1d080e90412070c07683bf017e0d1c1d080e910221eb438b8285029e1ba4167870f2cce1e847348251061f159c3014251868e1c3c408828504121c5c37482cf2cce1e840748e69038659946ff42098f5a03a40a78811068e082496b820511e2366c0348cd0841320441a387ad050a03a40a783a1059e5fdc1df830f00fa08241188ea70026366c29583750aaa185c31082512cc203042278d94861f0a143d680e9029e20441a386e907420b3c38b83d306ea0fac30b82130bb60c3c75343d38dd223c46cd8069104a1c3c38587a11cd23162142c34707421eb407482cf050a366c234904f1022186c0a786e911e2504c3a182bb01c217444a18879109a159c48d8d42850b0dd41b783b9197103a63d68811068e1ba41d083c1078a08b41e982851d4e004c0748e5f057628042cd8cfc81d30a141d0834707823a9c00983d30f5a515c92a8811078a08b4ad0800307e201a4074856303b62c1ca3587848ac74954a3588010ffa1fba1f8c3a1068e0f041428ea7002620441e2822d0f5a494415e95f325ad0a161e9834707420f043d68717050a004c35b8136850b0d1c1d083c510220f4c1f887ad078208b43748003059e1c5cb3385630f4239a42f887d5057a4b5c142820b020a4df430984870c8e2014475802f009e4aba309c5670a9917c638b86e9059e0d1cb3387a110220e841e283d307e239a42dc87ad28ae0f0492a837701d20acc30985630f0a17c2309d6670dd21414a3545f188be2c545528a731b7a2c621f8c2bb0c250f4e408834707420f143d686e900f601cc0a9813326aa1c3c2b186d10be20fc472f904f2d120f4c6cb45f1845a0af410885f08d0f054c30c467d9d4e0d1c21d8065078119c609a845e8b3f5c34af984e1308113a615a88170d0a215c5d342ab8bde5b8c20384e880cf609c033859f055600040e082888cd319a40a645df865a509200dc01b0bbd162600d85888a17006c28543fd80360ff209ac01b0269167600d859c82e7006c0b944df8036137a152c01b054915ae00d856a8a7b006c29e4239803608e2000c01b000111a600d84688753006c1d4433980360ce2144c01b051112be00d84ae854f006c1534273803609ca260c01b0981076e00d81da8a43006c2904479803611e207dc01b01f5014e00d805288e3006c23845db8036176a2eec01b0bb9198600d885a8c6b006c44145a580361692317c01b1871188e00d87508c37006c489405f8036017a002c01b0009186600d89108017006c005418d80360632309c01b1405184600d88268c07006c4fa45e980361b622e8c01b13b914c600d89d28a47006c4e744e9803627321ebc01b1391010e00d804286c7006c4ca434f80362612186c01b2be10b5600d897a852f006c4b641bf8036491208ac01b12c102be00d895c80ff006c1eb406980362542032c01b1291018e00d894680a3006c4a0404f803624f2026c01b127500be00d802e8097006c03f40218c9616fc1b195770ccd00760df82d48037006c291806300a228242f48361015e1d1c1a7804b2d0e013400e8507009e008403489f113c2341c3fa89eb11de363c1f789bb073e01941868b490ba213a42a18e7313f901962ab97da803b0a5c00e806500d214c4438852a803b04540348065052e5b0c297801d0036563c301816a852f014400d811500c60194026804b003a05b43df81c506c2266a08ac11500ca018c0e285590aaa0a5c00d80af004201a41f787ba852f01340258b6300ca018c028804b038a156424a8968809f17a402780b90c25013e3088115076617a430c85590d0a16e414b851100a2012c9968397009e26c447386df14625294509461980a217a4025932d00a2013428389968c2318442f4861380a2012c99689968c230454028804b009a01a42839635149117a608a806500c60712196c689060d04560258114809f17a4027838f25aa1a6435083a12615013e2f4804f009a0e84167832d0dde27f2301c04f102117a630188db0c0617a44838523003625941bf8247003a05ac0b2889f0f661e34308898f166a26d2308c52300c6006c056804f0096028c8698f6704e23e6a301c01d003605ac03280630096013430181c50f7d180e028804b265a13944cd45e9874a17a22f5c891120517a6027804b1b61148e445888f110e21f4291834f0aa648c22f0c637022e117a2efc10b152205aa2e8d0250346067c80345c38dbe557c48145b7a25a066488344dda8be4b0411886eb0cb65df4a4984f3041a137428f89708353517c96082310a46) (q (ReplayFast.packedGroup 6 0x1fc67b8ddb0b822e541bf80a323b63f5436b80b280ff01fc57640d9997211c46db407fa272324403f8c1f0ca60e7c0bc80031bbe0e243638b950c6e4f9c6e486e302ea362c05c851d1bb201540d480d882f301fc60f839f0ca632446ee81791bbe0fac5ca417980fe307c329839f1bba1b7c39c88531df632449bb8dd702f2376c4d68b9482f34ddc0bc92d52fb21a840ba8dd702f25b24648854703ea35345ca987113c505e61c68c91071e377c03f8c1f0ca62e541cf83eb0032377203fcaed0496559c5ca817500fe376c6da98272a2a35342a78d7e80ff092cab3829d1bb21b8c3288b9502ea377c31b84e319221b1c96b96c115da1cd442288431b923bec404880f0ff6362c37788cf0cbe375c02a8ddd004201fc23240818102051e1d28aed01d30d5c1ce816502de441a040cddf183e0fd45ca4039881609440d48506801b07540068081001a05e401c81d50a3e146c36f80e90d7e14442e885b90dea20c4417873f24264f2c56586df304e051a006c1790072075436f80e90d7e003428883fd2d8616e437a8837106220bc404873f24264f2c3cc8ac508be094425b83a309d22b4201cc1d50a3e146c03181790dbe03a435f800d0a3a1444103803907fa13642dc86fb065e082447e96350ab2133c29b420989b24a1429f8553099d00e601c8b12840f00e458988371df6075401c80e907fa5b0c2dc8ad724d22c940028ae883ab05e436f8039040e5b0c1048b2f11da075441b882f1012203c909879915d2117c12884510cbe008459541d58dbe03a435f85110dea16fc0ea8b2a8413003410396c30a3a05e436f80e90d7e147c28d85110ade0824918922d0aaa1c6c421883d0ff6484c37c8799065e117c05788fc841308c41048ae4846320c439f93cb1589082636f86bf0dea16fc57186bf0dbe1bd42dc86eb0412117c05783a327ca1974a8986030812026c0b3802e84131b7c2b88798840f00e40bc8b0f15ba2c4c288825116ae2c320bcc51d07a6147401c8b3115aa03a49e5883d24262c4428e800d15ce147c28d84792bb209449188b290aa615543718209028f1e6422a403980722a1c0064039801a4ddc1c784cb0bfe147c28d851d0aa615542a18b11028e00e422f80af07f5051e031863d0ba20f4411e83c680730e7c07484a70a361474288823104a20d6449885c2801b146c28f82070a3a003411c845504a200e419b8add2d86136427285371066058c306844106ee1cac2be8779028e1b7c0bc8d46866f003412882070463150c56e4207801a09441038230850b145456e4239815e17bc1d28d292e1613dc20486a10d5e09343084231958a5b0c56e420780721474006825101d205e410393cb108a20f4407921315ca2b9c5358ab30c9a240c1fa83970ce1081e00681d584a22ba209ec39d001d00e600684530072115428f851b00c6003432a985f06c600ec09e8ab114d20fd456b413d81d2147c28d8063001a388c32a836300761a142dc81730072115409e8ac3164a29f41cd913d155e14540ea413d827a0fd40e48abc827b072446640398a3e003401c8363079500e632a85d9040e508a006c51f0a36147401c8063001a196409e83631a2d04f61d28659040a0d0c5d383c50ab21a02006c13d0072147c28d800d0ba2020625b8adc801b115401c851f0a36018c040800d078a070c0b982cb046e00e428f851b00c60f1428e9635073e04f437796d3293e1e94551400d801a04f401c83ad03ab2b7428f851b00c612dc9a38285151d020609e80390a361474aff800515b9003601c851f0a36018c00683bf078608f40b9400d8072147c28d80630cc6147437781d5096e60ec9a38005238a0a141588cb7097658d41d883f70c1602cc11880c1066e0d147e9808123a200348e441d595ba04f601c851f0a36018c1fe96c309b204f431d80050bc618d40b9823906c6133c29f95d9117504f601c81d509b20ff428f851b00c61474ad795ff00ea08dc1f885530aaa133c29f960f02790fc626c83fd0a3e146c03192852d9e14dcb078099099e18bc2ac83950b4d075626c83fd0a3e146c031851d306a619c2a184e525da4f24b6785370d321a84ad79549081e188404c82310a1e0754082802e87a75b0c58840398a3a00e459483d30a3a2c44c3f8ae687a70f4c28e851516210f4e28e8aad0dc62cc4529864b14762b0201cc0e90d7e00e45938abf07a62cbc1f8856f073a4b3a1e9c03907a60fc6b618b0e87a700e40748b270a36147456983d327920fdc2f68b210b7a0f948fa43d38a862c3a1accad3164e0fdc2f68b210b7a620a01cc0e90a361474288835907a60fc459587130dde1b7c21d8ad12fc62c7c51186410daa00e492e93c92dfa2aa4b8493f306ee1554016850f09ce5bcc0cb887708be0abc1e2443bad862c321f8c0e90a3a0d641e985bf01d21afc288839d0b850f4e35f85110afa2b0c67686e10b7e4f645338ab10dea18b4bf18837157a2024407803903fa27b4559845f0cbe00821acc51106b22d5c676435986b22c3432686df0a2a28ec55443598a222d5a074c51d15ee1b7c28880e907a62be435d8a6d06b21bd437c85b9065e0fc457a864d099216fc1f58377173a2bcc54f82c70e2e1bac1964359906220bc3d7873f242648ac1ac8a13153e293455a43f187fa2bb21e9ca6d0a22147457b80e907a6619c5118af51b4e) (ReplayFast.packedGroup 6 0x60d457e42ab89c200ba146c00304a32c1c10b8b03156e0a3457f86c304a2117c5378381273e211441e880924260ad41d282ab068e4c541df8b01072a287430442ab874a0ad41c0939f15b6210c3fd8b05048a04f43288b012e160934155425184a22ada146c21716060a34329865108be5e54580428d851a2ada128c3f514dd085e15f8afd15422adc10b845f0736094458382b306ee000c3a08b0524ba0484575806115fd0ace27380030489094615f821708be2adc3148449022d085e3268ab7042e2bf45508251160a2adc0018b070c525934422880f068e4ccc14f82b3055e39f403482e18b723a9a128c251156e0b84550839d28f629ba170c251057f2adc3268217842e2c1c146c13d14dd094657e8a6f283a2a841d1828d160e1b7c32683872456211442188090ff6094435d88e5130e28c437b829f093e1444197853d25ae39e46cd8b012f520c8a146c4db15f909462dc85bf29d62c0210bca05113a2bea0fac55700a50616a7586ed2dd21a5429697511a561a7409b4079859e4b5c1d3829d2d825bcc03c92bd0f8e01fe191806da79e0c9202fc4471101014603f80031b06132c028838f0006360c3a0937714962c42028c017244e01b200bc0170bfe38942ff871310ca368a00bc01700a2017c5879377071e18f496a855d0d3e08fc56e405f80a2017c265809726ee0e3cb6481f5002e04e496a86a130e201fc1c7863d0aba4b549bb869f047e061408c8217170d08fe31e80030e2660d432b84b71eaa13cc15c8803310217ca10bc385185e3e040518d68830b4ddc1c792d50d3219cc31e855d16a232ac5ee8c77073e0f940518fd71f0a3f446418185306a0ecc7d741399bb632bc7168119185e2ed202fc051071e132cbec88ab2b5a57645238b0e80a322fc7124017802e619c2658e0e802f0e3cb6480030e264ddc6ff81f509b637246ca8e05306a195c25b8b6103de18f496a855d05760ae4401867b2fba025c3508499092a128c31082bf00a224cc3a7805f06da05cc082813912ce3274170811912f231ac00b91232102085c210846282271afc36086bd1929025ea4f95c100a501b636f838f0c9a0e849499483246a44e4036937717460a3435e85c12ab60cbc08994c9020a1dc2036c38f252644e49bb828d0b820e8436f829f00da20dcb5b854480db0e3c949913926ee0a342e086bd174648d411f9483012e0e84ace80030c9a3bec4078b8f0aee611c22e83db093e2e9403685ff26fa5324b02810504a10a365d186df187623341cf87990542214c5d88efb0b7e0fc4376828c87e32ecc65689ad1c550f4e02d8d1883c32fb45f88be903c22fecc3f8bee83c32fc45f583f117ee19341e986bb17de5b0c26c8be72796211442188090ff61bbc5f4846503c10fc65f78bf107e22fa4611922f3082564c00043f189b22fba1e9cbf917e20f4c5fb80b917d90f4e5f4800317f6549c422880917da1ba41a3851d0e1e599c28284f30b720fe4678434f82d20d3a1e5c1b9092d0d660018580866f05bc18c43178d3e1a641ff8504851f08ac44d42519bfe1bbc4b14207858e0024b0a831711490756377868280d722c4578404180822ffc0358d5703aa507466983a504720e7448188531012081c6ac839303f608240fc82112ee6354a104c33b2da60c8c3779614840f01ac6ab823900822ffc0ea941d19a61b7c32686bb06b107560358d570dbe01045ff82390c9a31cc56381d519a60e8c1259235053a559c1bb8d531ab216fc4be8081024255f40c1406b8472000c6ac862900822ffc326820718e601ac422880f024200641d2813519a6354c3718a3a840f05d4a1b8d4a808301042dc82511aae081cb528d50840f08e41038d59041231ccb5e8b72841308e41038d590c5244e46698209022d09461038d5904a22dcc1fa913919a5094611c82071ab231cc1cf82510991081e02082390c9a000c6ab86df0b8235441479377040e334a147c0410472000c6ab85c114463542020c04119a6091c1cd8239051e35640018d571206214c40781fd16e50a3e11c864d0c5208245164041a2720e7c6398239051e334c19b8d57000601046ac433784720e7c1478cd30c9a1b7c103428f84722dcc31682a10e8a2ec40fc86df1022355a128c389158d08e66aa82510c7a08e41cf839d17fe15746694239851e08e46a8428f84a24f24040854302e908e66aa825130ce31cc1478cd30472354c0018d570b7a44f45b9428f84a23554c338c7326ee0e84ab38d5116e6268c9a24251866e2ffc1478d571ab208e46a986e10f32213c39f86bb04a10cde6ac828f1aae1aec11c8d530dc2194419b8cd306b323cc5b94337851e355c6ac82391aa63554a0e8c7316e648ac422855d1df618ecc078d50851f05d46aa80b91a9509465b9939f07162b1a11ccd551a9605d420182390bb205cc69e825111b908e6a2f8d3c846301c432a866100ea1482038c655098a01c2104c383158d081e56381d58f3a31ca040c0810353051c0018ddc828f1b7c03f817906ee33dc0d48c9109ce051c60f41a9872605e60bc808180fe020467b417982f201fc67b800312565f646ee8dd71bb61704c2b8c9103522e520bcc17902e906a616c837903c61f920bcc07f19ee02040018aed0a8e01fc67b817930ce32441bd816f073a059487e828f1b160eccc1a41799bba49746eb8d4d15da))))) (q (q (q (ReplayFast.packedGroup 6 0x1284336427184320abc0e083b9077649740914219856a0abc0e083b901da0eec14f821924ba1d040019497037e09c4164854300a20b5c170864d06062b0455a8abd2e522ac2181c573073a54bc58842e182de04a43ad82cd17aa1bcc52189330bde17b2164c27103820ee410c82c9015d0b5e3a48774859b340413c42c9a4661a7c34c855b106612cc21782858a0a3652138c1c10772086405780ed0a360acc39888330c0e18344d48d94844312fc87e81b7218108661dc81bf0a520d120dfc3b9008d048e490812300525a5c166419d833a0e0c1bf8bd0833b2db41c58d3883330e4c64740f9aa2a03e20c9c3cd0969034e00480d303a904fe141924c81f303e45c4413b82b25aca07cc0f9118e03841d2812da65e030208fc1651a31047635186ad0a1103f60b28b6481f3231c07bd5b7177d035e0e8817281a71a9c3e540b7887e0b2a041c0e102aa0b24092802305ae51d4060405d81f205f43b240578f6e1532023c01d006e011c893403780ae545400e8fd501aa466c01b90df0766034a02bc0372f69007600e80b7006e015c06b8b3880af00dc86f81b70431007605b801d006e437c06690a901ee00d48d7813f0106475c01b90df019a42a409d80572f8a145c3b487e6803b020c8eb803721be033485480f702760174213842308560de48e991cb23b6007423891af025a1dbc3b587ab0ebe03f4998811f0a260cd207ed5f7117211cc52340b78106475c01b90df019a42a405b876d29d102de04191d7023a473c06690a9016e476401b90df0fae0664893819322062ce40ce91c7029200f407e828500a602320ccd1d90332474c2ab81c8833306fc0cc910284330ec48e341bf806e06ac86f4199893e020c8eb811d239e107401b84a5095204d428384952b26143457d411d8106475c06680b723b25f14b11845b08e6474c213811d0fae129208ec03721be0334a7190a8816f00dc86f80cd0eba42a2041c0b707ee020a07ec219044a461c18891ae81af0334a8a858a810700dc86f8083006e4f5407097b481a706dc8e340cd806e437c06681ab220503462ab934e819b5ac405bc03721be020e0cf9126809310c41709892808f034c0668fd4806f00dc89397c7034a06648e39103062613b201bc0fd06da474c01b903f07e2475c8548145084e053c02487432826071418680ed03723f5402391c680930db401b83f10092156a01bc037215254541fd8a45220501261b691d3060240fc06880491faa020c0dc91c681070fc48eb90a9028a00d41b691d3084e0c4c1d991af007a08941ea96492e2a5f14bf9845b149e58aa024c36d23a640fc1f891d72152051421381b9238e0ecc023c03d06260c748c387b904e202da01bc083220600dc7ea9515060500de1f883fd23ae0db48e984272152020c88180f9023a5f140a2803501ae06fcb08845b2c46473c024804703621f5c8e384a90626198c8d78275006e015c214916129b2476a0dfc757008f0fc48eb836d23a6109c8548145260e146404191030ec25dc407c811d2f8a00d40a781b1035e471c81f831301c24cc4bf98047037d020e1f8836d23ae42a40a2803523a6109c1fe814f020a4f3c1108fd501ae0fec180903f010606e43ab91c7260e1d34189851700ae5f121fdd5930a52256a041c36d23a6035c1f891d7028a00d421383fd060240fc04181b92c8658848e3845b23960c4c02b96492f3e5fca023d1af23ae08ac1198237230e00f48ed97f3008e0354215928a86db0db41fd43fdaafe366c88181b1035e471c81f80e1074a027a1fdc14f269d0fc61f883f78aaa47621f8d5b721523ccc1f884f903aa13f40a788f1269e038424a8adf190a04640ba43f19b36440c18180e127a90c0e0d7903e8443039c27a93c480af46bc110805722c108a602981c8819b0334a8a903e809b0134bc54057a35e086c114918700ae476a01bd0a9006e075c8d7933106060884af6886b28150b36166830487b7160c45b4379883a108c8e783cd23950db62ab91d885e71d5440642e18dca1bac29742bf8fe61e1a159c55527a901961168064851b0a340cf81a31f225454802428da19a3eb40da951520450a1609d8035008a1074b2442518d520bcc46f4245a0b205f47c841ad982e2e642cb81ad1f46062483441c9990e072400c8aba83930e74502817515fa2c249928163048a304c539418f80a249dc26d4135831e2ba41598a6b03922acc32681350c560a14128845e850b0e6c15085ea84a3072455981350c560944c23881b242651020e4c6df0c9a063c57481350c5629ac1c785f7054219ac2fd881a831f072457381350c56063c559828508be0944c23881d0e7e485c1c08a6a850b0fd453542518b7216fca758ae2831f072457386df14d60e8416781c915ce1aec09a8ad922724f2c54e877b10860e1c57187fb031e5b8c22f41c9826a2b7c56d851d04a2211440782e10d2504d656d8285051a09441468adb153a072457386df0d7619343158845108620f440787fb2426240c1cb8a3b0f322acc22f82cf0dde04d42e38ae283930a3456d8adf0dce1474753834715b216e438581c90da22b82146cae9051a0ace0018ae6851b2ba456e8ad915be1b7c2a1849f27922b842e497e284a34f2c56c405f8c86017a122ca051639085e55b82171606094456d8a6f051a0914c338aa105820de43a9845f056a) (ReplayFast.packedGroup 6 0x1dec9ce85130942168a1a9c05504de2a7454f854115364f2c4228efb15421364279800515523834553426f953a2abc0e4987f1541015602a81db953a48c4550405584f2000c55781c90a82076c54f8a9b0aaa2a8402a8ea704de2a9a12ac1c1038600dc31a868483bf1a142dc86c30c66198c01e87bb00025b54a17835d0aaa07040e181d703be097c12e8255108a0f8417f8d451fce3f343c68dbf02961faa1a7c16f2e8a112cba1434d862e0104c308080862f116cc2b80f503760c5c07a81bb2f7203d40dd8b8930ae56b219ad857066a26e44e84335b0ae2d6a18bd5d91a490c46c2b949f0ac903d607a914106220274c2b8bba86234504c2b987501ea0274188838f148d0c46c2b914130ea03d404e8a472282540c0b79745076e0eb4188872b0c1a49dc6cd8cfb0a6d0c461d683b70d321a7c29b83d708ae041445740f588b612348a0401d80ee01d407780ed1a15001e07a83112d4e01b400c83470006007438785b9072a0f1c003861b188a2cf46268a1b17bd007607a801900060e5400e40f586220024ab080f486231524b538019068e1ba400183a504e20e54a378689124d083e65a91f3083247f20e9c39503a503d62a483470dd251bc163832d0662083a038c0c50cae1a92003c34700da0f1c188861b00325a9c001826d003a413cb3380070aa2153431f844b170a1c3ca0997452a0658bc109941711e21f8a003c34700da0f1c30d8003209e504c00c831104da001cac9950304260d142e24007868e1c3c2dc904f0dd201b41e3854911d2186c13894130e860e5c00c96a70006001c07789910fc6084c5be802d068a58bc5fe85970935001e1a3806d078e186c001904f0e1e1ba42a488e904e2504c1cb80192d4e133c0388073029e1f8c07a821316fa221401683452c5e47548e890a71fa6165c00391c880e316e40e295952a8e01c41a28bfd093500761a3806d078e186c00c800327aa03241a2801c862315241a683170dd20c4218bc00912ae0cc413685d5041f0d3400485490dd20b1c107856d06cd0c4616385de841f1ba41074007828a001a181c71509dd0be607c8b98809313ec02442518d420942178c04f069d0b86402835485935d9c2e742af8dda137a144c4670511039630f80e4852f225c028427f8c52110a0fac55303e909c61df80370781098e223835284b735b414942578bba334211fc37b04fd08ee494886c837f008c280406d857601b41d581bf0032082600181d2837f5a9c374854900120ea4131406dad4e24fc1a3803707820064178403780da0724076806d05d24f54a09874304760ee401b83bb07661dc419189fb047e623412b936725aa0824b9188e3059a20d40df81891ff206cc82f425780da03b41dd823b07660ee417489fb282608fc2c28036847f56742948cc68477053c036944c84630e741cf81e084130ee492e80032d3906862ed870f09fa16d20bfc00b052e156a0bdc3d900a1048e8da91e30de6479a047c95302fd01c62c294970b2d01b60d08123011e07041dc83bb07660a7c094817b00e2117c1cf806d24ba086410497d90a862a8a10cc83f126d082655582792a5e2a9a036c12300da0ee40e9c345008d01c603681a103a601c20bfd10702fe42c20cac6990329074e036812307725c8c3a082568343023c1dd83b30c361ba469097f704764cd4a5b406d811e07041dc83bb07660b3c1b781a11a425fdc036887283430ee491a860f07660b3c1b7959d011e07041dd82b904620864c03832480e30704091812907720824031825b04e201c4023834525aa1a641dc81230766023c2aa83bb008e0d1496a86a10d3e497415c81c100c61cdc67e8317047e0c94109802503a60ee41dd875b0aaa048c1a282cd0e261d042a184590cde0682038c0710c7a095a138c16f1066095a12dc20902460ee4bec82578b0a011a10cd3cf0dda5bd2104c123011e0ee41dd83b30412086491986990d425fdc192421987660ee41dd808f024608240e081290aaa150c0b7875b1a4208ec02382cd0343290c37981a084130704094820882f7048c1dd83b3046605ec4fc4209808e254c0dfcfdf031242c20bdc123011e0eec1d986ef0dda15ec191957f00525a7a091c08f07720eec1d9879f11a607ec10486ed0af502860b28d1a811f0ee402381c1015e086415783bb0772048c050808f04e20ecc94082b5053e05ec3be81bf04ae06745614257870216ec558864d279611847ae884504b61fa20dfca67033b0e748f2417ba5020704047817b06fe0e2c67180a308c1023e25e864307da11f4243808f2c4905ee0bd86ab16e205940ce84bd0c860fb417c80e8833b525c60b94d7220905ee1c18b5e8143086415783bb07720704091827107664a0415a80af053e15540bd81bf033a095c20f82c90b7216fc05082e107062daa170d4eb179902861bf80a085931b7c3268c8105920dfc68885151a390b263558b71176203a42a0898a84af1794387417b8772011c1d98219055e0eec1dc81c1024609c49408009056a02bc14f877d0e7a0b249e18b910b72174c73e80eb103a1b8c39f8bb104ae05ea164c3b3077208649408271056a1df42aa855705b2070405783bb053e153c16482e115620b1c09a83070586238c10442e18aae0e0456b81350a1a100458342c98c9a299c53e885d10c229b4534839d0d8a47848da91e32556)) (q (ReplayFast.packedGroup 6 0x46c22f412982521b7c0368833161d04a63a0925d0dbe1bc45908acf0c9a18ac09a955b0b72024ca2f8afe80db170417b406b8392497409286f100d618f4bec805303ea1a1411e83d080d74db43a0925d024a0cbc1e1839700da01ac0fa97ad24661cc4306818f0afa04a428897da80db04941e1839724ba0cbc29e8139001a136c0364139824a14f4288832f10d204a602a86c1008e2e4c326983880d701ac57a41258076072208dd6e9164d01b655e88b1157d00ee01d833b00aa0d0c1d883b702b601b402381d324ba04a40fb811a80db011c1a1833b246a01b40e5811ba1620b9c8b5403b876e00dc0ad803b0a52179a01dc04706760d0c1cf845f00760d14023833b00aa0d0c1a3925d02525ba42f68093217a0b9c0fb917880770d8c32c803b03a50456bed848706a9044e20696cf1b2900760ad801c81bf5b0c22887150a82190cac793392596037c25684832d9e022c08683ed0d9614c489882492bc103d624085570909034617189fb00a902560288230804f00dc00e80d10252152c2aa94970e52205c1d6872701ea01440b78713012a077c05586ef0226049408a80272e3617b408d8a5319de0e740914115aff204543918292824b197c170833882270b44ac44095812a36542f697090cbe124c66586212f3220ea07ac713003a00dc10886ed055e096c34e957e81571bbca538326812b046c702401d811e594404a803701b20ec404783b7068e48a40b781d3076e497431e8833003a5e4a04ac34701ea023c1db809502de20cc0e9409581ea02ac04a83b702f648d4b438b3f008d03d6055808f30ea0edc1d880372f261d0c9a780f52b3a48d431080470226504492e872f00a21ccc299984f05e103d607a8138815702ac077808f30ea0edc01b812502b2082407ac04701ea0d120acc125076e04e616b8046824b0edc0928357008e504402d8050824b0edc05580ef0386023cc3a8037068e011c089c47f01eb497436b815881570d0c0478037038a012c499842f30ea0edc11a81592822497441981f70271025604783b72b260384b2d81c50a5205bc0c4853326ea074a047c08f2a2a0ec404a8315034d025604780e7012a0edc1d88371006e011c1498953015613fa04ac08f19fe0edc0478741292d023e1db8047076e51fc1a38343006e023c1a2925d2fb218f496a80d1003a0f4434c869f099e1a141ef82ff0a7e0a12047d36d076e023c1d8809501a206b204ac3b728fe0d1416b8347059a0ec40478095065e00dc08d85b924ba044c11888b2812b00dc18d8293068a1cc4108925d01a257044a1809505ad023e1db947f068e0d0c1d8803701c2071411a808f068a49743a08129024a5fe4126970b01ea0d8c32c803a81eb0d1401b81bb05ae17b408d8a4301a203d44db4125868a1c4c31183df05ae061404ac5ed0235023e1d880e1038a08d41db947f006e0304a4a8023012a049404798350689023e1a1862328fe0d1c047925d05ae046c17f85ed0cb6124a11ac3b7008d06260b7965b012248bc086816a82b328d40c48a1e815b016c7024093926256ac529406da4e24ebc080836e80c756dc3df4017802e0ad4031968901f1018e056806d002e0ae415d809302b221040318a010c3210fc24a891d0a6e368a049c093002e00dcbdc40ad812601b400b82b9057600dc2b0963d2f71024e15d9723015a113400b968b006e14ec5b098211b4501b600b806d006e157c2c04017806e0ad415d80172b6e0a6200bc017006e0ad4b45968901260eac5ae4093806e22a200bc037002e1efcadb8037002e02ec1d58924802f005c15a82bb0182493401280230126195c15285510fba153200bc037056a0aec02982a7046a0eac00b83a90f7e5784060847b0ffd0ea615d95b72e1a58c466f4017846a0eac01b8053054e03ec15a9689002e36544198da0846b00dc02982a701f6154c03682b507525a2cb44960f046a005c6d0838f2309005e494866310ca308c0b780170a9d0ea605d8a2f088a49321c5c06d07890d7607185292779067618b98572b820104be4835d2b82015418b817b06da15641bc8383148e121c1d6819d18c10e0ea4b96250c8a264a1bcd3c914be1814aeb436d82f60d342ad97db27925eb423a986102de231a1aec055069a000c046827886ab1eec0204353ae920fbc21a855a83bf008c01486ef0c0101e60fa853680cf037406a8fe4804336540338e0517420084704871300a218f4a2588651a0a020464e8afb06fe05941218bd70b25019e03380211c11019e6ff80510006019c6828e0707260e745d0947b1939019e02880030e82341492e80811c0e04841ce80611c01008657d802107162e82010cafb00ce3814326862909e2341401086df0032381a010c0671c0a011c57d864d0c5213c46828d9500f22604be58845073e3bec616838d11c232745d080211c06233c70040798c9a18a42788d050d8e0e3464e402180ce3814314864d15f636545d0838b027a011c682838d193a1cd4422883d1012203c90983a10032381c36f8799185a197c4708e030b7e0084abe860d00f1019e4ed89df1b2a37fc25b826f00ce00dc12a8ba116c204842678e011bfa10b40ef426f81f6158202acaa300aa07220edc5a5115d01560ed8a9d153e015413786bb10ce21ac2a08a9b2796211442188090ff60d4c5558aa109b213cc5548b572eda) (q (ReplayFast.packedGroup 6 0x104013811100a205bc035812306ee0664074807500c20c5c1f18b7701662ed2091c741066a07cc03a41118352369a074c22f00a205bc0018135013a01d4c2b89f3062e0f8c6578c7701670eac29a4075845e01440018135012a151c02980b32e46020403a80e902560e4c0fd40e98c7a0f4204ec05102de56dc188809707260962030c63306fe090c35e81e3058255143d987b10f1a1e6c13582ed013a0442013c135004e155403583790706121c0ce40278082009c117809501d201ac1cb8051075a34545b2874102f2335c030925f1a32619c63240e9845e01ac013809502ca0e5c1d6874102f203a4c338139119a2ddc0308bb481d306ec09c8b5106f607b2013c22f00a201ac124802701d22d92013c06b038208bc0b7808f04e2010409a80950246096c001822f012a03a41188d1518ca05042a3802684b708c41ce8d190c7a205a091c06b038205bc04780410246552401b8d41292e151c8f2424987260cec13842358dd22292095ce2d1a32047c095412f8c9a04bc333413583ea08bc028816f00d6615c09a8a2b0ab20db20bfc5610ab6133c48e815d02fd08be117854300d606742a1806b062e615c54a9285024108be14b85430c8a112c68f96c314ba02541a7971126fa59445b44095a4ba0e4c9e480970a86151c36a925d0c8201ac0018051045e61cc05887850382009c1d68095066d06a6288853c82174a1408581a88087010c3e4853680db014401e803700da345432093c90daa288c04b8547045e0a02036c64d00821b7c02886270b821af4a97806d1cfa0e5c197881f04e21f041c9857918ca078c5b242298a460eb4301421186760b1c37683a52ea9076e1d29231245a1bbc9e881f52e8a0b0c4ad8091017a076a085c6b505a2042c1eb420981c2596c50541f1836e069486b419f833e30120f7c1b70985073e299885e83531bbc3bf4135a93e025cae0855e80b308cc237805909a21ddc33b8475039d033627c81d481270d642a6406b812601ac02a97b700124f64584406b81260a5c035845f00821b7c09a837709ce033455c413581261d040e440cdb0c2024e035845f019a010436f809330ce015453481a90ad22ac2049c0cd14d20334569804101261704567806b08be04d4558839b28f6288c54d4135819a2b4c04980410b824ddc567409380820334569806b08be1b7c53482a10c5a0e7c5d8406b83920104049839300d60e941384093819a024c2a385431595024e0668093026a2ac41c783a30e5d04d614b857d27b1024e9e4804100aa04d4066839d012619145698acf102629a2049c0412792015409a839d05821b7c001872b0e621a841bb955d0ff607bc1d294eb0126479a0f7c0550d8217b41d296e2826b033431e98273062205c2dc922703ea2ac49e48acf14d20e7489e40cd819a04d40e482090a8607bc0f8863d09ca54d422b816b15b6041400685ac841307c456e41f7801a157a0f8c1c9026a18f406691c5096e00dc0f887270ac107c60668135039218f434f9375238a00dcbec8229001a2bea0d4c041071e01ac0bdc3a104e104d60e4817b019a04d434f937515c905ee5878135819a1a7c02086df026a07249ba80510afa05ec1ce879482f70104066800900aa04d434f86d503924dd40d482db161503360669377019a05ec36481c8831f145410b417b961203340208a23279201540bd8ab9161e1f14538417b83ea0954114800d042d03360668add0392033409a854325da2b920a3c13515c905062e0864d0d82078c7268b80819b010400181410726619c2c09857113a512c03581f50c0e18344fd827109260e5c58783f90c9a240c066885310120fa40a38061163e102c57f414795e2240453641418006160402081410e5a1cac1bb838f0a86051c0d48b0b00c20e7455c41478a8601040a38543157207d42a181410082015436f817b1642205c273845e82f718c41f28b0f1eaa205c2dc845f073626720a0c04100aa1b7c306863d02f62c8457a8a7907ca2c3c2a19375031e134c0a08abe82f7181c020805508b605ecc3f8051079e07c40fb8abd14ce17041f281e323f255248b741f7935e2c2a0f8d87f035105ee26d8216825732bc2bf8bb4808305ec0018b110082000c095854705dd04ae020829702f654fc0b78003014209e41a6811920d203e492a95c1025505eec308041800601040f881f702f62b020fbc1f102f607c4020800319c2000c18b85431a3507c600182ee8083000c02081f1041207dc177420980060c5c5bf41f78006150c5db41f183ee010600181f11622010444e82ee8083000c0f88af7008209e410487251645082600181f104122c420f8c0410c72000c051831703e2288c10885b10101084613c82c106fe090c1ab81190b261b3447c80a103ae4a9cbd2843904e60fba0f8c041062e000c0f885b1149507c61bf81f08083000c56a8d6b00820dfc1088d7b046a07c413c4235823228e2108c003041316c49e441f7800629ea0f8c393008d07361a38270810b0a4c04288a08397456c8b986f322f102160428942835b0734115857b1c4607c20c2d7d31349056e01b803c82b314742ce413986fe011a094c38528cd04960299276823702443fc850680e30cf419f804a80d70cec389812500d6046c31e83af056a0aec03888a8823701ac14f80550d824974378832f039204a432986510c9a) (ReplayFast.packedGroup 6 0x57430d82530a5d063600680710aaa063428a81d2831b05bc07c8110816f06e480d407180e2146c0b98215006e070c2aa8559002a057428883a1059e1bbc89c8325064e02dc27e803d143224d490391bf23fe00d40bdc1431e1d01c60e185550ab20574038801915b62bec22897670b1e21d2038c071075a070c167819b00e20eb400a800b006e0d5c0e185550ab205744638d9b064602dc3428a19015903be11b824e80e305ec00ac3290aaa070c1d883b7066e00ec1a58071065e146c21b800b01de4fdcace82fb002903be5108a4703fe42ac0b7810d267103b607780ec802f005c0e086750d0903b607680e1196d05363e4880a827f0424abf413d89b2308c181922d0dde024431d8141047504ee1388337078500b63108029005a5b442c382f4812b014c04a412f83e2123a094d0e903564432093c68507b61a02090c13f01c60a0c116820d2bc9030ec4780c2822f045c80c81b12081045e0dc81af22090406b6982c706760c9cadb897680af085ca1b805681d709ccb16850c80af1b9c004946f06820b1c28a8013065a015c7b040dd9572063c0e9409d8dda002438a87ca8113202440797732e6e07e414f8190801f1b7c35d800f01120e74be5408986ae03aa007c6290d7641242df86290c9a1b7c35d92a30ff65dccbb18ceb14625db410d841d01120e74264800f025e0df406e885d0b4502262df86290dbe0e745d84041808204843168101062e049c08b809d0f12606c14982ef01125b0c12e41278082040418b81210c9e18b4140839f024e346c13c85151452289c9f3410185de0484020913904f20e141cf812702020222093c2410c9e0a84316922b0d8e5af442282672f964a3c40781d903ba1b8c13b81fd0cd6172c15f820082030e8412e84792d8657649248292808304840448297073e0fd40808279070e0102080c56b15810106120864f054218b491586c72d7a21149f382670f1a4a3c407868d0dc60774134827b03fa19ac02081008243117c09081e1024e211c3b9913901d209e4620847902c60bbcb618c0b1852028c0944127aa4e090a090c64d027a090a080d64305e6172a044c08916090276123839b0ca64b92044c2850042367c04e80891a1e285c61a409d850a02741779767045203ea04ec2ef02c637442288089024202740804121811230d4299839f07424792080c2850fb614dc99c827902420e2443d811901f6211c0dd8d7c813b30d414286a700420e7c228984105de14dc0fa8dd101f61b14ac98c230932294c32d8e731c31022614280890496027401087f50c060bbc312816302ce3744a0e8279024e0e249e68119108e1dcc0c581bb034a03ec857409d874e02266878165050a0e746e88c131755019605783c4809346d481d81b321b500ae19a93a906e9002e00580e101ce03bc03b92510aaa2104b5885390055002e0aa83e7001500ae6ca913104c6064a005c2e9027601a40aa927b06920ba409d85552a0e00ac2ac852500d2055493d95c1020202241a98841013a05340058065031a1b9402482dd0f762b420a6c2b314323d8435840899082121c46480890d62590209dc2e90aaa156409d814d090e064e3dd8120829b0274174813b0aaa15640a6833f15b505362188193082210340a69515121634dc32d8898867f545424a42b38f762b4a04ec2b32d62585404e433d85b20b9400e91be866f007401d43358496031a148c2912ff1083601c820c865f10fc0af804a85571c5415585888007000c6d641d38006074a13ec00304f90c5e001841e8623000c1a240eb800603aa17fc0031b410bde0018e0885db000c2c242e780062cfa170c00313550b6e001847e803f000c00f42d18006262a166c00317090aee00187bc8573000ca0842b580063912157c00314ad0a9e0018c42854b000c5f2429780062cc2149c0031b0d0a160018e1e8503000c69d426b8006393a132c0031625097e0018b2e84bb000c71e425b8006333212cc003185509460018cba8493000c72542438006317a11ac003189908c60018c1a845f000c70e41f3800637120f3c00318b9078e0018e3a83af000c52d41a980060e520cec0030aa106660018d8482ff000c606417980062d120b8c0031781051e0018dfa8283000c36d41398b6e06940d890f2826b000c2a7412b83d6124a091c3132c2a27ea088d10d035e4142085c15d016d03a6001864d01d218a459b883d108e484c3b9810b00322b3461a8bdb183a1644481410b89e20782074c003186d031600192772d9e042c0bf982b0db61304263851f0c6902ce38b94c5018a4ea406389d1100201cc1288374813b03e44494097828e2b1204ac53d2d9e130203ac0031c2501b603680751f8209747dc407584ca09848a5406da2ba464c12f8fce80d71cecb86400380060d62030d6c102da04144b1405182a608d2020c2410f1a1fa4134402785820e741ad4003845e01ac0138003008204d404a805102de1b7c0308d1516ca01d429e8d190a2201b44cf811102e20a7c0eb81a52a2a364203ac05116ca619c00b85350102319492f8cd680c308bc020806b012a0184466923d073a486442a89031c5a369431e8017238901861ce822f00d6009c0208135012a044403a80610622027404b837f30ce2ed2030c05102de20040f387ff0e520eac1c98081025647146418061170d01d609a822f0006)))) (q (q (ReplayFast.packedGroup 6 0x9a0c7c521004d063633185aa8313198c11341878c6a009a0bfcdb5004d05ee267802682f30ac401341778cc659ea0bac61b004d00160028026806300c4013416188a6009a0a5c2c5004d05263318790828f5914013412db0be009a094c5d1004d049633197088247308c013412186c6009a08fc66329b1046633194f0822f4cac01341158bb2009a088c5d7004d03e632c802681ef195c01340e98c76009a071c6630bd9037e25b802681b71a140134041804e036c02082a704b2136411a82312672610428a817f08be31bc15281192bb239940bc4041808215d402086bb01be02046088039187a39cc0d881a52272117c5ee8b3711ee4fb206fc0410d76193426c845f0dde2cdc4228843107a211c40487fb24261dcc2328903072e180c0b1851509b2069406f93ed17b21f3c5f040df984a13cc60740418032010206dc02708be44e4074404180822d0a03cc4e100f102d60319822815b08f419740a386560a9a02dc3810bc1009e05a80db00b602b457a8515192e028c0b28389004e05d490c96c3109221ec11c40db815a020205acdcf015b02d406d83570159036e06d80b5042e02d41ce80a3182a2ea206dc0b50159032e2a080df0cd102d606d80b50146038c00c851d068e623475382d70da216e406596c30b4252cc07b827f0b3a0fe42198e69026607340b081c303420e94422883d00b620b4404924b02c620842358c56819702d400c8caf161e346408c80ca81ef1474c4686d1068e05dc75385a10b3a39a49e040e381b6294c071835701ee016c58740f78dbe028c15c9481107a211c90987730f32122c6578c3f02324b5c14e81632efe38ca071c0db05ae0f4c52986df01461b141ce85f9058217f455540db8146145458791391a320e7460a8bb480e301c41e340cb868e028c28e8cc10b3a3a9cb3281330376070c219823f0bb6058c416811e816b072405186c5177a18dca3e883d249602d46248e25247a348c14e80cb1c8d02d60518bbd0c6e072405a8d2301a300642c040cb81464b3c1ce805a8147078c11782af03ae016c1ab826b0a2a5b0c12d8199073a07cc91681db02c6079c12f82d7028e009c12381ed0b2604643d987b10376068c0de80a3251e1f843cd859d04f60bac28882df0559021e29483a7245a059c0b484511102197c91884d900d22e9c105802f0672101423b988880e300941384063804a01c202cc51d0249009602c8149006e31c401b83af075603e4119811500b21c34143806301c600940919427010e21fc15e40878a7a1602012c0f900b21c34012969e80c7008c07181532e1a021c12b851b0b01016607b803700b204541d5804700c60ebcadb80d120f901660d183a501f203dc08a831d2066018c1d58047006e40b4749805904360444adb8ff880b3032c02c80da822b0e9401b8b6301c60a6202cd67d00b1044617187a681f30eac02383a10f3e0c42031c3ab006e04444928a5901f2018a088c149075600dc08a8b5d02220e846d74115ab6e0524088c03716c503e614395e081ef0ebc01b911f07e6068c0a4903a81cf09c400883c48107349c14789a4808b039c022814f038a038407b8083022d03de2c080f7008a0c4c3a19413029e0c344c895b72cce0b341708dff04ea045207bc045029e0714070801504fa0442022c129059a1a9c356869f0e0e024c11480f70762011207bc1c901ce020c1388cff13ad039e1d683b701ce07140a780f701f233ec16640f99bfe5d9c6cb40f781ce07140a78035076e0eb405540e7875a039c07c827d01ee04b207cc0730242038407c86a7059a224a096c27d03920be40dc846c81f301cc07c8121826e03f608482e11bfd03e61d680f90352180c6ff40f9875a228a041c27d012608a410b82cd0d3e1ab4353803f044217d417640458d6a0eb41838311008d00ce01995b72a2a040c1d6808303520bf4022808f89aa441a022c0fd03623502019c0472a2a0ddc0198a5900660ddc022808f012203fc0b583bd227249c2047c09101fe0ddc1ae816a808b024407f892280670484a8a80332d6206ac7d3403381c20d4400596b1006e04840228033030203e42ab808f21f64424520803d2216052c112842704c20aa4136812c82875b7c060408f82aa0cec0474121ab6e545409096b11f2e06048634103ad62541c011810330825fe2090d5b72a2a328404880ff02d604847c78f952c1e014c0d28f9106d6138c16d4121ab6e5454650818721aa583c02980ff2d6a0c2c16d409f81c2027cabf411381c2312c060405180120cc4028946e80e300dc09c87c3115100460088071075600dc097946b027100461d580370022054c09740118b020ed4387803707560e2cc4686d1147e34ac0084071806e0eac09c8069075600dc038810b981222a2038c3ab006e04ba034c3b5075601a437784d9006e22a40488121032a08ea034c4d9075600dc29f922d08ae4b6405d4035802a002c0098ca8802b5274005c1c302f601a410a86f1031e1554038818d042e3d840058559006e00540ae803d237e42ec0a180351432042c5e186ff046e462c01f9177038e43a419e87830542079201ac0150aaa46fc00590bb028600d42ac92070a4a3c3c8ff81131c0a59541648189072105ee0c6800b0aaa156401b801502ba14bc2c7843f086e286401e9207237e42ec8ff86cf044a05ea0c7c18d006e) (q (ReplayFast.packedGroup 6 0x57cc2ce4009804e004c019800503ae5ac401d800903ea00c4353922e8013006c00980270066075c0e180051b3600dcac980cb08a2140c69b88750cb6002409280e30321002600483370ee100c600980270066075c0e0845103ea01e4311922f0d6a5e22013c65f0026006c0028451004e01dc03d807d096626a443a893328d60b0c29e80370b5e0642013c65f000a009c917804309c2074c0b582110b99009e00281f5058602f41d285a5004e366c06b402780a657cc097401380660014228851524624f440e981f502d2059c0c181410026197c44083390b1a5b6a009c1d3074207d40099593066e05cc1af82030329004e029812f002622a200dc1230062037c00280330342009c30780e9003614f4ac980ed008a00dc06d874f00425c3c1d180ea808b037c00d81c10a79006e01980270062037c00d858f02ba158200dc123000a00cc01389e9277a1c5406f8031012214cc0d080e913ce050400d82870aaa245c097401b81b605e42d4840700361a5a019c005007e00240198956807f00640e94033808a1494293804703a600cc0fa803f2d9e0bc2019c4510066016402286ff0dfa1c54293804703a622942b085330d620da40974047808a583c0198715008e073c2b04047808a07d416a922f0d6a2222022c0330b3900fe25c8623059603ba019c01903a614540028d9b000a5ac4a9683ad273500a60b7806a804705bc0024021822a04440254005804606ac0d78005201e0014022803300d6008c0d881ab2a2a008411481330206074c0508244804300cc0358045000a002c01481d300420cd46ca94a906ea0eb41b9402980d6008c0149495283a2b740b28ce6805300cc03580450043002c07b80df05750016022806b0066024c01f8029008e013401081d52b6e00dc35a86a7067604044d28325000a03a414881ac809b01ac0578515027d011e01f813c805300fc0358023036206bc0e98029208500feadb806b00770284066403380d600cc0e9803b007e56dc050403f80d600ec1d683b10066074c01b80450382008c0d581af0126403c01e90db008e54547cb8181014a085c069905e807700cc0358023036206ac022813d2a2a438c0e982d9006e56dc01e8fdf21620c6401d91b5044a0172019c06b006e01140e18023036206bc11483a10066071c0d395b70f263fc412593ff00823dbc150817d14e100ce1d0802900d5008e019808f004600cc05b9106804756dc019806b0052074c0fd806b006600a40e9802318f500a696b8112804701140fa806b076e5454adb80bb006600dc0e08029286e008c93f96d3134a040409a950f037a013408f84d680470114014800900d6024cadb80bb0386002c0118107037e5fe41b082ba8053002403583b7012656dc0198037008a070c0e082c72afe00fc06183090642027c014865f024e0a5426b8621025502ee019806b0c06074c28a9107011e06e4abf901b021202bec208208806702bc353869901761aa403583ad076200dc02281c301ce074c18386ef0066085a073c3a3028502ee049901b036a065c86340af819a01ac050800901261c1c03540a1875a07ea049cedb193e024c38b81d300d6011438a86af0d5a1a8c38b869b001607040e183b1075a1c2c18280a11eb63c9401086f30a0a07ac7b240938e2a1ab4351871700d6011410b80dd0076002c02b80930a0a0fe456e84f301763b341cc80af08bd02ee38a81b11e6e3c6c5868b110de64a52049c717042e074c357803b00160eb418395b7023901ae63880450b3a01ac05d87bf012603361d081d28127054c00480cd063e2292035c67f2a2a011404981f5100201ac02281f503ed024e0359515008a14f43c2800c80d701ac04980fd03a5024e049806b03a6011429e83a10f26006448b81da812701ac0e987cd03b61f42035c06b2a2a200489c821680d724540228053001201ac18f8138808b0114073809318c503f638b87d107424b5c3078617145e23d40d340e7808a2454073853f09c21364353970d08f2074ca12858081cf011448a80e72b6e0b4c2288d9681cf56dc225847903a6145409b82172afe01cc46b819d10010396244817a804b039c01288fc818f0064a3781d2817f039cabf8d9b01f9004eaf08153277a51ac9d481051716564cb4484fd018e62440a9946b09fa187406684f9279e48a492a80bf2452004c38f820d0282066400681490fb1031e30b862101ca031a0edc6170c420cd412580e581ca124a0ecd27130ea23f20ebc59d0b3e27a414c41cdaa5a0e9416383670f3d015e02b81d2836f287c06d4191947a06dc47f80da822f0f2c9ad40c181224ea408b80c0827b04f40c841c7a06a06c48094191a03606c4821413d835e06e48834133800e085c13986ef006e00340e181c12ae6064401380db126610cc0b0840e825b0c8c1418944815f197c0ef86ef0a0a14242008405026602bc096802f049a4e8a096c0af2dfe133405e804a8113197c04440f780c603dc09640418cc60102043c663010d009e09e8026829b05340134017802e009a076c0ed004d025604a8026824f049c01340978cc6025a062c0c5004d036606c8026835b06b40134085810a009a003c007004d06f612a8026816b02d401341a389d2009a0d0c303004d02e605c802680030004013419ba566009a0ccc289004d018e0318026832737f401341918982) (ReplayFast.packedGroup 6 0x14006823d015a53fc09080c1128a316c079400b872e001400081c12b26002ca358026801700041cb800f00c607040028011020a49fc1c6833706ca0c940d68003001a5c0c7e5800b255e084c03e80db01be103c282869f028e02d41cf80a3010100461cb800f071a0cdc00580aa801f018c13883c3027603649fb4003801e000c0008397002227540e1878e802322a438b81c1066e17a41038026801f000c0068397076e001445483b7181204ba003c009026a045a001c3970006018c1e281c10386008406d81610241000e0028001072e000cac98027000a0e5c0008003001a366c106815b170e0a840204003856e0f12000c007005a002414e852925ae000ca0e8397001e1bbc0988011002a00ac00b800103ea014c01888fc8023003c3778007049650740988019005a14a41bb829d25ae000c1cb80370016070c030970f0122026c10295a102fe0c6c32481730c52004c422880f0022127c0fa843d086a199cbed85951a610046001941d000e0064294837725ae003c377802d0496002c030809102fe18a400988470ee6056c01b839703865c3c102817302625944ad0895f01320cdc0e081bb02c60024033818b121a0aec1808417072e0c6c22d80f50faa0fb410e81b92e2a4132007c00700324b5c01692af053a000ca0e83970022009401b800b03860cdc6cd81d1004e05cc9c884b3001e038c02f82ba804b001c00180fb002f00b400492d7283a0e5c0158017022e56dc487401780123024012401180124b5c031817f0296081407280110b3a23f4078826e802307040e1965b0c46005c0c94007a5ae00b495783970a52004401780f902fe001c04d8c0902da04346ff83970dde57240ab402fa5ae14a40168011005e1bbc0548061012212746d1402f9bfe00b600c800d0b010096ad681ee801f064406d4003872e4b5c0078025006e00b4604849d000500b6a0e8009003a0b3c19386ef05ed009696b800f072e14a400a8025025e30244b9402b872e545462d8944804b0e5c96b8529001e23f400ac3b5021604b2007c00f00320034177400f802a003c00fc39f00810056378800f072e0024125941d001a00140b48167002a22a40138301003a00dca0987432ca261d46cd88f11322053c93f827124362a64b7f80a902920c3c4fc802f106a06dc0e581b90b660f24046890d044641340378a60802b003c378800d000a092c1cb8015006e596c63e80e127aa5c3c00f811b00e9007e286818903210056a8a800d000a5074125839700120094097927102a20c545ae829d00d2021c0d2970f007a24e40a4926a801f0e5c1cf800f001a08d2007c0630496066ca0e81f9053a0534074800d02e2094415a824908365f3a004c01f0012005457d40098392003401181c9001a002405c8a7116221b7c2b583a100aa48ac422883d1012484c3cc845f15ba0a7406f81a3161900260e4802b0012003c57d402b95b6003e00780570032003e00a800f0c9a29c4588801f0c5200ac02a83eb24562c2456e8397073e211401c845f01122c32015c56b001f007c00a81d301ba2c44007821100b629c200fc265002b00340e440138e221c72006c0152272003400280150a2a366cb5880092cb6070c0e0801300c60cec0158085010500560098063001a05d40e98015018a060c0fa81bd0281005600680051b36074c004965b0742009a009c00d0026007c00a80c6804f12c482181b521c5007e00f80270057074c002800d06760eb4b5889fa804f007c0e982d9001a004c00297451b360024b2d80272156595c19d86ed0646105445a96b1134a056c115804902e60894087841706661ea43f68fdf1eea06cc7cb402783a64ce43539656803f003400980051b360b3c00f93390d4e0e8489c8337064d007e89c8013000a00346cd80092cb60e8400f85571491007e0068013000a366c004965b006e0e8400a83372b3e009c45a965130ea0c8cad0895f059e0c9c36e864d0ee2070c0e082d1012e00f402482e700ce043c0c887d5031a083c2cc928b0636007c17f83dd0081009e0068013000a366c00484130321004e00680090a2a136437796c32b82074c0c182cf000a08248558013028200dc1d0800b066e12ac19296232b4206244b585950c1a0c6c29b81f502b610941808a1f14c228d406a86650082051427582a307a9004e28a803e801b004c0ac80130a2a074c002816703061bbc26c80090282003429e84ab00a65b3c93b83d7005a0a6a006c0130a2a074c01383a1000a05a4b6180b10dde04c4004802b001a010c05983a1022e0032015c51b0a3e074c00282cf0dde04c40fa83a1001a22a40158065272634a4018c1190fb1009e009851503a6060c0a0800502d25b0c05884d900120254074851f0a3605349d480270a6e07d40948141030e018c0794027802614540e98183028203a404a851b0a3e001430a804f004e093c0f4818e804f080c0c74013804e004c0048005272224e429e800713d1009e0098009000a24e49d4853d004e14a4004939100e6024449c9393298a00c2013c0090026001449c853d272201cc0489393298a009c018d503042e5d14c4881d3055603fc5e187d8804f002456d800506ca002400989390a7a4e449c994c50e2a009c299960f092227a2013c0050012004c02193a88027004c5b1401b8f7e540c10b8b49108203fc1eb4013800a))) (q (ReplayFast.packedGroup 3 0x40048007006e5944c3a801d064e0c8c37795a11a8242c48b591b505ca2d3a003c003001244e41d08001051a56b40cf912c800744e41d082cf0002000cb289875029e002400e807f2b42257c003800f001a30240ad91e5019e07d4005400fa2725684004801d029e0e840008c7d038a4d3c064800b806a056c8b591e3060242c48da91e1043e029a003d13907420b3c001814f020a002400e807f2b4261d4b288037000248d40368219299200345a9400381a2000c0068c5a800756dc00483a1253e00060688001003e000c0068001072e018c002800f071a076400583c50b3a004406d80b52e222e2c003401182be) (q (ReplayFast.packedGroup 2 0x140b785152a065d1449486e928de217c02882ab0a660244045801a8013001c00680010051001e003838d0012002e00680228013001c1c683b7075a1d0c002816f2e8a145405f832324fa009c376965b2b26040c14584110fea0614286864302ee03a2003c0010351000e0e98001800a000c89c83a1059e) (ReplayFast.packedGroup 1 0x644e40118003000a00040fd815506760274adb80070dd20732003c581000644e4005400580020cec03840018012001c2c0800103a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36954 : (runProg 6 (evenMask 217) (s36954,get4 s36954 0) p36954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h63 h64 h78 h79 h86 h91 h96 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u63 (R u47 (R u15 Z2411 15) 47) 63)
  have u45 := (R u63 (R u47 (R u15 Z2417 15) 47) 63)
  have u43 := (R u63 (R u47 (R u15 Z2420 15) 47) 63)
  have u39 := (R u63 (R u47 (R u15 Z2421 15) 47) 63)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s36954 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,Z6906,(R u1 Z4 1)⟩,⟨(R Z941 u27 27),(R (R Z4622 u45 45) u48 48),(R (R Z7832 u64 64) u128 128),(R Z941 u27 27)⟩,⟨Z1796,(R Z5249 u43 43),Z1796,Z1796⟩,⟨(R u53 Z2729 53),(R (R Z5790 u43 43) u45 45),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z175,(R (R Z4012 u78 78) u106 106),Z7085,Z175⟩,⟨Z1160,(R Z4770 u78 78),Z1160,Z1160⟩,⟨Z1973,(R (R Z5363 u39 39) u106 106),Z1973,Z1973⟩,⟨(R Z2909 u128 128),Z6022,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4242,(R Z7358 u46 46),(R u65 Z421 65)⟩,⟨Z1334,(R (R Z4871 u43 43) u78 78),Z1334,Z1334⟩,⟨Z2230,(R Z5548 u106 106),Z2230,Z2230⟩,⟨Z3093,(R (R Z6398 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z660,Z4496,Z7586,Z660⟩,⟨Z1509,(R Z5136 u86 86),Z1509,Z1509⟩,⟨Z2597,Z5700,Z2597,Z2597⟩,⟨Z3495,Z6738,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,Z6936,(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R Z4654 u48 48),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),(R (R Z5270 u48 48) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),(R (R Z5817 u45 45) u48 48),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z244,(R Z4037 u78 78),Z7128,Z244⟩,⟨Z1186,(R (R Z4790 u43 43) u78 78),Z1186,Z1186⟩,⟨Z2046,(R Z5384 u43 43),Z2046,Z2046⟩,⟨(R u121 Z2934 121),Z6140,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4285 u48 48),Z7444,(R Z487 u78 78)⟩,⟨(R u91 Z1387 91),(R Z4890 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,(R Z5567 u48 48),Z2276,Z2276⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z6526,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4530 u39 39),(R (R Z7672 u64 64) u128 128),(R u15 Z713 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R (R Z5157 u43 43) u45 45) u86 86),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2635,(R (R Z5723 u39 39) u43 43),Z2635,Z2635⟩,⟨Z3570,Z6770,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,(R Z7005 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),Z4685,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,(R Z5289 u45 45),Z1871,Z1871⟩,⟨(R u117 Z2784 117),(R Z5839 u48 48),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4158 u45 45) u86 86),Z7178,(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),(R Z4823 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2071,Z5405,Z2071,Z2071⟩,⟨(R u57 Z2950 57),Z6234,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4374,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R u91 Z1424 91),(R Z5068 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2376,(R (R Z5656 u39 39) u48 48),Z2376,Z2376⟩,⟨Z3333,(R (R Z6626 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4561 u48 48) u106 106),Z7733,(R u96 Z803 96)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5176 u48 48) u86 86),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2677,(R Z5745 u39 39),Z2677,Z2677⟩,⟨Z3641,Z6820,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z3979 u78 78) u86 86),Z7053,(R u68 Z159 68)⟩,⟨Z1090,Z4722,Z1090,Z1090⟩,⟨Z1931,Z5328,Z1931,Z1931⟩,⟨(R Z2857 u127 127),Z5866,(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨(R u68 Z365 68),Z4206,(R Z7261 u46 46),(R u68 Z365 68)⟩,⟨Z1299,(R (R Z4853 u39 39) u78 78),Z1299,Z1299⟩,⟨(R u121 Z2128 121),Z5529,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3001 57),Z6306,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z595,Z4410,(R (R Z7530 u64 64) u128 128),Z595⟩,⟨(R Z1473 u61 61),(R (R Z5105 u86 86) u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z5675 u43 43),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3415,(R (R (R Z6700 u46 46) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z879,(R (R Z4592 u43 43) u45 45),(R (R Z7786 u64 64) u128 128),Z879⟩,⟨Z1724,Z5203,Z1724,Z1724⟩,⟨Z2704,(R (R Z5768 u48 48) u106 106),Z2704,Z2704⟩,⟨Z3710,(R Z6859 u46 46),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3789,Z6910,(R u1 Z10 1)⟩,⟨(R u91 Z952 91),(R Z4628 u45 45),(R (R Z7842 u64 64) u128 128),(R u91 Z952 91)⟩,⟨Z1805,Z5253,Z1805,Z1805⟩,⟨(R u117 Z2738 117),(R (R Z5794 u43 43) u45 45),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4017 u45 45) u78 78),Z7089,(R u65 Z202 65)⟩,⟨Z1165,(R (R Z4775 u43 43) u78 78),Z1165,Z1165⟩,⟨Z2004,(R Z5369 u39 39),Z2004,Z2004⟩,⟨(R u57 Z2917 57),Z6074,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4257,(R (R Z7387 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1338,(R (R (R Z4876 u45 45) u48 48) u78 78),Z1338,Z1338⟩,⟨(R Z2238 u111 111),(R Z5553 u43 43),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3100 u128 128),Z6422,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z669,Z4502,(R (R Z7604 u64 64) u128 128),Z669⟩,⟨Z1519,(R (R (R Z5141 u39 39) u48 48) u86 86),Z1519,Z1519⟩,⟨Z2602,(R (R (R Z5708 u39 39) u43 43) u106 106),Z2602,Z2602⟩,⟨Z3527,Z6746,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,Z6941,(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z4660 u48 48),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),(R Z5274 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2755 53),(R (R Z5821 u45 45) u48 48),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z254,(R Z4122 u86 86),(R (R Z7136 u64 64) u128 128),Z254⟩,⟨(R Z1203 u32 32),(R Z4794 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2055 u39 39) u48 48),(R (R Z5390 u45 45) u48 48),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u121 Z2938 121),(R Z6154 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4290,Z7453,(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1391 91),(R Z4895 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2289 u106 106),Z5572,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3204,Z6546,Z3204,Z3204⟩⟩,⟨⟨(R u15 Z717 15),(R Z4540 u39 39),(R (R Z7687 u64 64) u128 128),(R u15 Z717 15)⟩,⟨(R u96 Z1633 96),(R (R Z5161 u43 43) u86 86),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2647,(R (R Z5728 u39 39) u45 45),Z2647,Z2647⟩,⟨Z3585,Z6781,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3879,(R (R Z7015 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),Z4697,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R Z5294 u48 48),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,(R Z5844 u48 48),Z2806,Z2806⟩⟩,⟨⟨Z334,(R Z4165 u86 86),Z7191,Z334⟩,⟨(R u121 Z1268 121),(R (R Z4840 u43 43) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2077,Z5410,Z2077,Z2077⟩,⟨(R u57 Z2954 57),Z6254,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4386 u43 43),Z7502,(R u4 Z564 4)⟩,⟨(R u91 Z1429 91),(R Z5076 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2395 u106 106),(R Z5661 u39 39),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3351,Z6646,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z819 1),(R Z4566 u106 106),(R Z7744 u46 46),(R u1 Z819 1)⟩,⟨Z1659,(R Z5183 u86 86),Z1659,Z1659⟩,⟨Z2681,(R (R (R Z5753 u43 43) u45 45) u106 106),Z2681,Z2681⟩,⟨Z3647,Z6829,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3986 u78 78),(R Z7064 u46 46),(R u68 Z163 68)⟩,⟨Z1100,(R (R Z4756 u78 78) u86 86),Z1100,Z1100⟩,⟨(R Z1949 u46 46),Z5334,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2881 u64 64),Z5962,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4214 u106 106),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1310,(R (R Z4857 u39 39) u78 78),Z1310,Z1310⟩,⟨Z2150,(R (R Z5535 u39 39) u48 48),Z2150,Z2150⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6326,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z645,(R Z4472 u39 39),Z7537,Z645⟩,⟨Z1485,(R Z5109 u86 86),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5681 u45 45),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,Z6716,Z3422,Z3422⟩⟩,⟨⟨Z894,(R Z4602 u43 43),(R (R Z7802 u64 64) u128 128),Z894⟩,⟨Z1735,(R Z5224 u39 39),Z1735,Z1735⟩,⟨Z2709,(R (R Z5772 u48 48) u106 106),Z2709,Z2709⟩,⟨Z3726,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,Z6917,(R u1 Z18 1)⟩,⟨(R u91 Z961 91),(R Z4637 u45 45),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1815,(R (R Z5260 u39 39) u45 45),Z1815,Z1815⟩,⟨(R u117 Z2742 117),(R (R Z5799 u43 43) u48 48),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4025 u78 78),Z7097,(R u65 Z212 65)⟩,⟨Z1174,(R Z4779 u78 78),Z1174,Z1174⟩,⟨Z2013,(R (R Z5374 u45 45) u106 106),Z2013,Z2013⟩,⟨(R u57 Z2922 57),(R (R Z6098 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z440,(R Z4270 u39 39),Z7400,Z440⟩,⟨(R u91 Z1372 91),(R (R Z4880 u45 45) u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2242,(R Z5557 u43 43),Z2242,Z2242⟩,⟨(R Z3104 u128 128),Z6453,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4514 u39 39) u106 106),(R (R Z7642 u64 64) u128 128),(R Z678 u46 46)⟩,⟨Z1533,(R (R Z5146 u39 39) u86 86),Z1533,Z1533⟩,⟨Z2607,(R (R Z5713 u39 39) u106 106),Z2607,Z2607⟩,⟨Z3536,Z6755,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3859,(R (R Z6958 u64 64) u128 128),Z35⟩,⟨(R u68 Z1006 68),(R Z4666 u48 48),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),(R Z5279 u43 43),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),(R Z5826 u45 45),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4134 u86 86),(R (R Z7144 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨Z1215,(R Z4814 u78 78),Z1215,Z1215⟩,⟨Z2060,(R Z5394 u45 45),Z2060,Z2060⟩,⟨(R u121 Z2942 121),Z6178,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z523,Z4297,Z7462,Z523⟩,⟨Z1410,(R Z4901 u78 78),Z1410,Z1410⟩,⟨(R Z2294 u106 106),Z5577,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3208 u128 128),(R (R Z6566 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z4544 u39 39),Z7699,(R u47 (R u15 Z721 15) 47)⟩,⟨(R u96 Z1638 96),(R (R Z5166 u45 45) u86 86),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2660,(R (R Z5733 u39 39) u48 48),Z2660,Z2660⟩,⟨Z3593,Z6787,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3883,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),Z4702,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1911 117),Z5299,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z5850 u48 48),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4170 u86 86),Z7196,(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4844 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2082,(R Z5521 u39 39),Z2082,Z2082⟩,⟨(R u121 Z2974 121),Z6270,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4394 u48 48),(R (R Z7511 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1436,(R (R Z5080 u45 45) u86 86),Z1436,Z1436⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5666 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3357,Z6666,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z845 65),(R Z4577 u106 106),(R Z7755 u46 46),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5188 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2694,(R (R Z5758 u43 43) u106 106),Z2694,Z2694⟩,⟨Z3675,Z6840,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3994 u78 78),Z7071,(R u68 Z167 68)⟩,⟨Z1135,(R (R (R Z4760 u45 45) u78 78) u86 86),Z1135,Z1135⟩,⟨Z1955,(R Z5352 u39 39),Z1955,Z1955⟩,⟨Z2895,Z5978,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z379 68),(R Z4222 u45 45),(R Z7303 u46 46),(R u68 Z379 68)⟩,⟨Z1319,(R (R Z4862 u78 78) u106 106),Z1319,Z1319⟩,⟨(R Z2159 u46 46),(R Z5539 u39 39),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3052,(R (R Z6348 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4481 u45 45),(R (R Z7556 u64 64) u128 128),(R (R Z649 u78 78) u79 79)⟩,⟨Z1497,(R Z5113 u86 86),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5689 u48 48),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3451,Z6725,Z3451,Z3451⟩⟩,⟨⟨(R Z913 u86 86),(R Z4608 u43 43),Z7810,(R Z913 u86 86)⟩,⟨Z1761,(R Z5228 u48 48),Z1761,Z1761⟩,⟨Z2715,(R Z5777 u106 106),Z2715,Z2715⟩,⟨Z3732,Z6892,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z6928 u46 46),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z4642 u45 45),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),(R Z5265 u39 39),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),(R Z5808 u43 43),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4030 u78 78),Z7118,(R u65 Z219 65)⟩,⟨Z1179,(R Z4785 u78 78),Z1179,Z1179⟩,⟨(R Z2027 u111 111),(R Z5379 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2930 121),Z6114,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z459,(R Z4278 u43 43),Z7428,Z459⟩,⟨(R u91 Z1379 91),(R (R Z4885 u48 48) u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2267 u43 43) u48 48),(R Z5562 u45 45),(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨Z3158,Z6494,Z3158,Z3158⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R (R Z4522 u39 39) u45 45),Z7650,(R u47 (R u15 Z709 15) 47)⟩,⟨(R u15 Z1567 15),(R (R Z5151 u86 86) u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2611,(R (R Z5719 u39 39) u43 43),Z2611,Z2611⟩,⟨Z3563,Z6764,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3866,Z6990,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z4678,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),(R (R Z5285 u45 45) u48 48),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2763 53),(R Z5832 u45 45),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z310,(R (R Z4147 u39 39) u86 86),(R (R Z7166 u64 64) u128 128),Z310⟩,⟨(R u96 Z1226 96),(R (R Z4818 u45 45) u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2065,(R Z5400 u48 48),Z2065,Z2065⟩,⟨Z2946,(R Z6218 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z546,Z4303,Z7472,Z546⟩,⟨(R Z1420 u32 32),(R (R Z5064 u43 43) u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2344 u111 111),Z5582,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6594,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R (R Z4554 u43 43) u106 106),(R (R Z7722 u64 64) u128 128),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u96 Z1646 96),(R (R Z5170 u45 45) u86 86),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2666,(R Z5739 u39 39),Z2666,Z2666⟩,⟨Z3613,Z6797,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z3938 u43 43),Z7044,(R u4 Z151 4)⟩,⟨Z1082,Z4714,Z1082,Z1082⟩,⟨Z1919,Z5304,Z1919,Z1919⟩,⟨(R u117 Z2836 117),Z5858,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4182 u86 86),(R (R Z7237 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1288,(R (R (R Z4849 u39 39) u78 78) u106 106),Z1288,Z1288⟩,⟨(R u121 Z2121 121),(R Z5525 u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2981 121),(R (R Z6290 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4402,Z7520,(R u68 Z587 68)⟩,⟨(R Z1469 u61 61),(R Z5085 u86 86),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2498,(R Z5670 u106 106),Z2498,Z2498⟩,⟨Z3376,(R (R Z6686 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z869,(R Z4582 u106 106),(R (R (R Z7765 u46 46) u64 64) u128 128),Z869⟩,⟨Z1706,(R Z5197 u39 39),Z1706,Z1706⟩,⟨Z2699,(R (R Z5763 u45 45) u106 106),Z2699,Z2699⟩,⟨Z3692,Z6850,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4006 u39 39) u78 78),Z7076,(R u68 Z171 68)⟩,⟨Z1152,(R (R Z4764 u78 78) u86 86),Z1152,Z1152⟩,⟨Z1965,(R Z5356 u48 48),Z1965,Z1965⟩,⟨Z2904,Z6002,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z392 1),Z4233,Z7343,(R u1 Z392 1)⟩,⟨Z1327,(R (R Z4866 u78 78) u106 106),Z1327,Z1327⟩,⟨Z2219,(R (R Z5544 u48 48) u106 106),Z2219,Z2219⟩,⟨(R Z3075 u64 64),Z6366,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z654,Z4489,(R (R Z7566 u64 64) u128 128),Z654⟩,⟨Z1505,(R (R Z5131 u48 48) u86 86),Z1505,Z1505⟩,⟨Z2582,Z5694,Z2582,Z2582⟩,⟨Z3486,Z6733,Z3486,Z3486⟩⟩,⟨⟨Z917,(R Z4613 u43 43),(R (R Z7817 u64 64) u128 128),Z917⟩,⟨Z1765,Z5232,Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R Z5783 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3776,(R (R Z6900 u64 64) u128 128),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,Z6907,(R u1 Z6 1)⟩,⟨(R u91 Z945 91),(R (R Z4624 u45 45) u48 48),Z7835,(R u91 Z945 91)⟩,⟨Z1799,(R Z5250 u45 45),Z1799,Z1799⟩,⟨(R u53 Z2735 53),(R (R Z5791 u43 43) u45 45),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4014 u43 43) u78 78),Z7086,(R u1 Z176 1)⟩,⟨Z1161,(R Z4772 u78 78),Z1161,Z1161⟩,⟨Z1974,(R (R Z5365 u39 39) u45 45),Z1974,Z1974⟩,⟨(R Z2910 u128 128),(R (R Z6026 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4243,(R (R Z7361 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1335,(R (R Z4872 u43 43) u78 78),Z1335,Z1335⟩,⟨Z2235,(R Z5549 u106 106),Z2235,Z2235⟩,⟨Z3094,(R (R Z6400 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z663,Z4497,(R (R Z7587 u64 64) u128 128),Z663⟩,⟨Z1510,(R (R (R Z5138 u39 39) u86 86) u106 106),Z1510,Z1510⟩,⟨Z2599,Z5702,Z2599,Z2599⟩,⟨Z3503,Z6739,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,Z6937,(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z4657 u48 48),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),(R Z5271 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),(R (R Z5818 u45 45) u48 48),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z248,(R Z4038 u78 78),Z7129,Z248⟩,⟨Z1189,(R (R Z4791 u45 45) u78 78),Z1189,Z1189⟩,⟨(R (R Z2051 u39 39) u48 48),(R Z5386 u43 43),(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u121 Z2935 121),Z6142,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4286 u48 48),Z7445,(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1388 91),(R Z4891 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2278,(R Z5568 u48 48),Z2278,Z2278⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z6530 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4534 u39 39),(R (R Z7677 u64 64) u128 128),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u96 Z1581 96),(R (R (R Z5158 u43 43) u48 48) u86 86),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2639,(R (R (R Z5725 u39 39) u45 45) u48 48),Z2639,Z2639⟩,⟨Z3581,(R Z6775 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3876,(R (R Z7008 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),Z4686,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1877 53),(R Z5290 u45 45),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2785 117),(R Z5840 u48 48),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4160 u45 45) u86 86),Z7179,(R Z329 u79 79)⟩,⟨(R u57 Z1244 57),(R Z4824 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2072,Z5406,Z2072,Z2072⟩,⟨(R u57 Z2951 57),Z6238,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4378 u39 39),(R (R Z7488 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5070 u86 86),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2377,(R Z5658 u39 39),Z2377,Z2377⟩,⟨Z3335,(R (R Z6628 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4562 u48 48) u106 106),(R Z7737 u46 46),(R u96 Z804 96)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5178 u86 86),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2678,(R Z5747 u39 39),Z2678,Z2678⟩,⟨Z3642,Z6823,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3982 u78 78),Z7057,(R u68 Z160 68)⟩,⟨Z1092,(R (R Z4751 u78 78) u86 86),Z1092,Z1092⟩,⟨Z1937,(R Z5330 u106 106),Z1937,Z1937⟩,⟨Z2859,Z5869,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z366 68),(R Z4210 u39 39),(R (R Z7264 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1300,(R (R Z4854 u39 39) u78 78),Z1300,Z1300⟩,⟨Z2138,Z5530,Z2138,Z2138⟩,⟨(R u63 (R u57 Z3010 57) 63),Z6310,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨Z599,Z4414,Z7531,Z599⟩,⟨Z1476,(R (R Z5106 u43 43) u86 86),Z1476,Z1476⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z5676 u43 43),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3417,(R (R Z6710 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z882,(R (R Z4594 u43 43) u48 48),(R (R Z7790 u64 64) u128 128),Z882⟩,⟨Z1726,Z5205,Z1726,Z1726⟩,⟨Z2705,(R (R Z5769 u48 48) u106 106),Z2705,Z2705⟩,⟨Z3712,(R (R Z6862 u64 64) u128 128),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3793,Z6912,(R u1 Z11 1)⟩,⟨(R u91 Z954 91),(R Z4629 u45 45),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u91 Z954 91)⟩,⟨Z1808,Z5255,Z1808,Z1808⟩,⟨(R u117 Z2739 117),(R (R Z5796 u43 43) u48 48),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4020 u45 45) u78 78),(R Z7091 u46 46),(R u65 Z206 65)⟩,⟨Z1167,(R (R Z4776 u45 45) u78 78),Z1167,Z1167⟩,⟨Z2007,(R Z5370 u39 39),Z2007,Z2007⟩,⟨(R u57 Z2918 57),Z6078,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4258,(R (R Z7391 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1339,(R (R Z4877 u45 45) u78 78),Z1339,Z1339⟩,⟨Z2239,(R Z5554 u43 43),Z2239,Z2239⟩,⟨(R Z3101 u128 128),Z6442,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z675 u46 46),Z4505,(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z675 u46 46)⟩,⟨Z1520,(R (R Z5142 u39 39) u86 86),Z1520,Z1520⟩,⟨Z2603,(R (R (R Z5709 u39 39) u45 45) u106 106),Z2603,Z2603⟩,⟨Z3530,(R (R Z6747 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R Z6942 u46 46),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R Z4662 u48 48),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),(R Z5275 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2756 53),(R Z5823 u45 45),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z258,(R Z4125 u86 86),Z7137,Z258⟩,⟨(R Z1207 u32 32),(R Z4795 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2056 u48 48),(R Z5391 u45 45),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2939 121),Z6162,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z493,Z4291,(R Z7457 u46 46),Z493⟩,⟨(R u91 Z1392 91),(R Z4896 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2290 u106 106),Z5573,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3205 u128 128),(R Z6554 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z4541 u39 39),Z7688,(R u47 (R u15 Z718 15) 47)⟩,⟨(R u96 Z1634 96),(R (R Z5162 u43 43) u86 86),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2648,(R (R Z5729 u39 39) u45 45),Z2648,Z2648⟩,⟨Z3586,Z6783,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3880,(R (R Z7021 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),Z4698,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),(R Z5295 u48 48),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2807 53),(R Z5845 u48 48),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4166 u86 86),Z7192,(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R (R Z4841 u45 45) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,Z5412,Z2079,Z2079⟩,⟨(R u57 Z2955 57),Z6258,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4389 u45 45),Z7503,(R u4 Z566 4)⟩,⟨(R u96 Z1431 96),(R (R Z5077 u39 39) u86 86),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z5663 u43 43) u106 106),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3352,(R (R Z6650 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z833,(R Z4569 u106 106),(R (R Z7747 u64 64) u128 128),Z833⟩,⟨(R u1 Z1663 1),(R Z5184 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2690,(R (R (R Z5754 u43 43) u48 48) u106 106),Z2690,Z2690⟩,⟨Z3649,Z6830,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3987 u78 78),Z7066,(R u68 Z164 68)⟩,⟨Z1101,(R (R (R Z4757 u39 39) u78 78) u86 86),Z1101,Z1101⟩,⟨(R Z1950 u46 46),Z5336,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2883 u64 64),Z5966,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4218 u43 43),(R (R Z7292 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1311,(R (R (R Z4859 u43 43) u78 78) u106 106),Z1311,Z1311⟩,⟨Z2151,(R Z5536 u39 39),Z2151,Z2151⟩,⟨(R u121 Z3039 121),Z6330,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4474 u106 106),(R (R Z7538 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨Z1487,(R Z5110 u86 86),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5684 u45 45),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,Z6719,Z3424,Z3424⟩⟩,⟨⟨Z899,(R Z4604 u43 43),Z7803,Z899⟩,⟨Z1744,(R Z5225 u106 106),Z1744,Z1744⟩,⟨Z2710,(R Z5774 u106 106),Z2710,Z2710⟩,⟨Z3727,(R (R Z6883 u64 64) u128 128),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,Z6920,(R u65 Z20 65)⟩,⟨Z966,(R Z4638 u45 45),Z966,Z966⟩,⟨Z1816,(R (R Z5261 u39 39) u48 48),Z1816,Z1816⟩,⟨(R u117 Z2743 117),(R (R Z5800 u43 43) u48 48),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4026 u78 78),Z7108,(R u65 Z213 65)⟩,⟨Z1176,(R Z4780 u78 78),Z1176,Z1176⟩,⟨(R Z2024 u111 111),(R (R Z5375 u48 48) u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2927 57),(R (R Z6100 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z447,(R Z4273 u106 106),Z7401,Z447⟩,⟨(R u91 Z1373 91),(R (R Z4881 u45 45) u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2256,(R (R Z5559 u45 45) u48 48),Z2256,Z2256⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6486,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4517 u39 39) u43 43),Z7643,(R u15 Z706 15)⟩,⟨(R u96 Z1539 96),(R (R (R Z5148 u43 43) u86 86) u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2608,(R (R Z5715 u39 39) u106 106),Z2608,Z2608⟩,⟨Z3539,Z6758,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3860,(R (R Z6970 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4668 u48 48),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),(R Z5281 u43 43),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),(R Z5828 u45 45),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4142 u86 86),(R Z7148 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 Z1216 96),(R (R Z4815 u39 39) u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2061,(R Z5397 u48 48),Z2061,Z2061⟩,⟨(R u121 Z2943 121),Z6182,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4298,Z7466,(R u91 Z529 91)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5059 u86 86),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2328,Z5578,Z2328,Z2328⟩,⟨Z3209,(R (R Z6568 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z722 15),(R Z4546 u39 39),(R Z7701 u46 46),(R u15 Z722 15)⟩,⟨(R u96 Z1640 96),(R (R Z5167 u45 45) u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2661,(R (R Z5734 u39 39) u48 48),Z2661,Z2661⟩,⟨Z3594,(R Z6789 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3884,(R (R Z7036 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R Z1070 u86 86),Z4710,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1913 117),Z5300,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u63 (R u53 Z2821 53) 63),Z5853,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4174 u86 86),Z7197,(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4845 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2083,(R Z5522 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2976 121),Z6274,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4397,Z7513,(R u68 Z581 68)⟩,⟨(R u96 Z1438 96),(R (R Z5081 u48 48) u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2491,(R Z5667 u106 106),Z2491,Z2491⟩,⟨Z3359,(R (R Z6670 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z849 65),(R Z4578 u106 106),(R (R Z7758 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z5190 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2695,(R (R Z5759 u43 43) u106 106),Z2695,Z2695⟩,⟨Z3677,(R Z6844 u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3996 u78 78),Z7072,(R u68 Z168 68)⟩,⟨Z1137,(R (R (R Z4761 u48 48) u78 78) u86 86),Z1137,Z1137⟩,⟨Z1961,(R Z5353 u106 106),Z1961,Z1961⟩,⟨Z2897,Z5986,Z2897,Z2897⟩⟩,⟨⟨Z384,(R Z4224 u45 45),(R (R Z7306 u64 64) u128 128),Z384⟩,⟨Z1320,(R (R Z4863 u78 78) u106 106),Z1320,Z1320⟩,⟨(R Z2161 u46 46),(R Z5540 u39 39),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3072,Z6350,Z3072,Z3072⟩⟩,⟨⟨(R Z650 u78 78),(R Z4482 u45 45),(R (R Z7560 u64 64) u128 128),(R Z650 u78 78)⟩,⟨Z1498,(R (R Z5128 u86 86) u106 106),Z1498,Z1498⟩,⟨Z2560,(R Z5690 u48 48),Z2560,Z2560⟩,⟨Z3456,(R Z6727 u46 46),Z3456,Z3456⟩⟩,⟨⟨Z914,(R Z4609 u43 43),(R (R Z7811 u64 64) u128 128),Z914⟩,⟨(R Z1762 u106 106),Z5229,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2716,(R Z5779 u106 106),Z2716,Z2716⟩,⟨Z3756,Z6893,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R (R Z6931 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z4650 u48 48),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),(R Z5266 u39 39),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),(R Z5811 u43 43),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z225,(R Z4031 u78 78),Z7119,Z225⟩,⟨Z1180,(R Z4787 u78 78),Z1180,Z1180⟩,⟨(R Z2028 u111 111),(R Z5380 u106 106),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2931 121),Z6126,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z461,(R Z4281 u45 45),(R (R Z7433 u64 64) u128 128),Z461⟩,⟨(R u91 Z1381 91),(R (R Z4886 u48 48) u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2273,(R Z5563 u45 45),Z2273,Z2273⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6500,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4524 u39 39) u45 45),(R (R Z7651 u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R u63 Z1568 63),(R (R Z5153 u86 86) u106 106),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2613,(R (R Z5720 u39 39) u43 43),Z2613,Z2613⟩,⟨Z3566,Z6766,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3868,(R (R Z6991 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z4681,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1862 68),(R Z5286 u45 45),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2780 117),(R Z5833 u45 45),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z311,(R (R Z4150 u86 86) u106 106),(R (R (R Z7169 u46 46) u64 64) u128 128),Z311⟩,⟨(R u96 Z1228 96),(R (R Z4819 u48 48) u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2066,(R Z5401 u48 48),Z2066,Z2066⟩,⟨(R u57 Z2947 57),Z6226,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4304,(R (R Z7473 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5065 u45 45) u86 86),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2345 u111 111),Z5584,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3317,(R (R Z6600 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z758,(R (R Z4556 u43 43) u106 106),(R (R Z7726 u64 64) u128 128),Z758⟩,⟨(R u96 Z1649 96),(R (R Z5172 u48 48) u86 86),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2667,(R Z5741 u39 39),Z2667,Z2667⟩,⟨Z3620,Z6801,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3959,Z7047,(R u4 Z154 4)⟩,⟨Z1084,Z4715,Z1084,Z1084⟩,⟨Z1924,Z5307,Z1924,Z1924⟩,⟨(R u117 Z2844 117),Z5860,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4184 u86 86),(R (R Z7247 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1290,(R (R (R Z4850 u39 39) u43 43) u78 78),Z1290,Z1290⟩,⟨(R u121 Z2123 121),Z5526,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2998 u106 106),(R (R Z6292 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u68 Z589 68),Z4404,(R (R Z7521 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R Z1470 u61 61),(R Z5086 u86 86),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z5672 u43 43) u45 45),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3382,(R (R Z6688 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z873,(R (R Z4589 u43 43) u45 45),(R (R Z7768 u64 64) u128 128),Z873⟩,⟨Z1712,(R Z5199 u43 43),Z1712,Z1712⟩,⟨Z2700,(R (R Z5764 u45 45) u106 106),Z2700,Z2700⟩,⟨Z3694,Z6851,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4007 u39 39) u78 78),(R Z7078 u46 46),(R u68 Z172 68)⟩,⟨Z1153,(R (R Z4765 u78 78) u86 86),Z1153,Z1153⟩,⟨Z1968,Z5357,Z1968,Z1968⟩,⟨(R Z2906 u128 128),Z6006,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z396 1),Z4234,(R (R Z7352 u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1328,(R (R (R Z4868 u43 43) u45 45) u78 78),Z1328,Z1328⟩,⟨Z2223,(R Z5545 u106 106),Z2223,Z2223⟩,⟨Z3076,Z6372,Z3076,Z3076⟩⟩,⟨⟨Z655,Z4490,Z7567,Z655⟩,⟨Z1506,(R Z5132 u86 86),Z1506,Z1506⟩,⟨Z2583,Z5695,Z2583,Z2583⟩,⟨Z3489,Z6734,Z3489,Z3489⟩⟩,⟨⟨Z930,(R Z4614 u43 43),(R (R Z7822 u64 64) u128 128),Z930⟩,⟨(R (R Z1787 u39 39) u43 43),Z5233,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u53 Z2724 53),(R Z5784 u106 106),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3778,Z6901,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,Z6908,(R u1 Z7 1)⟩,⟨(R u91 Z948 91),(R Z4625 u45 45),(R (R Z7836 u64 64) u128 128),(R u91 Z948 91)⟩,⟨Z1802,(R Z5251 u48 48),Z1802,Z1802⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z5792 u43 43) u45 45),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4015 u43 43) u78 78),Z7087,(R u1 Z180 1)⟩,⟨Z1162,(R (R Z4773 u39 39) u78 78),Z1162,Z1162⟩,⟨Z1975,(R (R Z5366 u39 39) u48 48),Z1975,Z1975⟩,⟨(R Z2911 u128 128),(R (R Z6028 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4246,(R Z7366 u46 46),(R u65 Z424 65)⟩,⟨Z1336,(R (R Z4873 u43 43) u78 78),Z1336,Z1336⟩,⟨(R Z2236 u111 111),(R (R Z5551 u43 43) u45 45),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3098,Z6402,Z3098,Z3098⟩⟩,⟨⟨Z664,Z4498,(R Z7593 u46 46),Z664⟩,⟨Z1517,(R (R (R Z5139 u39 39) u43 43) u86 86),Z1517,Z1517⟩,⟨Z2600,Z5703,Z2600,Z2600⟩,⟨Z3505,Z6740,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,Z6938,(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R Z4658 u48 48),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),(R Z5272 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2753,(R (R Z5819 u45 45) u48 48),Z2753,Z2753⟩⟩,⟨⟨Z249,(R Z4039 u78 78),Z7131,Z249⟩,⟨Z1192,(R (R Z4792 u48 48) u78 78),Z1192,Z1192⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z5387 u43 43),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u121 Z2936 121),Z6146,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4288 u48 48),(R Z7449 u46 46),(R Z490 u106 106)⟩,⟨(R u91 Z1389 91),(R Z4892 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2285,(R Z5569 u48 48),Z2285,Z2285⟩,⟨Z3202,(R (R Z6532 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z4535 u39 39),(R (R Z7681 u64 64) u128 128),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5159 u43 43) u86 86),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2645,(R (R Z5726 u39 39) u45 45),Z2645,Z2645⟩,⟨Z3582,Z6777,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3877,Z7009,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1036 53),Z4688,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1881 53),(R Z5292 u48 48),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2787 117),(R Z5841 u48 48),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4161 u48 48) u86 86),(R Z7184 u46 46),(R Z332 u79 79)⟩,⟨(R u57 Z1245 57),(R (R Z4838 u39 39) u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2073,Z5408,Z2073,Z2073⟩,⟨(R u57 Z2952 57),Z6242,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4381 u106 106),Z7491,(R u4 Z561 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5071 u86 86),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2382,(R Z5659 u39 39),Z2382,Z2382⟩,⟨Z3337,Z6630,Z3337,Z3337⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4563 u48 48) u106 106),Z7739,(R (R Z806 u78 78) u79 79)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5179 u86 86),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2679,(R Z5748 u39 39),Z2679,Z2679⟩,⟨Z3644,Z6827,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3984 u78 78),Z7058,(R u68 Z161 68)⟩,⟨Z1093,(R (R Z4752 u78 78) u86 86),Z1093,Z1093⟩,⟨(R Z1945 u46 46),(R Z5332 u45 45),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2878,Z5954,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),(R Z4211 u39 39),Z7265,(R u68 Z367 68)⟩,⟨Z1302,(R (R Z4855 u39 39) u78 78),Z1302,Z1302⟩,⟨Z2140,(R (R Z5532 u39 39) u106 106),Z2140,Z2140⟩,⟨(R u121 Z3027 121),Z6314,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z602 15),Z4416,Z7533,(R u15 Z602 15)⟩,⟨Z1479,(R (R Z5107 u45 45) u86 86),Z1479,Z1479⟩,⟨(R Z2506 u128 128),(R Z5677 u43 43),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3418,(R (R Z6712 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z885,(R Z4597 u43 43),(R (R (R Z7793 u46 46) u64 64) u128 128),Z885⟩,⟨Z1729,Z5206,Z1729,Z1729⟩,⟨Z2706,(R (R Z5770 u48 48) u106 106),Z2706,Z2706⟩,⟨Z3713,(R (R Z6873 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R Z6913 u46 46),(R u1 Z12 1)⟩,⟨Z956,(R Z4630 u45 45),(R (R Z7848 u64 64) u128 128),Z956⟩,⟨Z1813,Z5256,Z1813,Z1813⟩,⟨(R u117 Z2740 117),(R (R Z5797 u43 43) u48 48),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4022 u48 48) u78 78),Z7093,(R u65 Z207 65)⟩,⟨Z1169,(R (R Z4777 u48 48) u78 78),Z1169,Z1169⟩,⟨Z2009,(R Z5371 u39 39),Z2009,Z2009⟩,⟨(R u57 Z2920 57),Z6082,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4265,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1340,(R (R Z4878 u45 45) u78 78),Z1340,Z1340⟩,⟨(R Z2240 u111 111),(R Z5555 u43 43),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3102,(R (R Z6446 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z676 u46 46),Z4506,(R Z7639 u46 46),(R Z676 u46 46)⟩,⟨(R u96 Z1527 96),(R (R Z5144 u39 39) u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2604,(R (R (R Z5710 u39 39) u48 48) u106 106),Z2604,Z2604⟩,⟨Z3531,Z6748,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R (R Z6945 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z4664 u48 48),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),(R (R Z5277 u43 43) u45 45),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2757 53),(R Z5824 u45 45),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4126 u86 86),Z7139,(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1208 u32 32),(R Z4796 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2058,(R Z5392 u45 45),Z2058,Z2058⟩,⟨(R u121 Z2940 121),(R (R Z6166 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4292,(R (R Z7460 u64 64) u128 128),(R (R Z517 u27 27) u43 43)⟩,⟨(R u91 Z1393 91),(R Z4898 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2291 u106 106),Z5574,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3206 u128 128),Z6562,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4542 u39 39),Z7691,(R u15 Z719 15)⟩,⟨(R u96 Z1635 96),(R (R Z5163 u43 43) u86 86),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2649,(R (R Z5730 u39 39) u45 45),Z2649,Z2649⟩,⟨Z3589,Z6784,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3881,(R (R Z7026 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),Z4699,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),(R Z5296 u48 48),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z5847 u48 48),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4168 u86 86),Z7193,(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R (R Z4842 u48 48) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2080,Z5413,Z2080,Z2080⟩,⟨(R u57 Z2956 57),Z6260,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4390 u45 45),(R Z7508 u46 46),(R u68 Z574 68)⟩,⟨(R u96 Z1433 96),(R (R Z5078 u86 86) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z5664 u45 45) u106 106),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3353,(R (R Z6652 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),(R Z4570 u106 106),(R Z7750 u46 46),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z5185 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2691,(R (R Z5755 u43 43) u106 106),Z2691,Z2691⟩,⟨Z3651,(R (R Z6838 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3988 u78 78),(R (R Z7067 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1129,(R (R (R Z4758 u78 78) u86 86) u106 106),Z1129,Z1129⟩,⟨Z1952,Z5337,Z1952,Z1952⟩,⟨Z2891,Z5970,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z377 68),(R Z4219 u43 43),Z7297,(R u68 Z377 68)⟩,⟨Z1313,(R (R (R Z4860 u45 45) u78 78) u106 106),Z1313,Z1313⟩,⟨(R Z2157 u46 46),(R Z5537 u39 39),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6334 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4478 u43 43),(R Z7542 u46 46),(R (R Z647 u78 78) u79 79)⟩,⟨Z1495,(R Z5111 u86 86),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5687 u48 48),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,Z6721,Z3425,Z3425⟩⟩,⟨⟨Z905,(R Z4605 u43 43),Z7806,Z905⟩,⟨Z1750,(R Z5226 u43 43),Z1750,Z1750⟩,⟨Z2713,(R Z5775 u106 106),Z2713,Z2713⟩,⟨Z3729,Z6886,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,Z6922,(R u65 Z21 65)⟩,⟨Z970,(R Z4640 u45 45),Z970,Z970⟩,⟨Z1817,(R Z5262 u39 39),Z1817,Z1817⟩,⟨(R u117 Z2744 117),(R Z5803 u43 43),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4028 u78 78),Z7109,(R u65 Z214 65)⟩,⟨Z1177,(R Z4781 u78 78),Z1177,Z1177⟩,⟨(R Z2025 u111 111),(R Z5376 u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2928 57),Z6106,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z453,(R Z4274 u106 106),(R (R Z7410 u64 64) u128 128),Z453⟩,⟨(R u91 Z1375 91),(R (R Z4883 u48 48) u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2258,(R Z5560 u45 45),Z2258,Z2258⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6490 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4518 u39 39) u43 43),Z7644,(R u15 Z707 15)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R (R Z5149 u45 45) u86 86) u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2609,(R (R (R Z5717 u39 39) u43 43) u45 45),Z2609,Z2609⟩,⟨Z3540,(R Z6760 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,Z6973,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z4673,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),(R Z5282 u43 43),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2761 53),(R Z5829 u45 45),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z281,(R Z4144 u86 86),(R (R Z7151 u64 64) u128 128),Z281⟩,⟨(R u96 Z1217 96),(R (R Z4816 u78 78) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2062,(R Z5398 u48 48),Z2062,Z2062⟩,⟨(R u121 Z2944 121),Z6206,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4301,(R (R Z7467 u64 64) u128 128),(R u91 Z535 91)⟩,⟨(R Z1418 u27 27),(R (R Z5062 u39 39) u86 86),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2330,Z5579,Z2330,Z2330⟩,⟨(R u63 (R u47 Z3230 47) 63),Z6578,(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4548 u39 39),(R (R Z7704 u64 64) u128 128),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u96 Z1643 96),(R (R Z5168 u45 45) u86 86),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2663,(R (R Z5735 u39 39) u48 48),Z2663,Z2663⟩,⟨Z3595,(R (R Z6792 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3886,Z7038,(R u4 Z149 4)⟩,⟨Z1077,Z4712,Z1077,Z1077⟩,⟨(R u117 Z1914 117),Z5301,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2833 117),Z5854,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4177 u86 86),(R Z7198 u46 46),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R Z4846 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2091 57),(R Z5523 u43 43),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2977 121),(R Z6278 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4398,Z7516,(R u68 Z583 68)⟩,⟨(R u96 Z1439 96),(R Z5082 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2493,(R Z5668 u106 106),Z2493,Z2493⟩,⟨Z3373,(R (R Z6672 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z859,(R Z4579 u106 106),(R Z7759 u46 46),Z859⟩,⟨(R u65 Z1700 65),Z5194,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2697,(R (R (R Z5761 u45 45) u48 48) u106 106),Z2697,Z2697⟩,⟨Z3690,(R (R Z6847 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4002 u78 78),Z7073,(R u68 Z169 68)⟩,⟨Z1146,(R (R Z4762 u78 78) u86 86),Z1146,Z1146⟩,⟨Z1963,(R Z5354 u43 43),Z1963,Z1963⟩,⟨Z2898,Z5990,Z2898,Z2898⟩⟩,⟨⟨Z387,Z4230,Z7310,Z387⟩,⟨Z1325,(R (R Z4864 u78 78) u106 106),Z1325,Z1325⟩,⟨(R Z2162 u46 46),(R (R Z5542 u43 43) u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3073 u64 64),Z6358,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4486 u48 48),(R Z7562 u46 46),(R Z651 u79 79)⟩,⟨Z1499,(R (R Z5129 u43 43) u86 86),Z1499,Z1499⟩,⟨Z2576,(R Z5691 u48 48),Z2576,Z2576⟩,⟨Z3458,(R (R Z6730 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R Z915 u86 86),(R Z4610 u43 43),(R Z7813 u46 46),(R Z915 u86 86)⟩,⟨(R Z1763 u106 106),Z5230,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2717,(R Z5780 u106 106),Z2717,Z2717⟩,⟨Z3763,Z6895,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,Z6934,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R Z4652 u48 48),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),(R (R Z5268 u43 43) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2749 117),(R Z5812 u43 43),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z228,(R Z4033 u78 78),Z7122,Z228⟩,⟨Z1181,(R (R Z4788 u39 39) u78 78),Z1181,Z1181⟩,⟨(R Z2029 u111 111),(R (R Z5382 u43 43) u45 45),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2932 121),Z6130,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z462,(R Z4282 u45 45),Z7434,Z462⟩,⟨(R u91 Z1384 91),(R (R Z4887 u48 48) u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2274,(R Z5564 u45 45),Z2274,Z2274⟩,⟨(R (R Z3180 u61 61) u64 64),Z6506,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4526 u39 39) u48 48),(R (R Z7659 u64 64) u128 128),(R u15 Z711 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5154 u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2623,(R (R Z5721 u39 39) u43 43),Z2623,Z2623⟩,⟨Z3568,Z6768,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3873,(R Z6997 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z4682,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),(R Z5287 u45 45),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2781 117),(R Z5835 u45 45),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z317,(R (R Z4154 u43 43) u86 86),(R (R Z7172 u64 64) u128 128),Z317⟩,⟨(R Z1231 u86 86),(R Z4820 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2067,Z5403,Z2067,Z2067⟩,⟨(R u57 Z2948 57),(R (R Z6230 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4306,(R (R Z7478 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u91 Z1422 91),(R (R Z5066 u48 48) u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2346,(R (R Z5653 u39 39) u106 106),Z2346,Z2346⟩,⟨Z3325,Z6606,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4557 u45 45) u106 106),(R Z7728 u46 46),(R u15 Z759 15)⟩,⟨(R u96 Z1653 96),(R (R Z5174 u48 48) u86 86),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2668,(R Z5743 u39 39),Z2668,Z2668⟩,⟨Z3633,(R (R Z6805 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z3977 u78 78) u86 86),(R Z7049 u46 46),(R u4 Z157 4)⟩,⟨Z1087,Z4716,Z1087,Z1087⟩,⟨Z1925,Z5308,Z1925,Z1925⟩,⟨(R u117 Z2845 117),Z5863,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4190,Z7248,(R u4 Z353 4)⟩,⟨Z1291,(R (R (R Z4851 u39 39) u45 45) u78 78),Z1291,Z1291⟩,⟨(R u121 Z2125 121),Z5527,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2999,Z6294,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z590 68),Z4406,Z7522,(R u68 Z590 68)⟩,⟨(R Z1471 u61 61),(R Z5103 u86 86),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2502 u111 111),(R (R Z5673 u43 43) u48 48),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3412,(R (R (R Z6697 u46 46) u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z875,(R (R Z4590 u43 43) u45 45),(R Z7772 u46 46),Z875⟩,⟨Z1720,(R Z5200 u45 45),Z1720,Z1720⟩,⟨Z2701,(R (R Z5765 u45 45) u106 106),Z2701,Z2701⟩,⟨Z3696,(R Z6852 u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4008 u39 39) u78 78),(R (R Z7081 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1156,(R (R Z4766 u78 78) u86 86),Z1156,Z1156⟩,⟨Z1971,Z5359,Z1971,Z1971⟩,⟨(R Z2907 u128 128),Z6010,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4235,Z7353,(R u65 Z415 65)⟩,⟨Z1331,(R (R (R Z4869 u43 43) u48 48) u78 78),Z1331,Z1331⟩,⟨Z2224,(R Z5546 u106 106),Z2224,Z2224⟩,⟨Z3086,Z6382,Z3086,Z3086⟩⟩,⟨⟨Z657,Z4493,Z7576,Z657⟩,⟨Z1507,(R Z5134 u86 86),Z1507,Z1507⟩,⟨Z2584,Z5698,Z2584,Z2584⟩,⟨Z3491,Z6736,Z3491,Z3491⟩⟩,⟨⟨(R Z938 u27 27),(R Z4616 u43 43),(R (R Z7826 u64 64) u128 128),(R Z938 u27 27)⟩,⟨(R Z1789 u43 43),(R Z5247 u39 39),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u53 Z2725 53),(R Z5786 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3780,Z6902,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3787,Z6909,(R u1 Z8 1)⟩,⟨Z950,(R Z4626 u45 45),(R (R (R Z7839 u46 46) u64 64) u128 128),Z950⟩,⟨Z1803,Z5252,Z1803,Z1803⟩,⟨(R u117 Z2737 117),(R (R Z5793 u43 43) u45 45),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4016 u43 43) u78 78),Z7088,(R u1 Z182 1)⟩,⟨Z1163,(R (R Z4774 u78 78) u106 106),Z1163,Z1163⟩,⟨Z1976,(R Z5367 u39 39),Z1976,Z1976⟩,⟨(R u57 Z2914 57),Z6050,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,(R (R Z7369 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1337,(R (R Z4874 u43 43) u78 78),Z1337,Z1337⟩,⟨(R Z2237 u111 111),(R (R Z5552 u43 43) u48 48),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3099 u128 128),Z6414,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z666,Z4501,(R (R Z7596 u64 64) u128 128),Z666⟩,⟨Z1518,(R (R (R Z5140 u39 39) u45 45) u86 86),Z1518,Z1518⟩,⟨Z2601,Z5705,Z2601,Z2601⟩,⟨Z3506,(R Z6744 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,Z6940,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z4659 u48 48),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R Z5273 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2754 53),(R (R Z5820 u45 45) u48 48),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z250,(R Z4042 u78 78),(R Z7133 u46 46),Z250⟩,⟨Z1195,(R Z4793 u78 78),Z1195,Z1195⟩,⟨(R (R Z2054 u39 39) u48 48),(R Z5388 u43 43),(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R u121 Z2937 121),Z6150,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4289,(R (R Z7452 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1390 91),(R Z4894 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2287,(R Z5570 u48 48),Z2287,Z2287⟩,⟨Z3203,Z6538,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z716 15),(R Z4538 u39 39),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u15 Z716 15)⟩,⟨(R u91 Z1590 91),(R (R Z5160 u43 43) u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,(R (R Z5727 u39 39) u45 45),Z2646,Z2646⟩,⟨Z3583,(R (R Z6778 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3878,(R Z7012 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z4693,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1900 117),(R Z5293 u48 48),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2805 u86 86),(R Z5843 u48 48),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4162 u48 48) u86 86),(R (R Z7187 u64 64) u128 128),(R Z333 u79 79)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4839 u78 78) u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2076,Z5409,Z2076,Z2076⟩,⟨(R u57 Z2953 57),Z6250,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4382 u106 106),Z7501,(R u4 Z563 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5074 u86 86),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2388,(R Z5660 u39 39),Z2388,Z2388⟩,⟨Z3341,Z6634,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4564 u48 48) u106 106),(R (R Z7740 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5181 u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2680,(R Z5750 u39 39),Z2680,Z2680⟩,⟨Z3645,(R (R Z6828 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3985 u78 78),Z7059,(R u68 Z162 68)⟩,⟨Z1098,(R (R Z4754 u78 78) u86 86),Z1098,Z1098⟩,⟨(R Z1946 u46 46),(R Z5333 u48 48),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2880 u64 64),Z5958,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4212 u39 39),(R (R Z7282 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1305,(R (R Z4856 u39 39) u78 78),Z1305,Z1305⟩,⟨Z2145,(R (R Z5534 u39 39) u45 45),Z2145,Z2145⟩,⟨(R u121 Z3028 121),Z6318,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z644,(R Z4470 u39 39),(R Z7535 u46 46),Z644⟩,⟨Z1481,(R (R Z5108 u48 48) u86 86),Z1481,Z1481⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5678 u43 43),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,Z6715,Z3420,Z3420⟩⟩,⟨⟨Z888,(R Z4600 u43 43),(R (R Z7796 u64 64) u128 128),Z888⟩,⟨Z1734,Z5223,Z1734,Z1734⟩,⟨Z2707,(R (R Z5771 u48 48) u106 106),Z2707,Z2707⟩,⟨Z3725,(R (R Z6877 u64 64) u128 128),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R (R Z6916 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u91 Z958 91),(R Z4636 u45 45),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u91 Z958 91)⟩,⟨Z1814,(R (R Z5258 u39 39) u106 106),Z1814,Z1814⟩,⟨(R u117 Z2741 117),(R (R Z5798 u43 43) u48 48),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4024 u48 48) u78 78),(R (R Z7094 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1172,(R Z4778 u78 78),Z1172,Z1172⟩,⟨Z2010,(R (R Z5373 u43 43) u106 106),Z2010,Z2010⟩,⟨(R u57 Z2921 57),(R Z6086 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z436,Z4266,(R (R Z7397 u64 64) u128 128),Z436⟩,⟨(R u91 Z1370 91),(R (R Z4879 u45 45) u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2241 u111 111),(R Z5556 u43 43),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3103 u128 128),(R (R Z6448 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z677 u46 46),Z4508,Z7641,(R Z677 u46 46)⟩,⟨(R u96 Z1530 96),(R (R Z5145 u39 39) u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2606,(R (R Z5712 u39 39) u106 106),Z2606,Z2606⟩,⟨Z3534,Z6749,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,Z6949,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z4665 u48 48),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),(R (R Z5278 u43 43) u48 48),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2758 53),(R Z5825 u45 45),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4133 u86 86),(R Z7141 u46 46),(R Z277 u86 86)⟩,⟨(R u96 Z1213 96),(R Z4797 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2059,(R Z5393 u45 45),Z2059,Z2059⟩,⟨(R u121 Z2941 121),(R (R Z6168 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z522 91),Z4294,Z7461,(R u91 Z522 91)⟩,⟨Z1394,(R Z4899 u78 78),Z1394,Z1394⟩,⟨(R Z2292 u106 106),Z5575,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3207 u128 128),(R (R Z6565 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4543 u39 39),(R (R Z7696 u64 64) u128 128),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u96 Z1637 96),(R (R (R Z5165 u45 45) u48 48) u86 86),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2659,(R (R Z5732 u39 39) u48 48),Z2659,Z2659⟩,⟨Z3591,Z6785,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3882,(R (R Z7030 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),Z4701,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),Z5298,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2810 53),(R Z5848 u48 48),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4169 u86 86),Z7194,(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4843 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2081,Z5415,Z2081,Z2081⟩,⟨(R u121 Z2973 121),Z6266,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4393 u48 48),Z7510,(R u68 Z577 68)⟩,⟨Z1435,(R (R Z5079 u43 43) u86 86),Z1435,Z1435⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z5665 u48 48) u106 106),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3355,Z6654,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z843 65),(R Z4574 u106 106),(R (R Z7753 u64 64) u128 128),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5187 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2693,(R (R Z5757 u43 43) u106 106),Z2693,Z2693⟩,⟨Z3674,Z6839,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3993 u78 78),Z7068,(R u68 Z166 68)⟩,⟨Z1134,(R (R (R Z4759 u43 43) u78 78) u86 86),Z1134,Z1134⟩,⟨Z1954,Z5338,Z1954,Z1954⟩,⟨Z2892,Z5974,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z378 68),(R Z4220 u43 43),Z7298,(R u68 Z378 68)⟩,⟨Z1314,(R (R (R Z4861 u48 48) u78 78) u106 106),Z1314,Z1314⟩,⟨(R Z2158 u46 46),(R Z5538 u39 39),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6346 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4480 u43 43),(R (R Z7545 u64 64) u128 128),(R (R Z648 u78 78) u79 79)⟩,⟨Z1496,(R Z5112 u86 86),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5688 u48 48),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3428,Z6722,Z3428,Z3428⟩⟩,⟨⟨(R Z911 u86 86),(R Z4606 u43 43),(R (R Z7807 u64 64) u128 128),(R Z911 u86 86)⟩,⟨(R Z1760 u106 106),(R Z5227 u45 45),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2714,(R Z5776 u106 106),Z2714,Z2714⟩,⟨Z3730,Z6891,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,Z6923,(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z4641 u45 45),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,(R Z5264 u39 39),Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R Z5807 u43 43),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4029 u78 78),(R (R Z7117 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1178,(R Z4782 u78 78),Z1178,Z1178⟩,⟨Z2026,(R Z5378 u106 106),Z2026,Z2026⟩,⟨(R (R u57 Z2929 57) u61 61),Z6110,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z456,(R Z4275 u106 106),Z7413,Z456⟩,⟨(R u91 Z1377 91),(R (R Z4884 u48 48) u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2264 u43 43) u48 48),(R Z5561 u45 45),(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6492 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4520 u39 39) u43 43),(R Z7648 u46 46),(R u15 Z708 15)⟩,⟨Z1553,(R (R (R Z5150 u48 48) u86 86) u106 106),Z1553,Z1553⟩,⟨Z2610,(R (R (R Z5718 u39 39) u43 43) u48 48),Z2610,Z2610⟩,⟨Z3550,(R (R Z6763 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3862,(R (R Z6981 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z4674,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1859 68),(R Z5283 u43 43),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2762 53),(R Z5830 u45 45),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4146 u39 39) u86 86),(R (R Z7162 u64 64) u128 128),(R Z304 u39 39)⟩,⟨Z1218,(R (R Z4817 u43 43) u78 78),Z1218,Z1218⟩,⟨Z2064,(R Z5399 u48 48),Z2064,Z2064⟩,⟨(R u121 Z2945 121),Z6214,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4302,Z7468,(R Z541 u79 79)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5063 u86 86) u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2342 u111 111),Z5581,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z6584,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R (R Z4553 u43 43) u106 106),(R (R Z7711 u64 64) u128 128),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u96 Z1644 96),(R (R Z5169 u45 45) u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2665,(R (R Z5736 u39 39) u48 48),Z2665,Z2665⟩,⟨Z3596,Z6796,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z3930 u39 39),Z7042,(R u4 Z150 4)⟩,⟨Z1079,Z4713,Z1079,Z1079⟩,⟨(R u117 Z1917 117),Z5303,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2835 117),Z5855,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4178 u86 86),(R (R Z7201 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R Z4847 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2093 57),(R Z5524 u45 45),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2979 121),Z6286,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4400,(R Z7518 u46 46),(R u68 Z586 68)⟩,⟨Z1447,(R Z5084 u86 86),Z1447,Z1447⟩,⟨Z2495,(R Z5669 u106 106),Z2495,Z2495⟩,⟨Z3375,Z6682,Z3375,Z3375⟩⟩,⟨⟨Z864,(R Z4581 u106 106),(R (R Z7762 u64 64) u128 128),Z864⟩,⟨(R u65 Z1703 65),Z5196,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2698,(R (R Z5762 u45 45) u106 106),Z2698,Z2698⟩,⟨Z3691,Z6848,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4004 u78 78),Z7074,(R u68 Z170 68)⟩,⟨Z1151,(R (R Z4763 u78 78) u86 86),Z1151,Z1151⟩,⟨Z1964,(R Z5355 u45 45),Z1964,Z1964⟩,⟨Z2901,Z6000,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z389 1),Z4232,(R (R Z7342 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1326,(R (R Z4865 u78 78) u106 106),Z1326,Z1326⟩,⟨Z2217,(R (R Z5543 u45 45) u106 106),Z2217,Z2217⟩,⟨(R Z3074 u64 64),Z6362,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z653,(R Z4488 u48 48),(R (R (R Z7563 u46 46) u64 64) u128 128),Z653⟩,⟨Z1500,(R (R Z5130 u45 45) u86 86),Z1500,Z1500⟩,⟨Z2581,Z5693,Z2581,Z2581⟩,⟨Z3471,Z6732,Z3471,Z3471⟩⟩,⟨⟨(R Z916 u86 86),(R Z4612 u43 43),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z916 u86 86)⟩,⟨(R Z1764 u106 106),Z5231,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2718,(R Z5781 u106 106),Z2718,Z2718⟩,⟨Z3775,(R Z6897 u46 46),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,Z6935,(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R Z4653 u48 48),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),(R (R Z5269 u45 45) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2750 117),(R Z5814 u43 43),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z243,(R Z4034 u78 78),(R (R Z7127 u64 64) u128 128),Z243⟩,⟨Z1182,(R (R Z4789 u78 78) u106 106),Z1182,Z1182⟩,⟨Z2030,(R (R Z5383 u43 43) u48 48),Z2030,Z2030⟩,⟨(R u121 Z2933 121),Z6134,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z464,(R Z4284 u45 45),(R (R Z7443 u64 64) u128 128),Z464⟩,⟨(R u91 Z1386 91),(R Z4889 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2275,(R Z5566 u48 48),Z2275,Z2275⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6514,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4529 u39 39),(R (R Z7666 u64 64) u128 128),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5155 u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2634,(R (R Z5722 u39 39) u43 43),Z2634,Z2634⟩,⟨Z3569,Z6769,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3874,(R (R Z7000 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z4683,Z1023,Z1023⟩,⟨(R u68 Z1864 68),(R Z5288 u45 45),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2782 117),(R Z5838 u48 48),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z323,(R (R Z4157 u45 45) u86 86),Z7173,Z323⟩,⟨Z1235,(R Z4822 u78 78),Z1235,Z1235⟩,⟨Z2070,Z5404,Z2070,Z2070⟩,⟨(R u57 Z2949 57),(R (R Z6232 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4373,(R (R Z7482 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u91 Z1423 91),(R Z5067 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2347 u111 111),(R (R Z5654 u39 39) u43 43),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3331,Z6622,Z3331,Z3331⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4558 u45 45) u106 106),(R (R (R Z7729 u46 46) u64 64) u128 128),(R (R Z784 u32 32) u48 48)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5175 u48 48) u86 86),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2671,(R Z5744 u39 39),Z2671,Z2671⟩,⟨Z3635,Z6808,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3978 u78 78) u86 86),(R (R Z7052 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1088,Z4721,Z1088,Z1088⟩,⟨Z1928,Z5310,Z1928,Z1928⟩,⟨(R u117 Z2848 117),Z5864,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4198,(R (R Z7256 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1296,(R (R (R Z4852 u39 39) u48 48) u78 78),Z1296,Z1296⟩,⟨(R u121 Z2126 121),Z5528,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3000 57) 63),Z6302,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u68 Z592 68),Z4409,Z7525,(R u68 Z592 68)⟩,⟨(R Z1472 u61 61),(R (R Z5104 u39 39) u86 86),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5674 u43 43),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3413,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z877,(R (R Z4591 u43 43) u45 45),(R (R Z7781 u64 64) u128 128),Z877⟩,⟨Z1723,(R Z5201 u48 48),Z1723,Z1723⟩,⟨Z2703,(R (R Z5766 u45 45) u106 106),Z2703,Z2703⟩,⟨Z3707,(R (R Z6855 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4010 u78 78) u106 106),Z7082,(R u68 Z174 68)⟩,⟨Z1158,(R Z4768 u78 78),Z1158,Z1158⟩,⟨Z1972,Z5360,Z1972,Z1972⟩,⟨Z2908,(R Z6014 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z418 65),Z4238,Z7354,(R u65 Z418 65)⟩,⟨Z1332,(R (R Z4870 u43 43) u78 78),Z1332,Z1332⟩,⟨Z2225,(R Z5547 u106 106),Z2225,Z2225⟩,⟨Z3092,Z6394,Z3092,Z3092⟩⟩,⟨⟨Z658,Z4494,(R (R Z7577 u64 64) u128 128),Z658⟩,⟨Z1508,(R Z5135 u86 86),Z1508,Z1508⟩,⟨Z2585,Z5699,Z2585,Z2585⟩,⟨Z3493,Z6737,Z3493,Z3493⟩⟩,⟨⟨Z940,(R (R Z4621 u45 45) u48 48),(R (R (R Z7829 u46 46) u64 64) u128 128),Z940⟩,⟨Z1793,(R Z5248 u106 106),Z1793,Z1793⟩,⟨(R u53 Z2728 53),(R (R (R Z5789 u43 43) u45 45) u48 48),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3782,Z6904,Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36954 ok36954)
