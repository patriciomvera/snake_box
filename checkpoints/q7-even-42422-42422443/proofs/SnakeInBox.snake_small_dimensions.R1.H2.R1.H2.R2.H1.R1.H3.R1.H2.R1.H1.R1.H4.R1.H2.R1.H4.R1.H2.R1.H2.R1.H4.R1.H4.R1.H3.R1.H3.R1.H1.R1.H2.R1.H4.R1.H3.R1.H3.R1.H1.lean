import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s25621 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 90117) (lf 90117)) (node (lf 3959808043) (lf 1144008871808253996) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 1022420479438716948) (lf 14698504387) (lf 14698504387)) (node (lf 16175177957) (lf 7674701306558673305632) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476885643) (lf 1035923580733145134) (lf 11476885643) (lf 11476885643)) (node (lf 16174686383) (lf 9371783757939645825076) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369429) (lf 1022431475763118118) (lf 48933972369429) (lf 48933972369429)) (lf 1728691)) (node (node (lf 10256632912558071889926) (lf 1135026961925505114) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136901614280857) (lf 1135020364117213262) (lf 136901614280857) (lf 136901614280857)) (node (lf 1024097) (lf 7674512144379207122956) (lf 1024097) (lf 1024097)) (lf 2056379)) (node (node (lf 2617548835) (lf 15033172022) (lf 2617548835) (lf 2617548835)) (node (lf 1548473) (lf 8855473106447699329120) (lf 1548473) (lf 1548473)) (node (lf 1892455) (lf 7010483405318030360596) (lf 1892455) (lf 1892455)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 33538393350157) (lf 9371981911925203976236) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523139599) (lf 1022425977131155478) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449927727) (lf 7969849213937586257956) (lf 7449927727) (lf 7449927727))) (node (node (lf 783705509597364358) (lf 1135006071070359604) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482805) (lf 8855464075059188760628) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 1022424879901212728) (lf 122610110881943) (lf 122610110881943)) (lf 16980549861)) (node (node (lf 3825475609) (lf 1080990363466727526) (lf 3825475609) (lf 3825475609)) (node (lf 105015911211163) (lf 1080981565829988436) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862863) (lf 7010483400919983849484) (lf 140202833862863) (lf 140202833862863)) (lf 17114833145)) (node (node (lf 125905692565667) (lf 131955220676686) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953868501719538221060) (lf 9372026979807314968678) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870067985174806694) (lf 6936804515414115024916) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424565))) (node (node (node (lf 1237127) (lf 1089590) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 8264979110216524578862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297862) (lf 1022431474957811738) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510992464) (lf 8191201142220318539824) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 139646432886791) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 131948912214070) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882133) (lf 1022435875420307518) (lf 66526426882133) (lf 66526426882133)) (lf 16712130775)) (node (node (lf 50031738707979) (lf 98967589650476) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107757) (lf 1080990361923141716) (lf 8389107757) (lf 8389107757)) (node (lf 6510288929) (lf 7010609501709550452748) (lf 6510288929) (lf 6510288929)) (lf 3162371)) (node (node (lf 88859811084653856798556166) (lf 125358956118106) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1022420478901846028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 6493974574551758274586) (lf 136904835899561) (lf 136904835899561)) (lf 3195205))) (node (node (node (lf 1384581) (lf 94566926155820) (lf 1384581) (lf 1384581)) (node (lf 7010555477762724118670) (lf 9298185929530488422446) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948553) (lf 1044959918857977888) (lf 16174948553) (lf 16174948553)) (lf 974965)) (node (node (lf 14161191059) (lf 126452763508820) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 1144052852273938486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376087579) (lf 1022439175700070488) (lf 6376087579) (lf 6376087579)) (lf 16712114393)) (node (node (lf 4093861901) (lf 136351119769646) (lf 4093861901) (lf 4093861901)) (node (lf 69823216705583) (lf 9150666042126304673878) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 6936768483318561112078) (lf 1859779) (lf 1859779)) (lf 3326223)) (node (node (lf 3825606697) (lf 139653412798566) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 1022420479036063758) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 7674584212968361459744) (lf 1941675) (lf 1941675)) (lf 3211609)))) (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (node (lf 11611234467) (lf 1008900880974118956) (lf 11611234467) (lf 11611234467)) (node (lf 13624713357) (lf 1022431474555158548) (lf 13624713357) (lf 13624713357)) (node (lf 1941733) (lf 8560226086891635212320) (lf 1941733) (lf 1941733))) (node (node (lf 9887652990688889487364) (lf 1144009971319816197) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8855234388183685070992) (lf 1080962874132299828) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48933972254741) (lf 1022418282294476848) (lf 48933972254741) (lf 48933972254741)) (lf 8121131109)) (node (node (lf 83573018345606) (lf 1144037459580928096) (lf 83573018345606) (lf 83573018345606)) (node (lf 1531963) (lf 8486466157483194499150) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 6124994649384040972300) (lf 53332690034767) (lf 53332690034767)) (lf 16980484285)) (node (node (lf 11476983971) (lf 17046683702) (lf 11476983971) (lf 11476983971)) (node (lf 1515697) (lf 9372026976508780085344) (lf 1515697) (lf 1515697)) (node (lf 108203214755541699262988326) (lf 8560009907512451268628) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3211559))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 97318390292621) (lf 9372080991117006307372) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104501263) (lf 1044959918186889238) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194343) (lf 8560081975002093977638) (lf 16175194343) (lf 16175194343))) (node (node (lf 927837190347636870) (lf 102263507337270) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538930286613) (lf 8855473082258443518004) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631447) (lf 1044959920468590648) (lf 122609976631447) (lf 122609976631447)) (lf 2023543)) (node (node (lf 10805780631) (lf 1135033558995271782) (lf 10805780631) (lf 10805780631)) (node (lf 9224218816401005428890) (lf 1026940568519524436) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699579599) (lf 8560009903114404757516) (lf 140202699579599) (lf 140202699579599)) (lf 2089201)) (node (node (lf 125906229469349) (lf 14630469716) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369543875) (lf 9298276037806919712880) (lf 15369543875) (lf 15369543875)) (node (lf 57731273498697) (lf 8560136008302017871892) (lf 57731273498697) (lf 57731273498697)) (lf 3227961))) (node (node (node (lf 204817) (lf 14630821978) (lf 204817) (lf 204817)) (node (lf 34637904994343) (lf 8043708253324154880046) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125265038) (lf 1022407286104293408) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312604388730732592) (lf 8560136028093227171896) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805715085) (lf 1008908580038639674) (lf 10805715085) (lf 10805715085)) (node (lf 134702322458773) (lf 1135026961187029046) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048106303450790821912) (lf 1022431477776384068) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1144050661371723990)) (node (node (lf 119857170497674) (lf 119858310889516) (lf 119857170497674) (lf 119857170497674)) (node (lf 16980091067) (lf 1135039055815114836) (lf 16980091067) (lf 16980091067)) (node (lf 15101321433) (lf 8191327223218675843084) (lf 15101321433) (lf 15101321433)) (lf 3383707)) (node (node (lf 8486285992611741450374) (lf 139652607492186) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 1022431474018287628) (lf 4899528773) (lf 4899528773)) (node (lf 9150634525732254580904) (lf 7969714100451206758426) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162439))) (node (node (node (lf 1646737) (lf 1080958477495304236) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715618958) (lf 9298239972726016966702) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 1022421580024102948) (lf 1728595) (lf 1728595)) (lf 811059)) (node (node (lf 12013756563) (lf 138546787287045) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 1135009369000935482) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126021967331868826) (lf 5903597691702104670220) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 136905641107641)) (node (node (lf 4093911061) (lf 102266661453876) (lf 4093911061) (lf 4093911061)) (node (lf 17114325167) (lf 9298167939321234718810) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 6936651393026784149524) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326229)) (node (node (lf 11879653543) (lf 139654620758136) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 1022431474152505358) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 7969741125347505913888) (lf 1859787) (lf 1859787)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 12550791339) (lf 9298122878036193493036) (lf 12550791339) (lf 12550791339)) (node (lf 15906414733) (lf 1022401787874983958) (lf 15906414733) (lf 15906414733)) (node (lf 1941677) (lf 6936768495413189017636) (lf 1941677) (lf 1941677))) (node (node (lf 774698310208405636) (lf 98964972421172) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 9298140896832749518900) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1022424879364341808) (lf 52232775720983) (lf 52232775720983)) (lf 8389566549)) (node (node (lf 1253401) (lf 1080989263955099748) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 8265123242996786741326) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701903) (lf 6493947545257412608012) (lf 69825498701903) (lf 69825498701903)) (lf 14093884496544902529086)) (node (node (lf 1351717) (lf 125356808634426) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 9298194966416557129828) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288167) (lf 7969732111551181389844) (lf 135805324288167) (lf 135805324288167)) (lf 3522861))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 9297969756748374245422) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967751) (lf 1022408385213284378) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 6936804530807277813808) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473615) (lf 123154362794038) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 9150666023434607001652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 1022431477239513148) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121147447)) (node (node (lf 12416393365) (lf 1144040758250029158) (lf 12416393365) (lf 12416393365)) (node (lf 4094124085) (lf 1035951066443415636) (lf 4094124085) (lf 4094124085)) (node (lf 1144037465621446862) (lf 7010510422517748121612) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 2072825)) (node (node (lf 8412526037914533249156) (lf 16107044948) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 1022398488668962828) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 8560262109091584475156) (lf 66528037642341) (lf 66528037642341)) (lf 3391803))) (node (node (node (lf 598057) (lf 16912449541) (lf 598057) (lf 598057)) (node (lf 91277957943850287122169894) (lf 1080959575597416494) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632502259728) (lf 1022420480244023328) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175177961) (lf 8560145037491505184828) (lf 16175177961) (lf 16175177961))) (node (node (lf 14027071633) (lf 1135009369605242938) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 1144037459110920246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043081) (lf 1022431477910601798) (lf 136903762043081) (lf 136903762043081)) (lf 13872496543863466164280)) (node (node (lf 981886983751221386) (lf 139649520484396) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685058221) (lf 8265123247394833252438) (lf 12685058221) (lf 12685058221)) (node (lf 15101272273) (lf 7010429358823966933006) (lf 15101272273) (lf 15101272273)) (lf 3260681)) (node (node (lf 1384489) (lf 138553498501216) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 1022398488803180558) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 6789194537325686030362) (lf 892971) (lf 892971)) (lf 3293511))) (node (node (node (lf 7379454317793767374980) (lf 1144008872278605868) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62125695688745) (lf 9372080992216517935150) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107586579) (lf 1022439172210409508) (lf 6107586579) (lf 6107586579)) (lf 2007251)) (node (node (lf 83418980840614172431630340) (lf 139646903238740) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119913) (lf 8486511182484352008250) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510305365) (lf 5682263784414951669772) (lf 6510305365) (lf 6510305365)) (lf 136904835801273)) (node (node (lf 499745) (lf 131953475846196) (lf 499745) (lf 499745)) (node (lf 12819341473) (lf 9371981937213971415130) (lf 12819341473) (lf 12819341473)) (node (lf 134705812644005) (lf 6789095454835348815892) (lf 134705812644005) (lf 134705812644005)) (lf 3277079)) (node (node (lf 12416524453) (lf 8264925065921484406828) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 1022399588717477908) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 7969786161343779700768) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457381)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 9371954890327439704108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129756332376204) (lf 1022418280549646358) (lf 129756332376204) (lf 129756332376204)) (node (lf 7584211023) (lf 7010591500505180471332) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593089371192508422) (lf 1008905281503756340) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12148170899) (lf 9150593965840568942644) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 1044959919931719728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7852433461)) (node (node (lf 5972893719) (lf 1144039658604183652) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648939) (lf 981902372551442516) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825364418639) (lf 8559982881516640485388) (lf 69825364418639) (lf 69825364418639)) (lf 17114783967)) (node (node (lf 88255274378863047984037892) (lf 139650460008506) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 9298276031209849946212) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 6789194534027151147028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244337))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 1008901980485500974) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439695047) (lf 1130506870898262042) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040714415) (lf 7231970450385677025328) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957261) (lf 136348368306230) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995749) (lf 9372080995515052818484) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061472918) (lf 1022424880303865918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7986798679)) (node (node (lf 14564139161) (lf 1144050653250650117) (lf 14564139161) (lf 14564139161)) (node (lf 8389107771) (lf 1035953265466703956) (lf 8389107771) (lf 8389107771)) (node (lf 6510338081) (lf 7674638245168773726220) (lf 6510338081) (lf 6510338081)) (lf 2040049)) (node (node (lf 30239724216359) (lf 119861129461846) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768226848774) (lf 1022407284762116108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835916005) (lf 7010483406417541988374) (lf 136904835916005) (lf 136904835916005)) (lf 3195197))) (node (node (node (lf 1384583) (lf 783720902088310828) (lf 1384583) (lf 1384583)) (node (lf 105015240155303) (lf 9298140893534214635566) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101206735) (lf 1022425977802244128) (lf 15101206735) (lf 15101206735)) (node (lf 16175145137) (lf 8191327260602071187536) (lf 16175145137) (lf 16175145137))) (node (node (lf 1812127763) (lf 119855693643860) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 1144040757645852726) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117015867454570648) (lf 972891875365814352) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 16712130745)) (node (node (lf 270363) (lf 11677630510) (lf 270363) (lf 270363)) (node (lf 1135011022429913260) (lf 9371954913417183887446) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 7674566188674247294990) (lf 827491) (lf 827491)) (lf 3244301)) (node (node (lf 7046766631) (lf 138553766936676) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 1022407284896333838) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 8191201130125690634266) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3244369))) (node (node (node (lf 10403029131) (lf 927837189676056622) (lf 10403029131) (lf 10403029131)) (node (lf 11879702701) (lf 1135006070465806388) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 1022420480646676518) (lf 14698569923) (lf 14698569923)) (lf 2023603)) (node (node (lf 810731505810817156) (lf 1135024762163740679) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289616048152) (lf 9298194943326812946490) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 745557) (lf 6493920523659648335884) (lf 745557) (lf 745557)) (lf 1007675)) (node (node (lf 499725) (lf 12482723894) (lf 499725) (lf 499725)) (node (lf 1564857) (lf 8486529217773582450784) (lf 1564857) (lf 1564857)) (node (lf 9003074085041039229092) (lf 8559982885914686996500) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211553)) (node (node (lf 15637881001) (lf 8855247897879028072492) (lf 15637881001) (lf 15637881001)) (node (lf 1663115) (lf 1022408384810631188) (lf 1663115) (lf 1663115)) (node (lf 7584194605) (lf 7674692299359418548256) (lf 7584194605) (lf 7584194605)) (lf 3457383))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 3959775267) (lf 8855274919476792344620) (lf 3959775267) (lf 3959775267)) (node (lf 14698504331) (lf 1022421578950361108) (lf 14698504331) (lf 14698504331)) (node (lf 1974509) (lf 7969849211738563002400) (lf 1974509) (lf 1974509))) (node (node (lf 13624369291) (lf 1080959577006932014) (lf 13624369291) (lf 13624369291)) (node (lf 11879686313) (lf 981883680853753908) (lf 11879686313) (lf 11879686313)) (node (lf 46734814781461) (lf 1022435873809694758) (lf 46734814781461) (lf 46734814781461)) (lf 9224480056518695862450)) (node (node (lf 10256777027746147745798) (lf 1035951068658057312) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622825) (lf 8043744299713359953998) (lf 16711622825) (lf 16711622825)) (node (lf 1024085) (lf 7969660049559096819724) (lf 1024085) (lf 1024085)) (lf 2072701)) (node (node (lf 11208532131) (lf 15301640246) (lf 11208532131) (lf 11208532131)) (node (lf 1548465) (lf 9298194964217533874272) (lf 1548465) (lf 1548465)) (node (lf 57731273252903) (lf 7674566191972782178324) (lf 57731273252903) (lf 57731273252903)) (lf 3260709))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 9298239971626505338924) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784583) (lf 1022431474689376278) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735119) (lf 8560172045895129923620) (lf 8523735119) (lf 8523735119))) (node (node (lf 927820697673220230) (lf 1144013269854748677) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339638579237) (lf 9150611980239078457396) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415303) (lf 1022425979412856888) (lf 135804250415303) (lf 135804250415303)) (lf 16980549813)) (node (node (lf 5972959257) (lf 1117019160351539302) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029098) (lf 1117010363385823316) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245099727) (lf 7674566187574735667212) (lf 122610245099727) (lf 122610245099727)) (lf 2089213)) (node (node (lf 125906229436579) (lf 138552290541646) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940559313576148996) (lf 9298276032309361573990) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 7969822183543728963604) (lf 1908841) (lf 1908841)) (lf 3424567))) (node (node (node (lf 1368199) (lf 12483338298) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 9150422825756193669166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8191291231262545068174) (lf 1022435873004388378) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510992432) (lf 8560136023695180660784) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715087) (lf 139647037456438) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025317) (lf 138546787287094) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769431) (lf 1022439173955239998) (lf 66526963769431) (lf 66526963769431)) (lf 17114783975)) (node (node (lf 120409073868947) (lf 11543167020) (lf 120409073868947) (lf 120409073868947)) (node (lf 11658900734477227950124) (lf 1117019159478976596) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 6510223393) (lf 7674692288364302270476) (lf 6510223393) (lf 6510223393)) (lf 3195139)) (node (node (lf 88859811120682653817520134) (lf 131956025983066) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489772093574) (lf 1022421578413490188) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150666052579048063176) (lf 6789122479731647971354) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260741))) (node (node (node (lf 1646725) (lf 981879285692973100) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715651750) (lf 9371972905825460846638) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16175079633) (lf 1022408385884373028) (lf 16175079633) (lf 16175079633)) (lf 958515)) (node (node (lf 10403111059) (lf 126452897726548) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 1008908577555513402) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610245066907) (lf 1044959922616074328) (lf 122610245066907) (lf 122610245066907)) (lf 16712114361)) (node (node (lf 221197) (lf 138550143057966) (lf 221197) (lf 221197)) (node (lf 69823216672815) (lf 9298239994716249522262) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859747) (lf 7674638246268285353998) (lf 1859747) (lf 1859747)) (lf 3178773)) (node (node (lf 7046832169) (lf 138554572243056) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 1022421578547707918) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 7969732118148251156512) (lf 1958115) (lf 1958115)) (lf 3227993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 1026915279752036396) (lf 12550774955) (lf 12550774955)) (node (lf 15906513093) (lf 1022435872601735188) (lf 15906513093) (lf 15906513093)) (node (lf 15906676909) (lf 8191327234213792120864) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940491) (lf 1144009971790233646) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 1116991671688134708) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 1022420481317765168) (lf 5704818709) (lf 5704818709)) (lf 8121131093)) (node (node (lf 963853893275631750) (lf 1035953267547095140) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399003) (lf 9150548944137946316878) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701915) (lf 7010438364923710062604) (lf 69825498701915) (lf 69825498701915)) (lf 1139548161054703804)) (node (node (lf 12013854883) (lf 12482936890) (lf 12013854883) (lf 12013854883)) (node (lf 1515681) (lf 9372063005305799114848) (lf 1515681) (lf 1515681)) (node (lf 108203214782563297027211302) (lf 6493992585651732906004) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309863))) (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (node (lf 95119232770189) (lf 6862999539014284247086) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300615) (lf 1022405086678351898) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 6936804525309719674918) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 8926167094) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 9150620987438333214772) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 1022421581634715708) (lf 135804653068487) (lf 135804653068487)) (lf 8523817079)) (node (node (lf 12416393367) (lf 1144040757645852677) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 1080983764853276756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008928926708973774) (lf 6493992581253686394892) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 2089185)) (node (node (lf 125906229502117) (lf 15033172052) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369576645) (lf 9372081028500401651824) (lf 15369576645) (lf 15369576645)) (node (lf 57731273498665) (lf 7231979442191768993812) (lf 57731273498665) (lf 57731273498665)) (lf 3277113))) (node (node (node (lf 335889) (lf 15033475168) (lf 335889) (lf 335889)) (node (lf 26941189316623) (lf 9298086850338686091310) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 1022408385615937568) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 7231979461982978293816) (lf 16175194345) (lf 16175194345))) (node (node (lf 11879456909) (lf 1026922978548154426) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 1026943867054456886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048137830297584074776) (lf 1022435875822960708) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2039929)) (node (node (lf 119859250946194) (lf 125355869110316) (lf 119859250946194) (lf 119859250946194)) (node (lf 103916399665325) (lf 1144046255204073556) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025179297) (lf 5903624714399380570126) (lf 123710025179297) (lf 123710025179297)) (lf 3178761)) (node (node (lf 1035920284480454790) (lf 125359358771296) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416071) (lf 1022435872064864268) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579047833768) (lf 8191075029336124031002) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211591))) (node (node (node (lf 1384601) (lf 1080958476085460999) (lf 1384601) (lf 1384601)) (node (lf 8781505959233624260750) (lf 9372026949020989390894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 1022424878559035428) (lf 5839167571) (lf 5839167571)) (lf 111830139851395718072385586)) (node (node (lf 14161240211) (lf 138547391594580) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 1144016568389894202) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126021967331803290) (lf 6124958620587021942796) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 16712016089)) (node (node (lf 270357) (lf 12080283700) (lf 270357) (lf 270357)) (node (lf 140200551866543) (lf 9371954915616207143002) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 7969669061156398088212) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162391)) (node (node (lf 12416524455) (lf 139654889193596) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 1022435872199081998) (lf 14564335817) (lf 14564335817)) (node (lf 1859755) (lf 8560036935707285307424) (lf 1859755) (lf 1859755)) (lf 3375461)))) (node (node (node (node (lf 1138823) (lf 3539315) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 9298140892434703007788) (lf 11745452171) (lf 11745452171)) (node (lf 129756332376260) (lf 1022405086409916438) (lf 129756332376260) (lf 129756332376260)) (node (lf 1957999) (lf 7010555471708161441828) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 837768495663366196) (lf 1171471) (lf 1171471)) (node (lf 3691405347) (lf 8412724202890844700724) (lf 3691405347) (lf 3691405347)) (node (lf 48934106488855) (lf 1022431476434206768) (lf 48934106488855) (lf 48934106488855)) (lf 8389566517)) (node (node (lf 1677910037) (lf 1117018060839911524) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 9371927887421373104206) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909938767) (lf 6789095450437302304780) (lf 52232909938767) (lf 52232909938767)) (lf 14093884496544902398014)) (node (node (lf 55528894308389) (lf 131953878499386) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 9371981942711529554020) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 8560027921910960783380) (lf 128108608413863) (lf 128108608413863)) (lf 3457327))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (node (lf 103915728511117) (lf 9371756733043346669614) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858267791) (lf 1022413882771505178) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 7231952435987167510576) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957263) (lf 125353251864630) (lf 5435957263) (lf 5435957263)) (node (lf 93091568007182266614972436) (lf 9372026952319524274228) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8191327264458147414166) (lf 1022435875286089788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8523800679)) (node (node (lf 14563877013) (lf 1135039056419192944) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860085) (lf 1080987063388209236) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 6789194529629104635916) (lf 1843297) (lf 1843297)) (lf 2072817)) (node (node (lf 8412526040113556504708) (lf 16643981396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 1022399588180606988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 6125012669280108625942) (lf 66527500738633) (lf 66527500738633)) (lf 3440955))) (node (node (node (lf 79791760605869320014184452) (lf 16912523388) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169870) (lf 1135002771931168814) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716465226540187664) (lf 1130506871300915232) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175177937) (lf 7969930291925018607676) (lf 16175177937) (lf 16175177937))) (node (node (lf 14027202705) (lf 1144016568860000314) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 1035953265466703926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043033) (lf 1022435875957178438) (lf 136903762043033) (lf 136903762043033)) (lf 13872496543863466033208)) (node (node (lf 2214813717) (lf 98967723868206) (lf 2214813717) (lf 2214813717)) (node (lf 16980091061) (lf 9298140915524447191126) (lf 16980091061) (lf 16980091061)) (node (lf 15101272225) (lf 6125012664882062114830) (lf 15101272225) (lf 15101272225)) (lf 3293449)) (node (node (lf 2751782949) (lf 139653010145376) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 1022399588314824718) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 6936768489915630878746) (lf 909411) (lf 909411)) (lf 3342663))) (node (node (node (lf 1006739467) (lf 810743599364210734) (lf 1006739467) (lf 1006739467)) (node (lf 11215841098488869093392) (lf 837768490630168628) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 1044959919126413348) (lf 14698602707) (lf 14698602707)) (lf 2007219)) (node (node (lf 99516071190675) (lf 1080981567373705302) (lf 99516071190675) (lf 99516071190675)) (node (lf 11511025036863824265240) (lf 9298167921729048674362) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389402715) (lf 5903624713299868942348) (lf 8389402715) (lf 8389402715)) (lf 9187586568371679461560)) (node (node (lf 4093812749) (lf 136351522422836) (lf 4093812749) (lf 4093812749)) (node (lf 1564861) (lf 9298239996915272777818) (lf 1564861) (lf 1564861)) (node (lf 128108474179749) (lf 6936669407425293664276) (lf 128108474179749) (lf 128108474179749)) (lf 3293463)) (node (node (lf 15637749925) (lf 9371729710346070769708) (lf 15637749925) (lf 15637749925)) (node (lf 1695947) (lf 1022401787740766228) (lf 1695947) (lf 1695947)) (node (lf 1941613) (lf 7674674284960909033504) (lf 1941613) (lf 1941613)) (lf 3359079)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 9298185928430976794668) (lf 1417261) (lf 1417261)) (node (lf 129755929673868) (lf 1022420479572934678) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584210991) (lf 7231952429390097743908) (lf 7584210991) (lf 7584210991))) (node (node (lf 81605370723237347941498886) (lf 1026919680013271092) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824099) (lf 9298167918430513791028) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 1022420481854636088) (lf 122610110882003) (lf 122610110882003)) (lf 16980582645)) (node (node (lf 2214797333) (lf 1144039658134208519) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648923) (lf 1008923970718318676) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025195735) (lf 6493974566855176880140) (lf 123710025195735) (lf 123710025195735)) (lf 17114718431)) (node (node (lf 88255274414891845003001860) (lf 13825114190) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 9372063007504822370404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 6936768486617095995412) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309873))) (node (node (node (lf 319495) (lf 11543814188) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 1116988373153005614) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609439662223) (lf 1022421579353014298) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762097385646) (lf 7305757426680649449520) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3288604689) (lf 138547391594550) (lf 3288604689) (lf 3288604689)) (node (lf 103915996995733) (lf 1116994970222805046) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 1022425979815510078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986798647)) (node (node (lf 7969822190145161576596) (lf 1144050653720461432) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094074925) (lf 1080989262411497556) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018385) (lf 8560081960708442816524) (lf 53332690018385) (lf 53332690018385)) (lf 2040033)) (node (node (lf 56628540153895) (lf 136353804124246) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023109831) (lf 1022408384273760268) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608659657) (lf 7969714098252183502870) (lf 128108608659657) (lf 128108608659657)) (lf 3350935))) (node (node (node (lf 1646727) (lf 810742499852582956) (lf 1646727) (lf 1646727)) (node (lf 97318524477583) (lf 8412724199592309817390) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948559) (lf 1022431475360464928) (lf 16174948559) (lf 16174948559)) (node (lf 132506789224625) (lf 8560262142076933308496) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10134659219) (lf 123154228576340) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 1135039055815114806) (lf 34638441930775) (lf 34638441930775)) (node (lf 1117012018962432152) (lf 1022435876628267088) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 136905775456441)) (node (node (lf 1812111373) (lf 119858445107246) (lf 1812111373) (lf 1812111373)) (node (lf 1564735) (lf 8486529212276024311894) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 7969714093854136991758) (lf 843875) (lf 843875)) (lf 3162383)) (node (node (lf 3288670245) (lf 139653278580836) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 1022408384407977998) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 8560136011600552755226) (lf 1958125) (lf 1958125)) (lf 3342673))) (node (node (node (lf 11476770955) (lf 95666437783598) (lf 11476770955) (lf 11476770955)) (node (lf 132503030849709) (lf 1144013269854765108) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 1022421580158320678) (lf 14698569875) (lf 14698569875)) (lf 2056403)) (node (node (lf 98966046916740) (lf 1135024762902249558) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416622761) (lf 9372026955618059157562) (lf 12416622761) (lf 12416622761)) (node (lf 1024091) (lf 6789068428839538032652) (lf 1024091) (lf 1024091)) (lf 2072827)) (node (node (lf 1297089471455625232) (lf 688182) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564849) (lf 8855464099248444571744) (lf 1564849) (lf 1564849)) (node (lf 8707908163813707907236) (lf 6493974571253223391252) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244321)) (node (node (lf 1400875) (lf 9371756731943835041836) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 1022413882368851988) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 7969840204539308245024) (lf 8389501029) (lf 8389501029)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (node (lf 3959775243) (lf 9371783753541599313964) (lf 3959775243) (lf 3959775243)) (node (lf 14027415749) (lf 1022424877485293588) (lf 14027415749) (lf 14027415749)) (node (lf 16175177901) (lf 7969930276531855818784) (lf 16175177901) (lf 16175177901))) (node (node (lf 7453250302387237781643) (lf 1116988374025961518) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879686289) (lf 1008905279020630068) (lf 11879686289) (lf 11879686289)) (node (lf 5973385285) (lf 1022439172344627238) (lf 5973385285) (lf 5973385285)) (lf 2007157)) (node (node (lf 84023517546404981246148614) (lf 1117015861816655968) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16711622809) (lf 8265105228598277226574) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 8191020978444014092300) (lf 1826911) (lf 1826911)) (lf 14020088513050675347516)) (node (node (lf 11476967587) (lf 16643981366) (lf 11476967587) (lf 11476967587)) (node (lf 1548449) (lf 9371981940512506298464) (lf 1548449) (lf 1548449)) (node (lf 108203214782563847118798918) (lf 7969714097152671875092) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 9372026947921477763116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 1022435872735952918) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 6789194543922755797030) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842263877932630150) (lf 1144013270325116980) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 9298185932829023305780) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 1022431476971077688) (lf 119311441649815) (lf 119311441649815)) (lf 16443547829)) (node (node (lf 5973155865) (lf 1117019160485757030) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029082) (lf 1135024762163740756) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612375) (lf 7969714092754625363980) (lf 140202699612375) (lf 140202699612375)) (lf 17114800369)) (node (node (lf 99517413531813) (lf 139651802185806) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 9372063008604333998182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 8560117993903508357140) (lf 62129454243941) (lf 62129454243941)) (lf 3473719))) (node (node (node (lf 1630343) (lf 1089620) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 9297996778346138517550) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781587041621250719886) (lf 1022439171539320858) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510795824) (lf 7969876242132420296752) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456911) (lf 102263507550266) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025301) (lf 139646433132598) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769429) (lf 1044959920871243838) (lf 66526963769429) (lf 66526963769429)) (lf 17114783959)) (node (node (lf 120409073868939) (lf 102266124582956) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107381) (lf 1135033558256894036) (lf 12685107381) (lf 12685107381)) (node (lf 53332287299617) (lf 7969840193544191967244) (lf 53332287299617) (lf 53332287299617)) (lf 3326211)) (node (node (lf 88859811120685952419553286) (lf 136354072559706) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466157489704943750) (lf 1022424876948422668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579048063144) (lf 6936696432321592819738) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293509))) (node (node (node (lf 1253521) (lf 1008900883457245228) (lf 1253521) (lf 1253521)) (node (lf 8781442908838841073806) (lf 9298194936729743179822) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948497) (lf 1022418281489170468) (lf 16174948497) (lf 16174948497)) (lf 974947)) (node (node (lf 12013723795) (lf 131950321729620) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 1035930175722389562) (lf 1515577) (lf 1515577)) (node (lf 122610245001371) (lf 1044959923018727518) (lf 122610245001371) (lf 122610245001371)) (lf 136905641238745)) (node (node (lf 499739) (lf 139649654702126) (lf 499739) (lf 499739)) (node (lf 12819325103) (lf 9372081014206750490710) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 7969930266636251168782) (lf 1876069) (lf 1876069)) (lf 3195157)) (node (node (lf 7046897705) (lf 139654083887216) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 1022424877082640398) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 7010510433512864399392) (lf 1958091) (lf 1958091)) (lf 3277145)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 1080958476085788716) (lf 11611234443) (lf 11611234443)) (node (lf 14027366541) (lf 1022439171136667668) (lf 14027366541) (lf 14027366541)) (node (lf 2072813) (lf 8560262115688654241824) (lf 2072813) (lf 2072813))) (node (node (lf 11610988683) (lf 1144009971319816199) (lf 11610988683) (lf 11610988683)) (node (lf 3691421747) (lf 1135006070466052148) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1130506872374657072) (lf 1761367) (lf 1761367)) (lf 8121131061)) (node (node (lf 117657945956486) (lf 1035953267681312868) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124558541550665770) (lf 9298122896727891165262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690001999) (lf 5903651734897633214476) (lf 53332690001999) (lf 53332690001999)) (lf 2089087)) (node (node (lf 12013887651) (lf 117660227125306) (lf 12013887651) (lf 12013887651)) (node (lf 1450145) (lf 9372081019704308629600) (lf 1450145) (lf 1450145)) (node (lf 131407277777095) (lf 6936714443421567451156) (lf 131407277777095) (lf 131407277777095)) (lf 3375405))) (node (node (node (lf 565253) (lf 3539325) (lf 565253) (lf 565253)) (node (lf 103915460059277) (lf 8264952088618760306734) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609573945547) (lf 1130491477735243802) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175194287) (lf 8560118003799113007142) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973581) (lf 117656670355510) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 9298194940028278063156) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 1022424880169648188) (lf 122609976533143) (lf 122609976533143)) (lf 8121147495)) (node (node (lf 14563877015) (lf 1144040758115811430) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 1135026961187029076) (lf 1548349) (lf 1548349)) (node (lf 1144037465621479638) (lf 6789140486433576091660) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 16980582641)) (node (node (lf 6641602578041397330052) (lf 15301640276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 9372081032898448162936) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 8560145015501272629268) (lf 66528037642343) (lf 66528037642343)) (lf 3309881))) (node (node (node (lf 598033) (lf 15033491552) (lf 598033) (lf 598033)) (node (lf 34637904994319) (lf 981880382318870574) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 1022413883174158368) (lf 1712209) (lf 1712209)) (node (lf 16175194321) (lf 8560145035292481929272) (lf 16175194321) (lf 16175194321))) (node (node (lf 14026940557) (lf 1080966174076698682) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 1080987063388209206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048137830297449857048) (lf 1022439174357893188) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 66527500640313)) (node (node (lf 119859250946186) (lf 136350985551916) (lf 119859250946186) (lf 119859250946186)) (node (lf 139100906021045) (lf 1135043453861691476) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321425) (lf 6124985643284297842702) (lf 15101321425) (lf 15101321425)) (lf 3211529)) (node (node (lf 1035923583082487942) (lf 126458870415456) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286983) (lf 1022439170599796748) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052578913616040) (lf 8560009910810986151962) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3227975))) (node (node (node (lf 1646745) (lf 1116987274514333740) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 9298276001523035996206) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1022425978070679588) (lf 6107603027) (lf 6107603027)) (lf 2023669)) (node (node (lf 7748434236364146507923) (lf 138546787287047) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 8265123232001670463546) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126020317460381850) (lf 6493893502061884063756) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 16712016057)) (node (node (lf 4093911053) (lf 119858847760436) (lf 4093911053) (lf 4093911053)) (node (lf 139650796044462) (lf 8486529214475047567450) (lf 139650796044462) (lf 139650796044462)) (node (lf 130307766132901) (lf 5903651739295679725588) (lf 130307766132901) (lf 130307766132901)) (lf 3211543)) (node (node (lf 15637749927) (lf 783720896786710572) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 1022439170734014478) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 6936768493214165762080) (lf 2056363) (lf 2056363)) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 8412724198492798189612) (lf 12550758563) (lf 12550758563)) (node (lf 114362766885004) (lf 1022407285433204758) (lf 114362766885004) (lf 114362766885004)) (node (lf 7584211047) (lf 8560081973902582349860) (lf 7584211047) (lf 7584211047))) (node (node (lf 43433863553039) (lf 98964972666932) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550840499) (lf 8486511179185817124916) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 972874283179769904) (lf 52232641372183) (lf 52232641372183)) (lf 7852564565)) (node (node (lf 2214797335) (lf 1135032459349426276) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 9298167932724164952142) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451415) (lf 6936669403027247153164) (lf 69825364451415) (lf 69825364451415)) (lf 14093884496544365527102)) (node (node (lf 55528894341157) (lf 136351925076026) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 9298240002412830916708) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 6494001592850987663380) (lf 131407143297191) (lf 131407143297191)) (lf 3178801))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (node (lf 130304007577741) (lf 837765192095285294) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606508239) (lf 1022418280818081818) (lf 131406606508239) (lf 131406606508239)) (node (lf 17114718415) (lf 8560118009296671146032) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731789) (lf 126452763508790) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025196665124454420) (lf 9298276004821570879540) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 1022439173821022268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8523800663)) (node (node (lf 12416458905) (lf 1144046255673950320) (lf 12416458905) (lf 12416458905)) (node (lf 4094124077) (lf 1135030259721961556) (lf 4094124077) (lf 4094124077)) (node (lf 6510338137) (lf 6936768482219049484300) (lf 6510338137) (lf 6510338137)) (lf 2072801)) (node (node (lf 8412526040113757855876) (lf 16912449620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 1022401787203895308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 7010456384819777716246) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473723))) (node (node (node (lf 1187975) (lf 16912539772) (lf 1187975) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 9298122879135705120814) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716473473078722576) (lf 1022421579755667488) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175177905) (lf 8191327249606954909756) (lf 16175177905) (lf 16175177905))) (node (node (lf 1204243) (lf 963883579015348302) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 1144039658134208566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117015867454570696) (lf 1022439174492110918) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 16712130793)) (node (node (lf 2214813709) (lf 11677384750) (lf 2214813709) (lf 2214813709)) (node (lf 16980091053) (lf 9371927891819419615318) (lf 16980091053) (lf 16980091053)) (node (lf 15101206689) (lf 7010456380421731205134) (lf 15101206689) (lf 15101206689)) (lf 3326217)) (node (node (lf 3288670247) (lf 126459138850916) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 1022401787338113038) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 7010555466210603302938) (lf 909355) (lf 909355)) (lf 3178833))) (node (node (node (lf 1812062219) (lf 95666437537838) (lf 1812062219) (lf 1812062219)) (node (lf 11216124826914795094032) (lf 1008905279020384308) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 1022413883576811558) (lf 14430134467) (lf 14430134467)) (lf 2023651)) (node (node (lf 810731505810817156) (lf 1135024762163740677) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94300641405253634983526424) (lf 9371954898024021098554) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 794715) (lf 6051198665889813790732) (lf 794715) (lf 794715)) (lf 1024123)) (node (node (lf 172045) (lf 138550545711156) (lf 172045) (lf 172045)) (node (lf 12819308721) (lf 9298276025712291807322) (lf 12819308721) (lf 12819308721)) (node (lf 134705543946405) (lf 7674539170375017906196) (lf 134705543946405) (lf 134705543946405)) (lf 3326231)) (node (node (lf 12416589993) (lf 810742496564248620) (lf 12416589993) (lf 12416589993)) (node (lf 1663171) (lf 1022405086275698708) (lf 1663171) (lf 1663171)) (node (lf 7584194661) (lf 7969822190140798730272) (lf 7584194661) (lf 7584194661)) (lf 3408231)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 9371972904725949218860) (lf 33538393350181) (lf 33538393350181)) (node (lf 129756332327052) (lf 1022421579084578838) (lf 129756332327052) (lf 129756332327052)) (node (lf 8523735143) (lf 8560118002699601379364) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961593105863934074886) (lf 1080962875541815348) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12550824083) (lf 9371954894725486215220) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1022421581366280248) (lf 122610110881991) (lf 122610110881991)) (lf 16712114405)) (node (node (lf 3825410069) (lf 1144039658738401380) (lf 3825410069) (lf 3825410069)) (node (lf 103916399583387) (lf 1026938369496236116) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195727) (lf 6789122472035066576908) (lf 123710025195727) (lf 123710025195727)) (lf 17114587327)) (node (node (lf 88255274414894044227608580) (lf 119860592590926) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 9372081021903331885156) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 7010555462912068419604) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375413))) (node (node (node (lf 581639) (lf 11678031918) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 1135002771930923054) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 1022424877887946778) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 7674692308155511570480) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 139646432886789) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447589) (lf 1144016568389681206) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 1022431477373730878) (lf 1777753) (lf 1777753)) (lf 17114800375)) (node (node (lf 1269787) (lf 1144050653250650119) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 1117018059967332436) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690018337) (lf 6936804511016068513804) (lf 53332690018337) (lf 53332690018337)) (lf 1974497)) (node (node (lf 56628540203047) (lf 138552827412566) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 1022413881831981068) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803301) (lf 6936768487716607623190) (lf 136905372803301) (lf 136905372803301)) (lf 3547567))) (node (node (node (lf 1187973) (lf 94566925910060) (lf 1187973) (lf 1187973)) (node (lf 105015240155279) (lf 8855446057362144362542) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448465) (lf 1022435873407041568) (lf 14027448465) (lf 14027448465)) (lf 16174948529)) (node (node (lf 10403094675) (lf 123154362794068) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 1144046255204073526) (lf 31339772698647) (lf 31339772698647)) (node (lf 9150593986187843141784) (lf 1022439175163199568) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 136905775325369)) (node (node (lf 4093861909) (lf 123156980039726) (lf 4093861909) (lf 4093861909)) (node (lf 34638576148527) (lf 9298185951520720978006) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876195) (lf 8560009904213916385294) (lf 1876195) (lf 1876195)) (lf 3244303)) (node (node (lf 3825541157) (lf 136354877866086) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 1022413881966198798) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 6493992592248802672672) (lf 1941731) (lf 1941731)) (lf 3424599))) (node (node (node (lf 13624254603) (lf 1008901982968873006) (lf 13624254603) (lf 13624254603)) (node (lf 11879702697) (lf 8264979113515059462196) (lf 11879702697) (lf 11879702697)) (node (lf 5973385299) (lf 1022424878693253158) (lf 5973385299) (lf 5973385299)) (lf 1859795)) (node (node (lf 98966248267908) (lf 1008926172224684122) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416622745) (lf 9372062984415078187066) (lf 12416622745) (lf 12416622745)) (node (lf 8389402709) (lf 6936642381429482881036) (lf 8389402709) (lf 8389402709)) (lf 2089211)) (node (node (lf 15100813457) (lf 14362001462) (lf 15100813457) (lf 15100813457)) (node (lf 1564833) (lf 9298185957018279116896) (lf 1564833) (lf 1564833)) (node (lf 9003056068993060733092) (lf 6789122476433113088020) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178789)) (node (node (lf 3154485291) (lf 837764092583657516) (lf 3154485291) (lf 3154485291)) (node (lf 14698537163) (lf 1022418280415428628) (lf 14698537163) (lf 14698537163)) (node (lf 7315693613) (lf 8191201133424225517600) (lf 7315693613) (lf 7315693613)) (lf 3309929))))) (node (node (node (node (node (lf 548875) (lf 3408241) (lf 548875) (lf 548875)) (node (lf 11745468587) (lf 981879282807242796) (lf 11745468587) (lf 11745468587)) (node (lf 14027415693) (lf 1022425976996937748) (lf 14027415693) (lf 14027415693)) (node (lf 16980484325) (lf 8191291205416773091360) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 1135002772535476270) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 1026919677798547508) (lf 16174686381) (lf 16174686381)) (node (lf 5973385237) (lf 1044959919260631078) (lf 5973385237) (lf 5973385237)) (lf 8389599349)) (node (node (lf 10256777044238822162438) (lf 1135030260326170720) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1116994424494424216) (lf 8412679181188222074958) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332690034775) (lf 8559955859918876213260) (lf 53332690034775) (lf 53332690034775)) (lf 16980549821)) (node (node (lf 12013838499) (lf 16912449590) (lf 12013838499) (lf 12013838499)) (node (lf 12416589985) (lf 9298240000213807661152) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798886) (lf 8191075026037589147668) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162407))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651596) (lf 9372062976718496792620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232238784527) (lf 1022439171270885398) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449731119) (lf 6936768496512700645414) (lf 7449731119) (lf 7449731119))) (node (node (lf 927837190414786694) (lf 1144013269854748679) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 33538930286629) (lf 9371972909123995729972) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631495) (lf 1022439173552586808) (lf 122609976631495) (lf 122609976631495)) (lf 1135043461982748852)) (node (node (lf 10268893333) (lf 1135033558861054054) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 1008926169741606996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699612367) (lf 8191075021639542636556) (lf 140202699612367) (lf 140202699612367)) (lf 2089209)) (node (node (lf 125905692598437) (lf 14362001492) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565910847266820) (lf 9372081023002843512934) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 66527500755045) (lf 7010609506107596963860) (lf 66527500755045) (lf 66527500755045)) (lf 3178809))) (node (node (node (lf 139271) (lf 1106004) (lf 139271) (lf 139271)) (node (lf 1433647) (lf 9371783754641110941742) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 1044959918455324698) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488242360368) (lf 7969930285327948841008) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14026940559) (lf 981886982274367546) (lf 14026940559) (lf 14026940559)) (node (lf 103915996881045) (lf 1008926169741606966) (lf 103915996881045) (lf 103915996881045)) (node (lf 103971162662587912732344344) (lf 1022425980218163268) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16577781975)) (node (node (lf 102264984453258) (lf 11543412780) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685107373) (lf 1117024657037197396) (lf 12685107373) (lf 12685107373)) (node (lf 123710025179345) (lf 8560136003903971360780) (lf 123710025179345) (lf 123710025179345)) (lf 3416479)) (node (node (lf 783718705347707014) (lf 138553095848026) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1646665) (lf 1022425976460066828) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 7674566195271317061658) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342661))) (node (node (node (lf 1384593) (lf 1026915281966759980) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651726) (lf 9371981913024715604014) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855446076609906933904) (lf 1022420480512458788) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 974899)) (node (node (lf 14161207443) (lf 136348368306260) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 1080966172667183162) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126021967331868874) (lf 5460875833932270125068) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 136905641238713)) (node (node (lf 2214764557) (lf 12080037940) (lf 2214764557) (lf 2214764557)) (node (lf 17114325179) (lf 8855446081551400173658) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 5903633724897170210836) (lf 57731139018789) (lf 57731139018789)) (lf 3277077)) (node (node (lf 11342766245) (lf 138555109113976) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 1022425976594284558) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 7674593220167616217120) (lf 1958059) (lf 1958059)) (lf 3342681)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 11745452195) (lf 1135001672419541036) (lf 11745452195) (lf 11745452195)) (node (lf 15906513037) (lf 1044959918052671508) (lf 15906513037) (lf 15906513037)) (node (lf 16980484269) (lf 6789194542823244169252) (lf 16980484269) (lf 16980484269))) (node (node (lf 11611021453) (lf 1144009971924451374) (lf 11611021453) (lf 11611021453)) (node (lf 3959857203) (lf 9298122882434240004148) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1022421580829409328) (lf 52232775721031) (lf 52232775721031)) (lf 8389566565)) (node (node (lf 117657878806662) (lf 1080989263820882020) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178124558541550665754) (lf 9371909873022863589454) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 6051225687487578062860) (lf 69825498701911) (lf 69825498701911)) (lf 14093884496544902529118)) (node (node (lf 8338730055520019054755) (lf 123157785346106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 855787295642878112) (lf 9150621013826612281444) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 135805324288199) (lf 7010501419716539875348) (lf 135805324288199) (lf 135805324288199)) (lf 3391789))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 103915728511141) (lf 8855247898978539700270) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945543) (lf 1022407285701640218) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114718439) (lf 7969930279830390702118) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731791) (lf 123154228576310) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337380) (lf 9371981916323250487348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068439) (lf 1022425979681292348) (lf 135804653068439) (lf 135804653068439)) (lf 8121147479)) (node (node (lf 10805780629) (lf 1144040757645852679) (lf 10805780629) (lf 10805780629)) (node (lf 33539064504365) (lf 1026943867054456916) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144037465621479630) (lf 7010501415318493364236) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 16980582625)) (node (node (lf 8412490009117514285188) (lf 15435874388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 1022395190134030348) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 8560226080294565445652) (lf 66527500755017) (lf 66527500755017)) (lf 3359035))) (node (node (node (lf 335897) (lf 16107217008) (lf 335897) (lf 335897)) (node (lf 34637770711055) (lf 1008901980485746734) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 1022418281220735008) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194289) (lf 7969849227131725791292) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879587985) (lf 1116994971095728186) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 1135030259721961526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509721) (lf 1044959921273897028) (lf 123709622509721) (lf 123709622509721)) (lf 13872496543863466164312)) (node (node (lf 981886983751221386) (lf 138550008840236) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100906021037) (lf 1144052852273938516) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321377) (lf 6493920524759159963662) (lf 15101321377) (lf 15101321377)) (lf 3227913)) (node (node (lf 1035923583015338118) (lf 136354475212896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028807) (lf 1044959917515800588) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 7010510430214329516058) (lf 909421) (lf 909421)) (lf 3260743))) (node (node (node (lf 1646761) (lf 1135001673023848492) (lf 1646761) (lf 1646761)) (node (lf 62125695688749) (lf 9372062977818008420398) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107586627) (lf 1022431475628900388) (lf 6107586627) (lf 6107586627)) (lf 2007267)) (node (node (lf 5704687637) (lf 138547525812308) (lf 5704687637) (lf 5704687637)) (node (lf 66524279136281) (lf 9298140900131284402234) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956382669815962) (lf 7010402336126691033100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16711884985)) (node (node (lf 270349) (lf 123157382692916) (lf 270349) (lf 270349)) (node (lf 12819341497) (lf 9298185953719744233562) (lf 12819341497) (lf 12819341497)) (node (lf 134705812644037) (lf 6493947549655459119124) (lf 134705812644037) (lf 134705812644037)) (lf 3227927)) (node (node (lf 11879653541) (lf 6862972516317008347180) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 1044959917650018318) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 7674638256163890004000) (lf 1663147) (lf 1663147)) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 8855446056262632734764) (lf 12550758539) (lf 12550758539)) (node (lf 1062963874826322060) (lf 1022408384944848918) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 8523751535) (lf 6936804524210208047140) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961448974183116652550) (lf 981883683739484212) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170915) (lf 8855446060660679245876) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 1022439173015715888) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7852564533)) (node (node (lf 3825410071) (lf 1144039658134208517) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559963) (lf 9371954909019137376334) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451407) (lf 7969687071156861091852) (lf 69825364451407) (lf 69825364451407)) (lf 115457101795695841518534718)) (node (node (lf 88253503491431971867082756) (lf 138550948364346) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 9372026978707803340900) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 7010510426915794632724) (lf 135805189808295) (lf 135805189808295)) (lf 3211569))) (node (node (node (lf 122887) (lf 3473791) (lf 122887) (lf 122887)) (node (lf 103915460010125) (lf 95663149203502) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945487) (lf 1022420479841370138) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718383) (lf 7010609521500759752752) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 131950321729590) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 9372062981116543303732) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1044959920737026108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523800631)) (node (node (lf 14563942553) (lf 1135043454465704056) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860077) (lf 1144037459110920276) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338129) (lf 7010555458514021908492) (lf 6510338129) (lf 6510338129)) (lf 16712081633)) (node (node (lf 1368103) (lf 17046683732) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 1022405085738827788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404901) (lf 6125039690877872898070) (lf 132506789404901) (lf 132506789404901)) (lf 3522875))) (node (node (node (lf 1253511) (lf 17046757502) (lf 1253511) (lf 1253511)) (node (lf 97318524510351) (lf 8265123225404600696878) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448521) (lf 1022424878290599968) (lf 14027448521) (lf 14027448521)) (node (lf 16175145169) (lf 7969930293024530235454) (lf 16175145169) (lf 16175145169))) (node (node (lf 1543675923) (lf 1135020364721520718) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 1117019159478976566) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008925627905540248) (lf 1044959921408114758) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 16712130777)) (node (node (lf 4093911067) (lf 102266258800686) (lf 4093911067) (lf 4093911067)) (node (lf 139100905971885) (lf 9298167937122211463254) (lf 139100905971885) (lf 139100905971885)) (node (lf 1013431976446263456) (lf 6493974567954688507918) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195149)) (node (node (lf 3825541159) (lf 136354743648356) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 1022405085873045518) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 6936804518712649908250) (lf 811051) (lf 811051)) (lf 3211601))) (node (node (node (lf 9597722763) (lf 837765197128482862) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914660876304) (lf 1080962874132054068) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134419) (lf 1022418281623388198) (lf 14430134419) (lf 14430134419)) (lf 2023635)) (node (node (lf 83572884127876) (lf 1135024762768031830) (lf 83572884127876) (lf 83572884127876)) (node (lf 11511308765289750265880) (lf 9371972912422530613306) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8389353557) (lf 6124985642184786214924) (lf 8389353557) (lf 8389353557)) (lf 1040507)) (node (node (lf 499733) (lf 139650057355316) (lf 499733) (lf 499733)) (node (lf 12819308705) (lf 9372081016405773746266) (lf 12819308705) (lf 12819308705)) (node (lf 9003074085041039229124) (lf 8191048004439824875540) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178785)) (node (node (lf 15637815465) (lf 8264952087519248678956) (lf 15637815465) (lf 15637815465)) (node (lf 1794251) (lf 1022407285298987028) (lf 1794251) (lf 1794251)) (node (lf 8389533805) (lf 7010609512704666730528) (lf 8389533805) (lf 8389533805)) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 9298194935630231552044) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1022424877619511318) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 8560136017098110894116) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198697611) (lf 1116991672560844852) (lf 113811198697611) (lf 113811198697611)) (node (lf 837768498751226002) (lf 8486529193584326639668) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653084887) (lf 882806688678707256) (lf 135804653084887) (lf 135804653084887)) (lf 16712114357)) (node (node (lf 5972893717) (lf 1080990363332509798) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276699) (lf 1035945568885194836) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025162959) (lf 6936696424625011425292) (lf 123710025162959) (lf 123710025162959)) (lf 9408965512754617893054)) (node (node (lf 99517413499043) (lf 123159127523406) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042054213) (lf 9298240003512342544486) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 7969786154746709934100) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391797))) (node (node (node (lf 1171591) (lf 12080685108) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 1144009971319881774) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131406606491791) (lf 1022425977399590938) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129454063665) (lf 7969840213335401267248) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 139646903238710) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 123151745450038) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348821) (lf 972881979761164350) (lf 53332287348821) (lf 53332287348821)) (lf 16712130791)) (node (node (lf 6107389979) (lf 1144052852743716988) (lf 6107389979) (lf 6107389979)) (node (lf 8389107765) (lf 1135032458745249876) (lf 8389107765) (lf 8389107765)) (node (lf 6510288977) (lf 7231952416195958210572) (lf 6510288977) (lf 6510288977)) (lf 1144052860462170336)) (node (node (lf 88858040197222780681601030) (lf 123159932829786) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 1022418279878557708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 8560136009401529499670) (lf 136904835899593) (lf 136904835899593)) (lf 3178821))) (node (node (node (lf 1253509) (lf 837764097616855084) (lf 1253509) (lf 1253509)) (node (lf 105015105872015) (lf 9298167915131978907694) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178595529) (lf 1022439171941974048) (lf 132505178595529) (lf 132505178595529)) (lf 8892402629997261095088)) (node (node (lf 12013707411) (lf 125353251864660) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1144050653250650166) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454455960) (lf 1044959922079203408) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 16712114409)) (node (node (lf 221205) (lf 131953073193006) (lf 221205) (lf 221205)) (node (lf 69823216705591) (lf 9298194958719975735382) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 6936723447322287325198) (lf 1892579) (lf 1892579)) (lf 3260687)) (node (node (lf 7046766629) (lf 138553901154406) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 1022418280012775438) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 7010501426313609642016) (lf 1941707) (lf 1941707)) (lf 3178841))) (node (node (node (lf 10403045515) (lf 1026916381478387758) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 8855274923874838855732) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369477) (lf 1022425978204897318) (lf 48933972369477) (lf 48933972369477)) (lf 1859763)) (node (node (lf 1237015) (lf 1135026961791287386) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 9372080998813587701818) (lf 16711622837) (lf 16711622837)) (node (lf 794709) (lf 7010429357724455305228) (lf 794709) (lf 794709)) (lf 2056411)) (node (node (lf 123156108083344) (lf 14630469686) (lf 123156108083344) (lf 123156108083344)) (node (lf 12685090977) (lf 9371972933313251541088) (lf 12685090977) (lf 12685090977)) (node (lf 9003074083391570215076) (lf 6936696429023057936404) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195173)) (node (node (lf 3959791659) (lf 94563637575724) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 846758100450377748) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 8560136014899087638560) (lf 8389500973) (lf 8389500973)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p25621 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d567138e3105ba36f230ec61d0b0d0e5e2158397077d3d4e01f804304c93d464d18519137908962fe819504493d3e4e8850b138d2d5e2b185eb036208fa58acb150a22143c5864b15962a14645ab4f4d8c4a18745324f4b8c560fcc2234d0582d605bc682401780b2005c0d84d819a4205d46c04013802600540a44f4985fe0b2a3a4c6f50e913d1e28188f09e8b0e1c1314f4386c20d7445f4f4190ba21641ae885e9e7b156c31086bb1e793cfe28188aa9e730d8479c4f3d837a161a79dc28704893ce631287118dea1c4279bc68f0bf61c1637a87049e6b0a1c105823e9e6700bc01a846308393b3e0ad8c2a9cdf14044574e4b840239ba697c031005e00cc69747118e0a3b3c3884ddf8f5e347c0ad8dc48f5f054c0b38d148e931d243d747f1806200cc3f84d8f8df208041ae830c9a5f363c6ef81671a5d36ae6d582ab1c953c960ca8c6696b3074c643425784ae097419545bd8c52166a2bbc55d0d3a16f42bb47f185fe0b423adc80d0fe1026601b881f0eb602625aac0370131161630e85848e9f20543a78052962f3c940294b138d1e17ec2ac82d1059e0644196856b0e0a1fbc40e8828961f1f7c3b5c81f0ed52356212849311a91dee3bd876e8ecb20843b24b0593f60ccc502451381ae040a283c5130a0e14242858b0e8a272c1458b851316b12c1628a851716092c46588851916a114365aa850d16253cc6287851116053cbe09681088f531ea43cc4f2d851e0a4453c47a3903a1e8a408c81d102219aa3cfc8270f3d1f8e40f875a8faf1f8c3bdc8150ef51d5e3eb88210ead3cae1af836114793ca619b833310b53c9e06880708ea3014c3a887e49e4b1d3c40a87d88f0320543c0491d923224740384f23818e01c20a6c13900e1052e0a6801902953c8613d8f1f8c5a099a1ccc47307320ef278ec1db032d3c6e37f863507fa1c7c33b84e69e333c2c27685f108f611e4106820900493c5e14e829b07f13c5637c835f1de91f7640e87dc8f6f1ef43db4f1384f2098a768c27904cd1fe640687f8905f1be41af8ed08e2320bc3d786678dee1c44333830c9e233a3c4114f0f9dca17c2769c55b1da53c36359861d0e1d3c2e2f4867d09d93c2622d84449e0f0fcc2094f0587d201c272fc7011cba0ca472f829b053a3b9a781c75100a5397638085ef042a085c72e47a9902a1ea23d6c7e90f593c062c985c89003185c38745d990021762778c3fd1de1209623c802489d31c04274868106551d1e3a388248e931d2441187049dff1c041088365064d3bf6380821106d618dc19186790e3d1c5637b87149df71c0410b814506513be6034806d02fd1c2e380870a9def18ac75a4ef58d6e1c4a26cc0e3021d135630b86b70e1d12e626a806d09b112ce25c867709653bce31286f70d6e0d8c3884ef18c5617c21fdc3ff07f60092777c6f70d661874388458b8ab6162a776c55f0c620eec36385a09dd707b40f385789dd3157c2b181c88fff1d243ff85d89dcf100c200802487f30fe41fa8024956b0d3c307823c95332a6439a8ab48fef1fdc41a4ee58ac2158c0124e1983ca077c70c4ee39cc22012770c6111d693b7e37b87109dbb18242f84edb8aba1a8430385788317062c0e74ed98422099a76bcecf105d1fde40e87f69dab07f413782509da70ec42c54ed185220c32387c6f70e1d3b3e41888228f2720343c94ecd838e18cc0e54ecb8086071c31982588f570bdc02987ab0ea3200c3a84ec987260efa16ac03303ce060c0d842cb859619cc16a4091805e08cc0484ec781c2037c3414ec5852a0c8a24dc49b093e1a0a761c031026201c2255c59307c612aa2cac55f0b2a17c2760c183035e06b475fc6a5059d3af60c181ae9d770b3c165869f0d4a07cc2e44eb9808a0e5c1f983bc82a33ad42f886ff02a13ade0f481e704790f161e2843907860f042178393082510e61ee83df08250f1621c83c49d6b1c0410585f09d6304e41f78eb09d6718c41f985f08957010c2554eb1808607ac03840f581ba03d2757c1e105e53ab60a3814906423aae27285f09d53037409880f49d4f081c3088ea587ee17c2255c1cb00460f02253c4ab094e1a0a751c3df085e119a750c04507c601c274fc3070b7206c274ec2371d2d3a6e74b861104793a661f686ed0cae172a74bc02f01211dfe410877e870f010c74b425983ce09621bfc377070e0dfc71b42598086060c0e5400584b2001274bc1cb002201c2002c04303d20732000c007000a000402983b30e961f2640f87c886070c0c18280709d2b0fb40384e9381b603ea748c63908953a3e41887ae9d1b1bdc14886b7062a39dc38845c58b8a13ba745c4ff16813a26380820b068e0c9a743c60f06aa0902742c29505a53a0e2ae85768e170c9419386730bc21c2a740c6ff07ee13b273fc6fb0c1a0fdc385867109d939f619d81951cf703bc6c64e7985fe0b3a739c3a9004939c637f8e709cd71a4c2ff833d0e091ec637b8e730e92208c73587b10e8e20cc38987150cc2173c3824e6b861e198c7354e77906639d641387b09ce71bdc3d7882f061e199c3894e7188e60ff429184e69cdf0a3c1864e6d8df61c2a735c3110ba21c12734c3e90b95399e3ad881f0fa9399614d81ca9cc70e4c1ee869d07593986418882e9cbf13b434083289cbb13b42e2c47908f600921e2c3970789170e2e1806f0b89) (q (ReplayFast.packedGroup 6 0x119a04dc0730135404e2b783ac8cd301dc06080a28ccf398474786668ccb199433490119dbe403e73b830ca01b07bc0d8500b83e206ba804c115200603643ae876f02053c1601a8f04a00f1fa43685005816202bc6f7500380ea2d52800c0bd0166355a66fc3d719bd3ffe6698c830b06338a7fec7850e992e2e5c585a716fd3fee2ff86910e09209e1ee88269ff308242f84ff78fd220d20cbc181032d3fd611881ae9fe71a841d684129edf3a0c7b788269fe300d401784169fdf04cc07e4fed80d205fa7f5c67306513fa631885f09fcf01e40a44fe580fe05227f1c0ef05613f86108832a96c33f8459084c516c13f8626184bf168d1d5e3ab80889fbf038c0854fdd832215aa7edc6310d8e0eec2cc4fd9832a1a5c2b54fd7866620327eac3471f293f4e10382669fa31a943414fcf840e17c27e6c1ab05a53f2e25384449f9315941d14fc786361a0a7e2c3fb0be13cee3528f3a9f871b1c3414f898c623e227e0c6091f7f1a947414fbd8d3a3dea7ddc07700493ec61b28fb09f7306ac2bc4fb78fee3cf2313c2950649176631385d89f6b085c1934fb38b46166a7d8c2111f0d3ebe037806b09bd39e634f8e789f5b17bc1204fab85220c3a7d4c3f30a553e9e0f581cc9f4b019c035817e9f47168c2bc4fa1826a05fc03383069e1f05140a183211e1d3e7e1bd83229f3b0a541674f9b8252042224bc46b092d3e660d58f7d8c1615fa56dc06509bd2b0656087351efa2b6a560cacd09fe2b02188c1ff06213e5e31c85f09f2b082c1914f93852a1a0a58bcb1708a53e461058f869f1f01ec74b4f8d833e08f27c5c3f709cd3dee35f8f7a9f130eec2204f87868a3b127c2c3651ebd1ef63de87d89ef716e42cc859f0bb618cc7758f7b038d3e0e2d184bd0d9d3b5e76b87049f0318cc2cc4f7f830e06b27bec50315813dee0c185789ef30e4c1de4f778c5e1b0c2d0859903da17327bac1ed038d3dce1d087bb00a5125e26084969ee31b3c40bc7cf102d3dbe30483ab1d053db617282cc9e6b181c79a4f6b80fe02827b4c1f90b8d3d9e34485a70da13d961338269041e072a7b1c79b0e993d8609880f89ebf08441914f5d853e006c0a340a980fe02a27adcec701f13d6605d8f578e9a1e6c13a4f3b83560b3279ac6a11d053c7603f80a29e3311641f984409deb09fc13e8070814f031c0534ed581a205fa760c49d09b93a7e0fb85c69d1b0a1414180709c97038c0844b578d1613143674b138e9a1e6c13b4831896612c423b81088bb307f42ec44438bca110a413c3930781208609087aa903f130436746f58dea2c4a40ec6ff1e31206e0f88e9e902b15745ab45c58dfe1712409c0331d810f1602283c4901f0d7c746461d8ab6187212bc70104ad1ebe0b487ae901b1be472545138072144a2c2c55b0b09202e3028f3a9007181479a47fd80563c723f9c61b1da9162637b8ef48ad3156c2c443118df20c421d2c5590ad106660158198833700ac0cd41978056065a1d1c02d07450e8601683a0820f00b41d24089804e0222082c0390209040e01c8102820300e408340f18072040204bc02901e100de01b8096813700dc04d409d806e02720e0c03b0381070e01d81c2837f00ec0df43a7805a0e9a0cec02b0339071601d81c4876b00f41da43b7807a0eda1d9c03d07650ee601e83b88e271bdc38945878ab6161a3c7c8270f1d1fb641387ec8ea720c43a947cf90621fca3e1c8030f851e0e40187828ebf200c3af47cd90061f3a3b7c8150edd1ef640a87cc8f231ef43c845d9901a17623f7c80d10151fa640e881a8f4320743d047c7903a1fba3ddc7bb0f8d1f9e3dd87e68fb71eec3ed47d38f761f4a3e0c7e90ff91e6e3f4879a8f171fa43c547858fd21e123a1c8210e851ee641087c08f0f20843dc4741903e1d023aac81f0f0d19ae409866a8ea7203c33540538eaa014a3a6c75300a51d2e3a680528e8b1d2c029400b8e8a002a3a1c74300150c3637c830c862b1be418a430f8df20c3a189c6f906251c5e37b87168ad715642b54397808a0e5a797c0411e5d1fc634f87f08b7b157c2de4f4b88b63d2a799c6031e650e6602283989e43081c7904f1b8a4e3c6a0c5c04303153b2e0f38eca9d9b010c766409181960242775c55d1dd53b260228ec8956b082c55a44d980821362762c7011d893af60f38ebc9d5300c475444ab83da12aa07ac03101e93a660fc8e989d3b01e474e41c78086071a0e4c0430391072e02181ca839f010c0e743c1808a0f021dfc045077d0ef602283bc878701141e1471f8dfa1c7a0e6c043039906be01981ae9ccb010c73244eb8dfe13aa195c701065513be37f84ee89cf1bfc27344ed8dfe13b20c7c563031d0e6e2b0839a81f700c407d40f7806203da052c03f014902a601f80a88b43157c2d04e9380623a4a085c0410215043e020810e821b010408640a7807e029a050c03f0141028e01f80a281f300c407c41098082042207ec03101f915e62ae85788afb15742be459f8abe167a2cec55f0b39166e2af859a8b33157c2cc41ad806606b20dac033036906c601981b0836700cc0d943ad806a0eb2191c70106450c963808324864f1c0419343298e020ca2735c6f51cd515ee2ae857a8aff15742bf40178066005a2bbc6010aed3c2e37f8f0a9dd3010c7744e63806a398a3a0c741001511d623a84770049) (ReplayFast.packedGroup 6 0x458e36086bf07813dce01e83911ee5458615b81b080fb18c42cd407b80f601f42f84fdf89423f7a80dc3e9203542d60f390b4a2bf10945aa515d80d604321dac3910b060ed2044c07301113f7e0968fdea2b7030474b4757805e0324038445387a202cc039875708a545663dc87ca8c6b18d438f51578d0e1c1281cc357207145561e387bf2099408e24981029547075c55147d787d2408a263c7d7098d454e2b882d4a2a3008c00f83ad00da03e28a7c43b07794536296853107fa13b28a5c1d30302066a8a4c43b1e39451e23391458c06106a74ac0d31d293f261f68fc90b8d1ebe3d78cf102ae33f28a1c6a30d4206c28a0c49318511fb62b587ed0fe944ee2f5912f0aba44ec00b808d1dc944fe03f8ee4a01302bc804513b8bd644ea5fecc6718ca326c1568bfca27b02bc5f4513b8486403412051398c7e316a59cc5ad1671449608980d701e12a8e16c82f2953f15742af8a9f154616b45504b59a24a2d646395137855a065a89ac6590b8544ce091811b181544c60608077014144be019802f048544b62f5867f0aba158c3378241047a4334896500d8aba158c806512d859e06c2895c33115cd2ac609380db01ed2aae5588aaa98cf319c60082a717ed319e15482ab18cd44a663c82a917f1449e03581a501f932ce6588545196544960ef81d918c5448e016802b18d54486890816902ae2fca890cc0102a630da5e4c0b5017a2f2288bd1171782059c600511782d2445a88fc60f0cde0d54736511d8582440a88dc0770149446675b81caa22f05b45d85115a22a32640ea8c86a22b078c0ec8c74a1cf0f84873511382720f8426f511198ae054c61e4f698cb63da2887cc0709262fc2886cbf52217057c615510982b23112771c5f51dc52d0e09780fc967b2cf42d28b42961f040c58784c68f7b123c3de510781ba03ea558c5a51561441607a8057219900de3f18036a20715742b190d29703440c5bc85b11701440e2d385ad16f54406747879ca1ff30d461782ab17e543f621983bea1f7159c62b50f9822a040a87bc7c30ee143d601e8039184143ce2ae855f163e169c58e50f18cea19f42af8561096e12d421783bea1df157c2b181caa1c743b48718c5ca1db150c2a08cdaa1d715742b181f3036143a662b848918b9439e2af8561093a0f02872c2dd1825438e29f8c5aa19b00c486650e198e6303c1558ca8a1bf04c407e50dd80a61eec1d350db8aba157c02d80590b8d4366630815902d6433c6238c0f00ae03d286bc16b02de2ec2867c159219d435616a8262a1a707c40d84b118e1a141c58850d1989e31241558bf4984f33546708493184d433e623816b02de303c5e790cd81ba01e477250cb8aba157c036806b0b8d43261f6865b01a6119a863c6170d563b7a7dcc6a51f713c061f18f008ea31d4426347bd87ae14ec21183b30f7a1142862c5db0bc2099a861c3cd072212241db84c90f9a1f92860c2d5216a42fe3058e82a17b1d9404b4f0183da3c0285dc393075942e62cb81caa16f07ac0e5410b81b6049c08550b5830606b2859c0cb1d2d42c614d821506453dd62d08f750b3142be2bf81f31d0542b630882429f6b05147da43a58d120e92855c38f0db21b8c34150a98c061194853c0c9083142960618f6aa14717bc10a882509cd42861fb84eaa13f1adc76f4f8987e6116c7c4509d8bf6169c7b6509b9dae1c3a84cc68109c639741954f2f87763f6c84884bb0b423cbc0f69097803e071a84ac5250e3d424e1948373065542461dd86c70961423e2718e5ea11b16c4367508b8d4239b2759c55f1d65422641a87e90d9d20e63db88391dbd421e836856a8a37146c7c5481985323b1c169479f8f3e2062842cedf0baa0c32240c7a10fd2204415884810da51d4e36887e910110a961528752a10707cc0da50818b721bca83fc1ff061941f62d1826d0c853b8e30b86ab0b623b8c76f507b88b23c1a83cc1f30b8d3db641b88350eb61fa42b586d103223db283bc679059941ae83588369df706ac0d18e731df541d614a90749df70fdc77d841b0826033474b50759d0a0b3409880f6a0e706ac305823ca0e31fb44035007a00e20d2837c5b10ad641b436843a58b620e92836c7ed10313f763ad8fdca0d71fbc32150698cee1bca833c69306661c127dcc60b1f713b8e77186409d173a2c5c04fe987820ef475c8fe8a0cb039c0728682a0c701dc0608e970cd20284830c3f30c72410a82fc7550e89107624480d7012d105620e85df0829417614d82150651416e09780f6a0b3160c0e050578c1615e23aac755037e091c0504027804e02e43a2443d8b1a10f41df44a38b1e128c1e050558bc217bc20c5053826a030c78241938326041a828c6a50afd413e3e98774a09b1224224c3910741110e2218448a09718bc38f44dd80d61372824c06509b9411e0668466a08b176c2f28418a08718447e7504180de019c233503f81c63cba1e7c3cf0e9d40f62ef85ef047940ee17d838ea073183c81bc6a31cd940d6203840f0be140ce0fc83ef0de21732818c11f01ae124c082502f88660292816c299060d40ae26b8459077940a60748682859307cc00f8ec70592409e2b881b0a04b079c0e350238ae61732810c55109bd407e06e80f6a03b1bc4183501b8ae60eb280cc3bf0b6e119a80bc05700be01ac1038213035a0a6401250158cae))) (q (ReplayFast.packedGroup 6 0x16442c090271b36322c64685bb09b604dc6f686e70d0603ac36d46e781d21b6e0a98dd28b7703946de8051009e035424683b70fa61dd408142c1826e1d5a0dcc02102f638c40ee8e1103ca390c80d8e391b36075c71380e51b7a014402780d505420a641678ebb0d3e16042c98e3b0722112471f817d091a0edc3e587650916025a0bec4db026e0dda0bdc0e51b7a013c02581d101aa00840dc8e3b02f60a8414c82c10b76366c36d82d3203638e42248e3f02721bc407383ef091a137c8b5853302fa1dea36dc5bb1b360b040bd82a1037238ec0728dbd00421a7c35285711c72112471f813907de40cc39e84de8b770b040bd829903a2007c6458c8d01c20b148b786831c4e131e2c881ca8893013c20e84890ece1f0c22442c19c86077c708817b0582366c1c5837782d637b20ddc1671a69064e00c8e9682f7074400f8c8b191a131c0bd8e4303be07647088e27035a06c41bb81c71d9a182c1038241081217c20bdc4c7037238ec0728dbd00a2074400f80211916323429e8e3f0926064c2b2817b0396389c0e98e11203638e41c885bb1b36122408387bf0f921dac1db81bb206116ee0988ec70db60c1a0bdc0e51b7a38ec0e8853d1c7e124c028804f009603542c08f7b0b6e16ec1838065026a37b437383b9083e206c0bd87771c6f1dac811481b8a6615142338e3c8dcf1f4c3ba90228b330de471b419381ca36f40e8801f0042322c64681b11c22074c71381cb0b0216447638d9b0326413229ec1392039064e1c8805109260edc3e587650f72064a263c1b91c7603946de805103a2007c33684c70dce0c1c0368139026238fc6cd8493204e38440e98e270396160429e86a70b2b1ccc2e6453d8aca15bc71c839109120edc8ac8106898f074472181d91c4e072c76685988373074400f81b9098e390c0ef8e110a7a1a7434f81b08a7b06e40e8801f098e390c0ec8e2703961afc0e381df1c2216546458c8d1d8e14f40d681b106ee182c10383dd0482023c8b5453d83720a6473c44c78b2a06e436580e51b7a014402781d1001e007c0108c8b191a1b6c1f186e70de21de47638e3f1c4e366c0e98e11203638e424484c70b72206c8b082a1083a1d8c3b487e30fce14f426444c79c7e0394028804f0096006400a800f003e00846458c8d077e0f0420f848d08ea12d4264868308761f7c0748d610fc6131a3bcc5930395165618281b88a7b03946de804b0042322c646848d0922114c1de8e410b1e107c8a786831ac203ac263d0031ba506e678084c71b3606e48c044c783a2007c6458c8d02623b1c183916f2172389a0dccf0120a638fc0e88019002a003c00f8021191632340dc8475098e389c0e581c70b261b1c721868303be40b414c8e11035a06c41bb90170c1609042048594898f414c71f81b9091a3c04028804f009607440108c8b191a07640e98e431c22406c71c8489098e14cc2a2853d1c7a390432b84a71d46019481644c7898e05ea0dcc0e51b7a013c02581d1004242ac0bd87770ef21dac3b281b900da0f741838e3905421072855c5450a7a38f472083df085e0ef2780d0531c7e013c02581d11e020c1c0368131026a366c6f690bd215606e60728dbd01aa06e4720849121f106e601083bd083e03946de804f0096074406a801f229e10bc6b08e3d0a8a03c40bd87770fc6027412381b9217f071c71350bd9c7e03946de804f0096123428990ab8ed61ddc2a0817a9e0319c43368c8b191a0adc3528e1103a6077c7138f011c85414e0728dbd009e012c0e880d5002a003c09c83e1222601c426d853302fa12343bdcded21f21dec0bd444980a211220c9c051009e10742448192a09b38e42b8c3e90759114e1f183c086ef06b485f81b081cf04e437883ef09b5039607280e703a2114c718812b06ee0c1c1c585709027005400783e51e4d15c66458c8d06f242aa229c0db1b36038c6e984530252414a229c1e51c86074400f81d71c4e072c2c98e3b004207747088c8b191a16448329153203638e41c882a10b02036c6cd8051009e03542298e3f0912025c3b187c9076e123408644538042077470881e51c86322c64681d1003e075c71381cb0b2241948a9901b1c721a7c2b882e501b60394409821b0b2638ec6cd80e31ba60fbc8298015001e01c42e687570186034431e8d351ac238f4212845286ef04ac82680e7191632341bb8e2703a6384415b86c702190dde06d8d9b01c6374c1bb905382a637b2758d1771ac10dde0e8812b01b6460c721904d0b2638ec00f8ecd038e16041508d9b00a2013c06a8019002a003c1bb91850186028c829810d1d62107c71c848d1c7e0ee424490bd0f95461606d8d9b01c6374c00c8fd302b634d40648e96a307036c6cd80e31ba607948c18e30a09b074400f904d1c8607648bf504d8542036c6cd8051009e074406a8c8b191a461483286a50d3e41342e45187814635828c2c0db1b36038c6e980e50cda0b3c8c1c15323030e2c6f6504d87c60fbc1f48e3b1c7e38e424480970ece1f0c826517f8396389a8bec6cd22f914a636285290c6945f61c58e30a2f70f2c1d951798f5a1dca8bbc25f1c6d45d62a48e40a2e7418c6b05171872212541d9516f83ae074c71882c11c2145b603c8e9a879f00f41e7516b801e00540385169830e0a7a8b3cec701ed0ade16182b70d0545961e5842308a1) (q (ReplayFast.packedGroup 6 0x41405980891c7a3b340e38407208502766de809d004200e40288e43000238fc1ed80971b3600a40278015001e1dc43ba8f030fce02ac03882b71c8212440b58ded026a38c4366848709910ade1de842f229e38f40598d60813b00841de841f1b7a00e40288e43000238fc1ed80971b3600a402780d5003e040c07884911c8210bc8a78e3d1ac202cc3a287e3013a091c0e382b6800300046f682f182d6366a15bce271eaa01ce16f85988003025c0288e43009e0054007813701ce38f41ec81b91b7a00e415b8e3b000239042a582f10eae01c469a80ab0186009c6b087e3084a01cc5aa42f1826e3fb2000c2b71c7606e46de803900a2390c0738e3d07b204dc04b8d9b0052013c6458c8d092a108c00083e71c720e441d987c905831d1401380e581660392000c423092a00e40278015001e1d5c0388d350156030c01380011ac21f8c8af42b7837236f401c80511c86039c71e83d9026e025c0278015001e0f843ab80711a6a02ac06180271ac21f8c03982b71c82109c5aa42b787c204dc24e854b09ad06e615b8d9a81cf0fac07340979b360474718811b2301022609481351ea901466cd805106ee091400a8089090e38fa044c3ef058101466cd83771b3601440dc8dbd0112025c122c1751a6908ee11d85e10489025e0898e11009e035400c8015003e1d5c0648e97026a3a6c10d8e31040e0aac04b87670f06065c85f41b9802a038c6e9815302b637b469a81290ead01461e383e307da0fbc1f48e3b1c7a38fc71c811f00a206e46de405187de38fc1f48e3907c638ec1c883ed1c7a01a400c849300a21f248bd82c3883e10948c341b98052013c6458c8d01c6374c0ad8d3520c606e46b040899b3602246de82b781c616ea0dcc0b31ee505ee2458e3881cb45cc69a40899b36013c00c800f004203fc08980e51c760f8c0dc8e3901120f4c1e88e3f1c7a039c6f6817b1d4204e418087730f160adc6b08433077e02942c08593048e389c7aa81c4856f044c1e98e3f001e00841e88e3d07c6039c6f6817b1d420c043b8875f0946013400f8c8b191a059c69a840f056e107c2158431200617c46e9822b01d603a40d68fd1035d0ade0078ea107c6007c01083bd077e133c2c69019035e06ee115903482f70f4471e80cd0375039e09b80d122d502260728e3b07c6366c08980390052013c00a801f004205ec25182c300ca02ac3a2874f0ed61d6407382f11bda1d5c0618d351ac2022410d81ad035e0a6475f40e780320054007801f1916323437880e708ea0adc18342c387c6044c01c8029009e003c00f80211d4204e471883010ee61dc43d68f030db60b0c0d882a105e50c0609b8ded02720bc606a80ff21f203c424684ab1ea90b0e09b8ded07c602f40578e3d1ac210cc1de84cf203105ee0728e3b037238e46cd801f1c7e12240bd8565058606b41788e31060215b42b2848907c6044c01c8029009e035400c8021191632341d387bf0f721eec3b587e10e961da420e843d04563fa4246810505d6132221ecd35048202e405682071c7a40bc6b043018912044c01c8029009e02ac86e42f1803e06b42b28113007200a402790dd07c6003c0108c8b191a02ac75081351bda02d405e80af1a6a38f46b0822b087a40d2161c17b0aca366c0dc8e390912044c150841d0ece1f0c1d3417b81ca38ec0dc8e3907c6366c089803901fe00a402780d5003e06c41508299083a1d8c3b3876b1e0605ec75d85931eaa03c20bdc00f01563a8400f81b107c600846458c8d026a0c046f685c9017a02bc2c78e3d1ac20adc2198477077903966cd802105e2039471f817b02fb044c06a801f072212240be841d054206c42b281071c6e1efa0bec0d51c6e1d8a072c2f101ca366c08980390052013c00f8c8b191a0fbc0dc8e3907221b6c3a284490f9206c414c82c31d760b3c2c0869f076e12340be46db81fe0054007801f015601c409c81371c623d546f682db038e02bc75844498aca0e4408980390052013c02987bb07450bc61e481b91c7103966cd8113007200a402780e51c7e0fbc0dc8e3907220bc424a8e410db6014c3dd84490aca122c0834449803e11240d846db8032005400780ab00e204dc6f680bd015e38f46b08437014516ee0af8dd285e30e441f78039009e035400a800f020a0bc43b687710b021ee478180ab00e204dc6f680bd1c7a195c7e444c78ed60412224c2991b36039471f81b91c720e441f7811301aa322c64682c3059e3aec34f858105e2123424a917509710bc608282c9a09e0eda161c29907de006400a800f003e1bc407382c30b9211d47e141b98042406a072c01f004203940bdd01b1c710396818876d0eca044c0dc841d0aca0a840d8405187d2455471c404f803e074402880e51b7a05ec71881dd03ca3844721804f07c60fbc1f48e3b1c7e38e41648d9b08920a8417381b10aca06e2164c17b1c62079472181dd1c22075c71381d1003e322c64682c8809f05ec71881e51c86077470881d71c4e074400f8c8b191a013c164c4c70591013e0bd8e3103ae389c0e8801f009e072a0dcc489072240c487b8106809f00840bd8e3103ba38440f28e43203638e46cd81d71c4e03946de804f0b02164c71d81b91c7e112424982f1218506e6010817b1c62077470881e51c86406c71c81d71c4e164c71d8391003e07440dc81b10b72) (ReplayFast.packedGroup 6 0x18e405046d7807204643a745bb835a3efc0d745998d3a15e22c9c0c7086e3c7229dc6390889114629d842708a1152e06580e489b7399c22844cf8bb6179c11e44cb83ee3a52264c083010217c2255c0d303ee196c14444a3852e009223bc1832049112631583f30c0617c221ec5c50863050c012442b82523c9a211c7011f2510761ef83be84d301a4824426184d2179c13042538c36094a207c60721150f4676286a30bc239b21e3c2c106ff0dfc4d543b9906639d47d543a789d613b4239853086ff0b041bbc50313a10c0637f840f00f23c2c03d407d80fa104a17ac47b09cd0bc6365873e858706840c742c189fe06e215bc5610aba0eb2122c5610aba01b41d6422b81863c720dcc50113690676239852509cd066e1408f1e81c304bc07b901f01c213b2083c331061d040606480e580f23a5a027c4f5009d037e593850316d10276343909a81130804407407d8c223a5c20a405187161bca027c4fb09f22cd2014cf030fca132a013c443104e3ae43188446800300046de80db03710006000806b00de322c6468027091a00a408981170232366c7188e3f00a2136a014c027000201bc246806b005238fc26d86d7011238c4013848d000201bc03580291c7e136c36580ff009e03546458c8d00fa07b40f986e51eaa38447638d9b05560bd43d3876b01e101f6013848d000201bc0108e4301ca01f40f38e110202009c24680291c7e022472180e500020084037807d03ce041c02680df1ba638441e085811c6201ac26d86cb00ce013c00c8c8b191a16d43fd877f013a3b1c6cd82ab033a056c10d8e971a69041e010800100de009c24680e51c8600a471f806b020e0f648158e3c820f0004010806f004e1234072807d03ce384401583c10b02390c03580291c7e136c3658039009e1d343e085b5020315942b383ad1c710396013848d000201bc03580291c7e38ec24a8e410a92135a04ec027091a0004037806b005238fc26d80ff0139037e000806f00d6136c6458c8d0dc201ca04ec6710ce61a7c07e80ec8113009c246800100de01ac0148e3f0dde136a03ec3bd00fa0f02039c0eb205100a6013848d00720004037804f01aa008424984911c7639041de8089085e38f41eb809d1ba603746cd80291e061dc407880df03d601cc71340df9c62009c2488e41092638ec010800100de12341de842f1c7a0f5c0278039011202746e980dd1b3600a478187710ece03a407583c101fe03546458c8d01e23d540f381ed0b2e38441658e430d060aac3668973083a398c71c409d804e124472084931c760084000806f091a0ef42178e3d07ae453c6b0841f011200e407f804f01aa400c3ae876f0e9e03c40158e1103e2079c7aa4027804e041c6f685551f4a0002013c1071bda000406a8e3d004e044c08b8d9b1c6207ac713809d06fe0b7c080409d800207e472181f11c2207ac713806f00421dcc3c2809d1c72159c8a582a1168502765a183ad058a025e3048578804f00e40008067009e035400c8021013a366c06f80e1012e039408187710ed63c0c013802b1a6a3a5c8938e1082fb08ac2f840098012066204ec02900720004027802102fa1e0c072809d1e0638e41ec8e4303da07cc0fc8e271c2238c40c082ab033615942b8417d8ee2144a083c1591ba6037417840e7830206fa04ec02d07a23c0a001c015001e04cc1f580708003000406e8dd3000605646f6409b80ea457a04bc3c707b20f2c7218e3b191632341e883d71c72026c71f40038002005409780030eae025c69a409ba026128c341409781ba058c6e940518dba1ba47634003800638fc0348001025e154c0bf4003878e01a404b8e3d000204bc06d8dbd0072013c0108119000638ec1f183dd1c8638e40168051091a124472080891e061f948be817f0a6612142664051805a036c6de81190072013c06a81030ee2039478140038002036c6de8119012e38f406a8051000638dc06d8dbd02320f1c04d40518002025c71e809d1c720fa472180db1b7a124c08c83c700a21f7c29f8376813b036c6de8493078e01a400c8391013a1f2416183b2813b00b406d8dbd0232026e01c804f191632341604097800204bc06d8dbd002a003c07380d1102638fc0388e39078e0fb41ef8e431c76124c1c880510f7e12141d04051803e1f24028400183720002028c051076d022615b83df1c7a02e40598d351ac210ec33440518b02160c8bf40019b7a00e40288e43000238fc1ed80971b3600a4027801f013a38ec249816b1bda041c71c80890156032406180d1079e1d1469a8d611c7a1d743e4842501360ee41238583217d041e0008e3f0926014472183db012e366c244839102fa38442b381070f721f848be84c88113366c0448e3d081a0912044c0511c86000471f80971b360c04036808886030f6c027848706010dde8be84ca813b36f404e83df07ba38f471c80e5000238fc6cd84890072014472183db012e00a4027801f1e061d2c3b387b9083a0e9c15085650ace06c47084301807200a418083771bd90c0605e830086ef00e401480e50ea214cc0bf40e59916323405c80e4813b366c0b5809d1bd90c062a28750813b02742468dbd011300e40288e43000238fc1ed80971b3600a402780d50032005400f8c8b191a121c0ba8d3520c61d5c0648d61026a3a5c71886cd09921f7c3f2876b1e06)))) (q (q (ReplayFast.packedGroup 6 0x460a8c3c503159d461619e8dbc88fb11f44084cbf8d1632fa8c1c25904c541ce10390729f3307fc19b8f991e220c328c0d10701f60a741924cbf88d6130465f88109cef39dc18a517f837a41328bec6ab100145ee264814e9e97116c7a5517784de32628bac62b08b641f48b9c3dd0825440614781ff032a0c4c88082b49b1b065419d8d8ca0230d843128201202145be2648146a2d716c42fa8617106e0a8c3f789f7145a09bc32142a38b6217d4355868b054545861378e94854720dc41a847f0eb61fa42b582a30da111fe2d885590d561bdc3458837106a1d6c3f4847f1021457e74787eaa12b42542f2819ca2b720cc73a8b68a123179c1204f839fb63e0c84851598c0a090279cc33703fe17fc79c4b798b622de27fdc3f703393e6619b8ffa9f2706b47c98f98a2ab19bc2ae87630599454e2f78401080644bc012514f88e61494277513b806600c416946358a4e18d284ac6c5212944de1dd86c70c623dd2236c46d0cd5162e0de858aa25b18ac22d865e8cd71bdc33551278c4a3b7a819cf0b206613b25c5cb8b170941f622d907d1d49446e2d883a5090a1b3a889c6ff21ef18b475350858f664212335c5d30cd620443db9085906a42122e9c5d70ba543764e989bf0a2e267a861c14502863b92818c4c9206142fe18e85f0a17b16dc32f503388f211ec81985f09fe3018c01a802f00ba451c7f84ea58c06116c75250bb88b60fcc20b4fa383221a847d150b9836e4132723c5431c8d42be0b98d0ca1570d3c7ca4fb38dd20fbc7d94fcf8c1e447c7e750a38c0e15fa84fc035006615fa845c60320ff0fdc20c507d8eee111283bc65f00ce1722773cee720e317a43414ee7852e3b9a1d1c567074541a63389068a0df03bc452506d943a1694510506b8ce619e4379447f8d9e11fc1d25059808601142d050538d620a34240504d8c2a16b43568586a09716b435686d0a09318242bd50439d8e03ea819c213041e0092818c073028d40be267865ea05b11cc341502b80460ea47bc481f8d16207a7ebc68b1fad40a631c83fd0be1409e00c80f6903f1abc40f502580da3ece03585cc84a31e4c3f782510c8606dc7d950238b5a2e4280ec62f0d86166a240c68b090114862908634a037177c2f78242973f0fcc5cf5019806600bc11d5017836e166a00ec01d0042051a7e6c3e70aad3a961f984189bab1a947e64d9d8c063a922dec6c70b7934de6ce8dd502b634da809c7f91cc5402e098901ea00f082c14a834b06513e360de8f8c973f116422341a38d4a068a5cacb950b4e2e7a5d1c5b1174510464ef8987037a258a204c409082217c27f0c36b1fc140162fa906ea00341c43214ff58bb617942094fdd87ce0eb26b7cd6f02d63f727f9c61b0c853fb62dc86bf8d7e166a0d1c6091d06068c2bc40978d3a16e404b4fdd9ade057c6e04d819b0205ac0b78cfe9adf35bc0ac8d7a9faf1abc26086d29fa303340724fc98b4a2e9a7dfc44d08291f3e3e788049d933b2427344eb8b5a2e4a274c4e90bde13aa412c70106561a0c03981451049164685a85910af138f614d8e3d06553e662e585789f273de403783e9035a15e27c6c6ad0c2a16b42c388170da13dee01086e69dd73bac734c5791cd215fa739c06b03d603dc16841a3834639ca7bcc57f215e06b27a5c6030c560fcc7a584410eee0f7420b4f738b621a242fa8e95218e09b441b8fdd04793dbe14a8f6f01ba3a1480582ce9edf0a5483a81af00d607c407b82ce9ecf080414887a5837a0b8412887930f493d5633690769e4f08247c64f1d86be25ea787c63304c641f42cd4f018b46190a77bc5fb0d1e15aa773c68105323b9c2774ed788f210042734ecb87ee3b82764c67d0be13afe3028ebd841608f275dce3d20b93ae62d88eb1a00e431a750c1f90b993a5630b85f5218e16c48354e638b4e3cf2720c6970b622d5271fc60507fa3bda28dc4730a3538f600d801f02911d4e3a986429c7717f434b85b116aa41b47ec4e398b6238da3f6c5f50b4a1fb46464e3786c62d54713cff7218d1e4619e81fd04de39ac1128791105936f676b8ede9ac3419c7888fd6991b169479e4b69851e0cbc83f4b398b622ce25aac2eb0d621b42593c7011e1d1d662fb875892e719cc7ea483987923dca40dc217214520562ee912c902718347f9475f8d6e1d7a3fdc065203d11461eb8450813b1aac04e47e78c2244ea332c6091edd174e2e986648fc7177440a475d85221d723f0c617213d041608c810488570104215409b8166026a1dac3d507691f7e08c902283a7074c89b47d783b241623e5c6ad1ecd029e21b80a687a30d341e847c983e245823e1c133203d1eee0f987d68a7b07e429e477983da1de20cbc1d3032d0e962fa83a48f2b07bc7fa4783816640123bdc0bf20011876359861c8a27044c28945858d66161201bc0b104ea00dc3ca46db81821b6a3bbc07722b51dd6097901e87bb0f7485d476d8182446a3b5c6c320951da63528f988ecf0f747bc439787be0e5a0c1c1831d951d961ee8ec88ec700cc75e475f86be20e4417475d83fe0d7c18644a38532128a3acced7213d1d5e3998b328e8b173c2e890108dd30fbc26f414d83ea05320fbc3ed0cb607dc2e642c5826203f416291668dcf025c1d646e587ae02fc3a246dd8c1a39b21e1c3df085e0f0a082c49301b2041236dc0770cd2) (q (ReplayFast.packedGroup 6 0x20d43f48a8f14222a0a3abc9f90e6a2a4427a8756952327e447d873316552a3e5948e4115052a1e0bc81711a4123ee399846d06be1ac44fc89b1218e20d441987e91cea183436e8e7f07ee19c435186a1027a39dc7d581fb03fe23ec7b98a8706be431c41a87e91c8226b2509c68921192846303835f0d620a44175868d066242143d087e9055e3e8c5aa4a0b86be1ac414882eb0d1a0cc436987e9210927e639a84ff08fd27d635186dc92031bec54b48fb86be0a4447c894b232239044fa48f9866a0cc44fc4199898606643b98512903f18e47e9419983020662236c46d103e0cb43e589b484f7081c316827b04c51f2e35886870ba906663c5878503821f2c0cc481f865a11b41aa8353103e1a3447c481f865a0d4c1aa846d103e23e64fa81ff0ebe185c3998a88915f04f4740481f86aa0cb41af82910d6242143f487a108da0bac5aa82af0b4606443998edb06be207c5058e411419207e8ad8195167519ae315860308b60e0c32f45d386be1ac476f8623134511b6236837789fe0dda236c32d0d1622bc1af86b1052219ac39a873d0ba60d442368a1316e607fc40f45d38e6a19ac196868b06be1ac4148846d0d1622bc2e98a90915f1ac42ea47178c46146438b47458d160a4480b45498c4a1522335c68b065a0d7c35882910e7a1cd433585d308d6175428d8b63151e185c1a8875f03fe28422eac29106be1d1438285d51539207e30b875e901f0cc451847fd80ce019418345498c46292a1fcc6290b3909c6386847f0e7a09c41af854907f21ff4863880f106a1fa42818b5322362a42407c50306be431c4198e75106a1fa4148919116a62dbc40f85a31f721d7450943f987f2140c8298a9087f30d7c14886b10d16203c8c890c7106a20cc3f48e750a0623fc4808b6f0eba284c7dc81ab0ed2182c2d18eb10d9e0b9425e8f3b1eaa0b2c340829705322ac425b84b5072615341fc84a3011a1062407c73d0ffb140c5b9454988fe1c34138851b06be0a4437b86b10d16140c4078617218e20d42a487fc901f1cf44f145498fd21a2c2a4854d137a32fc23584c1103e0dec4088cd90c7e32523fec2910dee3e2c8508469027a20442eb880e81131894044427184e2140c27c8aee893318241fc88af004909c623f8ab5159a09c414983a506b646a47da90b10a0626f44298855093200942828ed684e311fc5668271074b140c4f542b38ce23e2a149c51b08fd09c628d8503218e20d43f482711fae207c429885505d616c44ba8b7f13b109c686388350fd21e84345827105d60a340778e4116aa0ac41598b5d0b460cec0c88609142215e4105823d0ce63e7a138c8fb11ea23dc47c90c7106e1d6c358868b151e3ec452a8b7f16ba46442d88ee31d2a17d41d28eb90ad60e7c14980bf04de09c43fe82ef1ff92dfe14a8e5f028a050c30486a51df627c2566c73d0a06278a55ac503132d22be1d4841288ff22bc1b98ab506ee468c55a8377115e0d6c3998acd218e11fc8cd4ab586ee461a54ec7451b79175641185d51d1e20ba4fbc3f322e90dde4fb8377115e0dcc2074a1989ca2c9a4fbc9f70c1a0dda4fbc9f70d6222bc345837722d60d9c5bf9037153a0bac3998b8906ce0dec8028191032a2ad450c516b86ee22bc8b5872306d945ae4fb88af06d2274a54bc6391f9d2a4e27c8b6693ef0ddc306837713ee0d242079189115e0d6c5499181232e0ddc4fb80ef05d622bc1b2835b0d16467441a87a105660ac40c8833b23260dec55a4a93a3120ddc4fb8349115e0d941ad828d23022a5c54990c722d6082c7b95037869240da7e1c55f1f85467e3128201202205944075181915e0dcc8c0519d8d6246aa8c0d03706ed446e1758fd685e31c3417850758abe18a46ce501785d603bc19882b09fe31a2c88d46e58d9e190432182ef05da1b92768c6170eb12dee31786c3202d25ce3d082ae9163180c01a802f21763fc2457c973233e46744b98503159e0d2485888af11623ed48d480250e462b443558733081e3b5c5668acb0a0a185c23f870e94b718dc76849738a0625cc39189d092e725cc4e94a1780ca0a224f8c29505a6037483a4973a33a0f1c1a489f10c1e25cc73649f1a33a0f1c8d68349081e27c250ac349081d27c68ce8733069246048d7919d216206cc50b8a15145a27c471d8a5a942b1ac41b191a522d62a4c5bd8a14a35f467473ec3491f0a19cc36e4b7b81de0cec6d34a17952e285c73e8b7aa35b46741e883c6a35746948638a5ca3530a740a18324826b04d40bf45918cda16428d3c4df096d46961b19126a3471c8c56851a184f241ca8cec3770e4646744e9519f89f22b1a8cec9f71301456e8ad90c6a337103c5654fc388e63f0a8ccc3f70dba19c4273447f8b6217d4355868b08fe0a8c1458a750d463db24fbc9f7131e414e19885d385d60d7c14886ab0df242142e9905293ef263c1af918906ee46648cd8a97218e20cc73a875d13ee0d54207519b86ee0d4c2075199931e0d7c148918906ee46548cb475d866a1d728cbca9723222a4a8cac6a306a61b7273bc35f0522139c2768505027a39dc3895193942e28548c8c47f218d463e0ff875ea31b06f43d987a305c1462e00f8146893311ac8be88350fba1fa424c51898e660dda24cc6b109823f5c16d8498a09b140c5c6504b905620a43fc87e920960b6482651838c5a) (ReplayFast.packedGroup 6 0x274528ca430e7a2cd204ecaf914c2290c7d88345013a3e44105835b167a293c54b873d14a12cf657c86ab013a3e441ad8713106e1fe41a28b3d1f220d6c1058af914c219bc3088ecb1ee625ec73189b10c5226ba59ec4fb135102764a38fb115f229842fd89590c4a0d0404e4b2d8d5645f47fb8a12961f265c7d889629487140435184ff1369175619b85d4947728ec1af8a4295f32be434f89b28567141415949dd8b4a277257cc5030d3e1a8c4f347158c2e1c52578c26f04a5298653086a513592b9627d8b2895b718b440b4acd8d0a19c47c14ab58c623cba556c4fd08fd29862818a60954b188c28b870e94c31a9435189d88eb720dc41a875b0fd2298254ec96304de253a548cb3b168e169c5a04a8f96722cf2534cb49169a16c459f4a658b5a16945cc42a3854645f2530c6ab1fe129661f083c094ab01fc0a34a31850e4562400cf5703c2078c36846b594aa2964518450f8a1e1ad44004a5989fe2b9252acaf90a062b92525c6ab0e1d28c639a8af0846708cc2a54a2387ce00d401f80c50299287e09780f4943705746e84a119a3a05d46be4a0b87ee1f2a503c3f308b6104a4fcc6c7208525ce327807a91df25cc41448ed84223e5a474c669047d22c633f915487470f541d148af8c1240aa417c2151c79205e37f8d9c88a302cc22842f18c020bc238bc6b50e2d1f2e79988b08f931bfc7e1479f8c0642ea3aec6fb1f9d1d5e2fe8fd8830f061c3e4403b8076417a3a2c68f21391d063448f6c8dcb019c2e646418b4e2e5a1d8ca5514ca0ec452544719a0a361c0ba8d2688db0a448c6819886ef0d744b242938dca0ddc044829308da130439a85030c8202242388ab888db140c27f846d16c91be627c8b528c83140c32086e58e560dda320c089232a27aa309c189039d181e39e847e8baf0d744af45d38c0e427a2a4c72b08fd0a4e14985488ba316dc2bd429389fe0a4a2e2c06915b515261bb872b011213e428184ff08da2dda238c68b0d620bac3a2879f0da511be1ae8a3288db1cd423f430f902e2d5a0ccc2911b1d041e100830c81130c3c08385330f9606640448f4f1e2911a6315844483331f2c083830f06be1ac40cc8089218e3b7c78a91a50a923d34282850f14d23e2452a40898f960c3c04488331cea041c27f8a0a84e3113c322419986be0c3c3e581991e2a175c14085051dde022430185d308b63d2c17889de83331bfc04487cb020e0c3c1af86b1052220d441987e91cea066413881fb03fe282c8c88b5708da169c3168a1f0abe3672138c3f70df20a4441a81990ab21ac4344881108d239da0ccc8331cea1bfc04487cb061e09c4316819906be0a4418a8165105d11b63ae8a22855f185c320419983f607fc6ce855d1435022614886b1061e041c3e581990112467c237408983321f2c083830f06be1ac437f8089218e3b7c78a91a50c2615247a6850f14d20ff42af8a550c0a1d5a044c7cb020e0c3c35888350fd202245ab89b481131be41488835055e1a243588559102211a44198e7503321f2c18785a704e222bc37f835f0522022418a8a6503f641d2157c199055e1f2c18786b10522467c5304199861e041c3e5819909ea09ee27f8b2c840b13d45b94199840e1f2c187835f0dfe066477785d70c0a174c814855f13bd066623682792032081c15787cb020e0c3c1af86b1106a06643f4861107ee11c4120823d04b2023c04686e51e4e069413d8b5713f223bc3448f730d9e2d24261862d040a2c9413285c50a46028a13dc279040e1844238901904f61742372caa5151a2ab42d38b568baf431c4f145d1972a3dcc81144718dfe157c3198ea688df13d452c42af855e11bc41a87e90f96041c18786b1052206642388fb90b462d5c8cf8a5288e31f2c18786b10522467c518446f8f96041c187835f0d62431c76f8f15234a29a42a48f4d0a1e16dc7ed8a5483331a34175810706be1ac414888350f461fa41708b5503b20662157c46d23421f2c18789750c16081c2368279047a06441af86b105220bac346846f0f420cc4157446f86624212178c629217909ee14383f70c221bfc31682071ea640cc11e81a5040909c60838533061e0bc2102c611050e08f43168f53222609ec1bc8814840718ac7e2413f82322c3a083c35f140e2a3c1388a11061e11b408382030d121a2c4fc91a1027e02245294203861e041c1af90c7106639d441a87e9106e1fbc30b846d0d620a4437c84f911da23a409f8089062a294c2e885d7040a080c8d08811167e11c42378eb90b621d04372410785220d7c86388331cea2a4409f8106952313e4546427186be281c187846d061209c45088a90952f18447b94a91861e26d2547ca07061e11b41848a8f09f209c2547c35f218e20cc73a8a0b14231a1c19c8ed094171d745074a09847a09040cf802522a601e4276427b8dfe09ec87b855f04b1281e50384f9061e11b41848271140f0c3c50387cb1669281e187873d0f962d224fccb3f0f970ce43e548fb8bca106a171c68d16a906664198e750eba20d43f487a30f420d7c358829105d61a341988a0b05620b84171901103320aba3abcff9226d0c3e39a89f90eae23ec1af90c7106639d42368291027e13d43ae8089061e0c545278a09066207ec13c860f150a3dcc8398b2e91f70d7c3ab90c7106639d44fc88fb0eba281c81c835f218e))) (q (q (ReplayFast.packedGroup 6 0x2e9c2d98be3866e2c4a22fc55f037a14045d343058aba157c5a7837907023f248078be31e3a0d746558c7b08be0c1417e8131220639cc60182ad18d13c767e485e3071217ac5a7837904c615742af8ff114ce298c769c7390b4e29ba5f1cfc90cfe0e042f58379064615742af8af70d6a169c461c5a515fa1ce457d445fa01e19fc1c085eb06f20c8c2f18389169e098c2af8feb1ffa32ac7f5900f037a157c2f183890bd62d3c1bc82630cfe0e041918ff91f92117c3208ba10e620bfc78e83331e21117e1bc855f0bc60e242f58b4f04c619fc1c083231fd6403c7fe8c8f04962f8c0de8ff911863b4c2ee865f0e662e9c19b833314422abc7da82411e9e117c3b6500f9f9215742af8ad515b2169c2d28adf0e722b727fec35d1ff13fae7e485e3071217ac5a7837904c615742af8ff114ce298c39c85a71fd53fe635a81bd148d3f2633f83810bd60de419185e307122d3c131838b1da6157c6438cb71932318466288c30492291c51f888b06160b7c6238c2901c63b9403c8fc89fef3c745d54ff18aba157c5338a6b0b4a298a7f5cba515be06f45374fd99d2630a27ebcfd718b11906275855d0abe2d1c3208ba099bf337c1ed83d919b5337e66f8ce29faf312c2c18c60969f157c2b190b6966f2d3c8268b36969f140427f8b4e98db331c2b38c6c9edf17ac33f855d0ac619bc7b748c3918624c40de888e9e3b15742af8f1c9f9f43a45fa4fc982da2f3a7b7cf6f06513f1615f90de9f473c9c6304ed38dda3e8a5cbcb971da62aca237c46f15013f0e5708a7b06662af27b4c55d0abe0fb47b44fa383f239dc7d18f4a96d30cd41a08afe8eaf1d5c8af8b689f073e0c513c16702aa2fca50ec55d0abe289c50e4b8b8aba157c5c54fab8aba158c7734b058e8e3cda514cb0514522ae2582cfab16093ed62f585dd050e08f27d5c33d066e2a027d1c55d0abe07e41f485c89f3f2edc626821f18913e5e1258c4a9f2330bc619821f17693e266248c4f054e31427c1cecf17e93dc61f78b4c991317742f5823d1ee232625dfcc8918ca087c5df4f7998d232741558c029ee319bc33f82cd195231cc65b82a7043a27ea7b6c6750cde195c3794f4f806617ac2ee8241034a033403844a58abe158425283c09e9b318c2b38c7c9e9717a42ee84129e5f0cf47924a27944e169c5104f27a1f63122659ccb318a13c8e21d87649e3b3f245ce4a29973a06545144f118aba157c7884f158c3618545334f11954e16945574f098aba157c03480670b8d0f8e2af856107c513ae2af84ea9dfb15742af906c9df70f9c15b44eb89d616c42d28ba489d715742af84eb173508be2ae8563045e3b9e0f781ae9dc7318489c8c4c9da706545124ed181c644fa75cc6ad0d12169c7b885869d6f1714753c3eb08cd38f671e89ce9cef0fb45a64e73956e2a9c2d38aae9c7b11fc59b4e2787d63c8a13dc501009e09ea6eac47f139d374623f88da9b3b0cec45048fd809e23fc28088fc9b1f13143694d2188e63e2a66cc6c508e63362525c62b008a00fc1f98f088d87188c525462f8c5e1b0c82c4d05867e2d0266cc041008a12ea65fc28d05d6120264ac279047d2ea6308907a973304248d34b9587e610341c9844496ff26141b1896096cb0d2436e867306452d1e5b284ff168d0c4619a831096cb2d944e747118c4a1c425b9c60f069e082c7f58e6c96cb1cd45d48503168d1ec619c87b096c70e0c77e46b987be0f0230fc6b90c3d13be37f907109dd2d5604e86ff08e614943628ee7229d11b635d846c8e931d241894b4d8abe15742e447118e222d34331900e969b3b7c33087108fc30d7c3f04b418bee1c1259ec66306252be60f981ae95df417419283270ce619e414e85e10bce085c7bc8f7507260092574c29b042a0caa566c07b01212b260ca8c688c3f187c7694ab58d3203bc15a4a978c1e39b21a5c34b200e0a546ea900b1e75298603c802494871bfc816450d813a00cc01882d0874b141c28642c5813a0b3416282d283cf079c739409d95f20e9404e8a430a910c3e35885a7061e398a528ceb70399283e7888f368d47140459943a59592027439585011355027604e83a5136d0f8e1f183be8bb315642ec43a58d4602741d246af830a086228ac5ef082513de56e829315f5125e357849685670e2416541b98d56294204ec2b30372027450785170a2a13dc04e850515f2298435186710cda268c4c389bd01122c3c1238ef3156a20dc80989de941f1a8c50789c694a3389c5094a0f8a0606e24d7ce611de506e64d786a3037126be15989a9013a0acc5308af9152e29443558517133626ac4bd8ef3106e20d43fc87e91cc6283c4d74a9785662b2454b84fb14992b2635189b4952f2be454b8abf811225ea54bcfb1131529a65718089157d0ace159809c94a326a428a89a68eb70d8474a460795de022456444c5898a11fa2ecc5fd0bb102765308af9013a1d6c52886a30c0e278a3adc75b22f92946281809c941f147c56646a581ba051a303caf9013a290c303469f8112261a04eca6115f21aac34f809d06721a9204ec09d13151a9679b88231cc23c74389469f8d462be404e8ae901122b0a04ec69f0d4602745308af904160d2c7c8835b152e29445a4469f813a2be453086a50d3e1a8c50785fd167a2d24534917d0c2e20dc3f7864304de3ec45294b3d8d46) (ReplayFast.packedGroup 6 0xcb41c28f3718c220ac414812101761fe43f488010ad20f34367431581f22b84174855f15b222f4460855d15aa0c1433a866f0b4a32a464c81e109d6096418a82e70d5a0e1456f8c610de602ec4108efb158a0e7c66744eb85d23264002835b0bc617ac1318c87049228fa18ac55f15b218542ae8ad50b4a06dc12c858705ce1fd41968b0481f30ba4002835b060a178c2f5855f223e1ccc3988a0115ba190464c826f147e098c12c8c7301f23222174c55d0abe0ba457087330e62170a174c4eb0aba157c39d873d0b85001600283150e762b44174850115c10c562ae800505d22b842af8adf062a170c39e84eb8a022b42173c55d15aa0c142f5867f0bba19bc17343cf9e4a29ea18ac55f000a2b642ae8ad50b4e33141b9837d196e05c463042e98aba17742af866f0e661cc432085c3198a0dcc73642e7847a0b345008f2f14f503e62ae8ad5223e0d4c500819514f50016002838301f10a462af856303d2072a12fc5b3189d03e62f585e309d600141e780f909d6001418a830505d20a4464e8c8f05ce31a470c802b070a315409080bb0ede3ec41a8825e8edf15742af8aaf154e229c4964291800a13ac174836506e21dbc12fc5eb0bc613ac7a98291000a0c1433f866f06b21ddc1688ab104be25440ac8f9e8edf001407c835112ed0ba62f185eb0abe09641b9826281f300141b982e9027a03e427583050bd619fc2ae855f193a0b9c19582eb0d6a230c57b42e9854217ac2f184eb1ea6001418282e91d260f3c12fc45f1876097c495445f8062158c2b0807f01ba0092174c0f9054217ac2f184eb000a0c142ae855f0ac6117c174806b039606c4131876f21fd117e2f185eb079f0dcc13342e981f217ac2f184eb1ea60a4400283050cfa19fc22f83cf05d2043407687990ede3de23ccc5e30bd6157c12c82630edf0c5c4cc445f8abe042422f803304b23b9403f892a88bf3de487f831714a90f3e33482a10bc617ac2ae855f0ac6003c00c80a300ce072c0d887e304c643fc18b835885d313ac2f185eb0abe0ba412c845f04c50ba600283051ef243fc18b8e71029503e6275800501f20dcc173c5e30bd6098c01b8cc481f30c24148800505420d6410d84eb062a0c142f185eb0abe158c2b08373070a32741318c8f18aa0b9c17481cb04b202ec037806b1ef231a41398e9301f200ac3cc8c1d01aa1dbc1e78103197612341e044eb862a2592148c00506a60a44182800506e63272148c31509d628cc88f89fb08be0014196834915020a440ff830d0f6a1fe42af8aaf0bc617ac1c187330e62098c55990b9156d13ae2b1911f0aba06cc22f8c69060a3de47498c1d05ba31ec01b8733198a2e5c39884ea88bf0dcc00240378abe158c0f681ca800b0c5422f885719560c1433f866f000a306c01b8ab1059d00de01b8976800b00dc1828c9b0cfe15742af85630cde00e416e811718f2072c0e7825f000a09640e881ed17c2322c1668cb70162228c553892d9e2216a47ab4037860a326c2af856305420b9c4968c790396073c12f800504b201ac0f68be119162ff465b803701ea30da01bc55d00ea00dc2d289da925b0c1464d82eb054215742b182dd183624b4084806b024e06c4633492d85420c1464d86750aba158c33780db18ce43ac0d88cb700de160c65784a50de627a242bc857062a19fc496892f1f0a24e64988ab906722a02498c33f06622bfa497ca71067e28ca496c3050aba157c2b1911f0e6606cc39885c30c8233141bd8c8890af0c54182867f0cde0b3442b81a5834a24b419a8950925b24b47b78a46925b19fc7c28998922f305c61485831841069633783050cfe0b340c885eb223e06942d788150652245c4f5492b9862304416e8c34922f0ce42818aea911f29c419c8a468b5f447c2ae855f04da09e41438a6314e229ac7f885fb1e2a16ba42bc55f04b2178c2f5855d0ac6016401f888f035e09e413245b3a1ca312a2d7d0011ded117e2af89e0862b0c542af8563048e073c2ae845f0b6618840de8c7b06f60df41b98c4b10ae2bdc57f85af0d1e06443f68afb0e721cf457e8af50a823ae242bcc7918ea17ac33f832910ae245c0b68bba922f31e41828c770cfe15742b1866f122e246c16781b313f60874631491ba19a015407248578cfe17ac1948c790bba09040b48bf910ae433248bc2a1220a44a22d9c45f062a157c2f185e90bd619fc2ee8931125a1ad45d385b30abe15745c985eb0cfe158c7c38fd5155e28840d98ac88eaf17ac33f837b07060c8a2d9c37306522c9c27d8b7088bf157c2b18247039e157488f87330e6219042e18c87198a06f41bd8a2122ee2e8218ac3050cfe15742af866f08be0c543ab911f0e661cc451085b31742170c1a982cd04de3eac64c431588be0804148855f0ac6091c0e781bd1e7a31ec3fa837d06e639d46258c7902ae0c523abc2910abe15745c98ba70672283c08345b38aba157c5c98a210eae2aba2d7cc63060a17ac33f855d0bba19bc63c823d059a28a222fc2470abe117c398873b0e723fdc2d781bd0a022e122d7c55f0ac6073c63d8373067231e222fc55f0ac6091c0e783050aba1904275873d0e662e2c22f8c7718f607941bd837d06e631d46258c79017604842d985af12722e6c49e8bad0b522f8a2d7c5a70b5e245c48d8be3173916ce275855d0abe24ac4978b93174a)) (q (ReplayFast.packedGroup 6 0x190600985690c811eae09b817e8c83004c32086158c2a0ada3ccc0c902fd19060098efb0c811bd637585c28c83024c00985e30bd2157432083dd0889190662d8c5d0c82004c33a867d0aba157c337876518b2109437a84eb01c612dc6098493160e2c243b78c611fae169c5858b4f0de51dbe2ae85610ae11bd62d986f197ea1ae60ba8bb68b6716cc009464198b6317404985e30bd2010402284c71826111446a8c588c2b153c77c45b381ba16be15b806d01ed15a61f282b6885317a42ee8418873f109c2148cd081af15447a540138026035c6028f4b073e037461e81590aaa315a1cfc0d7180a416c62b856901ae301482d839f18ad131e33a867d0082011425b43cf807e3eea009c01301ae30142f4867d1e9613b41cf8c57025e3b521cfc0d7180a05c40b78cad178a246c1a89104802715742af80130d960e7c2e18ccf098e15742af8b80879b036c772439f873e17a42ee865708250e7e00983cf199e1ccc2ae855f09ea13ec5c185a716f90be68138e968027004c39c84c7139d004e1e7801309ea273a009c013199e1cc41e7855d0abe13d427d8b8316fa16945c340138dd61bb46658ca11e9604948658f0921b6004c06b8c05006215742af83ed1d46132c1cf84670b8e331c648843703da07cc01e83cd17ca31f489180b10e9a1eac3d682dd05f2307c2d4c2a11d25161e32b85c2879f035c60283cf01be131e13d80d7180a0f3e88f83cf18ae131c5e2891b0ad3056461e44c7879e05bc62b43cf8bba19bc173c3851cd9004e2f485dd083633340098c3d09c217a433e84e701ae301401886750bba157c2b18561079e00fc03b8777004a447c20980db183e0b9c26384bb07be43f2263cb510a022d4a1e7c013187a035c60286750bc617a433e8be5079e107c223844b019a0c542468ab1183e12d4804813302fe315a1e7c0d7180a2ac40098c3d199a13842f4867d09ce19d42af8561183e0b9c4df89b90a6e12d425d8cc907d60efa009c5e90cfa139c06b8c05079e2f1400990cc88bf17a42ee841a879f17a42ee808708350cbe01f845e862b157c2b086b881af0c5406b82c78bd217742aa841281af0f3c5e280c90ad20b1c648832f194204742f185eb06fa32e47d2817f21de04a409b8c7d04c6307c665824905b22a8c06b8a3714721e9c25f84c6879f059c62b8173079d0b1e2c38bc502ce0b1a2c3c38d18ae44440b48233195915a61978ca10aba158c15082ab055231ac6568237036513ae2b18561005e298212dc1e904b63ba21e7c38519590e7e2ae855f03a207940f08ccf1922196c1f685c686ef15742b18af906a243aa197c38b062b05ac62b430584ba3daa174c1f90de239da173c48d0abe158424884951996296466342c7871a315a135c67f0cde08bc167900c839701dc04841bf83ae0b740df41a584d60a441334191815e02ec5ee40f98b4e16945a34005860a001407c8191034a43ac2d182e7006e15740e589db06b6178c2f58977133206541bb8f1312a106962ae800501f2072c4ed819106b60c142af897713c226641bb81a5058e25440ca8c6505ce0bac2d289e90e722792163c00506b6064407c81cb13320ddc0d2855f13c225dc2ae89db060a178c2f585dd04f208f411f8fd30cd20cbc33585a513c9072e2b181910aba19fc002835b0bd60c8c1a381b3065603e418286750cde25dc4ed8951032a319417382db05d6168c60a89e9207e1bca0d2c5e30bd6157c12c900d04c506462af8563062a073c18281cb01f200141ad85eb0aba3e1c1cf82e905b2064463a83cf14ce2224531888d14e20b1c18a855f0ac6073c2f5800506b63e1c07c82e905b20b6c60b8041079e069463c42c783c219fc33782c7070a2fe437a8c4b023a16a42d28f58879f03e4002835d133106460c881cb01f200142ae855f1f560a1c2d7835d15fe1ad457b8afb0d1e1fb2174c3150aba157c2f5800506b63e1c07c8563039e0c1463b8ffd14c6299c1e782e91da63fc21e7c55f062a158c0e7830518ee17ac002835b1f0e03e47fe839f0396157457c8351111e326a1cfc0050abe158c18a81cf060a19fc07c866f05a20e7c63b82df156230621cfc305000a03e4337867f05a2157c2b18315039e0b6c16c8ab1182d0c56002835b060a178c2f5867f0abe19bc18a8f5304c6099c12c8037059a0b441a8845f0eee0e141e78739073e13ac50e43cf873e0f3c275cf9f02b23e421e7cefd14490e7e6238bcf02aa318218ac00506b60c1413c838306290cbe65490e105b63f6218ac5e30bd619fc33788b1059a3eac13141cba23e03e400283050aba157c0e587330e620d4c2e1864111620ba665482d9190d0b9e6328c7305b200dc63141cb8ac6447c2ae81b301f20014182855f0e661cc42e1864119520b6464381cb05220184644838521b103e6182867f0cde03e4174911f14023eac1c18757059a0b9c55e832f14f50ba657080f907061d5c55e82e915ba0a1c5008fab066e0b9a174c0f90eae0e0c2af8ad905d228fc310855d15aa2b842fd826d060a19fc33785a50c86202440387c70e8e3bdc79b8191059a3f0a174c0f9060a19fc337827914023eac1c18757059a3f0c173c55d15aa0c1433f866f059a0f3a07cc2e90abe2b6445e88c10aba2b54182856301f22b84347831515ba1ce456f85a70d5a32a464c84eb036e073c12c824705ce) (ReplayFast.packedGroup 6 0x31fc1c884950766040a001c67d0cfe03fc07680d503220124055813121f203c424882dd000607d46538495194504c602687710f9a05640038c4522e230fa073c563032215743ca8077007e00bc772867d0cfe03fc076825b0096091c12e81310ee605643c58c31185e0f5c073413181aa064412d803f009202ac87c80f1091a0c5422082df05ba32ec64e87df03ea04c47138cc08883035463d8c7f05b61f7c63b8c8303ea000a1ebc5630aba1e54017804b01560b7c16e8c69193a06040fa8f69026207040388cc507be160c65d43b38ee21f341d9419181760f5c0c8803f085305ac0ac8bfb219a30ca009c55d0abe195c37a400780263bec00340e18aba158c88a879516b100ee2ae855f0b0d00a62ae855f00522d32003c0130ad2001a014cf6d0b8d001e21480070026103401480bd01760af46498077012205c465840298026038415b806900b615741ee803b081a001c01a90cf005209160ac816b17e500a621391330cfa337c87686750aba157c3d680e5096e43d488f8441048a140c5ae8b5f11ea16ac2d380288883109c0b5910e884f05ac60542458aba157c58f8b1d21e62c8c58d85a50e6e2c82070c245203e03821edc55d0abe16c42d6890c81c3091407e80e1000e0afc1ecc15907b10f3602083cc81c30f6c01d8013081a178c33f855d0bba158c33780e10cbe1e5421382cc81c3001c0ac80070cea00ec33786f3002610346238c4101c205c45a38c370c7e30cc213c091003216ba1edc24501f90f660b88c36848b091400943d7817602d45de439f89261d4215ec0bd227908fe59885a7165d04fe23f8a848057338c8a08cd6800f004c0158007048a030c2f185e90aba05fc2aa854f027e0f74220413f8bd21774334841881c3310c62386cd1869036e2af8a9f07ae03e42d88aa8800f00ec01580070026036c5e8838502ee2f8206dcbef1df62fac1ed84271df62fac09786750bd219f42ae85dd056e0f7407b8ab101c20f945f3801901aa2f4c25b8be90832124c74b853f223e04fc062c5030df1021e39c85c680771dbc009402b800e004c2ae856117ae15c42b48c61057a31240ef802b007e00d42af856318b60f6411f8efb18ba00ec6268ee308a202fc04387810dae304c06d8ee500ee3e7c85b8c4b0b52065a043c0bf0fb23bec62e853f08a900ee11f8efb18ba316c630803f006a19d42af85630ac219bc12d8c4b007602e45db8077004a14fc06d8c130712313c37986cd05ba273c56b85571e463f5a01dc2bd1892096c6258181018a08fc77d8c5d18c2316c1ec81df005600fc01a85630ac2021c5db8077004a036c609811900760b7c16e8c5506f2313a043c087085108fe6308c5b07b22fd41cf8bb7017208fc266811d023e313c5118c5c899b0af4624825b1896060463081df005600d4767825b1896031401f807f1da2304c01d82df060a315211fcc5b073e2edc05c8bf518c20f6415e8c4903be00ac01f80350bc617ac2ee8c4d1dc6197c7cf823f10d613347688c1302262c4a266cf83176d0e7e5fa839f023e136a1cfc03f0ac2158c01a8077004a2fd462d8c61057a31240ef839f017e3134898825d01823b4488540c198aa312412d8c4b030201dc0608bf50cfa17ac33f866f182603b416f82330eaa314416983230efa0ab40e9833514e5121e119817718a10e7e63082bd1892077c0158c5b07b20e7c78187e50e9e1f6477d8bf507b215742af8c5d0a7e121c22a8b3909990e7e2ae803d073d136e77d8c5c88a3313c63086750cde12f436686f308a10af615e8c4f18c215a433a85e90aba17742b1866f1df6317437986cd08a21e5420c44518bc61774771865f168d0af6881911d057a31440bb8bf4888f07e476144278bd2177406890a687af157c5558a9e8763107c28890dc873f0f7462c43718aba157c32d8e9e81371cf40bf400780260dc40038c2b0132103462d80b31df6317429f83d70136316421284da813702cc2af8765083e109a04ccc2b02c62eda003c371000e0e1404c8bb502f230da04cc16502c62f02003c0930026178c2f4855f019210340038765104e111c28f824502fd001e1b880070c2a004a003c013081a0e7c2a98efb000e19f433a84b10cfe19bc27785e90bc6024c222809919a2334c1d88e6708a1026604c8cdb091e138458140998166026c3b087db0a6e4592003cc43187e310405987bd08a2001c04c87d489b7136c04d4553988a33542068cdd079602cc1cf8efb19c214fc213c4db076302cc801439f881a0e7c6208165070a32c21cfc55f083e1d942128c3f02ca0e1465743718126004c2f185e90abe16cc32084270fda10342238765073e19d43f687ad0cfa157c00985e30bd2024c20684470eca12ec2738101223e1fd41b88553000a0df438f43718cea1eb433e84bb0202447c6068cd502ee32d41198371192e024c2f185eb0abe330c133824d076213ec52445538e1a157c0098765092219f42f484e70aa61f8a3fac5e30bd2024c223867d09ce2c0c27d8b0c8fdb1fb45d88179070a30023f6c17502ee0e145e047e3800a19d433e855f0eca12ec28386b99e622c421cfc39f19ba109466a4491984e1ae4247849118411ae666984951849109e32085b30126004c2f185e918be2fd435c844718b6109c5fa86b918b6317c29b899f1f9a0ada3d6c04101c613aa35cc40d0d71))))) (q (q (q (ReplayFast.packedGroup 6 0xe002804b0006304c026c5dd0cde0b9c1e3404b800600146098047800e0e741634005800a002c2aa804680931cc401b4047814e002c02380ab1d2e178c18080050bba19bc1738036808f447c1e3403784f6013c06f400b8bba17a4003839d08250016003839d0bd217742098003014230ac06c8077014e0124026804b0156001c33e867f0016005400c80ed1d2e011c62680b117ae001462c83910282312403a83ed006e312c0c08447189e097c0488755048e1e9c3df876d05ee0e8422c8aac8123000c0538077014230ac06c800b0cfa19fc07680ab00323a5c0238c4d01622f5c0a08c4900ea00dc6258181000a316410d804b189e097c0df87550f161df43b98197020a0a847f78c5c80eb000c003839d1f4619f42f484ed0aba140c5724047803230ac04881268017000c61580a7005e02ac003839d0aba158c0818bd7016201d4626879501ce31247d182910016011418a83df01fe053412f89828017001c0018c5907223184023804b005a312c7eb818100161d0c3e98789076a02540e040a1814e000c003839d0aba157c2b180a118b603042758103008601145eb80b1189a1e540738fa31fae2432060c003014e03740a98bd7016203046264153800e000c0508c5b01ba2fd4245867d00ee19d42f480050b26316462f84e70976125427d8b188183121c5fa40a1814e000c02580ab0aba158c0604077814e000c02580ab0aba158c03b80a118b6030605980bf17ae3134081832f0f2a0c1406040a1814e02ac03b80e5223e000c003839d0cfe157433780a101ba2fd42458157167e05dc62882371f460ba416890d115190286001855f09d6040c02d8043008a24a45eb8fd701620dc46264077814e000c003839d0aba17742b1866f00ee02840818bd7016231343ca80e71f46054c1c18e6c82a715744ec40a180ee000c61580a70156001c1ce85e90cfa17ac33f85dd003203b474b911f09da054c0ab8fef07d602847d1837106a208f20abc00718ba03fc2428315164a124c62c4153800600640558e97028308dc093c16518a102862ae8b6f09ea13845be854718bd01de00180a70cfa19fc2ae856318b602cc05f8bd7189a01dc12d81030eee1e540e580ed0436447c09380031892096c62581810cfe19bc15082cd032e1df4050837518a9049e86f825f1f1229e2081c02f0ac615841e740ff8cea19f425b83df21e10356097817e814f001c1ce845e800701340558007016a02bc0c8800317922ebc073825b179e2eec0028bc70722160c0538bb301aa2ed406c80ff076e413c87c40ff800a2f1c003839d0bd212542498bcd179610dc2a383eb228d03560038005178e0e44197859317622f3424a82c90a25029e05a800303222f240738bcf015e2ebc12d8bbb000a2f1c2c180d5007e3b4405340d5800e15742af80330206242a053c003016a06440578baf04b62eec5e480e7179e00145e38583007e001c33a867d0bd619fc2ae855f176a0354018812701fe2f0419486b506162f0c12e810b014e12c471381ef13aa040e2b38bb881ff000c05a8191015e2ebc12d8bbb1792039c5e78005178e160c003822f1772159c2ae855f13a9035605a8003014b2ed40a98bb08007064405e8003057a072c01f825b1962320405280d50ac615743ca8c6f219a30240e9821b0a95035605e800303220af40e58cb102ae3102052c0bd0006158c0c8855d0f2a31bc15e825b1902060403b81cb009602ac3be80a518461d5405082dd197a0dd465240a5805e1eb41e691208143012c05582df0ea9000e0c88291015e000c05280a117ce001c0c880e717de158c2ae879517b2159c5ed858307122fac5f786750aba157c33786f317be1b345c740a5815e000c0508be7000e06440738bef0ac615743ca8bd90ace00bc055855f07d602945e9829117b6160c486814d17be0b7456940a587d6001c057800301422f9c1c8819101ce2fbc2b1855d0f2a2f642b3802f01560104096814d00e22f7c0f48bdb0b0602943e283a2814b0604026804b0f161e143e081c322960bac2da40a1800e064407380af00062fbc2b1855d0f2a2f642b380ab062a0f7c098842f17da0114003855d1ce214e405087ad094a2f545f584e1090a2ca2050c02f0cea178c33e855d17a612d40a68bdf05222f6c16e8b9f1595000e0018005886604c2001c1910006001c01f90cd0cfa164c3d6802f04b6039c2b1855d0f2a19d42af84bb219e05ac5f88c0d17ee2fe460385670b0612545ad4003807e00bc03b8ee50322096c07385630aba1e5402380ab0cfe000c00280a5048e095c050813101fe035400385e90cfa157c6088c15182e308448b818107221f5c35a84ed02061e22098c55f0ac2107207fc077032200bc1e68091224102860c88077000600bc07380a0800b000c01780770322039c00280a19852311c1e68153181d00162b181910aba1e540738077083e10dc21980ff0cfe19bc33a867d09de096c02580ab000e0e742f185eb0abe04c438f832b000a028412381411e9a159c63683b518d2160c3e886b50f160d7c0e241418aba27042858459139504c612e80a08207001c016855d0abe06042b3874302822db207fc19104b6001c2ae855f190a31c466a8ce50ace160c4ea40e787da0dc2001c19100ee00fc0178ee501aa096c024804d0156001c07380a5083e10dc2198003190a) (q (ReplayFast.packedGroup 6 0x218c2798864837f003410e81bf065a0d440e2812710b23d04164c2010e2106fe018802f0066202c16581bf10b90ac61488031006621a41a888b7059606fe17f81be8523140c1588290858f140443e42bd919213cc46342b1813a003443d80a111be1a3c10e8f3911890a4628182911e7d0abe34991848523003444a8e6b10463984779887a84f718040f4425d801a00bc01a91271dbe188c3cf887884af0cb47a44225806200cc1968f491e5108760188033013a0d1474241e9806600d42e841bf813a00c40178033037e02240e28e8510be202c46641c586a20d1442f41bf805e00cc5a3886d06a2202a006c00d0a062112006c00d10a5055e41b87ef055d0306437809110cd028e35b85d4814300cc01a86090afd02560198035038901de018803303d1003e01a89150aee24ca006c7310146003403b8687012a003c05088ab011223147d888951cd60cf40ca82eb051a23ba055c09d070244ea007c0950146003403b86870d561bdc02f803500c2055c41487e901560c1c00788df1166226c175833d01821b4a007c0a300ee003c0448840832300cc01a9048801f00cc01a800f209103063d082eb051a12041588489193d003e055815710521fa4051800d00ee1a1c35585a30d9e003c26088ab05c62252007c15710521fa400680770d0e028c35585a30d9e12f436888231cc220ac3f7800f012a17fc02f801101820bac45488b5115a08441b285b70d8e22dc30b917d1e1e14143bc8830818320fc055c077006600d47d8819111be22cc14988ca801f003404a85ff014601dc34386ab0dee00c4019855b001e20dc41a88330ff21fa43a38e6b0e0a0cb419b80c10156187436886cf05ca0b2c448889505ae11f2007c00f02ad0646304905082af003403b8687012a17fc1a087048183226c7d888ca801f028c00680771dde0d6c02e806100be018c2c08387012a1aac37b8829001e16b4055890f11be22cc31682810526098c10888ca8157156c01980350b4616b42bd857d0c02027445b88e5113a0cf465f400f90521fa441587f90146003403b8eef1e1a141402f86870d56003c36886cf0b0a187425e83af091e0b6445681090965025603b80a30142218404a88c5011222aa050c503001901de006850311cd003600680a1015601dc43640ab8142003403b886102ae02ac43140a1801a00bc019886f040e184464a400d801a24dc11288a111d6028c02f802f006600d4030819111a21c04108821d106a06fc1838141014218b4140879f177e205c06040a180c2018c45d80a3126638ec48a855d014218243198eb30be20fdc060421d801a24dc11288a1043a0a3445d421d801a23ac49b822511421fa410e832d0f421a2c0a08fe2843b003447589370322234411288a101461aac3458033006a3e1433988bb02820b8c36985a3098a15f412b4191861206420dfc02f006a45f436189330f3e235a0abc60d005e00d41fb841a801b003404889130122237c73e815681571cd42788dd0801b028c386827b001a097414882bd0a0a06fc8cc8735015506fe34480a30d5617f40488031005e00cc03080630e660b2c0df85cd05ca185c2d890050ea6087410f8d46857b09ec006825d05221cd405184c5165a0af40dfc7331f6206fa148c9f511290976006827b006200cc6c680ef04ba22aa006c00d06920d4c13d80a3032a0a4215ec733113900361a4835304f6028c006829191260224448400d869209ec048806100c6003446280ef0b2a00c401987331b2616c4466400d86920cb4344802f001e003401980350c1a0a4420d83f702ea057c0a78d0e852300c40178033052109ee018802f0066239c34a9195113e065413d832d0692233c0778291a202058c67a427ba32a227c19d88e7006200cc73d425f805e00cc01a8e1b1a7e087c719425d81460224462809111be02544308e3b0e662392112c2250145096e46880891175095e39e8237922a16c44994225917602247d888d083eb16b448541038206106a0f4c3531e91074e42484f31095072e7bb8f64812b0d1c04a40a381461c9c05181cb020901de1aa8076839723c439784ff1211071634e8f7c820b3d1c49f410387e6119a051c0a3020a040a0e1ccfd1afe05546b941c18242368a0cbc383127623c402f80630e6a242426f84c520de00c401780331b3e3644681821f09fa21c41aa893e820b04140cb872b120a1c8c27e8936837f233414988b6832f04142a480a3020a13f4391819191760a4c46841818446216a0abc14d0526054e465809111a10536459809111750416395872311b6140447540a381460412093c5fb0bfe219a051c14d0e4618dc1b58211024e0c9c1c1826701461cac47e40a380ba0034051414d8c6e0dac108805f00ba0184031876b16c63d12093c7230c6e0dac108812704ce0a0439588fd00c6017401780350a4e119c20a4141917622841758936824f0174007800d1fca028e29380a2820b22fc49d88f11f622294175806100be0c1c018802f20de33ec08281791b4104161a48503127d040e45f88f112760a4c46940df8ab21ffc3c682248183235c28b88fe8157229444c850b112d028601980350c12427c2bd869d0b95025613c901881231a842e94077840e183c89740098ace00241d140759d9a3f4c0e3404f9fde02748b3404b80d601bc07e80f7013a3dea002c2ab1b51) (ReplayFast.packedGroup 6 0x9bc0df80c110be216c34485b106c20b1c75882a70552364a11bc6ab001e05ec46682571139087e04a80910d5601dc0bd80a3043e0d5411b81531136095e19882c6846f01840078063012a024436585cd0d5605ec31280310d1217d42d88e950c861d4c1b0880911261f1c002856a843f003c0bd80a3001a01740308289043e03043ad885e843f01840078063012a024436585cd02f6028c10f815311360d848ad421f806616c474a8e1506c206544494077812a003c0bd8625014600c40198353044a087416582e500ee1aac06f88b7029a217434485f50b6209bc3a940df801e05ec05183630112233442f916102a501de04a821d044a01dc0bd862510da22e44678335231d02560bd80a3006200cc04a821d11762344100808904f6095c49b40958146228410f80df001e003402e803300c20254437828902ce367470840958146025449b868d001e24cc0bd8033006a08dc48a860b04b615ea04ac21f001e003402e802f006601841528289012a028c02e800f001a0184152828902f622ec35b82c704ba234204ac32d20360252152c21f01be05ec05180310066362c0b38e110552383c1bc88bb06c6384a0b3c02f006634ac0188d8b070a059c6ee421f81be028c007893302f61894136826f10de4064196834711a20d84100828f058e199c330879d043e0ad213dc2a502f5096e2d18e371175037e051800f126605ec006805d006200bc019803500c2037c136828907060e2480d82cb1142025449b86ab0d1a08dc48a860b0af644bc2d1820b11a20d8416382a71d6108de34680a31c7222ea04ac0a3001e24cc0bd8625005e00d404a891504f617d44028645089a07a6308841681bf028c007893302f600c401780df04de21bc80c8373070a0d1c46883611b01037e051817b04b624dc0f480df100907a60f480a3001e24cc0bd86250c86064411b41e98146003c49985f910de406412e81e911a1064632185a30321096e051800f126605ec312873b04f6201412d89150d3a0a460198035213e15f42f98f0084f7028c06f817a84b717d4475890700be00d403186430c8a168c2d28567089e249c46b8fdb11ee135c25f8e44843f03bc4754141813a3a1206fc9af1175003e0bd80a3001a00c4017801100c20a44007873301be0abc450814104b6087c0ca891504f623ac0e480ef19ee09241b98cfe84b71ccc051814102f60dcc1c28d2f06c622ea0a0c7390e66028c06f800f0522017c0178063126e050410f873d11d6137c2628d448283028c39980df055e017c0198061060e050470b40df81461ccc148803100660cb439c893701be228404e8e8504b5037e05180de801f1ccc007832d014600c401982b3114202741658e8511760bfc4688089126d0ace051800f0522037e1508d9c801f05ec14881fd0c7a028c159873301be003c48a827b057a249a163c28f20210af605189370d56228431288bb02820d8c14687a481bf028c39982b3114205ec14881fd0c4a1bdc2fe819501be0af4018802f00660e141c18ddd1b16059c69542bd87e200bc01980351c22197432a841685671ccc157c17b052207f4152c6250146087445d875f11a1097e344803304be383c2b386d085230a44051802f00661ccc405886e8523028c399886f05221ce449b4291814600bc01981e9100623420f4c6ab065a05ec0519011051e0d44450417b81460034443873302f607a400680a3110e220c30b822510b20a941a68290854b0034051888702f6089442c88830c2e07a404e803100663a14148c875231e21da112c03100660d5c159901883d30274051800d110e00c4019832d1d0a21d443b808900ee22120bdc00d0146221c0bd8733110505ee006817b10f506fe1aa901882f70034439800d0146221c048887f0bea185c31e8697006200bc019806100c606fc42c8355047609b439888850b9a05ec35585b10ea600161538004837f00340518887012221fc0ca873102f700340518887012221fc2fa863d0d2e156437b8031006600d40308063110a173435585b1200a15ac6c98e230fd6120c15240a3855e06fc0bd81e901463ce413782911151028e0f4817b055e0034051887683d300340f4850310f507a60bd81bf0bee0894454833903d1089615781bf0c2e00bc019836305221d64136832d0476217c044822510d90abe34286910d1e028446f4291837e17dc30b802f006a3bcc41b87ef1f7e19120bdc25d001a0874163817b10e60cf4148417b837e097410e82c70bee185c0bd88ab112a1adc1b182ae82f706fc31e825d043a0b1c13782bd00ba00340308289006200d4164817b1b350b2612e821d06820b1e0df85f70c2e003442c885d10c2216c35b83630d220cfc6de42bd843a0cb4148c00d0a0621ec44a8693037e2d044118e611de63cfa12ec02f0066082c1a390ac83d30d8416441c5868e08ea051c0a310e906fe2818291037e0b5c0f48f33141607120f4c1e91e66282c163836104ba0af2163c00d058d09760178033100507a6301800d006600d412e85fb10f6237c2bd81e90b46238477788370ff23cf4455425d84ba3ccc44c84f31416225a12ec02f00661a4c16f825d10661d1c382832d20361f2a16fc00d0d561acc473873710f6236c4708d6109e6157c31488c51d96236216bc50311c90ac6105912e837f0a4401980350562180c82881be838b))) (q (q (ReplayFast.packedGroup 6 0x54e1b48152844f02747ce4225813a108a111c09d0599088604e82d2843f0274167421d813a1a9a100c52519b107fe14383471d7d07d604e874483d302743a041d389923ab20e2c3f320f906fe30189f6832f02744f841918d323f8a0c0c6ff1d9105ee016883882cf027440c4153840e296a0a6c2310a9504ae00690c31e15049e49484fd11c5043642684ff108d042634d8e6c820f19b433884b681bf14fc70340c188b23c6422186db208902ae85982f08147003410a8430814307fc19b8b3d0e09027e04e82d0812f025c26289cf097e26ea04bc9ab134e130c4d940958256042408684af20c9024620d841907ca031c2334085801a0c0a03bc41f0762437428489c880c726a428189c680c31b643718072809f04cc027405f8fd21e8c35882eb05c60b842d18b7a80bb09e47e982610306133a01ac9d313020d7c4c740338426027c042403186f23f52017c6331fda42d404b401185b64492006c091001a0a2c055850c801f176c2f38242801b00cc0b38339006600bc0b3800f1e6e208c747805d001a1cac45f400d806600bc0b38f3710463a3c01a88290fd200c41728061001a00440e3868f03321ac406086d0806b00d40068885033222e202ec03502ce003405184fd1156066443d4031806200ce0a681670a062312018c091006600c41658351065a059c017809500ba0244019803105960cb4030800d0022071c01a8167005e1a3c2b2800f00c6017c4458875110a1ca444185cd203a3cdc825888080bf059c7a1835d0e5639ba02eca0f061900d60b3800f0e4e3d1a017c14d0122027401780a1119500be048800f001a017c02e8031005e0044019803500c2018c0bd80770ed224741a880df038e22cc165880b04da0d7417282ff1d42243c80e861b02a6242a03bc17b02ce0244007805f00ba00cc01a806100c6049c03b9051123a219c19b88b303321ed43db87ef105a041c4898725121e186c1378180820f455c0b340778122027403b80a110cd01de093817b0402059c048833700ee1fc414581070c3609bc0c088071cea1e3c1898163044d0606048809d001e017c02e806100c60a44393891c820f059c19b817b03220d740cc8f990f6e20b4382810711bd01de0b3833702f600340088061038e0604403807703220d740cc87b7105a1c143438107122506464598601116d01de048809d001e017c02e806100c618f430d826f0c860a442d1891d1226407403b418182ce39d43a381990e0a1a1c45c417b8122027400680a110fd049e0b38091006600d42f99051024d041e0198035012202742be85a320a218040b386630d0e041c5a387b50b721fe445b8f3d123d053610e809081bf037c04841059aba092c6f540df86a24062048c05d00c6053406f80910e56119c017803508290246007809102090536007800d02f6222c06f8935032221c4137818102990646007817b012224fc0c8850112110646017803508b20fcc0f441818122003c49f85f7001a222c30d8e6b0f2220ac48c87ef032105ee006883d0302065c0bd826d04de20ec01780330389065e048885303020534006883d0bee2104421835d1ac1060606f884e82f7037c427872702ce17dc0bd814d001a060441e85f706b61a4c6b0861b001a00440308367038e22a417586b11f1a1d4c35a85a3203906061ad800d110a35841b388ce82f71cac0c086bd02ce3c6c0bd80a2830318d429081d302cd05ee27e84f311b1059e048885282a71aec7b3414d801e229439588990122228427e889481bf0244007872902090306007800d1116168c2d3901d1101028e6e8890480ef01dc0fa40918e46024204ac00d040207fc42c4091801e1cc40488353032d0246048800f12321cc449d86890e6624d42d885f5001a222c30d806100c617340188095114a028c43881bf04da0e2432188090f8e15ac002c0051c920ab46d240a3801a01740198061043609bc0ca82891c290256048800f12321cc449d86890e6624d42d885f5001a222c30d803100660894165887105ca22fc13786b10ea501de2d885a7123d003e04a80c10e62028c03b889f06aa183c897820b119e0cc40bd809501821cc405183550c1e44bc10588cf06c20244489800f168e17d42f381fb203209b403b889f0c4a0b1c40686a90d661ed412889228183028c04a80df02f6003c0608095014609bc3988b468183025403b80a301821cc444f40c18146025406080df8e6221b2060c00f012a028c060805d001a01841448033032a059c19d8e10818302443988912814701dc04a8091001e05ec006805f00ba00bc01980610d96030418380a30512037c1a4814d121e219c44d826f05d638c470782231a650536007817b0d1205340a9826f1c72216a0a9c06100be1b2c183802f00662274434819505d6385c1108d2c829b0174007800d00c20a240bd8ef3106a1fa402f86cb060e0d8c3558e95113a21a4175825e81470304044817b06c601dc04a80a30c1e0d5480c912f04da082c11b8e9502a5030604a80c10692053430782b0829b030404a80a302f6189403b86ab00c2003c03180910d9617341a4821f00ba00341448257029a00bc01986890bea16c470a87531a76390c153818084af003c45b421f801e22dc04a826d037e05ec137885c818301840078063012a024436585cd0d5601dc0bd80a3006200cc11b821f04da) (ReplayFast.packedGroup 6 0x169e2a5850a8a8f1c1c370873e8a3f13ac6c083b104de255c1eb895489970b3463042418482132c68681751ad9132e0b1815f19e502ee27580bb0c7e132c0b5851e899713ac05d863f0a8e0a4219ec4cb0aa508e616f835915d208e20d3c1a7067916962fa85f9129513be7448f8f064d138615a90b280c7018c27c84fb13690bd603c814b05ea051a266caf306622a6a05dc4ef09c23622056c0bb01590a9e15384cc8b3318440e9459580f20c3476581488b170d447ae458780f20c6c0a34585a23e01ca2c1c1770ad6057c6e243cd88120f341d645819df61022076c08d01da08b22bec189038d0ab61fb8fa8845b184411685f0854f0ab46cc82a71b1515ee7cb8bd6885310a4626424182d605640b78cf0817702ec12044bb9af205cc68c42ab8bb623ea058c4bb0161004615580108aef348c0bc8df88aa715dc2a98d828aef05ac0ac8d748ad705ac0b881591ae50ae615c8f7e8ad33e3c81a45678ace05c40bc8d1a8acf37b40b78d348acb0fcc30684188ab73bec7a5454982e215222acc16502f234322abc17102de350a275c4eb02de05ac67c44dd89ba070a2aac94304de2552265cd6f0c7e132a0d2c5eb034903b633f867d01d9154e0af8dc68a9f0b7c10f42ad899a0ab41548e0e897f016c02b84d689030a5c04f40bf817e12fc70781df1c69070e09c830682db05b40e18481215e35b226ec06f09b902967c18bb7144e02922a4c16f02b234522a3c1751a45148662881651855147e0b78d0089d713ac6bd4517811a023c03e4235845208d42f845158a2a05bc0b88d468a2b34a40bc8dfe8a27144c0b8816b1b51144e6ff81771b1114462ef8fac8a1b176c848450b8a1a142c0bb817919e514360b8816b02de33f2285cd1f02ea35fa265c4cb0a1305ac0ac8d7889970a440af8dcc8173132c28080b88a0f1bf481844f38c221062277c16b02de341a275c1751a3513860ba8d2889b717d43449087142513367088e310556366a0e0c0050382364a11cc29d004905f611c817c897b12f46c144cb94ca2e8c5c844bd9be60aac6f041f39e6a0fbc0f940b78342009205ac0b5016d02fe25f84bc816b02ec05a40b7816a02fc05b8d2280bf017c3d944c38986275c2d689d487c30f8476044c38b62277213dc5e10a2903b6076827a83e7172c2e181f3214512ee05d84ba85230a446c140b1897602fc05844bf83c6076c0f084b51c3912f60ee84b583a243040ea41dd83ba079470a42919af618fc6c441c19c3a0aa470f40bd824a070205cc4b5139d02d605c80b5017a34e205ccd1b017237ba057c2911d2102b60578d57015a346a25dc7830ef6358a25ac5ad16f112962a08e46815f02d40578cec886719242e78646849f36541278d4e822f045c219411f8236047a058c0b11ab1128e2a185411cb5090605880b719d100e601c824089330bfc39f411f823e044c6dd4123822a048c6b544958ac6177433f85bb013d043e124824d1a9903c6256810e81b3036407844938c06281a247c60b091b1a74741448986da0e3a0ecc5330dfe1bec01b41d78dfa1bfc29641d583ae07640f181d51c5907660eb8e2503b238d20ebc1d703ca0784714401182260b6c008917905e505b60e1816d0f5d121e36384b689071c548be8b7e86170d947c2825121620c2a240c15d02c233ca0e1cddf038511f6391803688eb081c237c55d0c1617c2236c6330eb911567db8ef288a303747f3444f830a06b2092c11f024604946be44478bd2178c222408180fe0204133444387da4052220cac105d62d1a1d9c06b142d0ec61d883b2887b35646f3824b1bdd10ce08e81211acd0ece1d98a0488631c9c296442b8ae6420a211c3f3083b18c42224417808607b4038417f8a6605fa1ffca7f06be29da1fdcac106c6257a1fac96706c6254a1d9c9ef06c627f21d8c3b107650f3e1e7897887e3255c1ebc35f12c90f3e1b0835d1311096e283825a879b008c10c417f82fe142c4ce43b980de01ac26b425b8d72096c5b543b7876e159c6d543b79b5a0aac72643b394020d744f943b186c20d7c4f643a587721f821d1c6210b150e863458d8e873f082c743439185d61ac436943878e621cd43918e3d09fe26da1bac37904450dc682c892485870824161436b87d20e541d6435788de0d7c1b18a2a8187030c8a4434d89fe375219ec60b0b310cd61ee80c0865f09bc7f9431387ea0e6a186c079028d0c2e14e829083530d8c0d440f1822e0b6c07891791d5d00360068ed0860b00345774303801a2d52180c00d1411080e006820285ef003424c42e9801a2862173c00d2065068e00681a285c7003441242e1801a10aa16fc00d09450b5e006843c85a7003440d42d1801a132a167c00d21b10b3600690ce8597003484c42c9801a423a163c00d08e90af60068ef4856b003474642b3801a3c5a158c00d1cb90abe006881c854b003472f4291801a0fea13dc00d1dc90096006802480e30034038425f8e021bfc0a5424182320e7a0d4c1bd03510836120820d0416051a12eca3b06c60d8455d41a98c3e1fdc38b40f1822e03c2025c04b00d601bc07b80fd004206a41d640a18bfe0282004c1df0011096e29983a484af11fc53441c58c5607120f3c09d03cd028e04080a284a31c04476402987da00a20bfc70d076104a6094817e84871a4c682423786ba11b2019c3ff0065)) (q (ReplayFast.packedGroup 6 0x13941bd86ff09e6418483183c501ba166418684cf063e060c05b8209051a0bd41fcc50109fe294a17ac2f5079f10f425285411c5e092c6b243c581be1bfc298906109c61cfc2d480b706f6155c1b0c28d052305dc0b88290851b140414642f58c7e150c106c53f1be102de36f86d50d0500fe04682f50c161cfc1bd869d007e02dc06e9107041a10343b440b787ee182c37f83611dae139c23d820d081a01e405b8f7c86c314c421a845708ba074c03880e302750bd61bd808d0e7e18441fb836109c611ec834820d07da0bd482385951d7a18c483c43618dfe18441fb84e70a6210d4174906106d9055e59b81570e290b2603486e483bf162c0ef833305910d5e560835f13250cde2c583b103be0cdc164c3cf14690b161b089e4855f167c29f85411c0108262518e090a7e38320dfc60d075a106a0d4c3f506ae29ea055cdf70a82393a046c6ff011a06fc06f82c90a6206a430180ab20fd06fe04682090549066e1088365033506a61438e3f0a621612046c6ff0352037c301907f011a02ac298419f92e642ca055c6030c5606fc0e2807b01560f12046c2c51d0211e423d86770d020fdc30181a9082641fc37f8287055e023426780250342067c8a8856a858b1bfc0d4860320fe037c83183f707f2152c16243f98dfe06a4301907f01be418c1fb8287058b180c209801d0a6218ac19784450ae20bc41e241a987ee180c10482c50e7206a2162c62d055506a6230845b04123a041cc847b0cee1a0439986ff0ad603ec162865708ee0fe459b8501069a06a2104c45b0a621184232860307ee1bfc76b84e70c9a195c24e867108f613240128209030a0394373914483532c040d48a528bab17c403d86ae8b3f395c2a18e0283532c9456181a91689162e79589968b0b1bfc27380df0bca161481e455b901e2912284c50913cd14de835822281bf14dc06f45478ab6151a2c3c46508c201c22abc5570a82150c7294585837614422c0c0dd22dd037e2c080df1c1514de29a85390a6e38122c0c5410a8639620cfc19f058915fe32690348ab714d429c8dfa8aaf37ec29f8df88a8f37f42a08e548a5313ec5b5431986322bca24ec64d093913de27b8b4a8a3f27a44cc8989052626da28ac95912aa0a4c4ab45098d3e265a0d2c5eb0bba157c2b181cf04b223a40d243ef89ea14041f7447188e2039428a42058a02081218cc319171909162848245049209346754245848a33ba284c10f02b61424124824d1aa514266aa824b1b9d043e0878d9704963542269cacf05d62a6a268c6030bde085c13d841b08ca3a5a25ac4190c9a17c224ec6530be10fbe5ba860716ed0f9e09983e709bd0f5600383d50792335a1ebc5e30aba17742b1822f15f2197a18cc089159d080e14e831904050d864c9836112bd0d3e822865e865f180c89642d58e720b52181c01b23150b5616a804905cf140c35142d58e6201245c3828d89fe2d220c8c28d032107ce5c48bab09fa2d2a024c3830091077e173836312ad07260ef81e503aa0b54707417f8b3e18ea05dc007073a411c22f4049817617a42ee80490c7a07240ce873f223e05fa0e4c3850176012401b835306923fbc0a5855f0c7a15742e184c30a12318205dc049017618f41b990950e7e151c1a98349020a1bfc690849f093601cc7ae417f9ce218f475b85c5020a039483f410588e63a0205dc47d0175031e4e7847f135502ee05d8385009218f439f85470df61c241aa83530692031a076c3bb0845031e0a583ef0c7a1ba42e28fb31fde01ac2e580c70c623bb485a857f04823e3c2c040c78a5e01dc28a40bb8092031c07686fd0d8a013c2e2838501760cf40a5834701c903b61c2863d0e7e0d4c1a48fef02960cf2063c0c7070a0fac024863d09be3ecc2e28eb700d604cc30485cb07e618c41b985290e7e1bec1a485c70296090203bc07721ba05fc4d240c7809218f475b83eb09be0fcc7ed812d0266015c03585c5070a00dc37d870706aa0d240a58d6f01da090431c86db081a3a5c2e781f30036130c0e4850902090126063855b0091046e7d38556817b046c05e42e786ba0f5a100c5f9065d06962f181a483bb07840ee41238236048a0d3c201060500fe2e081a6801b00fc00641f58d5a07d2155c6ff05cd012636080c709a60d3c370838500921bfc239804f0176161c19e40c78c7a134406382ab208e1612063c0c7055739c402440c789a218f40639047208212d40248d21093a1bfc36084731d02013c26984d1069e0dcc370849b00e6174c36084731d023fec2c582ab0a3d161e34180730b0d171e03d85c68b0b3bec22f44b587d603460688466869f1bac3744257939e095c71e40c7818e3a9a0a7c6fb069e16140a740bf896a02fa2e9c7011f8d174667481751a950aae1308f811eca3b340c182ab00461b9a2e7c5cf09ea13fc52645cf94ae13e45274245849634c2076c24101da3e3c81a82452219171e1168e968b6f0fcc03e45b59bfa05dc6c3425d84ba16d457e835d15bd16d612e8a6e8b6719a4898877707e624022d7cba90eed160e2c1816502e2372a2c1cdfd02b237622b5c5af0b0615ac0b28d6c8b5f160c2b58d7e8a2b14546e5815f1b0d14560ac816b1aed0a7e14f85670c7e14522bbc17102b230e22abc477039e0a5c111429f8aae15da0c6d169053e063411e45ab861a142a2d4c31f06d9) (ReplayFast.packedGroup 6 0x1bcc1bd90eb0479055e1058a30801f003c0ab820d8e62031a0f4c5b103d107ce4e783190a5213ec5768089158d07be68f81631b89077e1d9838e831b19541c741838a0626aa0abc00f06fd006e00d8503099904ee6fb816b1b4d02ae349828f0e91006e59a8ae306662a12007c00f0156151c2c185390a6a04ea007c0ab001e151c0ab81790035055e29c853502f23492007c0ab001e11442a381710a8e16d429a81771b0904ee0b28dc8816f05f4057c0cd0ad102ae007852c811b02841e785430a7e356c1258de8807f18f439f402f871e04ec15a401b9a4e15046a4400f801e39fc160400f811a003c017801b007e037c1bc84e5015e05140a183d1216214c475480250156142a057c03f0712155c398840f232a034c75480b701ca0b24148403f9fa2402c285401b805e1cc4207800f011a2a5c81c86710ce6402c1c483790b0a00c428584e500f2006c2ab82af0ffa01f401f829107d23a8200dc4e52016142c0668ea3152e19cc018866d0e62103c2d585310306007c48084571d423dd4289801b09fe2a3a055c6ff20c618345b284130bce2e52030c06d060d00be007808d005e155c39f838909321bb47548360805f003c046802f1fa2142c24c8ea8805f003c1fb802f00c2139c340803080c30fdc0c18ee0805f023400786ff0e7e0bfc754850b019a0214308845700c200bc2718547166e14040bb8171162a361a017c2ff07121b64371818d0d05003e046800f005e02ac057838f0a96034e306907e815f037c27280af06ca007406986dc815f037c298837b0aae1cc420786ff06da0c848ca860d1d66441c05740d3813a441c285881300d2039205bc8f914060cec53f40ab805e037c272800f0e62103c04686ff152e183c81c8673016e0e3c7ea828504f2034a01fc03f01560ffa069c2af220e037c29882c5003a142c03c822900fa3acc2b8825d041213fc59c40b7a072441c30780df0aae1cc4207837b0a6224041b68eb50c6202be2e182090522006a055c4ff225500fe27b8b46805f00bc007838f015600fc2d340ab805e003c1c783f70dfe2a5c3078671007e139c0c185f10452142a017c3f7001e00bc0558a970c1e19c475a837b03061612017c3f7001e00bc055cfd10a1600fe8ca9106805f2a5c338837b0b0a060c3ae836c80373a2c07c84ff1675003e046800f0e7e00bc1c780b70036136401f838f1ebe3ec483591070b7e04ec15e401b816e003c017801b011a1cfc34e82af071e037c27285570dfe14c400e80af0b4e02ac80f853b00da0f048b19080816f006c017838f01be1394046873f001e02dc26c80d3007f0ecc01f40d3828a0e3c13f827d1ebe3ec4835807d220e04ec78240b7801e006c06f8557005e0e3c15784e50dfe14c405785a70156037429d83dd01a502be19b8b69076100be00d837b0dfe023439f80df09c600bc18f80b7001e155c146829f01ca1fec14840a1894a08346f7402f811a003c00d873f01be14c41bd835b09c613942828557027a1bfc1b6801d02ae0284055853b005e037480f830d00da0a7c2dc83c0805f1a7400e85ab015e03a401780b70cc9055e06f85310a0a1cfc2ab813d014202ac29d83dd01a603a406e80b70521034e1868414815f16ac00c854e8157418c03f86a50a1502860f989e30f620d04501403fa03e169a00dc08d007e1cfc1c783f7001e1bfc26c80a109ce1a0423d906905a24324255813b0c723d7c883814722de088c00d860915f10286046803f071e003c29880af014202ac304830a8157060c37f85a701ba18248b740a1807e0e3c046800f015e09f4298842f09c6141439f826d1fa2113409e80d30b4e03748838147003606bc29b85a3015603d42198807100a39d43a38e6102ae25444f580a11331055e26a850f12f903d61ab89e481572a1c05540d3828a050c18590b102ad02be39f838f01a612ac14483b320d607bc11180f50b4d00fe01f800f1fa202341fb873f03be3b5c273847b20d216e42e0845305ae0d940a3801b00fe02bc2218065203e142a16bc3f709ce1a0476b836d039a051419082d7031e15b42b9841a83bf00fc0078fd10dfe060c28580dd0c12074a01fc37b007d055e012840b062500fe04683f7001e077c39f836502ae139c340847b20d2051c00d8af9044600fa0abc1df06ca023439f835b001e3f44226813d0a0a142c18880dd220e407c2d2814700d6006c0d785370b46055a188c1f3158216244198e7513c613f457383111419077e046800f06da077c113901f00ca0394146856705eb140454e41df86da0c840a285a9011a1cfc26c83f7001e077c76b84e705ae41a488383ed210604ec0c78417019a142a0efc36d06421bfc0c1903502cf441c285403fa20e16aa007c03f071e09e417a8557055e0dac37f800f028a050c85882f6801f182c0ef81a903563d540b3916f061a003a1b5c08d007e0bd406f84e50e7e0e3c37f853106d61844279841304520fa47598e9e86d70abc2ab838f04f241ac7ea84f3046214dc0d481df83be24c217ac08d007e1cfc1c7836b09b20bd41e282d107ee04ec27391070d023cea1e2d0691f150dae046803f0e7e0e3c37f83f70c220f14273906906d60fb48648e9f083608a475943c5807e0e3c17ac3f70dfe184426c85310306115c770916f056a037409d4183886a14c201fc08d007e1cfc06f853109c6)))) (q (q (ReplayFast.packedGroup 6 0x10d41b980a70e7e142c00e87070e120ff437f916f099217c4039801f04320984024845708360eb42c88eea845b07e4752824483f300440b0801d048a148c37f830d003e005411681f901ca3f443bb806900ce09a40d6802f06b2183478382b7075a1a8476d8f9300e6163c21141f9802209140b0822d061a005429181f904b908b618680150a460ae411680e504d21ccc1ac800e845b0ae431583fd0dfe08b413742b9800e0e74249426f861a0054291825d897200ba0b0c18702c209020fcc3550e7d058615c8011048a061c170856b1ade0ff41b9877703f209740b041f98c72058613f816104de07e2170c2b9002209141fe873f06aa240424442b9848a18ac00883fd030e1ccc37f856b1e1608b41ac4245802214c423981870dfe091427282c70e7e0b84285837306aa1c2438384191d6e41041428593014e106c1f282b91c960c3a15cd0b504c20ae2187c01d075a39a437384870d8e163481842b98dfe040c15c87c90c750b86163873f002209142728531061a038c1708eb7019a3f441aa810685c30c34074801f0e7e007417083550e121c1c07284130f9201a40338f9307590b8618680e300f21cfc00e8473071e0b84072806910261b72170c73f081e0dac167807d00d2171425b83bf08da0db2167cfdd061d0b1e39982a984ae147c127c5010a11091600881db820a14c20ebc19306aa39fa0c3c3370021058e06e830c81ab033c06a4161928a25444a180891299056e0ad8d1702de37220adc15902c6349209ac439077d04a606481348207113c76e81b48033075c15682348023004423e852c8023004400c85c50f55006600c80fb8e460f1a024c207216900660088ef91f4a14bc1e3804900320b842b2403382c2076a00cc011071a0df41c583c7009214bc7d283851686159476a8437086a015c30683f30df603fc2f8814b01f63bb400c857d031200cc16340fb82963d9430980fb0b9d00161e5800481f709140ad8d37049e0aa40d44049819204a429783850c1a0fcc736840f0cda19c425b842f22e500661dd84868023052c01b801104821c8c29787330df601241aa87090e0e03ec07e81870042007c00c806d00d601940d686e7020616da0c5c43720a901260a581e30023052c008838121be15aa008c0370e461ccc1e783df06e60e0c1aa87090e0e004402489b109f2270a008c5b30a5e1bec00884a9095e12b4297818b019a10d47c780af1d66157401d82cf069a2a3c0b8418b87e6111c29d84230d06062c063808d0b9d004600880ff086a02ba008c14b018e057c6b781e11e0e154c008842b041218fc0b84011818e154c0af854300210f7e1e7814b0ad50f3e01b87230a5e1ccc74983cf032603ec07e8fef06aa0084036806507e62a5c1b583df10250fbe26181f9968e2b044f28089132501860fc80610b990f861058f8e87bf3a8c25b43d18af631321e7c6710cf619dc33e904282c30f3c0b081731ae10f3e67d815d1a250f2e25d815d02c2341a0c9c0fd01f601940c941759a8205d46d343c59b4205d469e43b187020e2c28541eb82de05ac67341c38a7a070c0f883b080eb07ac03a42b5856a29c20f9c3ef03e50f0632680ae87673c847c78f1e87631814817435d86e6078a124c24906b905f63808ebd21d605f2148c3730521048e38090be8233048c08c435789c20e3a083c3570c1a041c7364391882a3fd42d78b9e86d719b43608a970e7d0d8639d80368627140c27d8a8f165507be084803683c715242ac81ee830f03f4035806d0b96432c4fc4125881e2a5c0d8812482e305c427f84f5165505c65498b3280230abc00883130a7e12f2092d03d102504860b8816b1ad1047e03c85c51d2d046608f81e30232359a08ec187071e1ff427740bd817a049408e40119b0a378c0088dba823b37d408e81211b09061e1c787fd01ca061c7ea4307850a410418342a98552286a1aec24d1abd0c3e1ee84b6830f061c75e428f945e29dc5a38a8915520c3c5504205840a0a3a09fc13f139d0d5e1ef8466825f04bc7ad415b9b3634d40ad8dd2869f04e426b4337a20e03ec23d8e8086331a341c8431587962c5a15ac2b514890c4e27a84ff15050c462ad833f067228aa16bc2d702de056468842d79b82058c68d42cb85ae05bc16542d785ae370a0afc15f02d605646b8415f9b86057c6be430b942205ac0b78cfa85af058c68e42d18ce642aa0ccc5ad03310b2e0ac8d12859318cc13342c58b62136a15aca3d011229b211bc5b9056a3ef20ccd17f0f9e080202fcaf31536297c56784d3046e3cb41ae805f03310af615e8a7c846f2bcc52f8b83046e2b3a160c6310d7d03be34c80ef17fe204215eca75145a08dc54a42b58ece123a14fc13307c107768908c50829f01e40a780e481b3178c18a844a800b39446ed8e491c8636fc70f800501b1076e69e8da102b6375a0e4c1dd039238740ed8e3485230cac1ac428f96ce13ec5c341e38246047c6c241c983c60722146c2cb09d90a16036806508cd09fe28a8960840f11d410390d484fb19bc33a86f284db0614773425d84c2431402182aa8497180c1a741818bc2179c32f402f801e19bc2ee8e6d006e003c2f585e90bba178c0c08f0b0a62001c1ce802f1e9602167e8845e805f3c2c003839d0cde177473686750bd619fc7a5845f0926023c22b87ad219a1cfc0428e79005e) (q (ReplayFast.packedGroup 6 0x3f42b54023801e00140008023070a1ca41c0871b0706012203ec33d04090126380906306ce3b641a381931ade057c05382f501f5008e0008347001e001438090630e7e0dcc1e08ae9021a180c0108f070c5619ac0e2844907e6080c2e383e90562019c29680ed094e15bc2e4402183b614ba00fc7011fa2082c81a400f800a00040078101003e0d1c54b837d05a1007e0008005001e04041a3861101920f843cc805700f2007c1b38f9501d20acc38d8150803f1cfc0008005001e04041a380c907c21e6402b8fa500f21c040ff8729089214bc0a1837d0afe42c417b81b0801f01240008349000a007c50a80e500ca0154034860d023e3f443918e6d001e19b43388023075a0f740108b9880473c1c0118412803f0124307800104161ccc3918349142a001403c8701152e19b43398fd51f0a0dec11e8477003e038c26c80f11c9605240e990250a4605fa00fc60f0002082c11e8017152e19c4336800500f21c04067808f003e003c25b83dd00fa16dc011c4e50a5d007e03c8faf2286008c00f8fdd00ea01f2067c0cd206a10d42988ea7020d012600280010e02418c024873f06ce1c6438d80cf0a96039476c806900ce1ff41c780d101a6040e292803681a71c0418e831b01ca015403382ad0246040c304818f006e087417140d1838e0734011801f105e01d4293819d02460ef406840cf868e3e5407480751dc1012600280010e02418c0cd80d3023a152c0728fd100ce1ff41c78321019e012208ec0010e020014105857f0c0a0a1c0698079021a0494858811d1f2a03a417b412586f2000418f8701000a082c2bf87290c0a03d4831819b03fe11dc14380d30092139440b85170c52049424f8035130227444b780fb12ba27340de833f1c55049652185750439034e00080050e02418c0cd8729063a08cc1a380e51fa21124033852f019f205c31485c5039a031c01ac08d07f100ce0b48daf0a8a36c2002c0050cfe00d400085eb21250016069803500021c040948e8915d204ec77c8fa5035a054c77f8325064e3e840e380cf0ce619e414e85e7025e3e6c01980a7024a1cfc50a85cd000a166c26141258066029c19385e1064a19cc57481c7035a049480e80050af2130a0a9c385027700d400081291d12034c380813b1dfe05b419286730cf20a747ad8f6103bd04ee09d80d300020d2439f80351fc21a041a48e81006d04ee069800106920e0401a81291d120e0c09d82cb02a603ea06ac0d505b60b646848db302aa36da06ac0d505ba34c46f281551b9d054e17a82d682770b9c4f1412986fa00d41ae41258b9a172c3178304819f033c14440d38e52034a07dc981139e0bac4b740f58a5a3bc429840d59b72342c0aa8db481a73a94298852f08e600d474040cb81961ac435b89e88197261435589888107445c5db8c5102e62fd203ac08309ca052201ac075006a19fc2f5800106460e1488380c3a1ae1bc203ac001062e0df40b340498e020d9c1908048806b00d403a80d3071a00041be8fa51df20f1c50a85cd0196030c852822b087e08447af82630cf23e0473240cb80020df47d280cb04223d7c13082c91cc9032e7d28001078e0e7c50a81b5070e0e2c50f837d019642c428281c707f62dfc1fa8483106a1fa406a833b12960a8c72089fe81ab0fd41538b7f078a0924175834d146d032e0ba817702f233fa055c33f0682250203ac03502cd0186325865103a5017e326865303a500d601a8001069200da01ac03500020d2427184e50e7e1c6438d85d30246182410e403580020c7438080350e520126224852e806b000418e870109ca006624e908a802307ac2e840018002012401a80d500be00440c981e28023017c000804900220a1c03081d70e7e149438d8f0b003101860008049006a03540f1805fa20e0126000838d006a15ac0008011006a142c37f801d09ca138c181830d0a960054071823104520a1c1c480490a4a1c6c00c846f0abe2ff489a80db0a250126143828304f2032c37f873f223e103c54b82350cda071c02485171fba0b3c01740499d4607dc21a817e806b0e0c000c04901ea04a486f804900020e042b5401b880e0e9a000c0f500920b9400886ff027a13941818079061a0e041bc80350a4a149c39187290e321c6c33487fd09ba0c1c072807d02a601d41ce87670b42001c20481fb0002006c04683108003000409d8557057a09244e7805f14ba29042fb80aa806b01241bc838101ea0c0c3fe80e5006a1cfc2d9840f0dba01d486980610cda133c289859b07dd00d607a80490ffa03941bc83810e6604940e180fb0276155c01a41258ffa039418683030b2601d41d980fb000204ec01a82490a020ad207dc939049e006a07ac04907160e041d88ea903c503463048f76814f11044b8404981f6004402480a71cfe034c39f40b7890e1074298404981a6012477c8fa5003a0c0c0b08101014e02dc092873e816f004437f8161009204047d2830d002a029c40a80c90f560c0c27280d31df2061c068840d1d4606fc2919061016e1cfc54b840f0cda0df42e68f7504ae13fc07a8a8f03f207040d441f99ca205dc6d640f581ea0a3c59d8b61076e38820dfc43501a1058600884e5003a034c0248ef9070a1cfc20781be81a71ccc1e340a7870a012600881f9045a1cfc069801102c2061c0fc850b045a1cfc1aa82450b26) (ReplayFast.packedGroup 6 0x254113401f801a003c558801f0ad6038c186401f9562142a007c729001d00660598018803b273c23f823e802b005401a400f803e003c006800500aa0a548038329001a00c42f380af20c6001404e801d020a01a202ac01d003e1ccc08281f2806315dc616816518a5007e00782c70e02418c0028295061201e431e800d013a0a84282803101ba114403a84e3044a1aa400f849b094e121c0cb901f2016053412c806d00d6015c03283e11d2e3b1410d8a970c0a06ac180835b0b920e6c0ea840d016201544e7847f1c7a2cc459a8b2f03ea1c4a02ac0a10aae09dc3cb87870a020d0a00fc03101ba01d43809063000a0a54006809d0a6218ac525801f00e600ba018c00d000a05040a6822703e20a541bc80311d8a42c47e881af09a215cc0c0401d801a14c4525825c801f1ca400681e300be0e2400680050e66017c143828100c2007402a80dd031a193c32c84c900f6088c007901f00ae068a007cee704da42c4007407b89920a5c14a8219001d0076380801c80c30dec02fc00d03c6003402a805f20160e3a02fc05501ba097c02f8061049501ce24d829f08d214c202ac50b001b0e140064033818608cc011402180b601645a6401b8abe158c0d281cf086e207a008c15902de2ed2006c00506a6003439f8381003600440818032803700440058011003600141a8855d001a4104142855f0b86001c1ce8381092a015401080fe80ab14ac80f8f0a80430fac05d401b801a00141a980730e7d00360088381000a0d4433f807d004200341eb801a804319fc117801b9562027a006c05500fa128400883730e5200842978381000a0d14150800d00362ac4052400d8bd61eb400680ad156202f403d830a80fb00440108055070200141a8867f00fa0f5c04f83830cea178c33e85dd0cbe0f8c25b81330dd101f60088729004214bc7858011000a0d44003839d01090156010804f8e5214c201ac05701ed00ce0858351000e0e7433f85dd0ac6027c1bb915d0b75008615c8011870a0042007c00f22f5006621283148023004437f86fd000a0d141a981f280230e0c1b98019000a004415d8033068a0d4c045809d00421cfc38d8719009e1a0c01a8777015e01cc02a8267000a0274156852b0be218248b380c700da409415783991eee082405c80da80e7149c01b403582b600dc082809680431ca42248020803b1bfc0f94019802200141a282bb013a052c12f84e30d061c6400880dd00ea097c00283450296058c019835300321cfa008c383003a00141a98035002201560d3803680230dcc019808b00221ddc00e800506a61bf401a871b04ce02bc1c08345055a00dc27686810972027c23b80c7011a09fa01ac01d0dfa00440028345013a0c3438c8072803b0e0c00283530e7e00cc00e802108921bfc01b401d800a0d4c1b9873f0066022c00887771e3e0d140728fd1061a019c84b85c5006a095a008c033000a0d141a9808b013a090412f83731b020e041c184eb003a1cfc38d871900e6051c03f80810022093413f401d84820c2c02a814b09ca097c00e8005013a0a84394849d016a043403d807f028e0b7c039809f00fa148c3e49183015101f607a85310d92176c300865108761d8c2ce407b8c7a13ac6c08f1f002209341f880c880ab045c7ef80bc8067179c2f68005068a022c04e80910eee02bc7c7806500aa0aec0b185ed006601a438c916680d317bc2f385ed00423f2c29640338bde17b401984ec80ab022c00283530bda179c2f0809100f63e3c05380af0bde104c1a28acd016e033c394805500ce01a43bb838100fa0a5c14c823904320bdc1c981ca80fb179c2f680af0bc217bc2098f8f00aa027c2ea87bb055601f2067c5e70bc217b403d85ef068a0dbc1b485d501a102de2f085e70bda02bc2f784131f1e0154034877700f6001404e8021088a2e5416f84a70a5a209c15583cd05e21cfa053c08b01223e3c03385e70bda17840578777159a01ec0028345013a0c0c0a3814b09c6086407180730b8a1c642f785e706e609847b28597016d02461c18005068a033c07480d3014e0aec15f808b0e521c6416580d50bde17840c5809081ab2ac407482d701da098406a8555158103b62f68005013a1a0c76385ef0bc2010c0c480ed042600941ca841a81db17b4002809d1d8e079c2be40e98bce17b42f08580819f00141a280cf014d036e56085d71325034e38e80a681a3120410c40cf8bce1784002809d04821c6428340c983c209d43d482f2814f00141a283530551022e1a88004806719dc8b3400f8dfe3aaa002c001000a003c2b1855f0bba157433f85eb0bc6022c1948323220a029c0d981010a9603947e8806900ce172432f8379023e2ff409f80db196600cc63040a7801e17ac33f800101160c8c19485e30bd21774002911f0e3a0dec39f8ebd02fa1f9c19781430a5d023e003839d014d022e0008349001e001c1ce85eb0cfe0014000808b011e0d9c19580a79fa23d2a047c08b001e178c2f5867f0aba17742af800500021d5c39f829101ca3f44034907681170d1c00040239e1600da007c005011e064c000800f0116008c2b5837d0e15023e000800f16e6008a045c02306920002024c33b12e9008e011800f000a0004024836709de01a402a8065011603243fe83568093008c007800500021c0439f802108920fcc1f090a900ca))) (q (q (ReplayFast.packedGroup 6 0x1c039800700ce026c81d400785fa01ac14a8227044603cc329864d0e0200c432b865d000e00a40d785bb00ca085c0164029830a00a475d4027852a009c10f8139044207c4039402782661ce40214021958216c44c140038a3614741fe86ff0c1242847c5907b0182116420c8ed700f203ac1d5802100da009c107913080031ce439e80c7071a1ce439e8001050e0e0c001865d03b2037c01c87c303c501561af83a48073195401c4031806200da019c98712ce0ccc4bc402d80661014125401f87e600b2008c01113521cd439884f5018d004639880110e6a3752008c055070e1c8c37d9195142a01d42788011042225b429984c50d5627041628b2d032a01dc4a48639003d004650a80550022270203ac4f100bb1cc44e240558e6a1ccc0b84011870e00440dc8735098a26a2022c9690112259a011c3651f6209e402e80230089002e19a800a80130154004402f80aa00ba039c0550b0d01c602a80a280db015417b406980aa0ba2032c0550345018602a82d280bf0154158405b80aa0a92012c055004901660388055821a1cd402a885480af14040c140558a06211a029c61904e1014635d83a2809f1824246404d8d564224863401f87e6184400f40499516140c27f8a98808f08341bf404584761434288820680870fac8104041869200148cc400f932e279c4da8293130d0006000800e8077000456d40398002067a01bc001015d00d6000849c8067000425a4031800206ea016c00104a100ae00090428053000440b40238002418a010c0011fd1007e00085f0803b065455a401b931a02244be4017815601244a74015868a089a009c34106722512008c97f06c6256a006cabf1315002e22c839080130a342744007868e055a001c5a70ad50006001804d0001000e02380018012001c1ce855d0abe158c005800100b2010c022802100063f5c6308903121a3c9c0d7911f024d000e00080150002015c02d800b0012137c00b80310a822372000c007073a3d2c00883eb0016002401580070002004c6308011073a3d2c1f5800b001217a42ee855f0ac22fd426f848b022204e40968023189e000c24981e502f604d40144001800e0e747a5801107d6002c004802b000e0e747a5801107d6002c00485e90cfa19fc2ee866f09be04e40068e6d043e00dc273812b000100360048007073a3d2c005855f003e157400e853908be033433a866f001a00dc0a7801b2211003600485e90cfa0034273401f8022002c00f402b8266137a009c007073a3d2c0098010803f00247d782cd00123dc2008c00b001215742af8011003a13fc00880230e66002c004855f0aba004400e90e30046001c1ce849308be17a433e80371e16139c3d680ff009d006e004800d07b100462658009000e0e7401d8f4a8017004400585510a66118c0048021008a010c0208007073a19d42f1802b08be038400d802307b612147ff837080370f540018007005a338c614801f19ad004639a801b0e7a002c008845902610046005854d002219d433e84b10bd2139c004855f0aba170c5588491018a2c9418984ca802300242af855d0b86004400b802302d6303a015c4c70012008402280410aba157c4798911124203e4015401180223184011c0090aba157c54780090aba157c548401f890a00e200bc017000d006e003839d01ad005e242848b18150046003839d1f9d002639d8011001204dc76a800a8013005c00480110f860f64290401780220024099800b07d61cec16a84d680131cec2f4867d0bba006c084803709ce002c00d808300220fac39d8009003e177408480371ce2411c31e80231fa2086c3d6800300f20334003802d073a17ac33f855d0cde439c87a802907921bbc375865d043e02fc74d8b13002e10a2011c083003e1eb40118bf50226304a011c1150241002600d80830016007c7e8821b0f5a000c00883eb0e76001c01685eb0bba157c2b1856114b212fc1dc84d7069e43d4014881502220f2413580e72232132c070865d0e96014c82380090fa6107c1da8c628037002c008873b0bd219f416a80c3019a006c2738023223e1c843bb847101b2096a011c5e90cfa006c27383608037004439d800b05aa030c33e801b223e1c847e8914c8037004439d82d50862004439d800b07d60b541a7867f018603340118e9d013e023c10d84bf0066164c003855f0ac2296401483c909ae04b487a8003022200b42ae86eb0e4e0dcc0e4853100363d8c02f402998b205ac6034011802219d43378051006a004602a827d0052004406e80f70e72432a02ac02900220bfc75440118022015413e80290e763c2c01b911f0e5a3c2486582f880ab00a439d85dd1e163f140f740298052015401a827c80ab0e2c01440358e7615742af8ef91f4a021a014c73b0bd219f4014803509ce030c047911f006d00a60148055018600d439386750cde1bcc066808f223e1cec39c85eb0932440c1c0838922d900a606180350f5a157c02a80ff078643d42c980cd011e086c08c8003000e00c41e9873b005a3a640738657088600a486d81d103da1d343cd843100bf178c2f58265018610a4293812b06da09cc1e8816b021d01560618035011e001c1ce85e90a2d00d639d8731004500263bf87b9001100c62138c5c803f07748908c2b02ba2fd2008c0110131003e007800d000a027400f87011562) (ReplayFast.packedGroup 5 0x1f7441b87ef0f263e14191804900ba0d6c0fe82530c8a1cec21284970085008e01c8617008a1adc3878009028a050c41a87e9106e1fe4380820b004618440248363004a3acc009851b009a00fc014802f069608dc019911b008500a610580391ee6009e39d8042804b01243088045007200dc528917f191a1154021802f0b46013c01383a900490026004805a801700e4022804906c6011c3f7879300c600c402e85f904021fcc02980290b46015a004c3730011001e003800a80030004005403b8076002a035c2f1001501a639c800a80cf18a400540658c06002a01ec73d001500d632f800a805b0a6c01640238e02008a003c345000d006601e8018801700d44d840038006002a011c347004500d628180348073018c01c4057836e006c160804a800b1cec002404b80ae011c280804a80af019439e89a100961c34002804b0e76015a032c72b1349018e395801280bf010c01b803103320122008c0111ea1005e0088016801f0044007405d80222a7202cc011161d01560088850809b00444de404b8022268a024c01112c501160088986808700444f340418022271a01fc011136900e600889ea806f00444ef40358022278a019c01112e900c6008894e805f00444ec400980be2ba4004832b0802100c016c29d004900a6008803e80430044031401b80221042009c3c700231cd4008400d83fa1e4c2ec842115e100160028503136d00163818063000a032c009801b0a06003200dc6170d0e17dc2808503008e146c4d3897b06c625647d8896b067e090c84d88290a321fa44cd8e41000626b2009c6170196001434385f71b7a3b7c19680130a060cfc1a0896b128e0a541a581e91359004e00286870026006c31e85b1004202244c840138196185c76f88330e8e20d43f485f7000a1a1c6de80130b46006e026801b0019004e00285f700261c0c7dc80450066419c18c898b00371304262851b0035009e0d082c30ce6415a002c027139e001428089e6804f009c39a89e6804f140c4d940118022011c002838709fe0032008c731232a0042002c731000a465402440058e621cd44e7800509ea0172002c7350e620a84002802706924662013c7310e661c8c013813d168e26544f4833100aa2612013c7350e620a8400290a0802301040084007800e0df41c586270eea089a003c73d0e52001c013802e800f1ca414a802906523b1400380270e023ec4725864d0cae194c39e8379006a088c23b85bd072e12cc21680690a5d00a632e820b052a001c2f08215005200c40398067005900c603783ed07ca16ec1ba402d8bce1c0410580370bde001c02c82fb044e195c02591448053)) (q (ReplayFast.packedGroup 4 0x4c002803d00250006000800f0e76011c27f803e80030c2401c80450d6e000c0348043001220d43f4803f000e00cc0008058800f0bac01e83a0800300fc0228003001220d43f488370ff201a40218065000200e435b8007001600bc731803700ce00d401e85a316ae011a005c003000e0d1401c804506c61894123803f001220d43f488370ff21e4c034804300021adc02a834b007a01ac0188047098a0e8401b811b003607f45ab82e505da0bbc02882550b46005400c8fc107ce38ba004c06500721adc77980490422007c01d804b154a0102001c021001200e400985050a36000c00840098072185c02286b70e1e20d43d08009065a0d140198013007e06441758026801300e430b80450d6e1c3c0048145106a1e8441b8023006200340058fb11f0a00cc00b8673051600b4457803f003a00ba006c51b009a008c01885f90072185c02286b70e1e20d43ee88370fde1e4c01f846b00523e14024805d06c6191439d8043001a07f4129844d00be125c0258093075e108a006c0390c2e011435b870f106e1fbc01180310bf220d428d804d007e11ac0148f8500ba191402483630012050c37b802500e201842a6800d005e0ea413d4029807e1c0401c86f70ce60a2c33c8295005600cc00b80ee804b00c42fc80390c2e011435b870f106a) (ReplayFast.packedGroup 0 0x9872b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25621 : (runProg 6 (evenMask 217) (s25621,get4 s25621 0) p25621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h91 h96 h102 h106 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25621 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1038 53),(R Z5101 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),Z6130,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2780 117),Z7455,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4234,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1217 96),Z5339,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2140,Z6426,Z2140,Z2140⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z514 u15 15),Z4644,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1436,(R Z5715 u106 106),Z1436,Z1436⟩,⟨(R u46 (R u14 Z2364 14) 46),Z6742,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5843,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2613,Z7073,Z2613,Z2613⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1090,Z5186,Z1090,Z1090⟩,⟨Z1981,Z6206,Z1981,Z1981⟩,⟨(R u53 Z2819 53),Z7534,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4306,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1288,Z5404,Z1288,Z1288⟩,⟨Z2222,Z6502,Z2222,Z2222⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z563 4),Z4696,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1487,(R Z5757 u106 106),Z1487,Z1487⟩,⟨Z2435,Z6784,Z2435,Z2435⟩,(R u128 Z3291 128)⟩,⟨⟨Z897,(R (R Z5008 u15 15) u79 79),Z897,Z897⟩,⟨(R Z1734 u38 38),Z5865,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2665,Z7118,Z2665,Z2665⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1126,Z5228,Z1126,Z1126⟩,⟨Z2024,Z6270,Z2024,Z2024⟩,⟨(R Z2880 u64 64),Z7649,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4367 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,(R (R Z5469 u91 91) u106 106),Z1328,Z1328⟩,⟨Z2245,Z6582,Z2245,Z2245⟩,(R u121 Z3028 121)⟩,⟨⟨Z619,(R (R Z4905 u15 15) u79 79),Z619,Z619⟩,⟨(R u14 Z1520 14),(R Z5779 u106 106),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u46 Z2467 46),Z6839,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3317⟩,⟨⟨Z940,(R (R Z5030 u15 15) u79 79),Z940,Z940⟩,⟨Z1815,Z5990,Z1815,Z1815⟩,⟨Z2707,Z7295,Z2707,Z2707⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4150 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1176,Z5301,Z1176,Z1176⟩,⟨(R u102 Z2068 102),Z6342,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z422 65),(R Z4570 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1363,(R Z5508 u91 91),Z1363,Z1363⟩,⟨(R u46 Z2299 46),Z6678,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u14 Z660 14),(R (R Z4934 u15 15) u79 79),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1568,Z5811,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6972,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3390⟩,⟨⟨(R u4 Z987 4),(R (R Z5050 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),Z6062,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),Z7405,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1056 117),(R Z5150 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1957 102),Z6146,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7477,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R Z251 u38 38),Z4249,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1231,(R Z5378 u106 106),Z1231,Z1231⟩,⟨Z2151,Z6450,Z2151,Z2151⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4670,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1447,Z5720,Z1447,Z1447⟩,⟨Z2403,Z6751,Z2403,Z2403⟩,(R u128 Z3199 128)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5849,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2637,Z7080,Z2637,Z2637⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1105,Z5192,Z1105,Z1105⟩,⟨Z1995,Z6226,Z1995,Z1995⟩,⟨(R u117 Z2833 117),Z7576,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4314 u91 91),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1300,Z5408,Z1300,Z1300⟩,⟨Z2228,Z6526,Z2228,Z2228⟩,Z2999⟩,⟨⟨(R u68 Z577 68),Z4704,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1498,(R Z5762 u106 106),Z1498,Z1498⟩,⟨Z2444,Z6791,Z2444,Z2444⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨Z905,(R (R (R Z5013 u15 15) u79 79) u106 106),Z905,Z905⟩,⟨(R u102 Z1744 102),Z5869,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2669,Z7135,Z2669,Z2669⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4090 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1134,Z5260,Z1134,Z1134⟩,⟨Z2028,Z6294,Z2028,Z2028⟩,⟨(R Z2885 u64 64),Z7695,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4394,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1334,(R Z5486 u91 91),Z1334,Z1334⟩,⟨Z2266,Z6606,Z2266,Z2266⟩,(R Z3050 u91 91)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4913 u15 15) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1530 96),(R Z5784 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u128 Z2486 128),Z6875,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3341⟩,⟨⟨Z966,(R (R Z5035 u15 15) u79 79),Z966,Z966⟩,⟨(R u4 Z1822 4),Z6006,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2716,Z7302,Z2716,Z2716⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4174,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1180,Z5308,Z1180,Z1180⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z430 65),(R Z4581 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1397,(R Z5549 u106 106),Z1397,Z1397⟩,⟨(R Z2344 u110 110),Z6716,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3094⟩,⟨⟨(R u14 Z664 14),(R (R Z4938 u15 15) u79 79),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 Z1588 96),Z5821,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2581,Z7043,Z2581,Z2581⟩,Z3420⟩,⟨⟨(R u68 Z1002 68),(R (R Z5055 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),Z6078,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),Z7418,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1064 117),Z5163,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1969 102),Z6170,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7502,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4254 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1248 57),Z5395,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6462,Z2196,Z2196⟩,(R u57 Z2952 57)⟩,⟨⟨Z546,Z4680,Z546,Z546⟩,⟨Z1471,Z5725,Z1471,Z1471⟩,⟨Z2409,Z6767,Z2409,Z2409⟩,(R Z3233 u64 64)⟩,⟨⟨Z864,(R (R Z4973 u15 15) u79 79),Z864,Z864⟩,⟨(R u1 Z1663 1),Z5855,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2648,Z7090,Z2648,Z2648⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1114,Z5206,Z1114,Z1114⟩,⟨Z2009,Z6242,Z2009,Z2009⟩,⟨(R u117 Z2844 117),Z7633,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4344 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1311,Z5412,Z1311,Z1311⟩,⟨Z2236,Z6546,Z2236,Z2236⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z586 68),Z4708,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u14 Z1506 14),(R Z5769 u106 106),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2452 u79 79),Z6809,(R Z2452 u79 79),(R Z2452 u79 79)⟩,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨Z914,(R (R (R Z5017 u15 15) u79 79) u106 106),Z914,Z914⟩,⟨Z1782,Z5958,Z1782,Z1782⟩,⟨Z2677,Z7165,Z2677,Z2677⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4113 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1151,(R Z5273 u106 106),Z1151,Z1151⟩,⟨(R Z2052 u38 38),Z6310,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u128 Z2896 128),Z7739,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z378 68),Z4414,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1338,(R Z5493 u91 91),Z1338,Z1338⟩,⟨Z2276,Z6630,Z2276,Z2276⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z651 u79 79),(R (R Z4920 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1537 96),Z5789,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u128 Z2497 128),Z6892,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3355⟩,⟨⟨Z970,(R (R Z5040 u15 15) u79 79),Z970,Z970⟩,⟨(R u4 Z1831 4),Z6030,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),Z7332,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4186,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1189,Z5312,Z1189,Z1189⟩,⟨(R u57 Z2102 57),Z6390,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2933 121)⟩,⟨⟨Z464,(R Z4586 u106 106),Z464,Z464⟩,⟨Z1409,Z5567,Z1409,Z1409⟩,⟨(R u46 Z2349 46),Z6732,(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3098⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R (R Z4948 u15 15) u79 79),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u96 Z1635 96),Z5831,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2601,Z7057,Z2601,Z2601⟩,Z3427⟩,⟨⟨(R u68 Z1010 68),Z5066,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z7429,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,Z5177,Z1070,Z1070⟩,⟨(R (R u102 Z1974 102) u110 110),Z6190,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2809 53),Z7513,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4286,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1271 121),Z5400,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,Z6486,Z2212,Z2212⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z555 4),Z4690,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1478,(R Z5753 u106 106),Z1478,Z1478⟩,⟨Z2418,Z6777,Z2418,Z2418⟩,(R u128 Z3243 128)⟩,⟨⟨Z887,(R (R Z4978 u15 15) u79 79),Z887,Z887⟩,⟨(R u65 Z1700 65),Z5860,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z7107,Z2660,Z2660⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3886,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1121,(R Z5215 u91 91),Z1121,Z1121⟩,⟨Z2014,Z6256,Z2014,Z2014⟩,⟨(R u117 Z2848 117),Z7644,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4358 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1319,Z5417,Z1319,Z1319⟩,⟨Z2240,Z6570,Z2240,Z2240⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z592 68),Z4725,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u14 Z1510 14),(R Z5774 u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u46 Z2458 46),Z6823,(R u46 Z2458 46),(R u46 Z2458 46)⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨Z922,(R (R Z5021 u15 15) u79 79),Z922,Z922⟩,⟨Z1790,Z5974,Z1790,Z1790⟩,⟨Z2694,Z7193,Z2694,Z2694⟩,Z3599⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4122,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1160,Z5290,Z1160,Z1160⟩,⟨(R u102 Z2058 102),Z6322,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u128 Z2903 128),Z7834,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4558 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,(R Z5502 u91 91),Z1346,Z1346⟩,⟨(R Z2291 u106 106),Z6653,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R Z1551 u78 78),Z5801,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6940,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3375⟩,⟨⟨(R u4 Z980 4),(R (R Z5045 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),Z6046,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),Z7359,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4210,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1210 96),(R Z5325 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2126 121),Z6410,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z490 u106 106),Z4615,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1420 u32 32),Z5579,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z6736,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5838,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2608,Z7066,Z2608,Z2608⟩,Z3470⟩,⟨⟨(R u68 Z1016 68),Z5084,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6118,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2757 53),Z7447,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1041 53),Z5111,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1917 117),Z6134,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7456,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4238,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1219 96),(R Z5374 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2145,Z6430,Z2145,Z2145⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z515 u15 15),Z4656,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1438 96),Z5717,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z6743,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,Z3158⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4960 u15 15) u79 79) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5845,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2623,Z7076,Z2623,Z2623⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,Z5188,Z1093,Z1093⟩,⟨Z1982,Z6210,Z1982,Z1982⟩,⟨(R u53 Z2820 53),Z7544,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4309,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1290,Z5405,Z1290,Z1290⟩,⟨Z2223,Z6506,Z2223,Z2223⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z564 4),Z4698,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1495,(R Z5758 u106 106),Z1495,Z1495⟩,⟨Z2438,Z6787,Z2438,Z2438⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨Z899,(R (R Z5010 u15 15) u79 79),Z899,Z899⟩,⟨(R Z1735 u38 38),Z5866,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2666,Z7123,Z2666,Z2666⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4066 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1127,Z5232,Z1127,Z1127⟩,⟨Z2025,Z6274,Z2025,Z2025⟩,⟨(R Z2881 u64 64),Z7650,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4368 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1329,(R (R Z5471 u91 91) u106 106),Z1329,Z1329⟩,⟨Z2248,Z6590,Z2248,Z2248⟩,(R u121 Z3036 121)⟩,⟨⟨Z644,(R (R (R Z4906 u15 15) u79 79) u91 91),Z644,Z644⟩,⟨(R Z1522 u32 32),(R Z5780 u106 106),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u46 Z2469 46),Z6842,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3319⟩,⟨⟨Z941,(R (R Z5032 u15 15) u79 79),Z941,Z941⟩,⟨Z1816,Z5994,Z1816,Z1816⟩,⟨Z2713,Z7296,Z2713,Z2713⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4158,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1177,Z5302,Z1177,Z1177⟩,⟨(R u102 Z2070 102),Z6350,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z424 65),(R Z4572 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1364,(R Z5544 u106 106),Z1364,Z1364⟩,⟨Z2334,Z6682,Z2334,Z2334⟩,(R u128 Z3091 128)⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R (R Z4935 u15 15) u79 79),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1571,Z5812,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6976,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3412⟩,⟨⟨(R u4 Z989 4),(R (R Z5052 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),Z6066,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),Z7406,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),(R Z5151 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1962 102),Z6150,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2786 117),Z7480,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u102 Z258 102),Z4250,(R u102 Z258 102),(R u102 Z258 102)⟩,⟨Z1235,(R Z5379 u106 106),Z1235,Z1235⟩,⟨(R u46 Z2154 46),Z6454,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z543 u91 91),Z4674,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1450,Z5722,Z1450,Z1450⟩,⟨Z2404,Z6755,Z2404,Z2404⟩,(R Z3209 u110 110)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5851,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2639,Z7083,Z2639,Z2639⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1108,Z5194,Z1108,Z1108⟩,⟨Z2004,Z6234,Z2004,Z2004⟩,⟨(R u117 Z2835 117),Z7578,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z334,(R (R Z4330 u91 91) u106 106),Z334,Z334⟩,⟨Z1302,Z5409,Z1302,Z1302⟩,⟨Z2232,Z6534,Z2232,Z2232⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z580 68),Z4705,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,(R Z5764 u106 106),Z1499,Z1499⟩,⟨(R Z2449 u79 79),Z6794,(R Z2449 u79 79),(R Z2449 u79 79)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨Z908,(R (R (R Z5014 u15 15) u79 79) u106 106),Z908,Z908⟩,⟨(R u102 Z1750 102),Z5871,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2670,Z7137,Z2670,Z2670⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4094 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1135,Z5266,Z1135,Z1135⟩,⟨Z2029,Z6298,Z2029,Z2029⟩,⟨(R u128 Z2890 128),Z7697,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z372 68),Z4398,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1335,(R Z5488 u91 91),Z1335,Z1335⟩,⟨Z2267,Z6610,Z2267,Z2267⟩,Z3052⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4915 u15 15) u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1531,(R Z5785 u106 106),Z1531,Z1531⟩,⟨Z2487,Z6886,Z2487,Z2487⟩,Z3351⟩,⟨⟨(R Z967 u91 91),(R (R Z5036 u15 15) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1825 4),Z6010,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2717,Z7304,Z2717,Z2717⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4175,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1181,Z5309,Z1181,Z1181⟩,⟨(R u57 Z2086 57),Z6370,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z431 65),(R Z4582 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1398,(R Z5550 u106 106),Z1398,Z1398⟩,⟨(R Z2345 u110 110),Z6718,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1594,Z5822,Z1594,Z1594⟩,⟨Z2582,Z7048,Z2582,Z2582⟩,Z3422⟩,⟨⟨(R u68 Z1004 68),(R (R Z5056 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),Z6082,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2748 117),Z7421,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),Z5170,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6174,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2806,Z7503,Z2806,Z2806⟩⟩,⟨⟨Z281,Z4258,Z281,Z281⟩,⟨(R u57 Z1250 57),Z5397,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2198,Z6470,Z2198,Z2198⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z548 4),Z4682,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,Z5731,Z1472,Z1472⟩,⟨Z2412,Z6768,Z2412,Z2412⟩,(R Z3234 u64 64)⟩,⟨⟨Z879,(R (R Z4975 u15 15) u79 79),Z879,Z879⟩,⟨(R u65 Z1689 65),Z5856,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z7093,Z2649,Z2649⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3882,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1116,Z5207,Z1116,Z1116⟩,⟨Z2010,Z6246,Z2010,Z2010⟩,⟨(R u117 Z2845 117),Z7635,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4346 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1312,Z5414,Z1312,Z1312⟩,⟨Z2237,Z6550,Z2237,Z2237⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z587 68),Z4714,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1507,(R Z5770 u106 106),Z1507,Z1507⟩,⟨Z2454,Z6818,Z2454,Z2454⟩,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨Z915,(R (R (R Z5018 u15 15) u79 79) u106 106),Z915,Z915⟩,⟨Z1787,Z5962,Z1787,Z1787⟩,⟨Z2680,Z7175,Z2680,Z2680⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4114 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1153,(R Z5275 u106 106),Z1153,Z1153⟩,⟨(R Z2053 u38 38),Z6312,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u128 Z2899 128),Z7754,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z379 68),Z4418,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1339,(R Z5494 u91 91),Z1339,Z1339⟩,⟨Z2278,Z6634,Z2278,Z2278⟩,(R Z3075 u64 64)⟩,⟨⟨(R u14 Z653 14),(R (R Z4921 u15 15) u79 79),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 Z1539 96),Z5794,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u128 Z2499 128),Z6919,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3357⟩,⟨⟨(R u4 Z973 4),(R (R Z5041 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),Z6034,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),Z7333,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4190,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1203 u32 32),(R Z5313 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2121 121),Z6394,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2934 121)⟩,⟨⟨Z469,Z4608,Z469,Z469⟩,⟨(R Z1415 u32 32),Z5570,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2351 46),Z6733,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3102⟩,⟨⟨(R u14 Z669 14),(R (R Z4949 u15 15) u79 79),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5833,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2602,Z7058,Z2602,Z2602⟩,Z3428⟩,⟨⟨(R u68 Z1012 68),Z5072,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6106,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2753,Z7438,Z2753,Z2753⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5181,Z1076,Z1076⟩,⟨(R (R u102 Z1975 102) u110 110),Z6194,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u53 Z2810 53),Z7514,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z304,Z4290,Z304,Z304⟩,⟨(R u121 Z1279 121),Z5401,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,Z6494,Z2216,Z2216⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z557 4),Z4691,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1479,(R Z5754 u106 106),Z1479,Z1479⟩,⟨Z2428,Z6781,Z2428,Z2428⟩,(R u128 Z3245 128)⟩,⟨⟨Z888,(R (R (R Z5002 u15 15) u79 79) u106 106),Z888,Z888⟩,⟨Z1706,Z5861,Z1706,Z1706⟩,⟨Z2661,Z7108,Z2661,Z2661⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4050 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1123,(R Z5219 u91 91),Z1123,Z1123⟩,⟨Z2021,Z6258,Z2021,Z2021⟩,⟨Z2857,Z7645,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z351 4),(R Z4362 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1320,(R Z5428 u91 91),Z1320,Z1320⟩,⟨Z2241,Z6574,Z2241,Z2241⟩,(R u57 Z3014 57)⟩,⟨⟨Z595,Z4726,Z595,Z595⟩,⟨(R u14 Z1517 14),(R Z5775 u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2459,Z6827,Z2459,Z2459⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨Z926,(R (R Z5026 u15 15) u79 79),Z926,Z926⟩,⟨Z1808,Z5978,Z1808,Z1808⟩,⟨Z2695,Z7197,Z2695,Z2695⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4126,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1161,Z5292,Z1161,Z1161⟩,⟨(R u102 Z2059 102),Z6326,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2904,Z7835,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z415 65),(R Z4562 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1347,(R Z5504 u91 91),Z1347,Z1347⟩,⟨(R Z2292 u106 106),Z6654,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3087⟩,⟨⟨(R u14 Z657 14),(R (R Z4929 u15 15) u79 79),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1553,Z5802,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6941,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3382⟩,⟨⟨(R u4 Z982 4),(R (R Z5046 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),Z6050,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z7360,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4214 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1212,(R Z5326 u91 91),Z1212,Z1212⟩,⟨(R u121 Z2128 121),Z6414,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4616,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1431 96),Z5583,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 (R u14 Z2358 14) 46),Z6737,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5839,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2609,Z7070,Z2609,Z2609⟩,Z3471⟩,⟨⟨Z1023,Z5087,Z1023,Z1023⟩,⟨(R u117 Z1909 117),Z6122,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),Z7448,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1043 53),Z5114,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u102 Z1951 102),Z6138,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2783 117),Z7474,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z225,Z4242,Z225,Z225⟩,⟨(R u96 Z1222 96),(R Z5375 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u46 Z2147 46),Z6438,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z2946⟩,⟨⟨Z517,Z4662,Z517,Z517⟩,⟨(R u96 Z1439 96),Z5718,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2401,Z6745,Z2401,Z2401⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5846,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2634,Z7077,Z2634,Z2634⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,Z5189,Z1098,Z1098⟩,⟨Z1984,Z6214,Z1984,Z1984⟩,⟨(R u53 Z2821 53),Z7567,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z330,Z4310,Z330,Z330⟩,⟨Z1291,Z5406,Z1291,Z1291⟩,⟨Z2224,Z6510,Z2224,Z2224⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z566 4),Z4700,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1496,(R Z5759 u106 106),Z1496,Z1496⟩,⟨Z2439,Z6788,Z2439,Z2439⟩,(R u128 Z3295 128)⟩,⟨⟨Z901,(R (R Z5011 u15 15) u79 79),Z901,Z901⟩,⟨Z1736,Z5867,Z1736,Z1736⟩,⟨Z2667,Z7126,Z2667,Z2667⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1128,Z5233,Z1128,Z1128⟩,⟨Z2026,Z6282,Z2026,Z2026⟩,⟨(R Z2883 u64 64),Z7662,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4382 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1330,(R (R Z5472 u91 91) u106 106),Z1330,Z1330⟩,⟨Z2254,Z6594,Z2254,Z2254⟩,(R u121 Z3037 121)⟩,⟨⟨Z645,(R (R Z4907 u15 15) u79 79),Z645,Z645⟩,⟨(R u96 Z1527 96),(R Z5781 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2472,Z6843,Z2472,Z2472⟩,Z3327⟩,⟨⟨Z942,(R (R Z5033 u15 15) u79 79),Z942,Z942⟩,⟨Z1817,Z5998,Z1817,Z1817⟩,⟨Z2714,Z7297,Z2714,Z2714⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4162,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1178,Z5305,Z1178,Z1178⟩,⟨(R u102 Z2072 102),Z6358,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z427 65),(R Z4574 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R Z5546 u106 106),Z1394,Z1394⟩,⟨Z2336,Z6702,Z2336,Z2336⟩,Z3092⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R (R Z4936 u15 15) u79 79),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u96 Z1581 96),Z5816,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2560,Z7022,Z2560,Z2560⟩,Z3413⟩,⟨⟨(R u4 Z990 4),(R (R Z5053 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),Z6070,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),Z7414,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1059 117),(R Z5153 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1963 102),Z6158,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z7481,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u102 Z264 102),Z4251,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u57 Z1239 57),(R Z5380 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6456,Z2189,Z2189⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4676,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1469,Z5723,Z1469,Z1469⟩,⟨Z2406,Z6764,Z2406,Z2406⟩,Z3211⟩,⟨⟨(R u65 Z854 65),(R (R Z4970 u15 15) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5852,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2645,Z7085,Z2645,Z2645⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3879,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1110,Z5201,Z1110,Z1110⟩,⟨Z2005,Z6236,Z2005,Z2005⟩,⟨(R u117 Z2836 117),Z7586,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4334 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,Z5410,Z1305,Z1305⟩,⟨Z2233,Z6538,Z2233,Z2233⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z581 68),Z4706,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,(R Z5766 u106 106),Z1500,Z1500⟩,⟨(R Z2450 u79 79),Z6795,(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R u128 Z3301 128)⟩,⟨⟨Z911,(R (R (R Z5015 u15 15) u79 79) u106 106),Z911,Z911⟩,⟨(R Z1762 u106 106),Z5872,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2671,Z7143,Z2671,Z2671⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4096 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1137,(R Z5269 u106 106),Z1137,Z1137⟩,⟨Z2030,Z6302,Z2030,Z2030⟩,⟨(R u128 Z2893 128),Z7703,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z373 68),Z4406,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,(R Z5490 u91 91),Z1336,Z1336⟩,⟨Z2268,Z6618,Z2268,Z2268⟩,Z3072⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4918 u15 15) u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1533,(R Z5786 u106 106),Z1533,Z1533⟩,⟨(R u128 Z2488 128),Z6888,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3352⟩,⟨⟨(R Z968 u91 91),(R (R Z5037 u15 15) u79 79),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1827 4),Z6018,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2718,Z7305,Z2718,Z2718⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4178,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,Z5310,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6374,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2930 121)⟩,⟨⟨Z436,(R Z4583 u106 106),Z436,Z436⟩,⟨Z1403,Z5559,Z1403,Z1403⟩,⟨(R Z2346 u110 110),Z6719,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u14 Z666 14),(R (R Z4944 u15 15) u79 79),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5823,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2599,Z7053,Z2599,Z2599⟩,Z3424⟩,⟨⟨(R u68 Z1006 68),(R Z5058 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),Z6090,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),Z7424,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),Z5172,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6178,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u53 Z2807 53),Z7510,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z291,(R Z4274 u106 106),Z291,Z291⟩,⟨(R u121 Z1268 121),Z5398,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6473,Z2207,Z2207⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z551 4),Z4686,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,Z5736,Z1473,Z1473⟩,⟨Z2413,Z6769,Z2413,Z2413⟩,(R Z3235 u64 64)⟩,⟨⟨Z882,(R (R Z4976 u15 15) u79 79),Z882,Z882⟩,⟨(R u65 Z1694 65),Z5858,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z7095,Z2658,Z2658⟩,Z3545⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3883,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1118,(R Z5208 u91 91),Z1118,Z1118⟩,⟨Z2011,Z6250,Z2011,Z2011⟩,⟨(R u117 Z2846 117),Z7641,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4350 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1313,Z5415,Z1313,Z1313⟩,⟨Z2238,Z6558,Z2238,Z2238⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z589 68),Z4718,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u14 Z1508 14),(R Z5772 u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u46 Z2455 46),Z6819,(R u46 Z2455 46),(R u46 Z2455 46)⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨Z916,(R (R (R Z5019 u15 15) u79 79) u106 106),Z916,Z916⟩,⟨Z1788,Z5966,Z1788,Z1788⟩,⟨Z2690,Z7179,Z2690,Z2690⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4116 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1155,Z5283,Z1155,Z1155⟩,⟨(R Z2056 u38 38),Z6314,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u128 Z2900 128),Z7760,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z387,Z4520,Z387,Z387⟩,⟨Z1340,(R Z5498 u91 91),Z1340,Z1340⟩,⟨(R Z2289 u106 106),Z6642,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u14 Z654 14),(R (R (R Z4922 u15 15) u79 79) u91 91),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1541 96),Z5795,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u128 Z2500 128),Z6923,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3359⟩,⟨⟨(R u4 Z976 4),(R (R Z5042 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z6038,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),Z7334,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4194 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1207 u32 32),(R Z5320 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2123 121),Z6402,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z487 u78 78),Z4613,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1418,Z5571,Z1418,Z1418⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6734,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z4950 u15 15) u79 79),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u96 Z1637 96),Z5835,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2606,Z7062,Z2606,Z2606⟩,Z3430⟩,⟨⟨(R u68 Z1013 68),(R Z5078 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6110,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2754 53),Z7439,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1087,Z5182,Z1087,Z1087⟩,⟨(R (R u102 Z1976 102) u110 110),Z6198,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u53 Z2817 53),Z7520,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4298,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1280 121),Z5402,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6498,Z2220,Z2220⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z560 4),Z4692,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1481,(R Z5755 u106 106),Z1481,Z1481⟩,⟨Z2429,Z6782,Z2429,Z2429⟩,(R u128 Z3247 128)⟩,⟨⟨Z890,(R (R Z5004 u15 15) u79 79),Z890,Z890⟩,⟨Z1712,Z5862,Z1712,Z1712⟩,⟨Z2662,Z7109,Z2662,Z2662⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4054 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1124,(R Z5220 u91 91),Z1124,Z1124⟩,⟨Z2022,Z6262,Z2022,Z2022⟩,⟨Z2859,Z7646,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z352 4),(R Z4365 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1325,(R Z5430 u91 91),Z1325,Z1325⟩,⟨Z2242,Z6578,Z2242,Z2242⟩,(R u121 Z3026 121)⟩,⟨⟨Z599,Z4727,Z599,Z599⟩,⟨Z1518,(R Z5776 u106 106),Z1518,Z1518⟩,⟨Z2461,Z6829,Z2461,Z2461⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z935,(R (R Z5027 u15 15) u79 79),Z935,Z935⟩,⟨Z1813,Z5982,Z1813,Z1813⟩,⟨Z2703,Z7228,Z2703,Z2703⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4130 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1163,Z5294,Z1163,Z1163⟩,⟨(R u102 Z2060 102),Z6330,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u128 Z2905 128)⟩,⟨⟨(R u65 Z418 65),(R Z4564 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1349,(R Z5505 u91 91),Z1349,Z1349⟩,⟨Z2293,Z6662,Z2293,Z2293⟩,Z3088⟩,⟨⟨(R u14 Z658 14),(R (R Z4930 u15 15) u79 79),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1564,Z5805,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6944,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3385⟩,⟨⟨(R u4 Z984 4),(R (R Z5048 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),Z6054,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),Z7399,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4226,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1213 96),Z5333,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u46 Z2137 46),Z6418,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4622,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1432 96),Z5585,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u46 Z2360 46),Z6738,(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5841,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2610,Z7071,Z2610,Z2610⟩,Z3488⟩,⟨⟨(R u53 Z1027 53),(R Z5088 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1911 117),Z6126,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2760 53),Z7450,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3827,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),(R Z5149 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1954 102),Z6142,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2784 117),Z7476,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z228,Z4246,Z228,Z228⟩,⟨(R u96 Z1223 96),(R Z5376 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u46 Z2149 46),Z6442,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z519 u15 15),Z4666,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1444 u91 91),Z5719,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2402,Z6746,Z2402,Z2402⟩,(R u128 Z3197 128)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1649 96),Z5848,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2635,Z7079,Z2635,Z2635⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,Z5191,Z1100,Z1100⟩,⟨Z1986,Z6222,Z1986,Z1986⟩,⟨(R u53 Z2822 53),Z7568,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z332 u79 79),Z4311,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1299,Z5407,Z1299,Z1299⟩,⟨Z2226,Z6522,Z2226,Z2226⟩,(R Z2998 u106 106)⟩,⟨⟨(R u68 Z574 68),Z4702,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1497,(R Z5761 u106 106),Z1497,Z1497⟩,⟨Z2441,Z6790,Z2441,Z2441⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨Z903,(R (R (R Z5012 u15 15) u79 79) u106 106),Z903,Z903⟩,⟨(R Z1738 u38 38),Z5868,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2668,Z7128,Z2668,Z2668⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1129,Z5234,Z1129,Z1129⟩,⟨Z2027,Z6286,Z2027,Z2027⟩,⟨(R Z2884 u64 64),Z7673,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4390,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1331,(R Z5481 u91 91),Z1331,Z1331⟩,⟨Z2264,Z6602,Z2264,Z2264⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4911 u15 15) u79 79) u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1528 96),(R Z5783 u106 106),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2485,Z6846,Z2485,Z2485⟩,Z3331⟩,⟨⟨(R Z964 u91 91),(R (R Z5034 u15 15) u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1818,Z6002,Z1818,Z1818⟩,⟨Z2715,Z7301,Z2715,Z2715⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4166,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1179,Z5306,Z1179,Z1179⟩,⟨Z2081,Z6362,Z2081,Z2081⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z428 65),(R Z4578 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1396,(R Z5547 u106 106),Z1396,Z1396⟩,⟨(R Z2342 u110 110),Z6713,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3093⟩,⟨⟨(R u14 Z663 14),(R (R (R Z4937 u15 15) u79 79) u91 91),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 Z1583 96),Z5819,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2576,Z7038,Z2576,Z2576⟩,Z3417⟩,⟨⟨(R u68 Z999 68),(R (R Z5054 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),Z6074,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),Z7417,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1062 117),(R Z5155 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1966 102),Z6162,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2788 117),Z7501,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u102 Z270 102),Z4252,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u57 Z1242 57),Z5388,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6458,Z2194,Z2194⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4678,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1470,Z5724,Z1470,Z1470⟩,⟨Z2407,Z6765,Z2407,Z2407⟩,(R Z3232 u64 64)⟩,⟨⟨Z859,(R (R Z4972 u15 15) u79 79),Z859,Z859⟩,⟨(R u96 Z1653 96),Z5854,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2647,Z7086,Z2647,Z2647⟩,Z3528⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1113,Z5204,Z1113,Z1113⟩,⟨Z2008,Z6238,Z2008,Z2008⟩,⟨(R u117 Z2843 117),Z7618,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4342 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1310,Z5411,Z1310,Z1310⟩,⟨Z2234,Z6542,Z2234,Z2234⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z583 68),Z4707,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1505,(R Z5768 u106 106),Z1505,Z1505⟩,⟨(R Z2451 u79 79),Z6797,(R Z2451 u79 79),(R Z2451 u79 79)⟩,(R u128 Z3302 128)⟩,⟨⟨Z913,(R (R (R Z5016 u15 15) u79 79) u106 106),Z913,Z913⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨Z2674,Z7161,Z2674,Z2674⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4106 u15 15) u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1146,(R Z5270 u106 106),Z1146,Z1146⟩,⟨Z2038,Z6306,Z2038,Z2038⟩,⟨(R u128 Z2894 128),Z7736,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4410,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1337,(R Z5492 u91 91),Z1337,Z1337⟩,⟨Z2275,Z6622,Z2275,Z2275⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z650 u78 78),(R (R Z4919 u15 15) u79 79),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1535,(R Z5788 u106 106),Z1535,Z1535⟩,⟨(R u128 Z2490 128),Z6889,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3353⟩,⟨⟨(R Z969 u91 91),(R (R Z5039 u15 15) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1828 4),Z6022,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),Z7323,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4182,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1186,Z5311,Z1186,Z1186⟩,⟨(R u57 Z2100 57),Z6378,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u14 Z459 14),(R Z4584 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1404,Z5564,Z1404,Z1404⟩,⟨Z2347,Z6722,Z2347,Z2347⟩,(R u128 Z3097 128)⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R Z4945 u15 15) u79 79),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u96 Z1633 96),Z5826,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2600,Z7056,Z2600,Z2600⟩,Z3425⟩,⟨⟨(R u68 Z1008 68),Z5059,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),Z6094,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),Z7428,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),Z5174,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1973 102),Z6182,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2808 53),Z7512,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4282,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1270 121),Z5399,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z6482,Z2210,Z2210⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z554 4),Z4689,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1476,Z5737,Z1476,Z1476⟩,⟨Z2415,Z6774,Z2415,Z2415⟩,Z3237⟩,⟨⟨Z885,(R (R Z4977 u15 15) u79 79),Z885,Z885⟩,⟨(R u65 Z1698 65),Z5859,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z7098,Z2659,Z2659⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1119,(R (R Z5212 u91 91) u106 106),Z1119,Z1119⟩,⟨Z2012,Z6254,Z2012,Z2012⟩,⟨(R u117 Z2847 117),Z7643,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4354 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1316,Z5416,Z1316,Z1316⟩,⟨Z2239,Z6562,Z2239,Z2239⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z590 68),Z4722,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1509,(R Z5773 u106 106),Z1509,Z1509⟩,⟨(R u46 Z2456 46),Z6820,(R u46 Z2456 46),(R u46 Z2456 46)⟩,(R u128 Z3307 128)⟩,⟨⟨Z917,(R (R (R Z5020 u15 15) u79 79) u106 106),Z917,Z917⟩,⟨Z1789,Z5970,Z1789,Z1789⟩,⟨Z2693,Z7189,Z2693,Z2693⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4120 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1158,Z5285,Z1158,Z1158⟩,⟨(R u102 Z2057 102),Z6318,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u128 Z2902 128),Z7782,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4546,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1343,(R Z5500 u91 91),Z1343,Z1343⟩,⟨(R Z2290 u106 106),Z6646,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u128 Z3084 128)⟩,⟨⟨(R u14 Z655 14),(R (R Z4923 u15 15) u79 79),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1544,Z5800,Z1544,Z1544⟩,⟨(R Z2502 u110 110),Z6934,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3373⟩,⟨⟨(R u4 Z978 4),(R (R Z5044 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),Z6042,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),Z7343,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4198,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1208 u32 32),(R Z5323 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2125 121),Z6406,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4614,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1419 u32 32),Z5576,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u46 Z2354 46),Z6735,(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R (R Z4951 u15 15) u79 79),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u96 Z1638 96),Z5837,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2607,Z7065,Z2607,Z2607⟩,Z3469⟩,⟨⟨(R u68 Z1015 68),Z5081,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6114,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2755 53),Z7444,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z5185,Z1088,Z1088⟩,⟨Z1977,Z6202,Z1977,Z1977⟩,⟨(R u53 Z2818 53),Z7529,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z323,Z4302,Z323,Z323⟩,⟨(R Z1282 u91 91),Z5403,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2221,Z6501,Z2221,Z2221⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z561 4),Z4694,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1485,(R Z5756 u106 106),Z1485,Z1485⟩,⟨Z2432,Z6783,Z2432,Z2432⟩,Z3263⟩,⟨⟨Z895,(R (R Z5005 u15 15) u79 79),Z895,Z895⟩,⟨Z1726,Z5864,Z1726,Z1726⟩,⟨Z2663,Z7113,Z2663,Z2663⟩,Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4058 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,(R Z5221 u91 91),Z1125,Z1125⟩,⟨Z2023,Z6266,Z2023,Z2023⟩,⟨Z2878,Z7647,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z353 4),(R Z4366 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1326,(R (R Z5466 u91 91) u106 106),Z1326,Z1326⟩,⟨Z2243,Z6581,Z2243,Z2243⟩,(R u121 Z3027 121)⟩,⟨⟨(R u14 Z609 14),Z4730,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u14 Z1519 14),(R Z5777 u106 106),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u46 Z2465 46),Z6831,(R u46 Z2465 46),(R u46 Z2465 46)⟩,(R u128 Z3311 128)⟩,⟨⟨Z938,(R (R Z5029 u15 15) u79 79),Z938,Z938⟩,⟨Z1814,Z5986,Z1814,Z1814⟩,⟨Z2706,Z7255,Z2706,Z2706⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4134,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1172,Z5296,Z1172,Z1172⟩,⟨Z2062,Z6338,Z2062,Z2062⟩,Z2908⟩,⟨⟨(R u65 Z421 65),(R Z4566 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5507 u91 91),Z1358,Z1358⟩,⟨(R Z2294 u106 106),Z6666,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R (R Z4933 u15 15) u79 79),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1566,Z5809,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6961,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3386⟩,⟨⟨(R u4 Z986 4),(R (R Z5049 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),Z6058,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),Z7402,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4230,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1216 96),Z5336,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2138,Z6422,Z2138,Z2138⟩,(R u121 Z2943 121)⟩,⟨⟨Z493,Z4642,Z493,Z493⟩,⟨(R u96 Z1433 96),Z5586,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u46 (R u14 Z2361 14) 46),Z6739,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4958 u15 15) u79 79) u91 91),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1644 96),Z5842,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2611,Z7072,Z2611,Z2611⟩,Z3489⟩,⟨⟨(R u53 Z1032 53),(R (R Z5092 u91 91) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),Z6129,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),Z7451,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25621 ok25621)
