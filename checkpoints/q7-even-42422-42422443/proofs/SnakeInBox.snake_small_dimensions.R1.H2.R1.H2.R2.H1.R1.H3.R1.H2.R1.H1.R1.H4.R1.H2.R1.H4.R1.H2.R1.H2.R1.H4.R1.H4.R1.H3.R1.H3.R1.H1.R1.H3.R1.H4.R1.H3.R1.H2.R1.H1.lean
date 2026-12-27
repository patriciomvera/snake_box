import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s37439 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309881) (lf 891794096254402580) (lf 90117)) (node (lf 3959791659) (lf 1117004866700378188) (lf 1153049061915164752) (lf 3959791659)) (node (lf 7047094345) (lf 9297996778346138517550) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 124809066578008) (lf 1958091) (lf 1958091))) (node (node (lf 1812045835) (lf 3441009) (lf 999902481704796186) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 1117024658043895920) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945487) (lf 8855364995867386429492) (lf 122609573945487) (lf 122609573945487)) (node (lf 141303419314385) (lf 720657313635139596) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10134659219) (lf 837764097751072812) (lf 1044939577892864062) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 131948912050204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568621101206) (lf 1080976068271767616) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 141303956299961) (lf 103363489005580) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1288081172219478030) (lf 1080962874132037637) (lf 1153029268558086192) (lf 1288081172219478030)) (node (lf 138551150198964) (lf 8855274919476792344620) (lf 138551150198964) (lf 138551150198964)) (node (lf 811075) (lf 9372062995410194464846) (lf 811075) (lf 811075)) (node (lf 3514795) (lf 936852086116188174) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 3227973) (lf 882793497961725974) (lf 1204359)) (node (lf 11068532859376786292748) (lf 1080977169327194190) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1679563) (lf 7896134300734210031662) (lf 1679563) (lf 1679563)) (node (lf 7315497005) (lf 1022418282294476848) (lf 7315497005) (lf 7315497005))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 792723705108496420) (lf 80999653353768227677749252)) (node (lf 62126769446929) (lf 94562295316508) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434569) (lf 9150666023434607001652) (lf 62127843434569) (lf 62127843434569)) (node (lf 811059) (lf 7305586270103599759372) (lf 811059) (lf 811059))) (node (node (lf 5838675991) (lf 1035922481221517356) (lf 140751448309840) (lf 5838675991)) (node (lf 16577454231) (lf 1117005965339246620) (lf 16577454231) (lf 16577454231)) (node (lf 1777817) (lf 126450683117632) (lf 1777817) (lf 1777817)) (node (lf 1024123) (lf 972854491500707852) (lf 1024123) (lf 1024123))) (node (node (lf 55528357404707) (lf 102263507681338) (lf 140749837140024) (lf 55528357404707)) (node (lf 17114325179) (lf 8855355984270085161004) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777095) (lf 1144040757645852772) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211535) (lf 936826793993306126) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1613957) (lf 3178841) (lf 140750106050582) (lf 1613957)) (node (lf 130304812884133) (lf 1080981567373705302) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132458639373) (lf 9298194936729743179822) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735119) (lf 124807858847814) (lf 8523735119) (lf 8523735119))) (node (node (lf 5301985295) (lf 95666437472284) (lf 855780696961564720) (lf 5301985295)) (node (lf 1080961229026295952) (lf 95664222879772) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14027432081) (lf 7896125300132025040954) (lf 14027432081) (lf 14027432081)) (node (lf 7852564533) (lf 103364831576076) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393367) (lf 95666437619758) (lf 7010591500505180471332) (lf 12416393367)) (node (lf 11511308769138242289688) (lf 1135033558256893980) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 69825364418639) (lf 927853680135880780) (lf 69825364418639) (lf 69825364418639)) (node (lf 2089087) (lf 7305586271203111387150) (lf 2089087) (lf 2089087))) (node (node (lf 10847144904496058220550) (lf 113258757996608) (lf 7674737351848366751806) (lf 10847144904496058220550)) (node (lf 1017924579749298371) (lf 1035922479141126188) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 66527500755017) (lf 9372081032898448162936) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522847) (lf 8191048004439824875540) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1253511) (lf 3506533) (lf 882793498230161434) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 138547391594596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1695823) (lf 927840484519837748) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 1022439175700070488) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715087) (lf 131950321729564) (lf 1044936279357980728) (lf 10805715087)) (node (lf 31339638464533) (lf 1144013269854748700) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587159) (lf 1035930175722520634) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130775) (lf 747674510131773452) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129237069845) (lf 1135002772535476270) (lf 8560118003799113007142) (lf 51129237069845)) (node (lf 105016045559963) (lf 9297942734051098345516) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967054497) (lf 9150621000632472748108) (lf 14967054497) (lf 14967054497)) (node (lf 1153061708849987774) (lf 999887087736700942) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 7046766629) (lf 138547391594560) (lf 140750642446404) (lf 7046766629)) (node (lf 118211393151171) (lf 7527082325669036064814) (lf 118211393151171) (lf 118211393151171)) (node (lf 1117024664621220008) (lf 124807187431444) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3522861) (lf 738671708923527188) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548871) (lf 3473723) (lf 999880487445692436) (lf 548871)) (node (lf 11611234467) (lf 1135019265344110668) (lf 140753058463836) (lf 11611234467)) (node (lf 14564270279) (lf 963865983540789294) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 17181728928) (lf 1663147) (lf 1663147))) (node (node (lf 9597722763) (lf 3539313) (lf 891797394789285914) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 1144046255808168048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439662223) (lf 8486466143189543338036) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818464107210014928) (lf 666609716838957068) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013723795) (lf 918828891043889196) (lf 972885282389688388) (lf 12013723795)) (node (lf 12819308723) (lf 927853678659469340) (lf 12819308723) (lf 12819308723)) (node (lf 66526426882121) (lf 963883575726948416) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905641238745) (lf 8191210129628363997196) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10551960982613441822734) (lf 1116991672560844852) (lf 1153040263674527792) (lf 10551960982613441822734)) (node (lf 1564735) (lf 927836086473326636) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 1117010363385938006) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211529) (lf 7305766415188206534670) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3342663) (lf 87970997305366) (lf 1597579)) (node (lf 103915728511147) (lf 1135020364117164037) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893197963) (lf 9298086850338686091310) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 936845486160740400) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000834017453136398098436) (lf 3441021) (lf 891802896910827556) (lf 81000834017453136398098436)) (node (lf 91882494649641645356941328) (lf 94564711235612) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 12396576851988690042896) (lf 9372062981116543303732) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007267) (lf 8191029985643268849676) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 1116987273641295877) (lf 122056528871516) (lf 14429659287)) (node (lf 1107989974287270038) (lf 1035945568885194780) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 16711884953) (lf 139646433263680) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050675347548) (lf 1044912086343974924) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88255274414891845003001860) (lf 1116994970222804997) (lf 140750240579646) (lf 88255274414891845003001860)) (node (lf 35738356228145) (lf 7896134299634698403884) (lf 35738356228145) (lf 35738356228145)) (node (lf 128108608413863) (lf 1135043453861691492) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277077) (lf 140747018567694) (lf 3277077) (lf 3277077)))) (node (node (node (lf 319495) (lf 3293529) (lf 1153025968278323222) (lf 319495)) (node (lf 8707655931444491223180) (lf 1135024762163740677) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 9372026949020989390894) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734831) (lf 124809469460574) (lf 17114734831) (lf 17114734831))) (node (node (lf 927820697673220230) (lf 98965106622492) (lf 96767761416240) (lf 927820697673220230)) (node (lf 3959840803) (lf 1135002771930857500) (lf 3959840803) (lf 3959840803)) (node (lf 8855378520966094717072) (lf 9150503897146556252218) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2072821) (lf 972865489838211084) (lf 2072821) (lf 2072821))) (node (node (lf 14563877013) (lf 927837189676056622) (lf 8560145024297365651492) (lf 14563877013)) (node (lf 16711622825) (lf 1144046255204073500) (lf 16711622825) (lf 16711622825)) (node (lf 1827031) (lf 9371873843126332932172) (lf 1827031) (lf 1827031)) (node (lf 14093884496544902398014) (lf 846761401870663694) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15503532199) (lf 6711410693) (lf 1153035866567475262) (lf 15503532199)) (node (lf 11953940561512800755716) (lf 1144008871808630828) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642281) (lf 1022407284762116108) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 792721505279934484) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253509) (lf 3424615) (lf 87971265740826) (lf 1253509)) (node (lf 105015240155307) (lf 139647037456484) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232238784527) (lf 1080962874132135988) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488242360368) (lf 17181728860) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11879456909) (lf 138546786828293) (lf 114361827065936) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 963872580610506780) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 47834326425623) (lf 8855473085556978401338) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089207) (lf 7969786150348663422988) (lf 2089207) (lf 2089207))) (node (node (lf 1279072873654468628) (lf 837768490630152197) (lf 7674728331454972461094) (lf 1279072873654468628)) (node (lf 105015911211163) (lf 7527082324569524437036) (lf 105015911211163) (lf 105015911211163)) (node (lf 17248755921) (lf 9298276018015710412876) (lf 17248755921) (lf 17248755921)) (node (lf 141304358969585) (lf 7674584203072756809742) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11342766245) (lf 139647037456448) (lf 8560226107782356140102) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 8855247898978539700270) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 124807187447830) (lf 893003) (lf 893003)) (node (lf 3178801) (lf 792714904452071444) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 7010456384819777716246) (lf 286739)) (node (lf 12550791339) (lf 963883579015348302) (lf 12550791339) (lf 12550791339)) (node (lf 15638012101) (lf 1135002771931004974) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 124807187562532) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403045515) (lf 3252619) (lf 972862188082102298) (lf 10403045515)) (node (lf 35737416622125) (lf 1144050653250650117) (lf 35737416622125) (lf 35737416622125)) (node (lf 8191291231262545068174) (lf 9371909858729212428340) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464106941382832) (lf 720658413146783756) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10182728842672787832836) (lf 963864887183458348) (lf 108862389321798) (lf 10182728842672787832836)) (node (lf 12819308695) (lf 1080976068271767580) (lf 12819308695) (lf 12819308695)) (node (lf 12691900403601495359512) (lf 1135020364117164096) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956054201) (lf 1153029266142167052) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3422855203) (lf 1135006071070359604) (lf 1044938479991849016) (lf 3422855203)) (node (lf 4362592303) (lf 1080958476085624876) (lf 4362592303) (lf 4362592303)) (node (lf 107598678058756990325784612) (lf 9371981935014948159574) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3326217) (lf 1153025967741452302) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 7010501420816051503126) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 1144027564110495822) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132727140427) (lf 9298122879135705120814) (lf 51132727140427) (lf 51132727140427)) (node (lf 1957999) (lf 1022439173015715888) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 3383707) (lf 828753601639153702) (lf 918813498284261508)) (node (lf 132503030849705) (lf 1135001672419213340) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027448525) (lf 963872580610555962) (lf 14027448525) (lf 14027448525)) (node (lf 1859763) (lf 6789095450437302304780) (lf 1859763) (lf 1859763))) (node (node (lf 1677910037) (lf 1135001673158066220) (lf 7674593222366639472676) (lf 1677910037)) (node (lf 1515577) (lf 1144031961552699420) (lf 1515577) (lf 1515577)) (node (lf 14899822746) (lf 1144040757645852736) (lf 14899822746) (lf 14899822746)) (node (lf 14020088513050675347548) (lf 720657313769357326) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6641602578041397330052) (lf 1135009369739460666) (lf 140750777450566) (lf 6641602578041397330052)) (node (lf 175926223028272) (lf 9298086849239174463532) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394278) (lf 9298240003512342544486) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277079) (lf 846759203250028564) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3277149) (lf 1153040261929697302) (lf 1368199)) (node (lf 1433647) (lf 126450683117573) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 7527109350565335220276) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 1044959920871243838) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 112159246352412) (lf 103366442352696) (lf 1187857)) (node (lf 12148170915) (lf 918833285130780700) (lf 12148170915) (lf 12148170915)) (node (lf 16443285653) (lf 8855364999165921312826) (lf 16443285653) (lf 16443285653)) (node (lf 8523817079) (lf 140748226920460) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969822190145161576596) (lf 95666437914670) (lf 891802892347424804) (lf 7969822190145161576596)) (node (lf 1116994424494424216) (lf 6641611587432091074604) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17114587351) (lf 9150548943038434689100) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953183) (lf 828750301896310798) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8486285992611741450374) (lf 126452763508800) (lf 1153043563148984382) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9371981911925203976236) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 1044959917515800588) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227943) (lf 891800697082265620) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384593) (lf 3309929) (lf 738675007458410522) (lf 1384593)) (node (lf 131403519221927) (lf 1117019160351539302) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364581849158054887438) (lf 7896125296833490157620) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 141303419363537) (lf 720654015100207116) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14027202705) (lf 139646903238684) (lf 127555966599272) (lf 14027202705)) (node (lf 103915996995749) (lf 1116994970222805020) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881991) (lf 9150666026733141884986) (lf 122610110881991) (lf 122610110881991)) (node (lf 2039929) (lf 1153018271025725452) (lf 2039929) (lf 2039929))) (node (node (lf 6375563287) (lf 963869285229969460) (lf 8560118009296671146032) (lf 6375563287)) (node (lf 846779546229620890) (lf 9150395803058917769260) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140752388292816) (lf 9298122896727891165262) (lf 140752388292816) (lf 140752388292816)) (node (lf 17249050873) (lf 1153012773601722382) (lf 17249050873) (lf 17249050873))) (node (node (lf 11879653541) (lf 963882479503720524) (lf 999907975236386886) (lf 11879653541)) (node (lf 1646665) (lf 837765192497971246) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 124805711134758) (lf 811051) (lf 811051)) (node (lf 3375413) (lf 972880883537870868) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 792721505414152214) (lf 1204357)) (node (lf 1417261) (lf 1035941170838618117) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8855355985369596788782) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 140752723410980) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624369291) (lf 3449251) (lf 140747823874074) (lf 13624369291)) (node (lf 62126769446959) (lf 1144052852877934716) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 8855473082258443518004) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 6789077436038792790028) (lf 958515) (lf 958515))) (node (node (lf 12147925139) (lf 94566926286892) (lf 972891879459455056) (lf 12147925139)) (node (lf 16577405079) (lf 963883575726948380) (lf 16577405079) (lf 16577405079)) (node (lf 14564384969) (lf 1080981565829988416) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812229816) (lf 936825694481678348) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013838499) (lf 1144013270459334708) (lf 7674728341350577111096) (lf 12013838499)) (node (lf 69823216705583) (lf 7600977387255553949740) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 9298276023513268551766) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260685) (lf 1153029266276384782) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3244369) (lf 1153022669743390742) (lf 565253)) (node (lf 103915728511117) (lf 1035945568885194757) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140421) (lf 1116988373153382446) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584210991) (lf 1022435875017654328) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3506559) (lf 91270203277350) (lf 1171471)) (node (lf 797232803100295312) (lf 95661806960668) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178595473) (lf 1116994970222854202) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121131109) (lf 1153006176397639692) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972893717) (lf 810743599364210734) (lf 7010555471708161441828) (lf 5972893717)) (node (lf 66524816023593) (lf 138546787418140) (lf 66524816023593) (lf 66524816023593)) (node (lf 191323345494092) (lf 1135043453861691456) (lf 191323345494092) (lf 191323345494092)) (node (lf 1153060609204256956) (lf 720658413281001486) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 810742502202318980) (lf 112159112134720) (lf 122058407919708) (lf 810742502202318980)) (node (lf 5033730115) (lf 8855401020266358947884) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243941) (lf 9372081023002843512934) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522845) (lf 720660612706942996) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598041) (lf 3375461) (lf 792721505682587674) (lf 598041)) (node (lf 34637904994343) (lf 136347495727109) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 9150422829054728552500) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040714415) (lf 1044959921408114758) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473613) (lf 8926298140) (lf 936849888300892216) (lf 3288473613)) (node (lf 1466515) (lf 1035926877187244060) (lf 1466515) (lf 1466515)) (node (lf 134154915709076) (lf 8486466146488078221370) (lf 134154915709076) (lf 134154915709076)) (node (lf 8523800663) (lf 7674584201973245181964) (lf 8523800663) (lf 8523800663))) (node (node (lf 12550627475) (lf 1116988373152940037) (lf 1153049058962374692) (lf 12550627475)) (node (lf 11585104751532957843482) (lf 7895990184446622285868) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17114587343) (lf 1080976068271964236) (lf 17114587343) (lf 17114587343)) (node (lf 141304358756543) (lf 891800696679612430) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3825541159) (lf 136347495432197) (lf 8191291225207982391364) (lf 3825541159)) (node (lf 98530627489893313900199942) (lf 9372062976718496792620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621465768) (lf 936826794463068174) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3391789) (lf 999887088139354132) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1646761) (lf 3457387) (lf 1153018271965249562) (lf 1646761)) (node (lf 105015105904807) (lf 1144040757645852677) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300559) (lf 9298077846437966217268) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057856689) (lf 7674485122781442850828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812111379) (lf 810742494416699397) (lf 936853186835775550) (lf 1812111379)) (node (lf 101716973625493) (lf 113254932676636) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 9372062984415078187066) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164280) (lf 8191183108030599725068) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228046863) (lf 98962757812231) (lf 8191210149419573297200) (lf 4228046863)) (node (lf 139100906021037) (lf 7600896322462261133356) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153043564894748832) (lf 9150666037728258162766) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3162371) (lf 8560081961807954444302) (lf 3162371) (lf 3162371))) (node (node (lf 15637815465) (lf 1080976068271767557) (lf 8560262142076933308496) (lf 15637815465)) (node (lf 7047028807) (lf 837765194913890350) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 124807321747518) (lf 1941731) (lf 1941731)) (node (lf 3522869) (lf 8191210134026410508308) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 936830092528189460) (lf 155653)) (node (lf 3959808043) (lf 1117004866834595916) (lf 1153043564893814872) (lf 3959808043)) (node (lf 7047159881) (lf 9371783754641110941742) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 15235022940) (lf 1958059) (lf 1958059))) (node (node (lf 5033271307) (lf 3457393) (lf 140750106083354) (lf 5033271307)) (node (lf 8781505959783715651750) (lf 1135039055815114757) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439695047) (lf 9150512901047276126260) (lf 122609439695047) (lf 122609439695047)) (node (lf 141303419314353) (lf 6789068428839538032652) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10403094675) (lf 94566925991980) (lf 140750240350270) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 136347495432220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270018969750) (lf 1117004865827602496) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905775456441) (lf 999902480765272076) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1288081174635429910) (lf 1080962875541815348) (lf 1153030368069730352) (lf 1288081174635429910)) (node (lf 138551150198956) (lf 9150422824656682041388) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892579) (lf 9372081009808703979598) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 103363623223310) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3342661) (lf 891800697216483350) (lf 1597575)) (node (lf 11068532857727317475340) (lf 1117005965339246597) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980235) (lf 8486430111093989425198) (lf 13758980235) (lf 13758980235)) (node (lf 16980517101) (lf 124807187660848) (lf 16980517101) (lf 16980517101))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 828752502127525924) (lf 81000833945388945089052676)) (node (lf 91880723694654925561987088) (lf 918828887084204060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62127843434513) (lf 9298239976024551850036) (lf 62127843434513) (lf 62127843434513)) (node (lf 679987) (lf 7674521151578461880332) (lf 679987) (lf 679987))) (node (node (lf 5838659603) (lf 1080958476085460997) (lf 118757993971800) (lf 5838659603)) (node (lf 16577257623) (lf 1135020364117164060) (lf 16577257623) (lf 16577257623)) (node (lf 16711885001) (lf 131948912345152) (lf 16711885001) (lf 16711885001)) (node (lf 1040507) (lf 8191327223218675843084) (lf 1040507) (lf 1040507))) (node (node (lf 55528894308389) (lf 1080966172666970117) (lf 1153043562746331192) (lf 55528894308389)) (node (lf 140200551866543) (lf 9150503889449974857772) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777063) (lf 1117024657037197412) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178773) (lf 1153035863346249742) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3211609) (lf 7674701301061115166742) (lf 1105927)) (node (lf 130304812884109) (lf 1117010363385823237) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 9371981913024715604014) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 124808529936464) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723237347941498886) (lf 95666571690012) (lf 891809493980594224) (lf 81605370723237347941498886)) (node (lf 1080961228892078224) (lf 1035923578652311580) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178579089) (lf 918836585276473402) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980582645) (lf 855771899526365196) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563877015) (lf 95666571837486) (lf 1153022670682914852) (lf 14563877015)) (node (lf 12416622761) (lf 1144040757645852700) (lf 12416622761) (lf 12416622761)) (node (lf 6376054863) (lf 8486430127586663841868) (lf 6376054863) (lf 6376054863)) (node (lf 69826975227999) (lf 675618015605342222) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10847144907794660253702) (lf 117653516058629) (lf 8191246185913173721150) (lf 10847144907794660253702)) (node (lf 1613893) (lf 1080958476085919788) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 675616916563476492) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178789) (lf 1153006176934510612) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384583) (lf 3539301) (lf 891800697484918810) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 139646433263621) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523139599) (lf 963869282075672628) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510992464) (lf 1044959922616074328) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456911) (lf 131950455947292) (lf 140749837697080) (lf 11879456911)) (node (lf 64324987297813) (lf 102258876825628) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232775721031) (lf 1080966172667314234) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040055) (lf 6789194529629104635916) (lf 2040055) (lf 2040055))) (node (node (lf 51129237069837) (lf 1135002772669693998) (lf 1153022670817132582) (lf 51129237069837)) (node (lf 103916399648923) (lf 9371729710346070769708) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248805073) (lf 9298194953222417596492) (lf 17248805073) (lf 17248805073)) (node (lf 1148553160883421374) (lf 1044923084010487822) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 3825606697) (lf 138547525812288) (lf 1153049061109858372) (lf 3825606697)) (node (lf 127008023044291) (lf 7600869301964008489006) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 936830092997951508) (lf 909421) (lf 909421)) (node (lf 3359023) (lf 846767999343181844) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 140747421220884) (lf 155659)) (node (lf 12550774955) (lf 1144026464464650316) (lf 1153049062854688862) (lf 12550774955)) (node (lf 15638012103) (lf 95664223027246) (lf 15638012103) (lf 15638012103)) (node (lf 1071986468854513834) (lf 1022408385884373028) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10403029131) (lf 3359091) (lf 1153030366593335322) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 1135043453861691397) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 8855401024664405458996) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107210014896) (lf 8191020978444014092300) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013756563) (lf 927836086473162757) (lf 140750643003460) (lf 12013756563)) (node (lf 12416606375) (lf 963882476215304220) (lf 12416606375) (lf 12416606375)) (node (lf 66526426882073) (lf 113256409186368) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905641238713) (lf 1153025967607234572) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805772432) (lf 1116991671687872519) (lf 140749300269104) (lf 10805772432)) (node (lf 35738356244527) (lf 963864884029161516) (lf 35738356244527) (lf 35738356244527)) (node (lf 107598678076773038304280644) (lf 8855473100950141190230) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227913) (lf 7674701296663068655630) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3457357) (lf 999887088273571862) (lf 1335443)) (node (lf 97318390292621) (lf 1135020364721520718) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663171) (lf 9371873826633658515502) (lf 1663171) (lf 1663171)) (node (lf 16980484269) (lf 1022431476434206768) (lf 16980484269) (lf 16980484269))) (node (node (lf 112711552835723) (lf 3473789) (lf 90170691649572) (lf 112711552835723)) (node (lf 97318524526761) (lf 1035922479140667420) (lf 97318524526761) (lf 97318524526761)) (node (lf 101553901283135817486237712) (lf 9372080995515052818484) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007219) (lf 8559964867118130970636) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 1116987274514333740) (lf 17181179996) (lf 14429642899)) (node (lf 1107986675349635222) (lf 1080981565829988380) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14966939803) (lf 1080990361923141696) (lf 14966939803) (lf 14966939803)) (node (lf 1711436586065756268) (lf 140746884349964) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 95119098552483) (lf 1116994971095728186) (lf 140750643232836) (lf 95119098552483)) (node (lf 1441187619047669808) (lf 927836087949836332) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 131407143297191) (lf 1144050653250650212) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293461) (lf 1153043559927758862) (lf 3293461) (lf 3293461)))) (node (node (node (lf 581639) (lf 3342681) (lf 1153030366324899862) (lf 581639)) (node (lf 8707709976289488486540) (lf 1135024762768031830) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 9298276001523035996206) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194319) (lf 127558584074344) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 102263641554972) (lf 999895885037682736) (lf 7600842263877932630150)) (node (lf 3959840787) (lf 1144009971319816220) (lf 3959840787) (lf 3959840787)) (node (lf 16443449541) (lf 9298077849736501100602) (lf 16443449541) (lf 16443449541)) (node (lf 16980549813) (lf 87970326216716) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416458905) (lf 927837189810274350) (lf 1153025969217847332) (lf 12416458905)) (node (lf 16711622809) (lf 1135043453861691420) (lf 16711622809) (lf 16711622809)) (node (lf 1827023) (lf 963882477154910284) (lf 1827023) (lf 1827023)) (node (lf 14093884496544365527102) (lf 7010456380421731205134) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11745419427) (lf 8926298176) (lf 1153040264614051902) (lf 11745419427)) (node (lf 13758931139) (lf 8855473077860397006892) (lf 13758931139) (lf 13758931139)) (node (lf 108807751456828358694338600) (lf 124807187365900) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309861) (lf 828750302298963988) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384581) (lf 3457383) (lf 999887088542007322) (lf 1384581)) (node (lf 97318524510351) (lf 1080990361923141637) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232104534087) (lf 1116991671687970868) (lf 52232104534087) (lf 52232104534087)) (node (lf 13577312604388730732592) (lf 1044959923018727518) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14026940557) (lf 138547391594524) (lf 118759873577048) (lf 14026940557)) (node (lf 11363716797751741415444) (lf 102261292744732) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 52232641372183) (lf 9150620990736868098106) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 792710506405560332) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279072873654468620) (lf 98964972503092) (lf 8191291208715307974694) (lf 1279072873654468620)) (node (lf 855787295844221098) (lf 810742497637990444) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14564335777) (lf 9372062994310682837068) (lf 14564335777) (lf 14564335777)) (node (lf 17249067257) (lf 1153011674090078222) (lf 17249067257) (lf 17249067257))) (node (node (lf 11879653543) (lf 927853682350473292) (lf 1153035867104346182) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 9150395804158429397038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 140752723296278) (lf 892971) (lf 892971)) (node (lf 3211569) (lf 1153018271562596372) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 693636812161368086) (lf 548883)) (node (lf 12550758563) (lf 113256409186309) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 1144009971319963694) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 936838889090973732) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476787339) (lf 3375481) (lf 1153040262198132762) (lf 11476787339)) (node (lf 62125695688749) (lf 1144050653720461432) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781587041621250719886) (lf 1080962874132430900) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818463007429755056) (lf 6051207673089068548108) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10182836929063844724740) (lf 963864884028997639) (lf 999907979665588294) (lf 10182836929063844724740)) (node (lf 16577454265) (lf 1117004865827602460) (lf 16577454265) (lf 16577454265)) (node (lf 1549304248486395928) (lf 1144027563506122816) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 136904835801273) (lf 7674737324360576057356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2886000675) (lf 1135006071204577332) (lf 140750106329144) (lf 2886000675)) (node (lf 69823350956079) (lf 1116987273641459756) (lf 69823350956079) (lf 69823350956079)) (node (lf 107598678076771388835266596) (lf 9150666042126304673878) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178765) (lf 7305793436785970806798) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3457359) (lf 7674584207470803320854) (lf 106501)) (node (lf 103915728511141) (lf 117654455762949) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921869) (lf 9371909855430677545006) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211047) (lf 1044959919931719728) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 103365234393126) (lf 7527046280383705464964)) (node (lf 132503030849681) (lf 1144008871808172060) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178595533) (lf 102261292793914) (lf 132505178595533) (lf 132505178595533)) (node (lf 135256306630834) (lf 846761401736445964) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 3825410071) (lf 1144008872278605868) (lf 8560036937906308562980) (lf 3825410071)) (node (lf 35737953542185) (lf 126450683117596) (lf 35737953542185) (lf 35737953542185)) (node (lf 1654938) (lf 1117024657037197376) (lf 1654938) (lf 1654938)) (node (lf 141304224719037) (lf 846758103335731214) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 774711505958748292) (lf 1144016568389681157) (lf 999913479102775376) (lf 774711505958748292)) (node (lf 175926222979120) (lf 9371873825534146887724) (lf 175926222979120) (lf 175926222979120)) (node (lf 8781695141208057757862) (lf 9372026979807314968678) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162395) (lf 7010438369321756573716) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1630343) (lf 3342685) (lf 999881586957320214) (lf 1630343)) (node (lf 26941189349415) (lf 126452763508836) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886822541) (lf 7600896326860307644468) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 1044959921273897028) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 113254932381701) (lf 855785095008075832) (lf 1140973581)) (node (lf 12148170899) (lf 927840484519739420) (lf 12148170899) (lf 12148170899)) (node (lf 16376332484) (lf 9150512904345811009594) (lf 16376332484) (lf 16376332484)) (node (lf 8121147495) (lf 846766899294666764) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 95666572132398) (lf 1153030367264423972) (lf 1269787)) (node (lf 1531963) (lf 6862972516317008347180) (lf 1531963) (lf 1531963)) (node (lf 17114587343) (lf 9298122895628379537484) (lf 17114587343) (lf 17114587343)) (node (lf 141304358953151) (lf 103364831592462) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1384489) (lf 126452897726528) (lf 1153049060707205182) (lf 1384489)) (node (lf 47834058006599) (lf 9150666019036560490540) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803273) (lf 140752723214348) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309863) (lf 936836693356052500) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646737) (lf 3359083) (lf 1153011674895384602) (lf 1646737)) (node (lf 105015240155279) (lf 1135033558256893957) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465358) (lf 8486421107193269551156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363505) (lf 846754804666581004) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7674638256168252850316) (lf 139646432673799) (lf 17181409440) (lf 7674638256168252850316)) (node (lf 99517816152213) (lf 1135009369000722460) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 9298239979323086733370) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528305946681) (lf 846777894411108364) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4228079631) (lf 963869285364187188) (lf 1153022671488221232) (lf 4228079631)) (node (lf 855786745484361882) (lf 9297969755648862617644) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060287901856) (lf 1144027563506303054) (lf 122060287901856) (lf 122060287901856)) (node (lf 17249050865) (lf 7010555459613533536270) (lf 17249050865) (lf 17249050865))) (node (node (lf 12416524453) (lf 112156897542149) (lf 1153043563685855302) (lf 12416524453)) (node (lf 4899528773) (lf 7527109347266800336942) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 124806382223408) (lf 614443) (lf 614443)) (node (lf 3391797) (lf 103364025876500) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 828750302433181718) (lf 1335429)) (node (lf 26941055082509) (lf 1035941172919189582) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 9150503890549486485550) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 1022413883576811558) (lf 7315693613) (lf 7315693613))) (node (node (lf 7453250302387237781643) (lf 3473785) (lf 1153043560733065242) (lf 7453250302387237781643)) (node (lf 35737416605737) (lf 783720896249823260) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523156041) (lf 9150620987438333214772) (lf 44535523156041) (lf 44535523156041)) (node (lf 974947) (lf 846759202713157644) (lf 974947) (lf 974947))) (node (node (lf 12147957909) (lf 94564711235591) (lf 114359947460688) (lf 12147957909)) (node (lf 12013854871) (lf 113256409186332) (lf 12013854871) (lf 12013854871)) (node (lf 16711885015) (lf 1117010363385823296) (lf 16711885015) (lf 16711885015)) (node (lf 9187586568371679461560) (lf 8191291194421656813580) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11476983971) (lf 102263507386426) (lf 1153029269094957112) (lf 11476983971)) (node (lf 8523341883) (lf 7896125292435443646508) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 9372062999808240975958) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293453) (lf 891790797719519246) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155205) (lf 3260753) (lf 855787293360242710) (lf 1155205)) (node (lf 130304812916909) (lf 1035945570965700694) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 1144009971320258606) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 1022439173552586808) (lf 8523735143) (lf 8523735143))) (node (node (lf 3154255887) (lf 3539327) (lf 1044926383753330726) (lf 3154255887)) (node (lf 1080961229026328744) (lf 918829986595848220) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14027432137) (lf 1135009369000771642) (lf 14027432137) (lf 14027432137)) (node (lf 8121131061) (lf 738678309214519308) (lf 8121131061) (lf 8121131061))) (node (node (lf 5973155865) (lf 810743593928343559) (lf 7674638258362913259556) (lf 5973155865)) (node (lf 66524816023577) (lf 139646433263644) (lf 66524816023577) (lf 66524816023577)) (node (lf 191321264979996) (lf 1144050653250650176) (lf 191321264979996) (lf 191321264979996)) (node (lf 140754468896956) (lf 6124994650483552600078) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1368103) (lf 112159246352448) (lf 17181409372) (lf 1368103)) (node (lf 97322144410151951708749891) (lf 9150548925446248644652) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500755045) (lf 9298276037806919712880) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359007) (lf 6789095454835348815892) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598057) (lf 3391845) (lf 828750302701617178) (lf 598057)) (node (lf 26941189316623) (lf 136348368306276) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697804) (lf 9297996781644673400884) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9372026984762097385646) (lf 140752723689542) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5435957261) (lf 9060515868) (lf 972878685319921720) (lf 5435957261)) (node (lf 12550824099) (lf 1080962874132037660) (lf 12550824099) (lf 12550824099)) (node (lf 16376168596) (lf 8855401027962940342330) (lf 16376168596) (lf 16376168596)) (node (lf 7986798679) (lf 7969732107153134878732) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627467) (lf 1116988374025961518) (lf 6789194543922755797030) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 783720899873718316) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699579599) (lf 1117004865827799116) (lf 140202699579599) (lf 140202699579599)) (node (lf 140203773386943) (lf 936836692953399310) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7046766631) (lf 136348368306240) (lf 8560226106682844512324) (lf 7046766631)) (node (lf 98531217821735768226848774) (lf 9372080991117006307372) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080992019110232232) (lf 1044959917650018318) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3440941) (lf 1044923084413141012) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7379454317793767374980) (lf 3285391) (lf 828747000005984282) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 1144040758115811430) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609573945543) (lf 9371864822732938641460) (lf 122609573945543) (lf 122609573945543)) (node (lf 141303419347153) (lf 8190993956846249820172) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3422724115) (lf 810742494416699399) (lf 972881983854805054) (lf 3422724115)) (node (lf 103915996881045) (lf 117653516058652) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 927853678659469376) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466033208) (lf 1153022669072302092) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375530511) (lf 1035926877187244037) (lf 8560145030894435418160) (lf 6375530511)) (node (lf 139100905971885) (lf 7896044227642150830124) (lf 139100905971885) (lf 139100905971885)) (node (lf 140751985574048) (lf 9298239990318203011150) (lf 140751985574048) (lf 140751985574048)) (node (lf 3285391) (lf 1153018271159943182) (lf 3285391) (lf 3285391))) (node (node (lf 15637881001) (lf 1080976069681348684) (lf 999913472794525776) (lf 15637881001)) (node (lf 5436416069) (lf 8486340039101441851438) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 124807724400708) (lf 1941707) (lf 1941707)) (node (lf 3178809) (lf 1153025968144105492) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 1153035863748902932) (lf 548869)) (node (lf 3959775267) (lf 1135019264605519877) (lf 1153049062452035672) (lf 3959775267)) (node (lf 13490512069) (lf 918829986595995694) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 124809469231198) (lf 1859787) (lf 1859787))) (node (node (lf 1812062219) (lf 3482023) (lf 1153025968546758682) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 1135039056419192944) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 113813078204559) (lf 9298086853637220974644) (lf 113813078204559) (lf 113813078204559)) (node (lf 132506789224625) (lf 846758103201513484) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 918828887084204037) (lf 891820489096872004) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 138546787123228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 1135019264605519936) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283625) (lf 140750105968652) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1288081174635429902) (lf 1080962874132037639) (lf 8560226095687728234544) (lf 1288081174635429902)) (node (lf 1135011022429913260) (lf 9371783753541599313964) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859779) (lf 1035945568885309526) (lf 1859779) (lf 1859779)) (node (lf 3383707) (lf 140750105985038) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3227975) (lf 936836693490270230) (lf 1204363)) (node (lf 11068532859376786243596) (lf 1117005966212005966) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198019) (lf 8855364992568851546158) (lf 13893198019) (lf 13893198019)) (node (lf 16175177933) (lf 855780692867924016) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 103365100175396) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 927836086473162780) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843418185) (lf 9372026952319524274228) (lf 62127843418185) (lf 62127843418185)) (node (lf 111830139851395718072385586) (lf 7969669056758351577100) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777027746147745798) (lf 1080958477495304236) (lf 1044953871544025176) (lf 10256777027746147745798)) (node (lf 855785096216887446) (lf 1144027563506122780) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16711884953) (lf 136347495727168) (lf 16711884953) (lf 16711884953)) (node (lf 1007675) (lf 1153040261258608652) (lf 1007675) (lf 1007675))) (node (node (lf 55528894341157) (lf 1080966174076698682) (lf 1153049060304551992) (lf 55528894341157)) (node (lf 17114325167) (lf 9298077842039919706156) (lf 17114325167) (lf 17114325167)) (node (lf 135805324288199) (lf 1135039055815114852) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195157) (lf 1153040261392826382) (lf 3195157) (lf 3195157)))) (node (node (node (lf 122887) (lf 3227993) (lf 855766398747000854) (lf 122887)) (node (lf 6936768500368374268044) (lf 1117010364258517078) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827885064449117683724) (lf 9150666020136072118318) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449731119) (lf 124809066807384) (lf 7449731119) (lf 7449731119))) (node (node (lf 113811198697611) (lf 98959536390149) (lf 936845490254381104) (lf 113811198697611)) (node (lf 1466419) (lf 1080959575597105180) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 8486421110491804434490) (lf 16174948553) (lf 16174948553)) (node (lf 2040053) (lf 891800696545394700) (lf 2040053) (lf 2040053))) (node (node (lf 10805780629) (lf 918829990421299246) (lf 140750106165284) (lf 10805780629)) (node (lf 12416622745) (lf 1117024657037197340) (lf 12416622745) (lf 12416622745)) (node (lf 8523604055) (lf 9150512914241415659596) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529118) (lf 1153003977508569102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11342766243) (lf 117656670355520) (lf 1153030369009254462) (lf 11342766243)) (node (lf 11953832472922519257092) (lf 1116987273641754668) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642341) (lf 675616918174089228) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 738678309751390228) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646727) (lf 3359079) (lf 936836693758705690) (lf 1646727)) (node (lf 91277957943849737030778894) (lf 139646903238756) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232238784583) (lf 98962757910580) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510992432) (lf 140752723837016) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940559) (lf 136347495137285) (lf 104466222415934) (lf 14026940559)) (node (lf 11363716797751741530148) (lf 918836583665713180) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232775720983) (lf 1116994970223149114) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783975) (lf 846773496364531724) (lf 17114783975) (lf 17114783975))) (node (node (lf 51129237020685) (lf 1144009971790233646) (lf 140750106181670) (lf 51129237020685)) (node (lf 103916399583387) (lf 6862999537914772619308) (lf 103916399583387) (lf 103916399583387)) (node (lf 14966988961) (lf 9150666036628746534988) (lf 14966988961) (lf 14966988961)) (node (lf 141304359002361) (lf 140748226936846) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 7046832169) (lf 139646432968709) (lf 7969930297422576746566) (lf 7046832169)) (node (lf 127008023109831) (lf 7896017207143898185774) (lf 127008023109831) (lf 127008023109831)) (node (lf 893027) (lf 140752723279892) (lf 893027) (lf 893027)) (node (lf 3408175) (lf 747678908178284564) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 720660612841160726) (lf 286731)) (node (lf 11611234443) (lf 1144026464598868044) (lf 11611234443) (lf 11611234443)) (node (lf 14027399365) (lf 1080959575597252654) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 1022413883442593828) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3424627) (lf 936833391063072794) (lf 11476770955)) (node (lf 1450033) (lf 1135043454465704056) (lf 1450033) (lf 1450033)) (node (lf 131406606491791) (lf 9150548929844295155764) (lf 131406606491791) (lf 131406606491791)) (node (lf 8892402629997261095088) (lf 1153002877862707212) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 927836090164428844) (lf 936857584882286662) (lf 1220629)) (node (lf 12416606359) (lf 112156897542172) (lf 12416606359) (lf 12416606359)) (node (lf 1549287205854838808) (lf 1080977167783411776) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 141303956185305) (lf 882782498953134092) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1335331) (lf 1116991672695062580) (lf 1153043562209460272) (lf 1335331)) (node (lf 4362592315) (lf 94564711399468) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076773038304280612) (lf 9150621006130030886998) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260681) (lf 855762000700489742) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3490125) (lf 1044923084547358742) (lf 1597587)) (node (lf 103915460059301) (lf 1135020364855738446) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663115) (lf 8855401021365870575662) (lf 1663115) (lf 1663115)) (node (lf 15906480301) (lf 936845487771353136) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 3539325) (lf 1044925284241702948) (lf 112711552868493)) (node (lf 97318524526737) (lf 1080958476085461020) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396716465226540187664) (lf 918836583665762362) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023651) (lf 1153003977374351372) (lf 2023651) (lf 2023651))) (node (node (lf 963853893275631750) (lf 1135001672419213317) (lf 140752387833950) (lf 963853893275631750)) (node (lf 1107989974287171734) (lf 1117010363385823260) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1818826) (lf 1117019159478976576) (lf 1818826) (lf 1818826)) (node (lf 1711436586065756252) (lf 1153043559793541132) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 99517413499043) (lf 1135009369000722437) (lf 108864268369990) (lf 99517413499043)) (node (lf 1441187619047669808) (lf 8486430109994477797420) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 135805189808295) (lf 1144052852273938532) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326229) (lf 1153049057485979662) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1171591) (lf 3195229) (lf 936831192039817238) (lf 1171591)) (node (lf 8707709974640019669132) (lf 1135024762902249558) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 9372062977818008420398) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194287) (lf 17181728956) (lf 16175194287) (lf 16175194287))) (node (node (lf 927837190414786694) (lf 4295196677) (lf 1044931881311469616) (lf 927837190414786694)) (node (lf 1482931) (lf 837768490630152220) (lf 1482931) (lf 1482931)) (node (lf 14564237461) (lf 9371864826031473524794) (lf 14564237461) (lf 14564237461)) (node (lf 2007221) (lf 999887087602483212) (lf 2007221) (lf 2007221))) (node (node (lf 14563942553) (lf 963865986695086126) (lf 7674728330355460833316) (lf 14563942553)) (node (lf 136901614280873) (lf 1144050653250650140) (lf 136901614280873) (lf 136901614280873)) (node (lf 2089183) (lf 8486466156383682871372) (lf 2089183) (lf 2089183)) (node (lf 115457101795695841518534718) (lf 1153006176531857422) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15503515811) (lf 9060515904) (lf 999903577189875774) (lf 15503515811)) (node (lf 13758963909) (lf 9150620983040286703660) (lf 13758963909) (lf 13758963909)) (node (lf 108807751488355205487591464) (lf 855760901658624012) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162407) (lf 103364831641620) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646725) (lf 3506535) (lf 1044923084815794202) (lf 1646725)) (node (lf 105015240155303) (lf 1080990363332509798) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232104501263) (lf 1135006070465888308) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419363561) (lf 140753059471464) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11879587985) (lf 138547525812252) (lf 12617777244) (lf 11879587985)) (node (lf 103916265447603) (lf 1035930175722176540) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151174) (lf 9298194943326812946490) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023655) (lf 8191147079233580695564) (lf 2023655) (lf 2023655))) (node (node (lf 1812127759) (lf 918833288956182580) (lf 7231952435987167510576) (lf 1812127759)) (node (lf 855787295844221082) (lf 8486313016404165951532) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17248755873) (lf 8855401038958056620110) (lf 17248755873) (lf 17248755873)) (node (lf 17249067249) (lf 7305658328797149446158) (lf 17249067249) (lf 17249067249))) (node (node (lf 12416524455) (lf 927853682484691020) (lf 8560262136579375169606) (lf 12416524455)) (node (lf 8486466157489772093574) (lf 9297969756748374245422) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909411) (lf 124805308432410) (lf 909411) (lf 909411)) (node (lf 3244337) (lf 828743701471100948) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 1153006177068728342) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 113258623959118) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 7896125293534955274286) (lf 15638077641) (lf 15638077641)) (node (lf 7584194605) (lf 1022439172210409508) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624270987) (lf 3408249) (lf 999883785980575770) (lf 13624270987)) (node (lf 35737416622121) (lf 1144052852273938437) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125297806) (lf 1116991671688265780) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974965) (lf 6124994649384040972300) (lf 974965) (lf 974965))) (node (node (lf 10182836931263069331460) (lf 963864887317676076) (lf 1044943975939375174) (lf 10182836931263069331460)) (node (lf 12416508055) (lf 1135019264605519900) (lf 12416508055) (lf 12416508055)) (node (lf 1777879) (lf 117654455763008) (lf 1777879) (lf 1777879)) (node (lf 9445854497302812360920) (lf 891789698207891468) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11208532131) (lf 1144013270325116980) (lf 8191210153817619808312) (lf 11208532131)) (node (lf 8523358271) (lf 1135001672419377196) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 9298239994716249522262) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 7674728318260832927758) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3490127) (lf 7010555464011580047382) (lf 172037)) (node (lf 97318390243469) (lf 117656670470230) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1035923578652753966) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523751535) (lf 124807187726392) (lf 8523751535) (lf 8523751535))) (node (node (lf 918828891447050372) (lf 3441023) (lf 855775199403425830) (lf 918828891447050372)) (node (lf 132503030833321) (lf 810743593928343580) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858316945) (lf 1035930175722225722) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007157) (lf 693631314603229196) (lf 2007157) (lf 2007157))) (node (node (lf 5972893719) (lf 1144008872412823596) (lf 6789194542823244169252) (lf 5972893719)) (node (lf 35737953542169) (lf 131948912345116) (lf 35737953542169) (lf 35737953542169)) (node (lf 14899822746) (lf 1135039055815114816) (lf 14899822746) (lf 14899822746)) (node (lf 141304224653501) (lf 1153002877996924942) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 810740302977712260) (lf 1144016568860000314) (lf 140751448539216) (lf 810740302977712260)) (node (lf 1597507) (lf 963864884968865836) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 9298276032309361573990) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375389) (lf 675621314140225556) (lf 3375389) (lf 3375389)))) (node (node (node (lf 335889) (lf 3318163) (lf 140747555438614) (lf 335889)) (node (lf 34637904994347) (lf 131948912345093) (lf 34637904994347) (lf 34637904994347)) (node (lf 1062963875027697860) (lf 8486340042399976734772) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114718415) (lf 140752723673156) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473615) (lf 113258757996572) (lf 882806692772347960) (lf 3288473615)) (node (lf 1532083) (lf 963869282075574300) (lf 1532083) (lf 1532083)) (node (lf 14497120404) (lf 9298086856935755857978) (lf 14497120404) (lf 14497120404)) (node (lf 8121147479) (lf 7231862344203410636812) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959660571) (lf 1035923580733145134) (lf 8191291207615796346916) (lf 3959660571)) (node (lf 11585104751532957909034) (lf 7527055302971760164908) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967038159) (lf 9371909871923351961676) (lf 14967038159) (lf 14967038159)) (node (lf 141304358887647) (lf 855771899660582926) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2751782949) (lf 131948912050181) (lf 7674737355146901635140) (lf 2751782949)) (node (lf 47834057990211) (lf 9298239971626505338924) (lf 47834057990211) (lf 47834057990211)) (node (lf 136905372803241) (lf 124805308334094) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326247) (lf 972865490375082004) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1384601) (lf 3391851) (lf 747682206713167898) (lf 1384601)) (node (lf 131404458762415) (lf 1135033558861054054) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644899552838074382) (lf 8855355988668131672116) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507191877809) (lf 7010402336126691033100) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 139647037456412) (lf 882809991307231294) (lf 1204243)) (node (lf 103916265447589) (lf 1144016568389681180) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 9372026955618059157562) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 7674674273965792755724) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375563279) (lf 98962757812229) (lf 1044938479454978096) (lf 6375563279)) (node (lf 103916399665325) (lf 9371756731943835041836) (lf 103916399665325) (lf 103916399665325)) (node (lf 140752388292768) (lf 9150621001731984375886) (lf 140752388292768) (lf 140752388292768)) (node (lf 17249018097) (lf 7674638246268285353998) (lf 17249018097) (lf 17249018097))) (node (node (lf 15637749925) (lf 112159112331340) (lf 1153049061244076102) (lf 15637749925)) (node (lf 5436416071) (lf 7600896323561772761134) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 124806919094328) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424565) (lf 999902481302142996) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3457347) (lf 103364831658006) (lf 1597573)) (node (lf 11068262641749675245580) (lf 1035941173053407310) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893214411) (lf 9298077843139431333934) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 936839988602601510) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 3539321) (lf 1153049058291286042) (lf 1155085)) (node (lf 62126769446957) (lf 810742494416699420) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 9298194940028278063156) (lf 62127843434573) (lf 62127843434573)) (node (lf 974931) (lf 7010438364923710062604) (lf 974931) (lf 974931))) (node (node (lf 810731505810817156) (lf 94567060504620) (lf 999913477223727184) (lf 810731505810817156)) (node (lf 12819161239) (lf 1035941170838618140) (lf 12819161239) (lf 12819161239)) (node (lf 1777865) (lf 1135024762163740736) (lf 1777865) (lf 1777865)) (node (lf 9445854497302006923448) (lf 8560226075896518934540) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8338730055520019054755) (lf 963872583764852794) (lf 1153030368606601272) (lf 8338730055520019054755)) (node (lf 8523341871) (lf 918828888695078956) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563297027211302) (lf 1080990361923141732) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326221) (lf 8560181040999756775438) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1220741) (lf 3342673) (lf 936852086653059094) (lf 1220741)) (node (lf 130304007577741) (lf 1035945571099918422) (lf 130304007577741) (lf 130304007577741)) (node (lf 59929625501773) (lf 8855473078959908634670) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449927759) (lf 140752723574840) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301739535) (lf 138547525812229) (lf 828759099197292592) (lf 5301739535)) (node (lf 8855234388183685070992) (lf 927837185984806940) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178579145) (lf 1144016568389730362) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389566565) (lf 792721504743063564) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893333) (lf 810743599498428462) (lf 8560081973902582349860) (lf 10268893333)) (node (lf 11511056563710483300376) (lf 1080990361923141660) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 191323345494044) (lf 1144052852273938496) (lf 191323345494044) (lf 191323345494044)) (node (lf 140754468831420) (lf 846759202847375374) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 10846892702916925472774) (lf 113254932676613) (lf 140752388063326) (lf 10846892702916925472774)) (node (lf 13356277955) (lf 9298122878036193493036) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 9372063014101892137072) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408159) (lf 846761402273316884) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605869320014184452) (lf 3424613) (lf 103364831690778) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 136347495727111) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062962225558880396) (lf 9371783757939645825076) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 1044959922079203408) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 126450682527749) (lf 101165807927352) (lf 5436219409)) (node (lf 12550824083) (lf 1116991671687872540) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 9298122885732774887482) (lf 1761367) (lf 1761367)) (node (lf 17114800375) (lf 738667310877016076) (lf 17114800375) (lf 17114800375))) (node (node (lf 102264984453258) (lf 1116988374160179246) (lf 8560081975002093977638) (lf 102264984453258)) (node (lf 105016045559987) (lf 8855220876281263800364) (lf 105016045559987) (lf 105016045559987)) (node (lf 14967054545) (lf 1144026463994675276) (lf 14967054545) (lf 14967054545)) (node (lf 1153061708850118878) (lf 972865489972428814) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 3288670245) (lf 136348502523968) (lf 1153035866970128452) (lf 3288670245)) (node (lf 118211393167559) (lf 6862999539014284247086) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129196200) (lf 140752723230734) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3457325) (lf 140748226986004) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138699) (lf 3375473) (lf 1153022670011826202) (lf 1138699)) (node (lf 105015105872015) (lf 1144040758250029158) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 7896134304032744914996) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419347121) (lf 1152999579327774732) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5570207763) (lf 837764092583575557) (lf 104464342810686) (lf 5570207763)) (node (lf 6936804533563976614036) (lf 6711410716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568621101254) (lf 963882476215304256) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 141303956300009) (lf 891816089708183564) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6375858199) (lf 1035926879268028468) (lf 1153025970023153712) (lf 6375858199)) (node (lf 103916332548268) (lf 837764095402262572) (lf 103916332548268) (lf 103916332548268)) (node (lf 827491) (lf 9372026966613175435342) (lf 827491) (lf 827491)) (node (lf 3416479) (lf 1153022669206519822) (lf 3416479) (lf 3416479))) (node (node (lf 1400875) (lf 1080976069815566412) (lf 140751447752784) (lf 1400875)) (node (lf 5973286981) (lf 8855274920576303972398) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 124807858618438) (lf 1941675) (lf 1941675)) (node (lf 3227961) (lf 7674728321559367811092) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 972858889547218964) (lf 90119)) (node (lf 11745468587) (lf 1135019265209892940) (lf 140752387293276) (lf 11745468587)) (node (lf 14027399367) (lf 927837185984954414) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 127558583844968) (lf 1859755) (lf 1859755))) (node (node (lf 5033385995) (lf 3506545) (lf 882790195534528538) (lf 5033385995)) (node (lf 8781505959783715651726) (lf 1144046255673950320) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439694991) (lf 9371873829932193398836) (lf 122609439694991) (lf 122609439694991)) (node (lf 141303419117745) (lf 7674512144379207122956) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403111059) (lf 918828890909671468) (lf 936856485370658884) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 139646432968732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 1144026463994478656) (lf 1777753) (lf 1777753)) (node (lf 141303956283577) (lf 7674701295563557027852) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1288081174635397134) (lf 1116991671687872517) (lf 1153035865627951152) (lf 1288081174635397134)) (node (lf 138551150149804) (lf 918828887084367916) (lf 138551150149804) (lf 138551150149804)) (node (lf 1859747) (lf 1080981565830103126) (lf 1859747) (lf 1859747)) (node (lf 3178761) (lf 7231979438893234110478) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3260743) (lf 972865490509299734) (lf 1335435)) (node (lf 97318390292645) (lf 1117005966346223694) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695947) (lf 9150512897748741242926) (lf 1695947) (lf 1695947)) (node (lf 16175177901) (lf 1022425978875985968) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017453136196747268) (lf 3416479) (lf 855774099891798052) (lf 81000834017453136196747268)) (node (lf 91882494649641645491159056) (lf 963864884028997660) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62127843418129) (lf 9298276004821570879540) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023669) (lf 675616916093714444) (lf 2023669) (lf 2023669))) (node (node (lf 10268893331) (lf 1080958476085460999) (lf 140751985180760) (lf 10268893331)) (node (lf 1107989974287270054) (lf 117654455762972) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16711885001) (lf 138546787418176) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 999876089399181324) (lf 2072701) (lf 2072701))) (node (node (lf 88253503491431971867082756) (lf 1080966174210916410) (lf 936853188714823742) (lf 88253503491431971867082756)) (node (lf 139650796044462) (lf 9371864818334892130348) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805324288167) (lf 1144046255204073572) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227925) (lf 999877188910809102) (lf 3227925) (lf 3227925)))) (node (node (node (lf 188423) (lf 3277145) (lf 8191210135125922136086) (lf 188423)) (node (lf 8707709976289488486564) (lf 1117010364392734806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 9298239972726016966702) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194343) (lf 122058407960670) (lf 16175194343) (lf 16175194343))) (node (node (lf 783705509597364358) (lf 98964972404764) (lf 972874287273410608) (lf 783705509597364358)) (node (lf 3959857203) (lf 1116988373152940060) (lf 3959857203) (lf 3959857203)) (node (lf 16174948497) (lf 8855355991966666555450) (lf 16174948497) (lf 16174948497)) (node (lf 16712114357) (lf 936836692819181580) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416393365) (lf 918829990555516974) (lf 8191210142822503530532) (lf 12416393365)) (node (lf 16711622837) (lf 1135039055815114780) (lf 16711622837) (lf 16711622837)) (node (lf 8523604047) (lf 9298086866831360507980) (lf 8523604047) (lf 8523604047)) (node (lf 14093884496544902529086) (lf 720660612304289806) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11745435815) (lf 117656804573248) (lf 8191291221909447508030) (lf 11745435815)) (node (lf 11953940559313576148996) (lf 1135001672419672108) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227497) (lf 124805308317708) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227941) (lf 747685509006147604) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187973) (lf 3408231) (lf 972865490777735194) (lf 1187973)) (node (lf 97318524510375) (lf 139646433263623) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523106831) (lf 1035926877187342388) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 127558583386204) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 136348502523932) (lf 108864268927046) (lf 10805715085)) (node (lf 11363716797751741530132) (lf 927843783054671900) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 48934106488855) (lf 1144016568390025274) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 7674638245168773726220) (lf 17114783959) (lf 17114783959))) (node (node (lf 1279038238836817932) (lf 1144009971924451374) (lf 1153025969352065062) (lf 1279038238836817932)) (node (lf 105015911276699) (lf 810742495222071340) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248805025) (lf 9372026965513663807564) (lf 17248805025) (lf 17248805025)) (node (lf 17249067261) (lf 6493992582353198022670) (lf 17249067261) (lf 17249067261))) (node (node (lf 7046897705) (lf 139646903238720) (lf 936857580318883910) (lf 7046897705)) (node (lf 7896134315035445444742) (lf 810743597149618222) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007725) (lf 124805308399638) (lf 1007725) (lf 1007725)) (node (lf 3457327) (lf 7674638249566820237332) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 846761402407534614) (lf 548875)) (node (lf 11745452195) (lf 963883578881130574) (lf 11745452195) (lf 11745452195)) (node (lf 14564270277) (lf 1116988373153087534) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 1022418281489170468) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624254603) (lf 3539315) (lf 1153035864151556122) (lf 13624254603)) (node (lf 26941189365801) (lf 1135043454599921784) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092566125297862) (lf 9298122882434240004148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464107209818288) (lf 5682272791614206427148) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 83417800140907063963435012) (lf 963864884028997637) (lf 972886381901316166) (lf 83417800140907063963435012)) (node (lf 12819308711) (lf 1035940071326973980) (lf 12819308711) (lf 12819308711)) (node (lf 12691900403601495359512) (lf 1117005965339246656) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956185273) (lf 8191237151226128269324) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2617548835) (lf 1135006070465789957) (lf 1153049059767681072) (lf 2617548835)) (node (lf 69823350956091) (lf 1035922479140831276) (lf 69823350956091) (lf 69823350956091)) (node (lf 107598382910851810972958756) (lf 9298194958719975735382) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3293449) (lf 8191210130727875624974) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3408207) (lf 140748227002390) (lf 1597603)) (node (lf 95119232770189) (lf 1144027563976278094) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 9150548926545760272430) (lf 1679437) (lf 1679437)) (node (lf 1135039063399170220) (lf 1022435874480783408) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 774698310208405636) (lf 3359103) (lf 792724804620124198) (lf 774698310208405636)) (node (lf 132503030849709) (lf 1116987273641295900) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226405969936) (lf 927843783054721082) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023603) (lf 720660612170072076) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 1135001673023848492) (lf 140753058922600) (lf 1253401)) (node (lf 1107989973884518550) (lf 1135024762163740700) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1818778) (lf 1135033558256894016) (lf 1818778) (lf 1818778)) (node (lf 1711436586065690716) (lf 1153049057351761932) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 99517413531813) (lf 1135009369605242938) (lf 999907981544636486) (lf 99517413531813)) (node (lf 175926223028280) (lf 9150512896649229615148) (lf 175926223028280) (lf 175926223028280)) (node (lf 9076870068535266394310) (lf 9150666050922397696102) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162391) (lf 720658413683654676) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3244381) (lf 1153035863883120662) (lf 1237127)) (node (lf 8707709976289488437388) (lf 1144031962157006934) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 9372080992216517935150) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 936853182742134846) (lf 17114718439) (lf 17114718439))) (node (node (lf 927837190347636870) (lf 9060220956) (lf 140749300826160) (lf 927837190347636870)) (node (lf 12550840499) (lf 98960341893148) (lf 12550840499) (lf 12550840499)) (node (lf 16443449493) (lf 8486430117691059191866) (lf 16443449493) (lf 16443449493)) (node (lf 2023543) (lf 1044923083876270092) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 963865986829303854) (lf 7674737337554715590692) (lf 14564139161)) (node (lf 136901614280857) (lf 1144052852273938460) (lf 136901614280857) (lf 136901614280857)) (node (lf 14967038159) (lf 8855401037858544992332) (lf 14967038159) (lf 14967038159)) (node (lf 141304358953199) (lf 792721504877281294) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15503581351) (lf 126450682822661) (lf 140750239793214) (lf 15503581351)) (node (lf 918844288368394372) (lf 9298194935630231552044) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205353373736) (lf 1022439170599796748) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211559) (lf 855771900063236116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253521) (lf 3211625) (lf 140748227035162) (lf 1253521)) (node (lf 97318524477583) (lf 1117019159478976517) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465414) (lf 1144013269854847028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074417) (lf 5534662810227242549260) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027071633) (lf 139646432673797) (lf 122058408460382) (lf 14027071633)) (node (lf 101716973740181) (lf 1080966172666970140) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 9371981919621785370682) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023639) (lf 8560081960708442816524) (lf 2023639) (lf 2023639))) (node (node (lf 4228079639) (lf 927840488210939956) (lf 7674674293757002055728) (lf 4228079639)) (node (lf 855787295844155546) (lf 8855247897879028072492) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 17248690337) (lf 9150548944137946316878) (lf 17248690337) (lf 17248690337)) (node (lf 141304224751857) (lf 7674593210272011567118) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15637749927) (lf 963882479369502796) (lf 1153040265150922822) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 9371756733043346669614) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 124805576917028) (lf 909355) (lf 909355)) (node (lf 3309873) (lf 1153022669609173012) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 747685509140365334) (lf 1138821)) (node (lf 6862972516324592599178) (lf 113258758176846) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638143177) (lf 918829988206706734) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 1044959919126413348) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476885643) (lf 3424633) (lf 1044919782925369370) (lf 11476885643)) (node (lf 35737416622097) (lf 1144052852743716988) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092566125265038) (lf 1144013269855141940) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958547) (lf 6493929530858903093260) (lf 958547) (lf 958547))) (node (node (lf 10268876947) (lf 94564711235589) (lf 140750777221190) (lf 10268876947)) (node (lf 16577405095) (lf 1144026463994478620) (lf 16577405095) (lf 16577405095)) (node (lf 16711885015) (lf 1035945568885194816) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360888) (lf 1153030365653811212) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11476967587) (lf 1144013269854748679) (lf 1153025970560024632) (lf 11476967587)) (node (lf 4228341807) (lf 1144008871808335916) (lf 4228341807) (lf 4228341807)) (node (lf 57731273252903) (lf 9372026971011221946454) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244301) (lf 8191237152325639897102) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3211601) (lf 1153018271696814102) (lf 303109)) (node (lf 130304007577765) (lf 117656804687958) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458688525) (lf 1080959575597547566) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 936849884207251512) (lf 7584211023) (lf 7584211023))) (node (node (lf 918828891648401540) (lf 3473791) (lf 936839992696242214) (lf 918828891648401540)) (node (lf 132503030833297) (lf 837765192095219740) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948559) (lf 1080966172667019322) (lf 16174948559) (lf 16174948559)) (node (lf 8389599349) (lf 8191048000041778364428) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410069) (lf 810743593928343557) (lf 846773497975144484) (lf 3825410069)) (node (lf 66524816023605) (lf 136347495727132) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718491165) (lf 1144046255204073536) (lf 68725718491165) (lf 68725718491165)) (node (lf 140754468897004) (lf 5682272792713718054926) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 810742502000967812) (lf 112155286831109) (lf 140751985410136) (lf 810742502000967812)) (node (lf 4765294659) (lf 8486466138791496826924) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 9372063008604333998182) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 1153003977911222292) (lf 3391773) (lf 3391773)))) (node (node (node (lf 598033) (lf 3514795) (lf 1153049058022850582) (lf 598033)) (node (lf 26941189349391) (lf 131950321729636) (lf 26941189349391) (lf 26941189349391)) (node (lf 936861435992506508) (lf 8855274923874838855732) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718383) (lf 1022439174492110918) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957263) (lf 117656804573212) (lf 891813892027105336) (lf 5435957263)) (node (lf 1466531) (lf 98962757812252) (lf 1466531) (lf 1466531)) (node (lf 16376332436) (lf 9371873833230728282170) (lf 16376332436) (lf 16376332436)) (node (lf 8523800679) (lf 7305649320498383061004) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404224881745549475850) (lf 1080959577006932014) (lf 1153035864822644772) (lf 10404224881745549475850)) (node (lf 11585104751532957909018) (lf 7600842279266732589100) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114587351) (lf 1035940071327170636) (lf 17114587351) (lf 17114587351)) (node (lf 141304358887615) (lf 882793497424855054) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3288670247) (lf 131950321729600) (lf 8191246189211708604484) (lf 3288670247)) (node (lf 56630687948871) (lf 9372026947921477763116) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621465800) (lf 124807187382286) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375405) (lf 87970863087636) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646745) (lf 3441003) (lf 792718202986954778) (lf 1646745)) (node (lf 131403519221903) (lf 1135033558995271782) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300615) (lf 9150503893848021368884) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419347177) (lf 7305550241306580729868) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1543675923) (lf 783720902088310828) (lf 891817190561988670) (lf 1543675923)) (node (lf 103916265447573) (lf 112155286831132) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068487) (lf 9298276008120105762874) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164312) (lf 828739303424589836) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375858203) (lf 98964972798004) (lf 140750106263600) (lf 6375858203)) (node (lf 139100906021045) (lf 7527109346167288709164) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752388227232) (lf 9371981930616901648462) (lf 140752388227232) (lf 140752388227232)) (node (lf 1157564759124410608) (lf 8191147080333092323342) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 12416589993) (lf 1035940071326973957) (lf 972891874896052304) (lf 12416589993)) (node (lf 5973286983) (lf 7896044228741662457902) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 15235252384) (lf 1958125) (lf 1958125)) (node (lf 3473717) (lf 140750106034196) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 855771900197453846) (lf 1138823)) (node (lf 11068532859376786292772) (lf 1080977169192976462) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13758980291) (lf 9371864819434403758126) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 1044959919260631078) (lf 8389500973) (lf 8389500973))) (node (node (lf 42334217805837) (lf 3187075) (lf 747687708834709540) (lf 42334217805837)) (node (lf 62126769446953) (lf 837764092583575580) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523155985) (lf 9371981916323250487348) (lf 44535523155985) (lf 44535523155985)) (node (lf 974899) (lf 7231799293808627335180) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 1035922479140667397) (lf 1044949473497514064) (lf 1237015)) (node (lf 16577454247) (lf 1080977167783411740) (lf 16577454247) (lf 16577454247)) (node (lf 2040025) (lf 1144031961552699456) (lf 2040025) (lf 2040025)) (node (lf 9445854496202495295672) (lf 1153035863212032012) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1351717) (lf 963872583899070522) (lf 999900278654992440) (lf 1351717)) (node (lf 12819325103) (lf 8486421102795223040044) (lf 12819325103) (lf 12819325103)) (node (lf 135805726957799) (lf 1135033558256894052) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162383) (lf 1153030365788028942) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1351813) (lf 3424599) (lf 103364160094230) (lf 1351813)) (node (lf 103915460010125) (lf 1080981567239487574) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140365) (lf 9150620984139798331438) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927727) (lf 124807724630084) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301723147) (lf 94567060045852) (lf 103365905481776) (lf 5301723147)) (node (lf 1080961229026328720) (lf 963865983540641820) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174948557) (lf 7600977394952135344186) (lf 16174948557) (lf 16174948557)) (node (lf 8389566517) (lf 828750301762093068) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780631) (lf 837765197128482862) (lf 1153018272636338212) (lf 10805780631)) (node (lf 11511308765289616048152) (lf 1117019159478976540) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1826911) (lf 7896134317226884448332) (lf 1826911) (lf 1826911)) (node (lf 139104597409980) (lf 7010438366023221690382) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 88859811084653856798556166) (lf 113258623778880) (lf 140753059151976) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 9371909854331165917228) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 9372081028500401651824) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 693635712649740308) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187975) (lf 3457381) (lf 855771900465889306) (lf 1187975)) (node (lf 34637770711055) (lf 138546787418117) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062963875027648652) (lf 918833285130879028) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856716849) (lf 140752723771472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731956877) (lf 126452897726492) (lf 999900283084193848) (lf 9731956877)) (node (lf 1482805) (lf 1135006070465789980) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 9371909862027747311674) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130791) (lf 7674593209172499939340) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 1135002771930857477) (lf 1153018272770555942) (lf 15944730714125)) (node (lf 105016045559979) (lf 9150368781461153497132) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248805081) (lf 8855473095452583051340) (lf 17248805081) (lf 17248805081)) (node (lf 1153061708850118846) (lf 87970460434446) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 3825541157) (lf 138546787123205) (lf 999906875724759108) (lf 3825541157)) (node (lf 127008023060679) (lf 810743594733699118) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579047833768) (lf 124805308383252) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506477) (lf 846766899831537684) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1006739467) (lf 3408241) (lf 103364428529690) (lf 1006739467)) (node (lf 131404458745999) (lf 1117024657909678192) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 8486430114392524308532) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057660081) (lf 5534689831825006821388) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812127763) (lf 837764097616855084) (lf 999903581619077182) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 126450682822684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917878962077846) (lf 1035940071326974016) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 141303956299993) (lf 972880883000999948) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 6375858191) (lf 1035926877187244039) (lf 7674728336952530599984) (lf 6375858191)) (node (lf 1135011022429913260) (lf 8486340038001930223660) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 843875) (lf 9298276019115222040654) (lf 843875) (lf 843875)) (node (lf 3482023) (lf 891816089842401294) (lf 3482023) (lf 3482023))) (node (node (lf 3154485291) (lf 1117004865827602437) (lf 1153043564356943952) (lf 3154485291)) (node (lf 5973352521) (lf 9150422825756193669166) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 124808529707088) (lf 1958115) (lf 1958115)) (node (lf 3277113) (lf 882786896999645204) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p37439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c4c29952e787ae16624c6d2c3194e0a5c5f582110e464c6498a898d131214ac0ad81590a924bbc646860b0db219346508611268222bc3c288a325cd4be635582db09a60f2c01852c398d60e549ae8ca125f218ac9618b70a5f34ca414b8beb04221cfc35592f8a6bb4ca43119216a65331ac1bc8b71072a4b0c3c68ca0a5871c8c31a829d10321d2a3c6c6230ee64b223c0c5d90eff07dc1a8477b89f20cba14bd32911721e043df88b70efe20cc457878510224b0c3219319262a262c4c3854b0a92320c64680c118d606140c383b1075e054c0908295052e0cfc3ff877b0f1a01741e98475083214ca994d2c30c864ca29adc4b309254d6614883b0a6af107422a5355882201ea9a9c20b26a30b541b8534f8e5e18749258c76a5f721d41b8853305b60b7497d47b3913e1eca9a6d2bd00b94d2e1b988758c1214ca3fec8910ff920be43a88a7105d4d2619f88491003215440053478a2a14029a2c6e90eb94d0e3c287d6a68318d43a2487990f217d299fc6490eb94c6698c8c6a8853189c2138428a66b19341415319a66a4c5499f931923a14cfe2979335262a0d848de533d8dce1d7299dc7210db21d2299cc6090a694c6698c83950dd232a299ad335266f18242965335a66a14b298cc395072232a498c8beaa66b4cd44c4898d0a5e4cdc1b5815b15ba4c54300842118ee31ac99c8379194e14dc8e68395241a32a299ccc6b18ee2b744c48b71070e02d404f87671e120e54654533785b64bf42965335a66a329c3b3877318d632a465087230c6a1d2c457878510220e241d88299073e2faa99ac52f15ba0d8498a91b90a6e4c7c63b53338efa2292998c49d0ccd4cbe3a58c6aa65b0844305532b8c56485a3a5d315072a1d2a994d315264f1c8c3a55325842a056c1b8532387ca4842990c6410e954c7e210852ca63b22944538812a637192c94953198cae1d8a15fc6c909ad0aee15f807105754c5698a930f195214fc98bc3a124194c5698a8c8d261e32a432a854319054c5629f92cb261e32a4373853f26214c4e21092f7a5ee31da988c3a10ec510a6325860a884b10a42128030a61f496c2a38c828e531c8c394930da5ae4c2e39186d70c761d1a2cec57f0b394c261d1875ea60f0e943af53058b06161c0e853038f0a21cc2fa5301813e3c2297fc5f5114622c443952fb885a4bea97ec09902b24bee2158030883f108c20f8030a5f30e7c1b552f78a6e2b7297ac2dd00614bce13682c0a5e34b5445a52ef8b0a161c01852ed8c52329c973d2e719294bae36c85410e8920ae442882aa5d318a439e52e78d7a1caa972c8a5114e21fa8a0c1e703c24502971d21910f94b86458887ca5bf18b494952dd8c6a4b6e3918746a5b30a7433352d7a58a22ba96ac89910d14b4e0ff829304c1488e91185f4a5a30f5c2ce52cf81d20b02966c5570a594b2e300852c8e8b1c8c3a252c98d921cda963c14f06a14b1645888a2a5870e4c63547e7910a1f9a132c72304060e64132874d25831f9c44288b6a57f0ea419e4341868201743ff92bd90f61e3295dc2d90d654ae61de83e8a56f01442d1827103a10c1e01f81e9032a06d217ec2fd0d560c1a057c03b047202ba95ac1050d654ace167836aa5631bbc09652af859a0ca2956c03d059a0b6408e52118dda4842955c40708fa1322954c5670aca1a3a953d2a3221e0fd488c52a5a23e44942009118a23f100c1ff911ea5470fdc1ff910ca54300f40a3807a8b57160c2d5860aa53f06540d9529d8d9a0c02883c053077e10741f35105a20a0fd41f99106a20b44341fd9104a53737f41fa8dfe8907120c1df83e684f309e41b4819b042d4a6694a929707da0fac23d83bd08a94a5e202840708a94a56241920ea527082c30552918ca21074305527d840e49f2000c00f00020f1284fc1d703ba427a947c05103da01ea946c10302394a2e0ae8369251314ac30552878206051c08e5285a4ce02c4941c2070c5a4a06210860a89ef13dc359527f8296062a93ec653050949ee029840b00f549e68978661224149de11c82c2a4eb160c37286b2a4e708fc933527182060be408e526fa4ce02c43168246a4db0d840ae526b81ce062a934c4150e1e1a042ef5267807602ba3e2c8a10f89499625d807a8f7b201445387bca4c70e5c0608184a4c3105403d525f91461e14401888b06aa17c435245e58bca17ac3528355111a2264403525d8a3e15d292dc54b24814966391839b249248e43a6525788560fa292ac8b11005494e29f852ca467188491952518e460e6432182030e9648e41ac522b8afa1b0430d922aa49f0b3c182524d8dde1aca925c4210a654926391839b02aa491e1008358903322ec1d887838f062062922c2d50d65490e2aa9241884e14b291fc6bf0c3e1caa91ec2d506d548ee391923aa46b1c8c91a87851146489c402877d116648ee3a4874b0d2a178c395522786ae1a649135239916648de4538804a46b1c8c40188af06ae1a7c3a45233813e088a918c2c706a948be16a922d84220daa915c1a50b2548a619b83aea44f0d642f5872aa44b109c29a5223914e21d2910c6b70c3a1caa90fc6bb066e1bea90ec2910c860e4c1d687472437204490cc8b1115d485e364873ea42b027c760521382a614ca908c5830ca6073c2da520f877e0fba906c6e90ec5176603780750585175e2eb80790bb1) (ReplayFast.packedGroup 6 0xd6e392835a86af1c941ab47318e421cc2397c7210e5d488639092208e9b1c8c3a6458d8afa16322c8c57d0b21163e2be858e8b2715f42c9525780a6495a9fec05328314fc602694168973189c25c5313809a4c4a8a1c58322854f3e31293fca6cb18949f85241840e4d922acc55924814ac602792b0a56f07ac95b40af81d202ba95cc05325714bae32092eaa52b014c94a448380a6120a94fc1e9253d09e604b8278a50f00f4943528d807a4a32934c1fb24d1074602881d087d7014c1f543ef80a60fba1f4c05307d10f9e02983e687db014c1f6520f80a6483a0d9c03f036502d601d80b4816300ec058419d8b0e06721e0c5850781047601e811c8197013406540cf809a033a2dac5830b6904b6027812c819b013406640c7809a031a064c04d019102ce01d80b2816f00ec05b45b38b0616ca2d8c5830b6116be2c185ae836300fc0d841b9807e06e20dac03f036906de01f81b6879f01041e7523f8e4248fa23cc04d08f14c1631393ce8ef3014498240158ef20052a12c0dd07ea4e82a11c0c701260254305542180ba043c3d28788a83f507ca108c1105262e52a10c299053a2d82a0fcd35188e0a445ea541d87d61614359409b8c0e181404d92eea83718ec2cd447981ca11e4a0b541988ee495aa0bc09501915056108839f050d504e026805105094f962c181cf27c950462a28d70a81f186c0d2821ea81b161c30381b504911496362852489730adc25c540b8dae1b646c751679f22096c8b3540586965012a04c6e10d8a145c38c471f8dc2140238ec71d0d4e1c7aa03c14302821c62a02c34900f5500e69783d71a39500637185d506921c5a9ffcfd31e62119c7e851c79d863f3c0b290fca3873e3c8e384672385418687b8f5508ce43e2810cf471ce2057c7984f579eae40840b69060a10f41a4814816d1ebd3ffe7ff908702be3c329fec64b09661a3a25cc64b09721a3a9fdd21910b14d0e35e82030732190c402c7211009200e9a18802a7f31af430b872b8e421caa9fbc58327c94fd61058248a7e70e5498647f78fee1f7644287dca7e300ec02084bf08bd4fbe01e804109b54fb66ef8dc727d7057c6f653e98c9612dc24b53e7a4360eba396c7210e5948c61019230a7cb174436f9142845308a430553e38c9612dc34752c58ba2191c34548058e564b144024833910a20ca9f0c393071e24fa9efc54d267d4f7601e8041274b1b149d253db915a1e0c1d6530d8e424c3439553d98dc60b549ebc6c50d654f360d293cca7ab0b1c17253d385ca217e42f88850fed4f461c18304a79f00ec01f82af040e09229e6c6c10afa186c14881ff0b1a4f2e10f93c990ba22643ed53c793224efe36393bea75f0a449d753c58c061a3a9e1c6e30d654f061c0824c86130c2435953bf807a00fc16693be8fc722c43f153bf868e0c0a9dec1a51c214eee0ea8e1ea77309ac13983728ffb01743fe80a8a76f1934108839f05154ed6033806b05714ece01d803f0d16180c12451438c8e16c2870d1a5228616248cd50d5807e010485190e10b1243529d8d25510214ebe0ff8260a75b147c38a48698dc61c52418c869113220c29d5c2d5064d4ea628b84fca74f221442f53a58a3e13629d1c63b0b311e2e448878b00b94e86256936fa6de01729cfc30706554e7635e86170afa0c0c0cf858d0e564e6e42e889911514e660a0807aa72f09b40e85395a7064e0438c539390821ebe44f87aea703052c9c0539188ce139c508538f869601ea9c6c8430f4b22843d2538b883611123fec7950f111fb63fe87eca713131c03d5387809e0144197488d9132223435247f3914e1fca422c89110891e7e44f879ea70b20dc3cac8a10f294e0e0a6938181da01ea9bfc389064d4df6027805106554dee2098714a6f303bc03d45258a4a1c629bbc513257b017495e8846a6eb0bdc1c0537380ba12bc9b7d36f0f154dc6422936f912220e29b6c2b700f51f1e44887c6a6d72994534807aa6d3486c1d65367829e01ea9b2c2af26c719341435361865e0c9c083814102594d7e1de84d2a69f187c39753098cae4c22997c6e50c9e1d7a102c201040a069a41fc899107d4b862aa852c90e717d433192e110e520be31b849d0bea20bc237483590ae20d2406c81b101921ae442886aa653153429648af8a9214b2402c8af10061d1e39187470d3e0d5214bd31519520a5c62c87230bf614b4299853f02a615242a58c8d19061b64320839b0e8a22cc45388052652329c315924716e14ca62fd852d0a7e14cc0a9931519520a5c62c839b24694c663b38ca6a62b153497bc5fb0a594bd692a88a2a5db19941468282a5a31ce4355836aa5874bbc305498d852e32a42a69318914b0e8c32b860b0a5610b421592f506e51e162bf92d0852f0a5c4c6877d8bf614ca14bc29718d51d2e36b863b0e890a5e98a92c3194e054c3a5898d0c1a17dc14b8beb04221c8c3978395114622943c2877d0f7622bc409818526160ec405c8c9b051a073c142474ba586329c63592f7131a18343918625194218d497692d70e954c4e07180c8931b4b0c653829717d608444c693132652160c3588c9519360dcc35e861707121ca2994c98d26264ca297ac2db25e94ca69618ca7052e2fac108872326524cbc457878511464d3a9aec6050a654cbe391932ea65318c4320860b084e320a989d2c3194e)) (q (ReplayFast.packedGroup 6 0x14c1ff90f9080644042928df926aa13240fa81f9085e113c223844d214e4304761860b031e086ca918f550127024c064552380ae016c12d807f037e1f3e05287950f9d548625883ceaa3f11ec27c83e6aa3b022c05845258a4243ec1fe90f507ee43dc1ff90f90806440403a83f10a4a135ca8dc3bd0d8a0f3c25f85e08a4b148487d83fd21ea0fdc87b83bd07fe43e4201910100ea0fc409e8147079e12c425f83e707d2178437585250ac614023d0c7950f4154661f883f507f643dca2a90f485b30b64018551780fe030a3d9c56922051e4e3d98792aa2b022406f80c88e8f486492a8746aa27204c408923724321d1aa88c6b10d5a0caaa87c7250d3621c440488b70e8d1a6e34d86a12a1b4b6ca85d23906a954260f881b4aa0f1b8c193535580824d52009d34d00ba1ec4414812500260f62a82c8550df1540e2f192daaa034e6c2c554ff8d3e0d52a7ed4f909ad53ee06a90c4a9f3051c17b8350a9ef035c7a754f58dda16d2a79c643040620122e7c78f109a173aa78c6d726164bc444747298d6e1ca2a77c20304c549de2029276a9db215445a54eb831e069aa74c2350365498e13980e305711ef61cb820324c61ef41ac524d85aa4932a73c6ab06e1539696b872ea7270b549c954e38dc64f5aa70c0e7016d537e07080cca9bb194430542a983ca0aa2a6dc6430e9953660b68f548e5b1adc39654d785aa0e841b654d58f321ea2a69c06f05814e4e1cf821106e5143e9c9850ea9a31b443a454cf8d861c52a66c62b06f21ce2a65c1cf065d4e1606d84af270a0292a64c61d0e5d531e083812ca98b0e44a61c1ff290550961a39424a9831ba41d0875ea97f0e6c65b54bd8d9a52a637194a8a9771b44a4a54b98d9a1acaa5bc19f0b1952d632886eb07ca16baa59c1a50d821632a58c39d0e910d6e1cd93270e9217bc34f835aa95f0e743219326a84b0b34a1254ad8d961ce2a55c5b70b194c1e3748657260d52a61a38718a94f081c12554a5840e0a1aa51c2070c1552861eb8474a93f185c30f8bc2a93b1b749d6549b86c61acaa4cd10306c241baa4bc4250c1552563989493a5ae1d22a48c0c108e9523e37586b2a8cb1944a32548d8dba1d82a45c6431879522635f8730a4071914901436f842a0dbaa43c5b70b61521635f872ca907030432282628f231e4445154818c12092a961c15b02b20da4961547f879e1352a3ec3cb09a551ee0aa8356a8f30b3c180547786ee1cfa16ed24b02b60b72a3ac20b06d551ce16786b2a8e30e543a4546f8c2e1af4398546d8126033aa35c20b256551a60469266a8cf06b4123546587ca123aa31c52d0bf64b22a30c6e50c9e1d72a2fc61f0e55517691c8748a8b716dc1e885aea8b34b5c3955457833206c2a2ac3bd07cd514e39592f506ad51460608f7ca89f16d42d781ef0bc151361e784d2a897448488b84671ec9146695a82ef02390f7603b922507ba146427e84ff2893041c9585447878a208c02e54459076224aa21c3cd09a55106893911709ce40baa1fc33105fd50f604880c6a8771b142918718a8734ccc44a543783f6176aa1ac6b90b761be2a19c7ef0f1d50c60a3811ca85f0b1c1ab542da01a50ae83184e720cd50a604880cea84f4ad408e51a3a346482a8e5d04909ce472aa12c6c70601508e09287af0f0d506e0489312a83302440645417820e05729d1c6570dba1d729cec51f0e394e5e32b933ca7031874398536181ca03329a7c6290e6d4be632a85530eb94b9e3618716a5a707e42ed42a98f1e1fbc15452bf8dba4a6632a875c9eff0f5c0608f7ea50b038c066520383fe21c2248c6010921468e8d186f5240549de1de83ea824704840919271802a1e1a16ec2dd25f149be02594248ffb00cc3fe52478e424e72452c211114920be20d882ea4630134a115227a70e4d8290ec03b2509179e01d926e8bcb179c2f248b18e42489a453c7232439228636d92e6913f078c95f42658c86099244cc0532531225e2bf941a91231c94918488f8afe4e8a445c051272d22160fb9380840b00dc10248838e4a491a43dc721269d21e631c92d290ef051c9384865811649b242dc0e924ed0d6639283588b1715f42c5410f806a043a2ccc57f0b3106a601b81a8834f00dc0d343c580720f121e3c039078d029601980a4814f00cc05340a180660282051c033014502a601980a8824b011c0924113806a044a061c045018506fe02481be838301240e041bd809206f208ac03502290f2601c83c8838701240e14111806a04421ecc04b07b10f6e02583da8e931c8c3a4459b8afe166a3ecc8a70fb11ede45387b690af229c42d479191621e4241dc8b110c91eee45887ba8f9321ec3e4479990f61e62413c87b1075209643d88269043224441047d191221f423d3c8910f4d206e44888248ff3206c3fc47e190361f823e0c81b0f811ee640d87b8905b215c41647bf90ae1efa438c88510f10eee44283ba90bb221444148559132225a3fac8990fe9214e44c885c901f203c4294823901e208a425c80f109520f6407883c9053203c414484d90aa21c23f7c8550fdd1f4e42a87d28f9721543e5481f9142213240ec8a1103d005644f80148f9b227c3e646a5911e1a923c8c88b0d4917d643b85f4877720741dd405d8f2201723c7c78f00b91e263c4805c8f0f1e1c02e53218e464c821aac72506a9) (q (ReplayFast.packedGroup 6 0x17dc34855dd8eda5742aecd5d90a9a152c56586411579576e31284bf0d11576621b8ac90a7e153456586d90e8a575eacf95d591664cccac2872a914315fc45055d382f23d4aae8c6492981573e09f812cab9b2174ac555ab8dca56aaae5d45f25ca562aae4c5990dee0f4428384fcab8f155c3b155b5ab6a2b2c1d095b5159657162a695c3a41a153496555c19076228aadfc8ab10ba198aadad25b2b6956f62a588c1118648940ac92ef24990f961f286eb09f956e63a592eb158656e455f55bb8dc64912adac43715921844ada8abd0a8e56ec56186d70e9622dc45a93a710aa56fcade84d2ab7f5614283851f158e16fc37b55bdab7a16e456055bd878656142c58ac0ab771bb4ada8583248956e62c1924cab6b56d42a395b7a4b62af2adac4371592184431a95852b5e56cea2c8744ab63171437b55af8da21b1456355ad8c52485aad5c3a12a7556a6362924ca523160c94855a78786162aad2c8b510aa1bdaad1c5490a5d568643393330e55567e30b8ac0ab3b109c247559b8d9a0bfaaccc5b90c66562aacbc1f1057156462a4931eab1310dc564557f8f2a1faa21bc6c9086d2a6e07882b88ff34b6c2f78354886f1fe456384370ece1dcc5658ab9158a562439f957f156e0ddc1bc8ab52b222a6aacac6f92b2721544405591853a0cdc3689591102a0e541d65591866e561442a95910df155fe31a86d1071e4b6cabf95918b8a2b02ac7c29d043d4f5619b93d4aaff22d442a88b710ba5614ac586f915360cdcabf55898c6a1834315958915362b0455b829d040217141c7874710fa1992ac6c3892479562e30a829d0cc9562631a86d12b0a17f4306862b0e6a2a6c560829d0b8a1994440887d10a648642c692db034a0e249598ab4aaff0dec55a4437886e2b1431192c8a953192499e44378e764d3c55d86130ff24b243158a9b158252a455b872504022b1c56085c50afa2a6c309865d15720aecac4829d0bae462cabf866510fe1f649118437044152a656385c52b0a0ddca548ab511020694429858cab132a6c32e8ab905760a748c7557f8c6a55faac3c55328c155fe56586372afe5182a54cab9053a1994318863529822b2a9e1c54d0eb91fe63b8851f259217e4306862b15362b04a548ab5034a134c56095850786164c26b8863021a1fe417482c52785561635a8ac10d7a1ae43608ac9158e2ad428f87712951560e20883ceab031dcc9a7557f8aa62af2abec635071e543aabdc3d725d6150445b883308dd55e69d883acaaef1ba42925575853a0eb2ab9c20106a955c63b392c8aadf0a748be554d8c6a1b442e2954d25b54d5e2589356aadb1084a1fc42b079d254e9fc8952982f22dc45a93a710aa163437c819f287d254e4a986110e5e14dc60b5557aaae22daab5c6e12ad3152427e55678c6a559a60bcbf9182e302c98f924b071e14fc5f3c1532469254e308863512a61cac34a86bf17ce0dd46058b5b2acf0a74aa7c39510324b6a4a9c6112aca14dc39586b50d6e1afc5f382cf12a6254460b8c3924960564aa755658c221cbaab1c85710fd5586a8288b4aabf17142c6955b0df155762e2858aaab7215c44a5559a4324b6aaabc85d0cc955563718347255d554e90c8744aaa34b8c3a2554fa64a4bbc9e1554da5c6198aaa5c5d527ba01eaaa4c2e1034d042608486b2aa63022406f926701625454063841d0cb254c2958c13d023a1b3495892ad0d65551e3298282aa8b55143c3445f81ee044a22bc45f0bf6115a414c2db04260dc23eac597037d0f6e2cb81bf07b620a43ea55458f9a06f412880c6aa8711341e755418bfa182422d553f829603849aa553d8e1e0d4224bc795014a08640dc44918922125aa9dc64f0ec51fbe3c787ef0549208e1e288230f39534e03a94d2aa730b040fb81f90e3954de3748760aa6b1a9c26b55338bee180422d55318c5a528aa97d2552a5b20441d755298cc2482aa91c6112a331afc3955507859a541aa6ac6ed0ca6073c2d850f58766199485ac85d102d1abe2fd8609048d114631586cb0e7d112622484510c150cb60ef8037008e04cc9a64325865a1abc19247b389961aca049c09321f61ecc87c925b0a2a54623d9c0930f6643ea3e7c10b0d651e8632886ed0b611e6e07b81108a4b0b34359431985e6047202cc05900ae016c0d387cb0f561e6c005c10f00160282186c319061a1aca25ac31b0d650636a6a8110812754a41ff90f9012603ac76180e51eaa03c486080710f42407c1fe90f500820fdc87b83bd00a6100c88083f11bf210bc223844d096a0f9c1f486eb0b2a16842d4860b216a1494a91818d031e429c0d981b5041a1b340b680310d66042c82f45258432086c85381970365024e1fe90f507ee43dc1de805307fe43e420191010a4a0fc46fc935503de07d40fc90b5214e43040c79527085e113c223844d1d86086c3e78f5508fe0fa42d080930c151f3e02b805b04b601fc3e781bcaa571bbc280552581f2057c08847a187ee43dc02983fd21ea0ffc87c84032202149402b83f12a4a4ae4230847f1eaa54a4217844f096a3b0c9aa807f03de07d40fc90b5214e430412d821b2a2e1e84052552987ee43dc1fe90f507e2549e1de83ceaa4b0fc41ff90f907ee43dc1fe90f5077a547c20191010a0e16542d085a9216a15d434095212a4a13041e7552587e20fdc87b83fd21ea) (ReplayFast.packedGroup 6 0x1b9c2ad965287b320e441b881b0f2a59d41fa83d8ad0707ec03d5681821204b2b3fc40907cd59f604480df016159ee080812c86130c4c184567983ea49eab3bc1fb06a159d600780a2ace7022c2f356718032008403d566f802e007c03d566d87ea1194254566b8882028ab34c11d0d8a4ad2b33c04b076e511ab32c1fb0bb9598e32885b0acc30bdca18565f85ee4a1a046c08d011e182a279c4f32cb1567e0f4959eac4f00d4b13565d806a04e41ff9626abef189cafb565b8d921ceab2cc143298d595e06f9266acab00ec073807aaca719543b1474787162242245c6b70e5512161c782010e8d11461bd845084ef1214245860a84d709ac13b860aaca3086c052422580ea01dc2d485de843b08742f58224ac9f050c279812cac97063c3e988010f96592ab26c18f00921e243c787c50fa62004b25c1a7037a0a4419e564980920fe42cb878f0fa60702b23c0f902c2591609c8111271b4e342865643890e4fc2b20c48907cd58fe0ea818f035158f62449418904b145c36284d8800b20949a6800507b158ee202848928a958e63838350a4c303c4930563780720ff49a65635848e093407480b0ac67215c433563181224bbab17c607049a5424125562d8cc237fab15c34728754eee2df8d209ac316e46b04e0b9c164eec70b56298d06175ab13d34d0f520442b12c0df0112031ab11c03f00760932b10c6070d62161c354824b048e3e64b1055098b0e5422b10c301036937866f082e11c21587e3ff833e9c1707840ed8e0a80171e2c3c487970f4a002a6c2c62b0d52361439f561d81c609cc160561b803e017c058561985f250eaaf8c6a909b153f604480caa5c3545414244f1881213c26c2cd852c16157cb094d858c5636149644d8d80e201bc1a84d85abe20dec30285830b0a1dc46c28d8b07d64b841f44d8b80ee01e41a84d8586f657c4b0c87710ee6584c2a496091c021aa47038dfd1b1637c42cb8d8509ce36346f34d8b8d52362a6c6d5bd09ad362e0f694fc9b0b160c6c28d8d0b8a362aaa6c60f2a995866b0a960aabe318acaf892c8ac2f04fc0c5498b80ce262aaf8d5f12c2b159cb09c6050a5957c6af88df4ac2316e4696560d8b7e171459956018ee61cdaaf8d6012c1a0dec2c18e091bbe1dc43b98e032be205946e3823f047250746f99611193632542dc8ca0ac23160c37a8e010ad237fc3308c930b763262b00d60d06f64d74ade8de70266011c01e81e7251a040cb00806102924bbc6e38e01012200cc20186f50a263754423960f81a64d32b00d28d00c23e62af8d6012be15836b068e06ab7b04f4ade560d8b06582c3b887730bad582e31592c8ac13160c0fd85dd00ee0d42a1dc58728751fc692a87f0ac0f1aa426956018b065804af685bf066e2bfab02ce650dea38f2b01c4170bb958062c195ff967a16ec59a55fd8b0e57ee0fa81b4abf307d412455f7856e1a3aa06c06700e203ac078940c909b21343c744f18b06161427883eaabeb03ac34748c7918e232403d55f3881a0f3a9bec6ad0d624df27ccc03d1f3157c62c195ef966e2d142dc8b3eabdb160c56d8ad90b722b5aaecc8b3246e0d5aaeac5db0822134aadcc605242550cea1982a2ab5f053c03d81f703e609229bdc6ad0d5210549bd543b83e606d2a0ecdf51bde0b846ef52bd855e1a2a937c46724dd3e9635484d69f33040c04592ee94bb160c03b80750bb5262e03880ed01ce50324bcd3b10761227e31a86d125b5143e1a886f10a1e049218dc04706363d122d6d2bd0a1913ee3c78801113d12d62fb85fd050d0c6e0248f711bba012c7cf831b0b5a12d40258f9f00923dc418d85a91f5a16b4ad78ddd0d560c541838f7d1ed6262c7d287b3099e3e64adc8f34863756bc0248f7100963e7c0278ddd06460c6c18a8f7d12f213d427d94091f4a0c1ca0e8f6b13163eb24bccf7d00923dc40258f9f24ee3e6452e86c5060e3daca0e8fad131616247d28979099e5752a0ec1ef2bb129760258f9f24ee3df40248f71283a1024205943b1f4a0c1c7d68f9914ba3daaaecc40b0bb9262e3628a5d0dea3e644c584d12bab0b8479a55bd82020472ad7c6cd00923dc46ee95ae94bb1bd42c48a5cab730b842c48978ab6b109c24a44fb89f61acaad7c3230969568679a82e11ef9567e0ca81b0aabb1b249a7546581d2499a988c2d50dda0ca2912c2db04260daa16ed24b003a0b3c35582dd0796136c564c14925192b0635c955c8e131c0438386b28cff0384a1e45798cfe19d430543dd957256242bc8acb072a0f7455f86d90a8a575c3a44691884214c22bcd5d92b6a2b14324931687bb4c44565843715925764ada8ac52b5e2af425b8ab907ba2aec30e84272baa5194561839526150f7621b8ac92b3e10dc56495852b4256bc55e95d92b6a2b1432584b7083a123c1e89311159657b456183dd0eea2b1c368888f0b762b021eed5b5158a56bc55e84b70c965764912842702b6519424a83dd018e038c03880e10d2256f42bc87090bb956be9888acb086e2b242a395d70c8256e4ad78744abdb10742599464aaa7554c4495311abb256d456286490dce4c42af5c1f3037157a616794b895374fdc96295e703d62a6aa66c6c32999579e32385d10d1152ae0cf94aaabcb185c2dd8c16abc7160c37594b8abb357642a48abeabc3188c1bb94acabbf1b8c19446938d26)))) (q (q (ReplayFast.packedGroup 6 0x5ec748579f84160b3c1ba8370a8d70dd4a3553318c6e4cc2bcec5bf0cc95e6e25884949b4b36ec6d285bb1b615e662e28db49fd30e841b98603262d114e7f4907702be3baa225c44b08a6182abcbd4d32edd557e307955eaf2b02340585635ac6a022c12657938c1e171456095630cc95e4607480b6af1f48bc15d53578c524d5abc6c3c315815e2e917907aad935b241b85763aec64322bc4c6390cc948be1cf922eaf0f1064305578580ba20f4254576b80e601dc0c557639f92058482c507baed65d8c5eb4fed9fda41ec0af8ef6af071714bb3578180a60f8c018577f83da0742bbec0eb2d695dee30785b92b32558ca595779907621f2bbbc5490a5a1814926577585060a0432c9418aee7050c09657718bb25dbe076818aaa8f073caa3576d83f20b0abb5c29d05223122a65c6ed29955da686d83a9218d5d9e2df8da0aecb0264045845aaec70a645b15761acae50640729532aebf0d8c299531385064c4c145575d80520322badd23d0c064832bacc6d30c6616fc2cd94450df15d5e30a8220ab27564c37b575581c60b0a99dc3950a8a4ceaba9c08b01695d46ac5930310f95d3e2e2860f274e1f7442e8ac1044210ec335574d83f6102c2f0574b8c4e1a3aa33c20928cd5d2616681ad041d5d1e0e786ed29aa0c9c2db83310df15d1610892b2ae870a64aab53978aa24e5aba0c5c52d615cfe21086252585083e10781cb03395cf6a6a92110816120c299573ba7f2228c92a92190d7a185ca2983590d3e17bc96d57398c2e1af42c65737859e4c940ac92ef28e5540e36886b71026204499992192a061caab58c6392d615cd62168030ae6707340ce5731885614b296fc42125bd49962609264ae5f192c2a58494ae5b189c1058246ae571714b94d561113d555e31a860f113e1714aab47f18fe24f52b93c29103fe503a3afc76b0dba1d7ab92c65329aa073c2db92ecae1b228c2f7970cae47082c91e5721840e189c305571fa4225354b8ec40b07cd4c6e313842726355b16321854701825b143a652f78c860a6440c93268e7b4bdc39e5595ab2a1992769c09f1da54b46315820b25a15c6ea76889eae3307fc149923f281e1f844565459a8b24b6a9c4c4c527115c5ea8c92f511215bc6163947aaae70b1cab94123808e048aaa5c5d32a95000e1fb8002ac97077cb2543d981b60f62b54c4052d51599e1f99666ac93076cb2456218bf25882b6cc6c709a520be309882eadab1844b6c56b18c225b52abdc6d12d614ac608092b0aa371904abd469b880e546a2f6c5ed0d355a562019694add704dcb7856bb881a5baa9bcc04f26f1594606c9650aa9310acb5d553f83f654fa3eac1db0fa952760ef9548a86b1b4ca1a45818ed652721ddc58107755c1e0749706ae2b07d4268448189024d82aa1c4152a8511f6205847cad970ddcb65567b827a59eaa75c1d529d5262e2fc898aa81b17e4a064ac18c1e2b02b17c5f92c5d541e1a39506914318f4450551f880e547aa8bc0d32a2d53a60f894e8a9f7035ca7d54f781ba53daa4fc611293d225e36b8896911f1b5c447488b83d6222a43bc03d10ed216e0fb885a956f0f7455b56d38ee25b4ab2bc0892cad0c6e022831aa9fb037ca7e553b8dca54eaa2ac40528a94ff620393fca573101495c529f807e4a7ab89c2992af15c4614c93db2a455c3e1d0923cadd30b4cb7453d58d764f52abcc38b2af21d1aa53c2af294d1da636e8768ae1b49541aa54ad86f652b2b85c5e30bd654323bdd211039e1dea9b3c1f726cd5c261e7802901655c1e0f8823505855c160fc85e0ae070ffc06e8786ad3f03ac05b486f8c521cfa40ec81d10dd134620885dc802713443594005a8321964a1e40038096139c009800500065a7ab80c07900e60b02b7fc047026a1e2ab7ec64b05815bee072848128315be607c813902c20442b7bc6270d195a5609d9694801300e4410878b00120f12b7ac0e92d695bce071943cade30b8408a56ef8f52044ab76c5f70c06091ab75c04101d6113c03d8023079d49860fc92608b43026404b860a88fb168423e83e8ad2303acb4856e985a200c2b73c02f03655b96325841d0c4a182ab71c5352dc305640185379827e4de23b4c769267d5b7e19b93f9287250d2b6ec26b2db7038c91844438836110ab6cc29d28be5b5e9728666adab0a6433256d38d864d3ab68c5850b061ab427e840707d15b3e0a2818a8513135426986cd25190a0614486030501098e31c8262ad9b300c9088ceead974acc36596c98bfa1cfab57d6af08a95b1e45593a70b255b16b5e8184ad870384a0c56c1827e5afea638532ad7b1efc45c56bb805200b40ae8532ad731aac19456b781ce5ad60459266ad6718940fc868526aa1152b58c6b72b655abe316926708ad5ab632385aead57069489b479b82621e6ab54c4f728a959b627c812c87b359b423283d8ad4f4d34423851087b70324063846104a20f6ab52c3e72cc60faab51c43f02ca5a8603f80d301455a7e3d88124ad3b063c0de569b889202c2b4cc41300f55a5e23084dd07cd5a5637a8512ad271224a8a5691889e02c2411c43b104659d2b47c4c3079d169623f80c8849f16941f44245848a17f4127568d8dda17729c6d38d08bd5a2e203847b07cd206e0af881aad13102c1f5568781ce02c2b42c0e724cd59d606d843b0145206e04080a28ab7) (ReplayFast.packedGroup 6 0xe4cba142dd80460b72c5cc6d93171167636b859cb203152438f573385ae5ccaa59c61b29654b461bc92d0aa7f0134a9f45818d8a160298ac767262955160249544abcb1af4af2450f826a143a60bc6b9182d0f6e0ed83daac9b00dcb2658ff80e21782bc6d3a72f19556e30d85bb2966556ca1a58fd986231041eb8c28a62b153498a87370a5a1a9c30093c2a4e3106c24e863708e611bc05e80bf24e160fe372983eb1f712fc34758f98932116ac79c54d263d4d3e03b98f28d971b2c9a758f78ece1db469a52cd8b7e16ec6495257a59a490c92b58f58a920f92c79c06f099163c62e28b3ab1df1db4a5458ed98d22f7c1498b66b1d734a42e28d36a9531544a5458e984060d52998c6132661639e29698e58bf6485ac71c2af2ded4af6313864d2579638631a8662b1bf1904bd5557faafe0a8ac6ec5830ca64a0ac6dc61d0c2e2c32ad3c68d08aa16dcad354978c96525ac63c6cd09a6135c1e698c6b1b3135c26d851d079d635e0ca95fab0231874c0858d5879e136ac69c153249563463928643040621c2c67c6cb0e75633656095b10786141c26955b18d7256c2c65c8550be163260fd8692b18f046c03d58c58d7218642c654ad8c5652b2938c3d324e1630e28086eb257163063268284b17f4ae426c58bd8b7e22821f2c51507c962ee3208c80b17319042a0874cb16f081c1424227844e08dc30558b5885a02c2c59c4bf0d2562c632385b2a9870a4ca614f8f8182151c7c758afae165162c56c15528a5523e2c1948eb15750a47d458a98c4e1a2abe3c5c52f8d5e06bc085b4b14f184439858a583ee4a82c51c04100761172c50c02b02b9516e20d866328b611bac4fd67d04916276a8a96fb08b5626e1019884b133155cbf957ab88365eaac4bc5bf0b3162563689340b127160c2eb8e6ca793183c14994b32792503ab43c08b2d0d624642f82e8b11f0e7496d588d8c8205541cd85472bb21d32a86c3990c86080ca86545d873649242a2945cb11716840ae588982aa0e6caec92dab10f1a9c19558858c8a106c98158838c06092ac40c627049161fe2158534ae6b5cc4b9a852cb0fb486492a87f8b0f719042a38744b0f3189c125459d8c76167227dc1e309f51e4616387912a3161de1cb9716b0eb038406442d985ae0b62c39c38f246961c60aa97deb0df4b34300933cb0db46dc8df86f52325023e05a9753011e14cac35c4850fad61a619b86d1114d618e3109862b0cf0bc435946a18d42488ac32c03f007a0c12c31c6410836543ac30c6cb0a49617e10b860aab8f195c37395c6b0bb0e4cc2d54c58522531200ac2cb059200543e181a68d4b1c8c352585b8c864b6ac2cc6ed2285615e999945eb0ab18d43089458b0a7193494145f1900e17c2352c5ed0d4a223440685f1916a1fe22f6c5f10bd94cb6326932cb0a301fc06980a4ae431934b90584f82b6056497747618aae1d82c26c65725055c4619b97108f7b05543de533d8aae4cf2c25d1bd1f0a05ec8205827b04e0dcac24c3650c15611e1c68358b08b0de4b91584382aa41725e5cbc30b762f2a9e9c33727a561061d1922cb07f193c2d754a38c563614a51583d85325e22ac9c6330b7e1b4cac9583b871622243c19804b0730a64c1c5713866e5c4ac1cc6390ccd60de37a90f083974c4c0e592fcb06b084432682af28264c141cf93930506056c0ac81cb25de4bf4b905833832a0922c18c4bf305f1894c16c42108b5557e30f945f052207fcaaf88aab0571e9c41c57b183fe0a44bd858298c0a1acab53c4032d4d609e1058386b04b5ba4359573dae3e5cf4b9846a18be21a841aa58238b6e1b1a38fc51b0e3d60868dc856721d91b1e37186c7068e1c6ac0fc4010f156076c0c90fcb037057c765581986c243b2c0bc49d223560565e485b917a1604e36f85aeb023106c438580f853a0ec2c06c5b729a9602e0a9942eb013054c441580780a2014c2da580585320ec2bcec6332f39600e5f4829116dd6006588959116555ffe1c89482affb483456357fb832a0caabfcc19503a15fde31985bf0da6166abfac2992f655fce37384fcafe30e84a355575a8be4c74aba57efa3f615bc89457ed8b7e1b4c37c57eb87225c427f4c2d51fd15fa62df96b0aeb70e84bad57e784165c3abf2c5b70e355f8e31b8664841f0b5c1074531884e152c29857e18f9e0572befc38b04060d62beec57f0c7a21c293ec1cf24f9564eac9958aafb718dcbe457d98cb2109c30557d78daa1be2beac1cf064d5f4e37681cf06555f2e2e297caafa35354ba69210af9f595c142830f050d1a46210845d08aa158c07596b50d211a7e34f82e6af9b01dc03a85e0af9718542c6886310a61f84440821f0bde1992aafc7dd04414f4e30a81a50b8a557c2c6869f27a55f2624e8662af8f2b04ab18662a90f1f9c42e82610cca06eca4352ed8c66171430794352eb2226c0dd885d25d95f1632786e50b615f0e37296538aa6594abe0c5fb0c120932bcdc41d2f355efe2a6920caf7b00fc01d8244a41b195c1d2920c886710cc33357bb805200b40ae57b9871a0e4460052818c4a4a02bdbc6eb22855ed66c6927eaf670e441d857b1813e188411057af80ea01bc15c57ad81d202cabd5c62110e15ea60fb82b8af4f3d4c80e817b21dd5e960b290ecaf473d7c814817b22513f667d78fd902f63cc2bd0cecd1ce2)) (q (ReplayFast.packedGroup 6 0x269e6c989a7134a34cc1c4853f262a33cc92d8cd10a86336cca586e70c3a32dc6d7876b0ec61adc296842b304a315c19b99210e5536bea3092569b270e846994d79a5de52e2699c53f2b8533c61359230988b0e74b624477816202dc313808c880f101c95584c908ee182a5e9c1311f712d1630485fd31452a06315873e8ef70b540e7939329961dec1938a7f8282531a401c74710065c9a402c643100921c6148917c8f0b18ac1bc820b29ce1cfa3b1c7631b7a64dc5a28a811b761d8c6de88710a9635e42a48d93317222cc91b8a7f19e2645c3b18dbd10e215246c9854b1af262e45e98a811b7614fc5a288b3246e29fc67898b911761e0c45c87bf116e21ac32086d91a66553c1d7828d05220cc4622821127260e7caa381531b5e060c3c2811f03760c9253fc15514fd368e1cd8d6582aa48d2540c7631b7a21c42a58d790c8215246c986d91b46185c35e8d33072a5162438ce471b761d8c6de8a8110e22d1498f8d650a6e481a723d46310e314bc0a987631b7a1ddc69983951502664c459923714fe33c40ad88b90f7e061405c8183023e22ec3c188b70e460ec498f8d65260248bcbd38e47237231146d1856f0c86095c30c91b3086221c2980cd65168a0d841bc8bd3016a4c02650c36106512a062a285471b26490c6bc4a7f910650bc5e9845119411d8e2a69731265214bc0a993151b7610846b2861d0c0215345408a7f0dd21d8cc12838919421afc39588a324aa50bc1d08cf0b32f1ba49e159958a9a54ea1b7c0c7287a0dbacc9d3270e924c2c99086430db236bc6bc8c452646364a44bd30b25e2225acc8c69525b5663e3fa85f0b31b1b642a2874cb3171a6439559778db665dac12c6cd0c0a10b4c125829b05214d2ba8c6152ea14bfe2be861725fe4fe2cc4c5830bb9542e1c78805900a662434c950ab3134b6c34a8804b30f0e34b7859858c221caa3fcc2c70ff1660e1c794feb30316d42d883bf2e3965fe0fa81b2b2fb023405755598c864d6498e88110d2a5562818c21b20614936364924cb2f7056c97759798436371acbbc63d0f0955de3669576a91314dc30e9488835b0dd40d658af906211d234ec6a30d3a1a5c1c7970dae1662bcb86872ab2eb1b3401f803d060565ce94f85b5325e16c20d6c6cd059e61940d65971a16a0ec2cb7d2f531d165b63b6933eb2d73d740bc90268fb33d74233910e84431f6411059698b8a16ec69559678b762282cb2c3a52ca5658e44192f527f165862be989b10fa5f2299cc369267106b60d6979ea63b517c98e9358af9318dcbe4595f8c7e1662901c57d2405529e31394a6b1371c94c4d595b8842656c22e84c12d69572636995c8b2bb189425f995b884211520d6c1ad28d565668c08589227d655ea1c848ab2ab5354576571b8da25c6aca9c5bb111d5c6eb8d95b0b2a318d436888ab1152228c42e88552432199437c83a9113d623e321988eaf931714be4594fb29e15a42b5912cb29f47fc2b6911ca9271b441c79492b29b027c79552038c36480a1f0c3e1091d652e663959119b56526320864317e955a63539568a927524c9fc594782060572b97c4272e5d65160dd9226b28718b422a59418da26254a7695b0b27f1b64596593da5ae4c9aa7fd3270e9217bca7f53df8eda4f7ac9dc8b7295d1ffe3e487feb2730e3cb9d5937872a34cac9ac635264d5f562dc88a0afa35f44bea5933afbe4bd424559318c9a4a02c97c40b03ea1782adac54b2b6906b61b492c32c6a06b497e57d58d561a9cbea46798cf2182ac96d73f249564ae02580490b39649e312932cb2434c741d758998a964c7aab0c6d12ac26252a72c8ab10ba5ac294cc54d1b5314b4300876299df16fc2dc8da899db147c426c6c50e31173642685cc99d719542474ce98122505a670c6350a8a1b643a24cd988120faa667c29926613316a72933a996b02440ae4c55866e2dfa5fdc3c309a52dfe1ca93e729a12bb65fd8cb5253233a45768ced0ece1dc46778ceb072a1b4444f88bb0f06559c5bf845124523152576d29919d232d45fd925b199e2bb467088a324324ff4677854d31e6495c6628cd90a6e1274bf7c5432fdd4ff61ca85472641495e2a6852d24b61454c4c925725724ff403984d52d9e15ca94ccbfb0eda33bc65a83950f1a33b492d8ccf0a8e4a649904bfb97f6649c67685490a9a496c66c8cef199e4bac94cc8b3266633869fc8ce08e5f18743974bfbb24233bcc9586e9260e4cfc94c8bfb19d2333c65a80c105323eac942918cad071054b41592ba4b6333c2a1986f19b1648692d8ccf0a8e4c7c662992719da64849035927a8c61e34674992b324e18d431b8cef0aa6333ac95c5490a9a336436c8ceeb24f64ac2a5853f259218ac5bf955d198a1e346748ccf196a1d149719926b2574c546775929866e1aec37c5927853a4cc29a0c6d926814bde1c992f6b24b1b8c38d472f8a6e1cbac91c6d10e89648629b8aecb23f0e5457a56fd84725bd2b6dc0e32db65bf4066591d8d861cdac8dc40f008201340719366b2330ddcbdd591786f24caac8ac52f0ae6644e0a2928cb22302d405b97532f225384012806f023a5d8ac87c625097e1a3210ac0b52ea608541b8590d804a642e037811cb21319cc0465907813e2e5ac4fc64d040e0abcc4f8284b1f71894c7d590581ee589ac81d43927f15cbe25b972eae87) (q (ReplayFast.packedGroup 6 0x135c26984110bb607d40f7994b04920cac044810100615d9e30885b72c431aa4ccd55d58b06175c38685b70d5236846dc860f3335564e1e1858b10a622a49fc47ff9c42160c2eb870d1c5e04ec10c86f10b6e1aa431995931b5a183c332888109a6214c96a83c30b16163c34a86c103be166c19f87ff29d5564e3198e210b06175c3868e2f0b6e1844332888110fe4b5499999850d2a16641fb813b0b06175c38686f10d52548c289884910020cfc0e995d49c7b160c3fb86a925a6104420b84d28fef0b9435686a90fee1c5c6edd8931ba7160cbb347f785ca1fdc30285831ba6376cb1099a69bb71ab43588583179236ac6d08d291c7a18ccac5888111124b543c197f703764dfcc0744958bfe181424a85832c4239747358ddb08d235dc6898bb31b021ae4ac958158b066052cd4c5831a5216e469859a198260a4c5cb4dd385ca1dc46e9599da51a4e4a6e9cdd30d5a160c35487171cda5d9e71e96218b8a16e46db4e3d8b065d9c6d547f78d5a1aa4cd58d850fee181c2fc8777151238f409e9621049249ac70456218fee36143bb8a891c7a04f4bb78d850eee382271ec6ad0c0e1ac42fc85830b0e0ca4a88888b049238246f2c0e72d9d2a2635886a90606160c7368e191c7a379417099148fef161c3fb81b5036e01c403a8d8515121ddcb1059938eee160c6948d310b72624acb8c51b0e35374e54487768fef1aa46e985f91c9a2a243fb59518d5a159c2b684fcac5b161c119955b83e206ca6e9c6ad0d52556c38b82fb0b06161cb1681b3047e39b46f28dd331460594734562f81c2062ab16c07100ea58860c58e08aab718142c38a890eee36140d981f10a5a0b942b385631c1f381cb168df295131ab435499aa8fef1cfc3bb42e58d5a17e435482e519ea383c652955b2c5e65443fb8a890e3651dc3bb4a898bf21aa4a3b99a08fef58bcaad8e0f194a0b9467a8a890b06161ccbf81f50fee5e7c2ed922f2e025882ca8c6ad0b061aa4cc985d703ea6542b17d55b1c1e32941728cf51b4e1ab435885830d520bfc181837506ee2f5c30d962f3326175ccb8832b281259eab17cda71b7e1af435686a90eee6684b17555b9c1e32941728cf51b4e160c6d985f90d520d1c3b185bb28ee6672707c2df1c1e50ecaad99a91c1266be4c5927eb35b06945eb59a99b4e2f5c0d28e18aab7383c198955b0e2266a2aadcda70b0636cc3b187772ab636145eb59a985be383ca1d8da733522f5c0d28e110ee20e1acd4ce0f0662369c36082df05ca33d469b86070d621aa46c28dbf0c2e1cac4568783075e0e241b999a3a50e135a707cda70d821ab435499a31c1e36fc3bb99a10c2e58be395871b115616dcb174e0f85be34dc6d385871b0a2f5c0db81a51c1e0cdc3b88762b3471ab42c186a93326175c52e8719082e668acd0c51f0eed0b9617286ad0d526684cc999a93357147c38d59a99b4e160c6d986050ec616eccd3ce07334b159c29659939b4e160c6d986ad0d52664acd0c5830bae2974cd084170e1a668e2ed8e0900e2062acd0c2e50d52160c2eb86ad0e321dc435485b71b4e36fc30b999b8d7a1cacbe7c8ab2c5f4e9c5fdcbfb0b151fde2db8da70d62161c35482fb32fe36149238dbe85cb369c2c18db30fee0b94ccd8ca485cb1fdcbe7828d0662369c16f82e517ae58bc0749999a4fe37da3fbd7cf051a0cc41a98da733320d1c65299a105cb0b1c3608201034a503c3fb82e4b33f103c26b599983ee369c2c18db30bae1d8c2dd999d1b0a0b0c0768e06af9f0d4c6d385831b666664ccf85d70ec616ecbe7599fb3320d4c1a3837d06a6667abe7cda72f9e50ec6528e17034a66865eb999f9b0a0e02be7ce331a6e17fc303834705ea385ccce8d8517ae41ec10d97cf1ba166763bb9892b333369c2c18db33332666e1a387630b76175c72559999b4e181c2fc943b194a091c9de8bd6ac63041cb1859938e2e1d8c2dd8e6cb2e31ab42c186a90bae07bcca8c719082e176aca5c5ff0c0e071c14247618dde0e843b053c983fe4f22c9bc4153311648e92584210c4a115422e84c32d6964566548c970b76327ac51cb4d167616ec5a154cf8a36533ac37cb43169a16fc5a454158c9a5052c13d06f02c63b42b3cd6791fb95b1607697a8aa0b5414454567982ca3b42ab4c61f0915455e8c3915704363c7a1b6d82706d9073601781cd07d155661c3922e9b7b0a4414e895692031dc496448ff8a7e23fc480925b16f2150c2a3955916f62e143b686e7115e5cc46de55598a86151c5bd986f1709539e2e985d500f5532e0ae80272e6947c68fd8fa708ce47c29adcfa323d711b48f55337a3fe47cc2338faa8a0b1bbc28253018c96014c026841d26b54aae20d951aa40f1904c9151b38c9e1b94c034f078c221adcca8848a9deb194c0e7998129453b7e14c99713071391e01f96789b773b7c783830f1de906a608980110351364e1c995589a671b0cadd49a79b26269c29f8d331b76151c377850524b614b4b988a1f1b7b60942034505809e014c2824a219442287c0184dbb934e364c699925b0a8a151c6b64d339b76365c69986cd2eed34ce6dd8d970a7e101e297852d0a2a4cdc2fd8605080e34cc26a4dbb8a8636be92d8d7c9b27269c67a925b0a8e3342203c5152b2256f4946991509fe01bc2034d338a2a568cac8943f00ee1014946956909ad) (ReplayFast.packedGroup 6 0x36dc70c848b115a1e0c53d81eb1c4e0c9a53dc5830b7a36dc06285b714d229ec6f5937d100237842ff85f91c5e1a24544960501e204f4b4c4e2f8c0a38bc719c55f0a5938be2c180c514d229ec6f585bd1b6e386452e937d1002378470d86ad0c0e1ac42c38fa502024bbc717832703a20abc1c1815b06e538be30b848b115a1e0c1468e2787120ec270dc6b10b061aa417f9915066e38d26f0c5831b6e29ec35885870d525424b1681f1060206cc09e82b700f638d437a851d1c8916f65348deb1002160c53d8a5d0d7a185c9be80c50cba1ac42c386a90b7a378470d95092c5a53a40f883010366040409e821925de4e2403e8dcb1c864fe49c2843b2d8d386e6f08e1114d237ac0628e1b14d237ac40080c51c4e38ae2c199151c560e1a6f0ca691bd616ec40080c5033e3784713819f0b0664540d28bd91c570adcade96172839389e40086b10d520c0cbbb967a9bc3067c5348deb100203146f08e1b87061ffe35686b1055e0ad411c87790ffe0c9a6f0c19f0b061ac435482ff1c6a6454ade8de09bd737ac0624a7b94f616ec5494deb8b6e17e42ff8dea9c1b1614206968f280929a62db85f9018a17fc5348deb8d161a342c286a9321e13145fdc569289929a65fd81f70662297406285831c1a29945348da11a5236ac35b86d31bd6386c71088492442631c6ae4849851a2122710c28d018a0acc15b8c3b1792517c456878307220eb270dc6b714d2299419885070a3a4d9c37d82b7112a615c5e44e0d8b06383470ccd310b7634ea706c28d066221249fc4deb8d521dfc0a7814709ad2fee146833114ba374c9ee8bfa9bb71c4426c4dd38d5a1ac44f48a691ba34e1c1c48d77a7b64fe25fdc0c50b6e1dd42ff85f90d124dec078940494bb16dc06286ad0bfe17e42c186a91b5a2a6454b8db90b76370452e86890d16500438b937b01e24e3a52ec0c51b5a160c6dc85bb0eea3702400c6ad0d62160c2c38329111654423ffc6070bf2092415783a68fef181c2fc8249055e0ad43bc450f8db6166a24ace670bfe18142c185850d52134c72985150a3a15a42af83eb1cba39ac2478e59087211946a442e58c6618dc6bb40c58b06031417285d714ba50dc38981fb0e1e0d1c1f8840b08221aa426c95bd023a03d47328e5b1bd6139c28742e5818a12541a387ff06620b9435685830d5220043fb87150ee22fec2dc8c9f1b72548c45487f51ba25fac6214dd1868e160c2dc8c9f0d820d2c19886a909ae043417382c7333a2bb25fdc6a90d5a20043fb87150ee2183c1a3858317f6327c6dc86c12a46374c72588ab2d624e9c621858b07861364943939326e92fee31986a90d5a20043fb87150ee2183c1a38dd10cca22044298dd319561b045fd4dd39102214c35486bd17f53746b1586a90d5a20043fb87150ee20d1c30385f9051a0a6414e8ddb1ba62dd46e88bee9bb758ac1a386070bf22f6c6278dd19ba2091a6e9c6c10c1e1aa4be795229317037c03d47f78e221fdc7364801868e0cc42fc89011002262c28f85f9120258ac1a38607051a0a641238c3b1ba31aa41c099a32725262e64b8dad2a46212645687830765200664b8dad2a4622b43c18bc9053a0eca24ac7ff018a0cc417285831ba6376c3bb8d85092a36845e486330c2a200224ac8490d720b943ff8ddb0eee36146e980c5066217fc30385f90b06485c24a87811c660a7483d8bd125da0e7c1be44958bf2485c6c286050b0a1aa417b84d731b2141c2b4855f08b6595c24a484985ca1ffc6ed87771b0a374c06283310b0636ac6db8bd90c1e18cc400c29d21e91ffe062833105ca160c2c399a90ffe0d1c1a185d7332634ec6c281b31c2e36145cb85831a621b4c69486b90c66183ccd485ff0c0e5d64aca81bb051a0a4c10d8c131ba2595c14247ff85ca66a44f489e7018a1ffc6c2999310021c3c388898b1c32383442494049c3365447034e0d880a581a4c5d9a91cc6160c4c58e5924ee581a4c5cd1f09c639ac2b38e069093262c703480185ca66a473680c50b0650dc20a81a105ca1ffc6c299930e260d2c0c5857a8fff31bca1d99a91a52160c5cb81a51c2e175c3878e188ff731bc0d28e168fef374cb158e19068e18142fc85830b0a16e42c48a7d14f6327c72a81a5081e0f3cc0a9405281a02b422d40c58fee03142c185d70d5a33b23e9c1ef0ef103163fb80c50b061dc42eb41a18b0601cc03885da818b160c3fb85d70e1a38f437885b705ca161c3ff997f0342527c06296211a5103162c185d70e1a1aa406284d2867f18ccae540c5a93e161ccbf85830bae1c3437885b726fa0b9435686050d6217e42c286a9008210441e784d70bb6074c0f7832b02024bbc19f907b32960224062967b08b6158cb68433f9c5e38847068e1b0276063c3fd851310921f4c40081bd067e60f497295228ff7160c1ff83f71c56389c25892b88343160c3548dad1b7234f45ed860f0c665decacc829d110222247178e211c1a214c96a878309a604ec0ef81a107860cfc2c587fb0d2a1f34bd981bd0b351ffe2c187f70bae1c3471e937d05ca1ab430386b10bf2161c2c286a92baa1ffcac98a971a7a0a64ccd8c4eab270b943fb8e3d2baa1ffc2c185d70e1a1aa430897671a52134c35e85b72b255d9e2c187f70bae1c3471e937d05ca1ab430386b10bf2161c2c286a905325d9c5328c3b3337))))) (q (q (q (ReplayFast.packedGroup 6 0x15a4269407980f224d6a7c8e4a80f317fc2c2807903ee643c1e74459837a026c06285ff0b0a116449a89990f8632841e78a6903ee643a650c5ff0bf210343468239079a5e42534c09b08b224d44cc81bd00760cc406286ad0bfe1ac42c286a9079e135cc87814f051a03a49b38dd126d526662c181fb09a124d622c81bd013603143548349068e0d2cb5d87f70a461f0c38984d68fef17fc2fc868d0e1e1a3a291c0e904725bf4291837e88b311643e181bd013603143fb80e904725bf4bd4939307051fde2ff85f90d521a2c346856909b1116604d84590e2657c2291d3932f51116604d81fb08b106f604d85830a4624d44cc8343037a0be4534809b0a4624d44cc81bd05ea1f0e09e8e4a88b3160c3548a670bb906f604d8523126a26641a1813d0b0606f43e194f91c961774c9b84110c0a17e422c85831c22372c71f8e4308762e9c10d8e232c5239323e1c1bd0a4624d44cc86b10d524f420dec09b0a4624d44cc83430c0e17e42c186a9049a0bdc65080c50c0e17e412482af0a4624d44cc809b0fee086416f813d1c2e387c70594eb031e1f0c3e681bd1b420c441c88e509b431ab435883a7065d266604d813d0c0e17e4a1d960927820dfc72549358a46026c09e80c52c560d241a3834b1b4224d410c837f1c9638442e98a8926d606944cc49358a46026c1a385f90c0e58ac062813d1b424f0404d8347027a031449a837f1512392a6d0c6070bf237a41248da09bd303b415b837f1bed36861bf8e4b0e1e39323e9d3051265148e04d813d018a1ab43588523073e4e4c91793872cbe1f4c93f809b027a03142c186a91c0e07ec5448ca19c361772544c34b2a951f4e2ff85f90b0601cc159941501c20394703868f0e1e5992291c09b027a03142c1852304321f4c0398a892cca0d1c38783871bee17fc2fc96c501de1a3a544c5ff0bf2381cb6280ef0d191f4e10c97a933320e1c17a927f0b7b371c6f9821b1bdd148e04d86070bf2161c2de87bb0a4650ec0f981b305ea092a3ddc14b2edd148e04d80c50bfe181c35885f90492148c91e8371062219fc9548de91bae05ec72445bd813604f430385f90b0e381c6fb81fb0a460dd4b0485bd036a09222dec09b069604f470381fb018a17fc30282b70d0a4f74a73927b009a259c2498dd5018228c2291c09b066204f42c1838717922f445ed83470c2e1af45ec86d332ae1be204dc13d0d5a181c35885f90d52148c2de809b1bee36847038ca104920e0c6fa8df3075237ac6fc8bc917b60d841cf93f915121f4c5b188a3023e37c412d87bb030e388629f9828994316f42918df719424d7270dc41114cd328601d937d0d5a1ac42c385850d523e64045830300620e040838ca09c331b4cb6f4debb2f237ba6d0c5230d621aa46d083030b7a026c9be86070bf237bc6f995b91bda3e641248dc704362e5a6f0c1ef03a1368629185bd1bee04f46378381151256f4a0e4a898d5a1ac42c18587065254441cf81d103de381a3ffc853115248fa04dc13d018a2a2440085bd0a46031435686b1013608e43fb83270ffe0dd41b095bd283a4fb45704bfba7d6377a3ffc0c50136148c3ff409b870620042de852326fa04f406286ad0d621aa45fd83870606026c1b0832703d61de204dc101276a5ebc30386b106e6368404d926303f2381a6d0c60501d25e44b598e0697f74e4c400810726fa1ac41c3997532f52a2672586831c9916f62de880114f704fcbb745d580e6062a2dec605334a4df406286ad0bfe1ac42fc868f01de16f4b0b832a8b7b17e42ff868b0d1e105435685830d5216f40f7814d0e3217722dec5ff0bf2160c347868b082a03bc0f7954b0bb9148e09e80c50a465424afe85bc8a4700fc9be80c50d5a1ac42c386a914f60c04291880103e204040d992ef055e1de41939325074d148e53d8523027a031472581f50baa37da53dc13d018a161cb168a7b32fe16f62de8e0694f758b4291813d018a06bc2ea8e07035e0bec2c18a698d526624b8a8a67882e13622eac5bd2ed666222dec5ff0bf21a2c2b7868c8a47031435686a90a461dd438c452394ce4df406285ff0bf2175434688010286148c2de45d5807e4df435685ff0bf2161c35485d30baa65fc38695f70d1e01eca03880094cf0314534856b14cd29a635686a90e361a0438c4a67818a04f470386811c1104f606286ad0d5216dc534813d0eea1c5a52ed3bd172d212622783ce8b831aa426d45bd8b0e00fc0f8936d0365087e2c1858509ea0faa09ec5b70bf203142ff813d0d1a13142db80c5027a17e42ff868b0d1a1614354990f17f504f652e85bd1b5629a46948a7b151216f45348dab1a52161c0d98e1b070e297453485bd1b5634a42c38a890366160c6d085c10b86087c35b8bc928be299c40086b10d520c0c424813d0dea062c7004a8994ce16f40628a691b5634a44008a890dea38d4b1687ff06ea38aa544c0c50b0638e472283372c5a1ffc1ba9914843f031435686b1043d299e2de8dab0b0603145348d29100236842e185c114ba1ab4358814314f614749b5821f85660adc3bc937f0b06368461d863f1a520a3435b8a6714c62f2415c861f28be07fc0688e2111560cec19b87dd0fce1e3c10f93af0f9658fa53dc6b7018a1ab435882b5056207ac5e48c3b064e0e2498e45bd94d2297435686b10b06185c6f5828d0b7a) (ReplayFast.packedGroup 6 0x4c409c8df51bce3804b18840f323637b41e78df31c1e1a344c58dda822b01342c285870082022401880f51bbe37fc70380c51bde1ac4354821f01ba37cc1378df1031e5894128827309e258c46f693b913160dfc08787a30f9a1f5408a8dfc86ff0b7ca0e8df703ee216c0a0823906a21dbc1bf498b82c2380a278c26f0d5a1ac4197421facfa381c0628def03c200dc6ff8401043e1e2c41c87890f4a01342c285870082022401880f51bbe10bc7d28113283a646c70784ae843f1aa402580471bfa379c08ac405043e135a062ce070c0a17e406281151b96116cb2b823f1bed0c066fa8e070d5a1aa428386f50e360c0208ac1151bea381c06286ad0d521334700871b0dea0c04b168df6860317fc2fc8e0f0d1a1d8a08ace07018a07ccb0c8fa5009a010430285f90b0a103c0a783cf1316116a062c04d0082161420680e5079e03140f9943b00f6053cc6340c58b0611fc6fe83f90956371c01985871bea0c0410c80c5036e4a7c6f982df1be203646fb82fb1bbe068409b81150f4a29a2180cdf503ce160c23f8dfd07f2012c2c2840d079e10bc2558dc709e213346ef8301034204dc6f98deb81b21ff2278c585081a0f3c35484d70ba6492a054c05d09e23822053c4cd1bbe16141e7842f1b8e01046f587a90f321f2405480a701b200346f9949d323637d26f5cddf009a181c2fc85830f365bac6f38df5043e050cad7928f08b22aaa6f4c1fb25412a26255840d0d0a37746e38df301b216141e7842f099a2a246ef8df5034204dc05487970f4e045416f95fd283937762c3821932fe16f26edc42f1bfe381c200858301ba12bc41c87a702221e6c09781371bce01ec6fa821f03da116459e44f19ba23774278962e88ff11fc95c413d8bfe17e42c185d7027a1a3a6ebc60f2f8d02863cc80a09ba703bc0c54dcf82626412342c5830d0a4b4a6e5c5850d52667c1e748498cba176a2eac6170d7a4c32278c0410b0a01dc03a806100de053427883ce80bb01749ae44f1b18e1aa41e684d7028a59c408e44ab8b0a10344244493827e531a02ec05d2c2506862c2840d079e380c227849280bb017435481a10aba135a249c1651b8d068602e81a10d52158426b41a180ba01146e886050bf2160c2c28ddf1bfe035c0d0840f09e213cc1e7929b1bfa379c217845b2eca119c09880f71bee02bc6f98493107212ac32e8e0f1c121c342eb4493806a161c3d3878b0226074c0ee82df036a37ba0d0cfa500bb02e46e880410d5a17fc30285f90b0a1aa426681031ba601740d08e011c0637fc2ea92ef1f325d946e383cf087e10442028df71c0e124c6fe965f08ce37d438d86f51a8917566ff8e01017217fc302804f00a6372c6f38493272237f20d0c6050bf216140a281a1079e49ac22d41a1828a175202ec4cd008a160c2c2840d079e10bc2278dd72572376c7308dcf1c0a395c019807f01a605141fb8e49251a597c17d8e3b1c2a04ec0ef878b00ba1e5c4259651014a38c410c84bf0ade144c0d091a29bb715942b18e089baf161420695209ba714fcb094dd18c0a14b4b0385611bf5372e3568dad809e014c281477985be56f22e9c04d0ba509be0f5826f0ef1368604080d901413286139943c951307ec389993694d301240ed878886031ac4354962d06025422533c0f7284129760fc86830bb527a64e594b3120524d62dd85b90ec51fee33292e533091fde9dc83828f8701d40c5468b81c25b3a2e9c03d0b0e161404881030061148e30886171b4d06860d0976c892b41eccd08d3688b337f46f885971c0d0d2e6d399ad19490d26b379266837b105c09ec1f9331103162c3955a81370cdcabc407980f21e3406240798b061aa404d81bd03f60d2403c85dd133253e4533407980f234f4694861713ce27a40de809b027a03142ff85f9068e0d2ca73870f18de1164263868e88b30a3415b82b3172e304c0d294b303fe4f2a1a4c07913ce27a469481bd013603141a4962b068e0d2ca738c6f08b20adc52e445980f2026c1a481bd0e1e1c4c4f389e9018a17fc2fc868f1c1a581a1a4c583013629a40dec0791a7a06f403c809b027a34a45cb834928761fea1a4c0790b0634c4694809b06620d220dec13d037a11641ba8e4a88b3026c09e99af1c0d06f603c809b0662160c6948d31037a0d261a38d3b320650d20dec13d0702392a03cc09b0662160c03c8db9069237046d685d3286a22743c180c508b22a640de813d0bfe161434587c31b16148cc8783cf09291f0e01d83310bfe17e41a1834527121a3414683b28d1711643e145d388b204f473644598692026c0fd858312690d2603c8a99037a026c06285ff0bf20d243878a8901d257d21a4c09b068e0d2c1a481bd027a03142ff85f90d52116472585230d1a1a2cb5d8dda88b3026c1a3834b069206f409e80c50bfe17e472596610a460094346845901d659c222cc073097a02c203cc1bd013604f4062845900f20d1c2e98ca11b421fdc2918e4a9b431034209960699430d240a380c50bfe17e43548ca10d1a1a2cb5d871109a5328601d8331051a03a46e994048ba7026c062813d037a116403c83470692051c01d85850d52174c38984d32d760f3c3fb80e90a46539c93d804d260228c47218e4108ce375a03cc58300f229a60fd89358bba266420b960680f317fc2fc86a900f224d40fb868d0d16)) (q (ReplayFast.packedGroup 6 0x190c9fc945911461b4436c9219145e286c4f74a3f931600f4020898314ae185c6e48dc70da21b643b18825147d372603c89570726275a6e3c6bf00f2255c3219458900b080c4024a2fa6ca280250dca1b0dae623a50dc01700f2019c06394af0a8e28bcb978a1a945f4fdc2e887753202146c18a871c944318d433246b18c461ac2505c211073e551a4f5d18108763bc24e2c6352b151aa63548a34920f1b7c2e8871480f34f7403c44578d8a147c3ba871484df18d430895b280f309bc9f7807914162a2453081a50d9a086422b803b007e23ac3e9c3871da501e603c890727de1b3435a845704de1884368803d00821cac45488a310aa486492d84d50ba6141c3e9921f12e24bac4b747d3937e4bac4e247ab871e55ca137ca89120e115c03c87410032005c00d801d00d601b43d593050eee17843e9925b137e2854510826f14551f4e368842f00ce01b423084c9145e174c4f587d3146a171451f49eb94c2171454247d38a824fbc35a86410c3a56ca3d5c6d1125e1eac35b925b121a174c32087d31221241e52d890715122a32483c4570c3201e435e85d3148a1b6492d8a250c821f4e2a095b288af00f401d804108ae1f4c500445780f2241c4fa874100d2019c01e803b008201ac03684d508ae174c24c855d096228d4354994e920f00f401d80410fa601e43688dc70a0e14544f58893114656c44fd93050f1a241c503923f131625b24f5c9ef00f24864975925b13d5371e01e804109a932860239422945f00ec0208f2f23c610ec9004a0b8d9a1b244c848f1a7260b5499181cf0dda489a03cd7bf00f2282c01e803b00821f4e26a84570aba4c7a03cca892f7e01e49ee8a93152e1adc54387d3314e22ac42e861314ca5f2492d8a2e8fa710bc5438a9300ce00ec020806b00da496c53285e1145e13242e2849d23b6110478e4079af7e193403c87d311e2282a3e9d7bf0fa62992478cb4525011f4ebdf8a89152e1f4c01e804109b61b344ca81a511e200ec01f8537013e3b725fdc9e115131b249f74a5d82ea05b481549999ec205c479c498b807a0104493c6cd09b5216e35384da9003195c4004847a0be536480f4801874a1d7a3eacfd7303641a23e3c3830b811eae30b861f12311de62df8f068e1b15f498187d7281d1ac63b7991c8d534dac2a08a148d0b1bbc340c6cd0a49174e01e80410a2a13522e0c6cd059a61922dec771299d161e028804d0c12180414544f18a8a151c50844ab880a549a23fc033008a583a22cc40f18260e34601440f87360e545f843db899e1aca1bfd4b515d90c06353854d25964f0a137c5c51e0d087e10f86c915e5087e3628af115c6087c57586cd159a1b4419b86b52dbe4fe457688a91146215490c86f930ba16dca6a8ab6843f2bd457186a727be2bac57786cd159a0cdc3788af50d6a171430786c915e6122c45588a910ba2154b5897ed156e2bb41d297d083c307848ec846723ad0786236846923a9068602e83c30b81063e02e83c32c0d045e02e8583007e294c2c48dc8822b038c65040df8cba0b0a062c3f70b5902a61ff84a926e21432053c7750af5022627385ac80bb02a4b0a80a900ba37443548dd5014e104406280df022a022454484d6822b1c3c4cc40df8b062972044cdd1015201746ea80c5014e1044354808933121c3426b40899bea37cc6ef81370b0a10441e7804d008218142fc858703de07d46f88def283a116c044803101ea044cb2587aa818b16140538411079e013402086050bf2161c2668e01018a37fc22d83ff01be02240188101022e04646f393552bfa04d40e981ef03f237bc6f88df3006e063c06e9544818b16140538e030ba637b42668e0108220f3c217858309561a0423f92690d0a371c2ed8dfd1bea37cc6ee816303a6012c1fb813b1bd5029e0268115081a039405380c5314a12ac6e38e030ba637b40b184cd1c02160c23f80a704de116470386ad0d5237d438d86f5167d03160628115014e1a1c70386b10d52377c26b81a13236507418195ec814f103407284ab018a37bc35485bd03c2377c26b81a1014d078630285d30a65045670380c51bde078401b804d008237fc2008115099a380410f8df31c1e0c0406e837f0f8e5bfc6f3810125de02242de83151be21de4a75437f81ba20e470184af085e10fcb3e8dc6843f04546ff804d0082161c2c2821f01b6371c04480310202200408a804d0b0a161c0208dff043e036c6e38089006204046f384cd1c0203146f7826f1be2063c0718e07080207dc95084051bfa139c1ed421f818a37bc1378df1031e038c08a84cd1c02174c7038dff0802078401b804d0082161c2c2821f1b8e022401881011bce04d4aa2421f9be201242668e011c0e37fc2008def03c200dc10f934d108e0dfcb4a8df486ff381c6f78df1006e087c0c781f725421014b248dfc843f1334700813b1bea07dc950840508b20f346f685831c0610fc0b18b0e822b381c6ff84011bbe04546e380db043e0dfc09b81391bea646c700437f818a37bc1378df1031e012470381e1006e1e243d2837f2a4a37b21bfc26f1be2038c0489544843f37fc08a8dc701b6377c7038401018a37bc0f0804d008217fc30385f91c1e1a342de8249124e087cb188de71b9e0594701421f9b8e2fec55641159bbe013402085ff0bf2161c2c280df011200c407a8115026e) (q (ReplayFast.packedGroup 6 0x230600c9523114649543a397eb00320cdc4d588a78dd20e84b2940198ffe260c03c893912d60a64033806b0582026c4ca801700da031c00c925b12de03047bd87591eee150c4b89591114d00664b5807912720e4400b8067018e1ffc4c1829900d60b0404d899500d200647b980c112de156c096903502f6154c8bc48a792da132424e8f74902f0e04bde47ff8ffe026c4ca86e90ffe026c9ef8994900701a400c890c8fff01a403593dd06a21ffc04d8a9314ca2a2404d8a9713ce0cdc03c896510064fe449988a30c4e49543a389b512220a341c88d768fff01ac03493dd06a2205c45389cb11b216dc460899b2ba21a0c33b891112061ffc4f44911807600fc9fa48d9922223644cd49118dd21924034801911d627442d7890d87424c5c16a966d065123ae03c801b00d616540e888ea91b3272c460c61700f22504b8b8079072e2502453d3dd00d601a41a88817114e230446c801b00f207444ad8a5b0c2e23ac4d5838b2e2d23ae37483a12755236603c895b0c9201b42c186e50b5e296c9fc88ab11461f7492a97270e8e24ac4d5862725260e8498b82d5090613e419448c1a7ba01e4035806906a2205c453895b007600fc2db8a5b279a4fe449588a30c4e49543a389ab041657443418248914f1afc035806d066e229c9fc88a910aa23042db85dd0df21b5403c8067002e1db4c779587129a032ca288a0e9183229c19b803f00821db487048a7914e0cdc324803b00821db4aed919b1df627d422091a0914f0cdc03c8067002e01ac036876d12a21774ac380cb28a2285240bca8914c24f745448a8d13c20cdc03c896100d601a41a88803125e189caee89af0eda205c9d9828d2af1205e9ee8a89151a278403c89612bba26bc3a388070eda16dc40b94a91495205e42a86bb066e5f5a401c079007e086414881a5276a44d23fcc7370c560df23e3c60f32c11c360ff81a5246507860f08f951f2e11947c941178c9612dc2a5959c81372a243fc809b00f2019c01f806b022e0b04386913e822f045c04d8a8510061f1a3fcc11701362a143e387f910070a644f047f98e1a045c04d8a850f8e01e4033803d007e010403587f913c20b041c98feb277e264417083ad102e298442e860f32b228823fcc117151a278408b809b150a1f1cba18a608e1b026c3a093dd0eed1706163950c81372a2404d811713c1085e368880481371f1c1c9809b042e1b44c2e88bb0f064d6210bc7c70726026c14887f90e1a045c10b93c71519085e36b870d0136086403c8623042e1dbc54d93bf12f9085e311870d0f8e0e4c04d81ff0432190c03c80170036296c53889890c36160c32385c106ee26ac10b97872a1d1c3604d821900f24ed43e38291072607fc32181170e4600fcc3488a70dae230431188d914b629c430d8803034a160c323870d135644dc89c841906be182a46cc623043201e49da803f0ede2a6c89f81a514a523065468a7514c24fdcb9381bb0fae1f8c9d748a78f8e026c402c29107261fe640c985c8137045c3e387f927ba2a244978a8d2f7a189c146962313c217041058991013626ba3e9c6230d861f4a3fcc117151224bc3fc93dd15191fe631387c7022e00ec01f86d10ff226bc105837513c209244c8839330ba0a3419b93688ff31b443e381170732080cc2d88b3246e0d640aa88ea8fa71dbc39c47c780f2045c544896088bb18b401d803f00825f0422e46a980f2019c01d803f00d618b410582c10491174e1cc8804822f4fbc3628117007a010492d84d50ba6141c3e988a30d5248643e347d38d6a66123e3ca4525d62892354c8a3243222a442a81170e8201a4033806b00da1b44c4a95b10d511bee09d85ac822f28fc08b87f913de01e437d893911ee25440d2807911ee1c9c01d803f0fa6230237dc7f90df624649fc88a324321f1c48892eb24b624323e3c03d0082209449586d1311d1bee08b803d00821bec4bb923f11464864c4786d10db2296c4128a348df707fc32189ef0e4601a4033806b00da4fe497f88ab274e1bec04f84352456231a37dd3f911561f744f781ff0c861c8c97f841b0c3a088c0d2925b12dd045e3fc81170e4e1f1a08bc2cf32ea0cc4366803d0082045c4e586bd27f222a442a93bf09b2276c28386d10df5045e167997506621b344f780790076229c47b89511182371c35e93f9013e22a442a93bf12b650d437c8955022e1bb4a3948a7859e65d419889ef1242246446c88a7013e1a54aaf49218726190c1679975066227bc30e86bd0baa35dca2c82910db22484af189108ff300f401f87f90d9a24fc1ba924e927f1fe44f7861d00f2267449f89a11336190c1c986bd28b21b449df89aa933b27bc30e8079133a272c9a18940933b1b344f7861d00f24f8434e880512a223046e386bd2e76175429b86a502a62554a4a82c50dda38823fcc9ef0c3a28bc3fc8dc929e637243fc8643145e27bc30e872b28b2228c45686d10db21b5c3c18a1b133a291451d82d50b06538a50dd21914364f744d54a1b8c4e00ec01f820b04920a3450d97b313b5372635e86bf12ed1fe651789ef0c3a01e449c86bf12a24fe498688a312aa486492a85831b8e4b6c32089490ff24c6c49f4dc780f200f402086d10db2256c412894c945f01e41ce8395128127be03c898b147e4d944a2896d13de0e4c4dc49ef93ea185c35f8079128a) (ReplayFast.packedGroup 6 0x275c52b8dbd070e5aaa01dc7ff0036006401d806d13f6275c0348925279a295a036c03b00360064544863900da27844dc86bf0c2201a448182930ff501b601d801b00322a2401e8a0700d224bc9e68a6080d301e4033806b0ffe0b0454486a9102d00f6a729522807701e43ff801b10060064544896112ae25244a289410d7e18dcae588f70d520e0422e401d9ef245ec12f915c8037200c00d89bf003a200c03c801b12921ffc50f8a891456026c00c9523115621743b58a252e82285200ec7ff00f2019c01d804100d6007401e82c113d500f6401801b0ffe287c03c803d12910076401801b0ffe287c03c8949003a00f614c89be803b019c3ff807900d60b0440187ff00ce01b421784c9230d006e03c87ff04aa255c24e86371512258430e841b00ce01b4401842f0992026c00c801b007e01ac0f0853f003a11c4455883310ba11bc33183d10b6e0af4c1f81d112aa165c898401d8ffe026c00c803d007e0104035806d229a3ff4170919904ae0074034932f0bb501a6034806b2a79007604d8041003200fc8a6803d1ffa0b848cc825700ba200c034801d00d601b48ed82e3307e5f1499783e7061658e427b42e380f2006c00e804100d601b40e883e912aa45a42cb91d484af01043ac91dc83c301e43ff825512ae1274033806d100610bc264809b003201a401e803f008201ac12b81e12a760b8c8a68ffd05c246641a8870f061e5f12171c2e301360784a9d80790ffe09544ab849d0c6e2a244b0861d00ce01b4401842f0992005c0658019007e11c4455885d0cc616dc15e97c51ed20c740bd903288e31874a8c42bd80f20af2171c0790ffe09544ab849d0c6e2a244b0861d00321afc033806d100610bc264803b007e01048ec8f1b05c645520f0c0790ffe09544ab849d0c6e2a244b0861d00321afc033806d100610bc2648017019600ec00d801d008201ac0e883e912aa07842c4847108da3c6c8b584410e6111c603c87ff04aa255c24e86371512258430e80190d7e019c0368803085e132400b80cb08e23dbc398c7310b2e56fa2c4ca8900f2258430e86bf007600fc789914f05c7110439888ab10ba198c15ec58912a1095e03c87ff04aa255c24e806700da200c21784c901360074a3083e904ae47ac8ff425780f2005c033880301963e8a12ac2570c4207fc470841b013600643ff8a8900f2095424e8a850e4248fc45588ad2fba1e0c536953b28c20e243b5876313ae0cdc6de83ac84ab019c3ff807900d6095415e806d100610bc26480170196006401d82e311d6086c4608e7885c718840ff80670ffe01e40358255057a191420d806d100610bc2648019151200f401f8e2d1fce44ec71482e324465eac43f88ab0cce1cac542425784aa1ffc544892504ae24ba470c54d0135230601e803b007e3a1c76c8ee705c2097412d8dba84ab026c12a88c1071203042a6806700da1ffc401842f0992026c00b8079019600ec00e80412a760fa40f0843b1cf6119473b48c191821ffc12a8a89150a187400c9717134a030400b806700f2200c06587ff00d6243416087ff002e019c03c8803019601a401e803b2f7a23841b0818b2041243601d80411f0e10ec73a42558ffe2a244608a850c3a006435f87210c8a019c0368803085e132404d801700f2032c03580c11bb211c49c088ab11466044c4d82c1134a3dd41d082551f1523ae3ff806700da200c21784c9002e01e4065803f11d52306033806d0ffe200c21784c9002e01e4065803f093a095c46088eb81823da2460c7ff11822a2403c8067007a01ac16089e105323f9a460c0190ffe2a2403c806700d60b8446082c113c20a648b748c191821ffc544807900d2019c03582c113c20d4414c918714c21c3c2c4918491831ffc544807900ce010403582c113c20a648bf42578c26006439086bf04ae1caa238c03b00823e542208e7884af127430986450836019c03687ff100610bc264809b002e01e40658019003601ac45588a31066217433386630b6e095c2388dd907a26214c1f825303a23dba12bc49d0c2600f401f825d04ae096cc428e1d1c9e378c709830f05c238da401c8030137026c4f387ff150e0064532809b00f225945448a972a4622ac42e96b1007a01042e293a51525200e460890d1006236403c895b0532276a401c9391242195437887ff00d201ac03683510dd223ac4e88803289d24e6490890d00322a2403c89e11282266c499c61130ed248600c86f1121a23043ff806900d60a6419b835100f201a4033806b00da062c2f090d512a12436460828d00321ffc5448079150a24343b1892113ae36f419b89251266269435489fb32424882499c0190ffe2a24542807912ae00ec01f97170c1a18741248b4513f524863ff89d700f20e444ab490d80f21ffc4ab890d0722275a486c6dd2ca61ffc5448a8500f2255c00c8a570c2e5c5c1d089a491831ffc46089d7121a248400c88c100f2250430883892e2e0e844cd49218dd2594a488c179203124365fd88c18ffe2a244608a8500f22584033806b0582195400c80690076005c02080c70722154c46c979b06a22a3450383370c2645b4771843b1dbd230646088d98dba1dac97c48c1803201e43ff865511821d8c4ab83372af226942a993169183006435f80792a4622a445688550f0623044ad83372fda0eb44aa83892f85)))) (q (q (ReplayFast.packedGroup 6 0x1f6c52a92c92cb617ec2c788630fc2088c10089a300720174baf94e28b1f00dc01c922b0b1e26042db87150e3a0bdca9a47db806600dc14e821d0fb61f7c429882d0b22111492d8a12906b5b4c019803713f20a7410e87db13e6214c2c840799516147c545925b00f11cf62c895632b311646307873c80f3164c4ef8079106a1b8c52f85b908ae2a0a222c0330072106c309849d088901e62c989df145220d447c8a5f00f2216441d88a111ba292203cc7750e3a22f401b80390b1e164430c861b0d822814496898f00f20d3415b8a56906b164c514863d0072017401b85b714be237452483d70a862284433886d10ae20d42c785e90c1e186430d84751506281449680c130a6257a46ec63d0072017401b88dd152a1b5c1ca85470e9a22dc9d385910d821a144c748dd91ba63bc54148f991f22a0a47ec8a125e24baa47cc8dd152a0e54a7883d107ae55ac52448dd8c7a1dac98394bd12be263c14c80c10a9a52341d089ad0e8e20243f397b929dd201e01b803511f2245c47e86c1058e6244543473d806e00e42dc858e8b272a14539880714f2164c53787710d62647453585fb0c5622bc48f8a390db2559c4e745938b2623744fb4593900e29e43688a8514e600dc2c9873d14d618d44e78a1915da0e3c96d88b511761fd43c1980f27aa247c1bd897a9433201c53c8a8514e60de4ab3891e8e7b2a143c68a728b272a145398a510d7200e401b86190b26214c4408a8914721524921873d14321dcc4d78a6a95131ae401c80370c32164c42c9219100e29e4975925b143123765428a730c52485c4038a790da22a14539803711ba0dec1bc897b15da273c16393d5071e663a46ed5911472201c53c8a8514e6273c46e8aed06ee25ec19b854516fd237648f95911472201c53c896111b9201e542931514e50ba610082c7006600dc01a87ab071e202440387dd0fea088c17486952e152a1e01b80390d82164a542ca5114e3185c9fc939b14e129d61c68033006a05540b387b50f72495445688b094e300dc01c86bd0b2529b609a81391f69005e00b8d7894cb005cc124a61802e532a52dc0173259295e00b98c694a7005ca4b4a4b802e5e0216cc01705b1291600b9734947f005c9324a3b802e5cfa51ac0172e6d28be00b93889457005c9bc4a25802e5ba250fc0172dc5286e00b9366942b005c9304a0f802e4b0a503c0172809280600b9394910b005c44248a5802e22924fdc01725f5109600b842493eb005c97e441f802e107a4f7c01725dd27ae00b927a8063005c018407b802e01ea044c135011127a628f87752979279e67e8c1505222e6a4a6c13312992786782821b2289276e1b0838093af65dc97898b893a364f4cc249cb9eca05e481749bf826a139c23380a8802b00dc00a49b98dda3bd24dac72125fd101e2a48406935f183cbe448e18c4e627a04bc09711c10c2e24e830a881f0e7420749ab8c0266024a8c6b912a100fe098803e8b4b03942d242bd859e0af20f0c6fd03c123c61cf88f0934b0754b4e49a18d9a51e2182c6cd0609267636695fa9337051c0a4871c932b150c93849918c4a569a4c5c3973009262636695e493071b3460b4015858e00524bec1dd2c9925de2d0928a92e31ae4be5496f8d9a491a4b6c721302125ae39198de92cb0e747c749618db251724adc6bb27a5255e30a958e92ab1b44b9449518da25caa001c1350005253601c9666821f005c20b81f9270500fe07b810e800f10ec00487970146001c007803e92931b341834945846a5bd24a0d103225a05fc7b2493fa66648dc16395190bd60d5249cc3a50cae5292497c377245d072e00b815b0c02109c0e5492b802e613c9ae4925a55a0f6a491d05502da3ea2490d89527f62b0248cc33700d124360bc9024920714dc9c048f780a6013c28b86e10a05127e20d849f017a11ca475c053009a44747b084672225238600b82132dc109de16694e284831234243860a845b0904116827691830e0c1c3836306071b341814887906a221a445c0172d051e1e01980d30f0d20c6b4884d4902f04d42d64803950618ac49147ffa4ee0fb420484d28e631b849d4471780e601c42ef46a98daa18dc1eb85bf0b3f1664418846e8b1314bcc8984d689ef1b1426b44718a82650222ec63710ba20cc24e945a8617106c31b846e85ff15c4171c0ef2d9d0af6366837505fd095e88183a921c502ae316820d0156092212ac6e329f10786336859f0bad0696ac8951c81970d84083832e8137084414140798eea62ca036cf512162096c85e406b802e03c493093670e2d01a686c8f5108ce435a033c32911160caa020c017009e4e6201fc03908760feca2340179316005a01dd0b50759006e37493de80333d8c12d90ba802f2a2403c8067002e00fc03587ff0032200c065801b058200ec4b08a851456281c4f080690532298449781a501823d9a01dc01b00da27d400d806d0ffe27ec4dc8079128a0a6401d806700d60b0404d803f00821714cac876b140101b601d807900ce01ac3ff82c1013600fc020806900da249447b890312320a642e299590ed624aa036c03b00f2019c03587ff0582026c01f804100da255c4a089511b7a1714cac876b12b501b600c806d03c25c644e541e1803201b414981ff1006548c45597190fce5ffc50a406d80d201e4033806b0ffe0b0400c8a89007e) (q (ReplayFast.packedGroup 6 0x242c5e34101822e2df42cc8bc907361ab4371891d0d865524495837d059a555448b8a6513520404b27852c92571dc48d4491b83de176a485c98724691beec7a86fa8d5b2f145c6890b176a045c5be8aa90b322f241c786d102aa1514a688b7f24a222d445988b911760cc419b8b5b10aa48dc3df878316d60d5cc238183030a0ec4166869903fa047c05c828d2e8e4abc19284b517821ab40dd97d913ae2eaa485cb8d0b322f24368811716fa2aa448e86ef02aa496c457954917562994320890b16d5045e08b888f178a1adc35d8bc72d962daa08bc117178a223e37182d5123a24ac9eb41178b322f243688b8d12be2f1c4c09503111e2d6cc2e81170b061bb4af4891a911f2e342cc8bc912be2f1c4478bb51252045c99d49818b320e545e4495f8b322f245c6839513022d6c5c6895f06ee2dac19b859917921b4416a83af102a204442a92192e8e1bea4c0cb8d12be0ddc5b583370b322f24368839330ba22ec3c183ad05321e345e1495fa47a17f490b491b971a48a45b54917aa0e4a7c4af47e1885610b401842d185a206ca37dd30b178116663f0876b178a1db45e189d5178216fc36989cf171a1d9c5e389171236260445588a910d6217442a86e92ca62eac31b97f7317a1bec2cc49d5b32a273e3f08767178e1dac5e286b70eda527c5c68bc30eb21cac4519255115621743a98389123a14b4297925b263e10ac0a98bab173a299424e8b6b307250bc5ad83a316f91f862a68b8d0fc21bc4a308bc10dd2483499f8b5b1786175c15d85bf0532463a4e1c3a12a6d1f865e287692746523495f8bc316b60e245d587e107422df23f0c29904065ffc3f2923726664c54c7487e1178d26de101839906b126be1638354935b10ac53249a38b6e16fca6a8bc09303527c24546fb8cba527c35b86650cc61bdc37c82a103ae0fd437d4117978222cc99988b710d6261c4478bb513462e7408b8bc3317a26024d1c6b72702167629b8aa8822f2474495888f176a2f0431d886b10661b4435b842132ba649c93b8b5b022e0e745d583d70b3a17a4a2c488f931e22cc99989a28b3b2f043208475111e167405c80c10b7e2f2c0dd93b716b526a635984d3078601724d1d591173a1cbc554498f92f6261e2a38981a4b62eaa4bdd4af0e962d6c4948bc092d31dccaf0495f859a0d1c18149598b7252ca4abc6b910a621542c686f9033e0cc4acd492d885e086485294e11da510ce31a8201053a0e3c242882d2a1e21f421949298ca608441cf81cf272623c498980910515247e100950a8c43188496c490b871e4b6c91c942e920b18ec31a948a91f31bbc376927691bb07dc0f98244811b03ac117808d2d3522f601980d9269921b6070963c905f036c40d457f8afe0f5c417455ba62a304c368855b0d9221b460289af1102214c42a98cc90db21b498a8c130ab656443148421263e30242b192eb08aa5e3445b486da62a304c2ad94632aba14fc602989510cf4b8c4d7455ba4b6301a096c55b0259218e5aa80c11731161e2c3829d052630122c3cd01052230620e5c21127260e7c2c381ca90c3043426b4857859a566a41dc39929b501ae36185d1258a579cc0392e70e2a104c0a7806a906b2cfc5908b2d26462b1a416c2010c6a0a74c35975682a3046c0a84803840618e414c8611290e202445598e90fc31a64cc247df83d25fe2059c08d01651f6e1d893b11121164614997888b1f3c5477085971e51088e362851f0ed61b7438c421d869a4a8203cc21d0d8a147c03c85930066496c26992b92ad6163c46689bd13860f5c11189d50b2226dcc7989e5139216e447e4591885e14dc24e8f1523ce103407584c88447087428f86c509a6496c95c956b00f2163c4e189bd119a13dc39387750b2226dc29b859307ae00cc1114591884212fc312845b1bca15ea2c7c51f0d8a134c92d92b92ad6163c2c8859314e2147c27b925b006600dc52a8a130eea0f5c3ed915305f646c2111c2231e291f6e28f84f72b7a1b1426987d71bca15ecb48808b0b11163e28f86c509a6496c95c956b0b1e16465388a328b1f164c2c7851f0d8a134c92d92b900720174add85908faf3ab479284e71e2d164628f84f72ad659ec08c87d724961cf42c847d78a3e13dcab5967b02321b1426985910e7a14cc21680b100e655b239ec08b02b9164601c805d0b220bcca714591806600dc76b8edb09ce3a4a2c7c58f088b1dac2a684448b1f1b1401c805d0b1e231453a95bb12d1163e308803900ba1afc9f995bb11de29d44d944458d8a147c2224589885a14ca222c58924b90ba636e93de8447164c01b803509ba0f5c93b9151200246b411f82fb070d087603c8a7114b101e62c98079044627643c68763262a2a4436b925b144618cc472821d1252645c22889a9130e0b1cc44421d806600dc14e858f05d208744ff84450fbd163e31187630e7a2962174d315152218ec36b803900ba5644210858f14860ba44d48377130e0e54ab385450ec61d3499688b712b21f74b938a5885d300dc10082e9130e1b34ac08763090a1f5c4ab458fab22290c98a8a9125d24c7c3b9854b14b224d447e8a22888b20b4222422384461dc4b69878d259218ac4018917120a1644430882d088a496c4854223ada61e3411189d5136e27242c88861105a111492d89bc84471e3441a86210a3e1dc43618033006e) (ReplayFast.packedGroup 6 0x3f3c0bc8f3089b71aac26d4bc18b8a58425adc16f20b9128625284a119f52a1e0238b5a944718dcbc94847908e288c7a3817920190b6603182d894e329c45434bb5878601741218231287e182a1aec35d0d652eae3a787b2973b07740f190a294e303745384a6f83f229ba5c6c1df03ce44f25bec3bf07cd2dae1d283248f0f1e1c3cf951696b701240228f3a96af077c0f390ac968b01440f5807a9553434417090a495373dec83c816d206d272ea6390788b8f272c8814007887659d400387970b8e20841e44a97952e3ee2411c3fb1045206e3d4879910352476026891c952f3ebc0b68f30952b10041fa91f495273af406d90c481a73d3c0698ebc951b2a4c546490d921a3d6a549c0db01ae39c2546cec701a63d6a545d06f1eca05b4817490d921a43e2544c59718452a1ea7d94f71ee919ae7a7901902f6432a334caed195e228465845e38cd6178c33447fb8c221adc3fd4a85a7f21af4a804a8385322d7a53cc29d05322d5a53acb5505322e1a539c293181d29c606a8f5a94df177c8d9807a94d7113cac14a6587ea47b2202c053080a01ea52fc5c50b722f3252ec0451e81296606a80d91ce1295607b81248113011c0444a51827204c48134a438072511a1dbc3fb076e208a51dc6cd05e61aca51cca39147607940eb9160947728e48ad81db22e128e60ec81e703c6457251ad16303ae45ca519c1e7303d28a67a9905d02da4072511c84702e605bc79c427b84f651b250cca19133329744cc4a199e8e40340bd906a8ebb1d9436e86c30e6e1cec2fb862b0ebe1d742b08719068e288a509ca1314323cac21c8f1094470e841be4a19887610fc8f04a13a3ba3c7c22091fc941f3dec2339182940b4cdc23484651f3d27fe73e84671e2d27e60ef81e3227d27864f0917693ef0f2c01843c1878200c24f9d12b02c23f724f7c2010c3e662c1aa45258d9a160c376852480d71b7c03549e986f24ba2445c14b01de222a4f2c6cd30cd277e32994a293b318249944511826a139c288400188720fec06d84a9107220dc4108795000259aa4eac1970361273e09c813b1f9506a609b82e10351002e01a800a93535b9cac1479181c25904244975c825b065495b805108224a7c113841f287d042608495ce819748bc9c982d504220e943748657064e0cbc141828b01960504071812d28311c86390879093471b34a3b47db87161f6a4cbc6d128e1263e215842d05b1261ea8d866111f926063f394c283df07bc0ce497fade248e4cc6497baea603ca4b4cf5b216e096c862495f8efa4b22495c3ff0a252476071807a923718d4c5d488f911e3c9c74581611d6d223e447909502ca3f02447c15f02c6402242fc04f00a20c920dbc05103de01ea0ccc199036d1ca636f85da8df7217c91546ada0f2423c330909c8b3b00e401b80331da916664bf992b132d0d9e13d84790c15045e25f857a820321bc5e38101022e2df42ce836106d216645e4891d02b2056c4f7836716d61ab45ce84212b222ed42a286fb11664ccca918bc314766574b7299270c8e5d8493b8bab16b63dfc5e046ad90de2f1c1b38b6b022e2df45548599179252244519219131d0d9e2cc8bc9022e2df42ce8367173a56445da8545084224740ad815913de21bc5e3810106d21bec45b88330e5218342f185e9293e283cb7299270c8e2eac3568b5a8e5316645e48367173a56445da854510de2f1c92d8bab0c821ca4abd8bc48e53045c4478b7c86cf1b3408b8b7d0b3a2aa44378bc702020d841b383890b322f2448e861d0a6e246c5da8a35291e1b845e087291789246e554886f178e16645e48b8d0a6e1874662486f8202045c5be859d06c2054c1c485991792246c5b586cd12d221bc5e18b9d0c262e3439d873f0ee217dc5e286d1113e22dc45c885d0f7e261c0c280b9073e2d6cc1c8c45093256d45d5491b971a040408b8b7d0b3a0d841c4859917921e34b2d8bc30ee22f14485c33727ce227a480c6cd059e0ddcb6446fb822e2df42cc897b17911ab606094a11781167608b8b7d123a492c297853313f62e7429f85fb0d5a1bec2ce8bc68df7045c5be859917920ddc4808b8d16d631545e246ad8b322f2408083890a7e496c5d5932111664ccca648bc70f1a4b245e185630ace605a08bc11702020e242cc8bc90d5a2dac37d8bc7127e2254459930b1782242c5ad93e529aa2e345e285b7122f1b44c94490b8b322f244c394ae8df71e3408b46ad822e1ab43c68bc68d5b045c5c681010b3227a45e282cd0d9a0e245e486ad173a56442108bb50a6615145f346ad8d6e16645e4861d24424fcc4518bc12432523c99d8bb48a4f1b8c1a38cec822f2aa42cc8bc90a4e2f145e18117176a151436c86ad11761e0c45c87bf116648dc45a88550c6a0d4c080838902aa5bc45b582cd171a0e9c4d1988903060ebc34c811f06621bdcbe984e729e22f02293c5991792045c5da854502020e242938bc71aca2aa2293caa90ee22f0c2cc8bc9022e2ed42a286ad11721efc459923706a604041c481552de22dac1d386e3297a0d1c16681830a4e4b9c08f97d312360caa08bc5150dde2f0c3568117116e20cc2a4959109fa496c5ce83d106162eaa356c599179218d40808389331a2ed435685470df62eaa356c10107121664c9a8bc8822f16644c38bc8820316645e4811716fa0e6c55481550202))) (q (ReplayFast.packedGroup 6 0x1ebe3d78a5493a318d44e841eb83d64bca542c617150914461fb851080d7188c03545918c2a1642219c613086538a604899468ef70e7c3bd445f8262117a52ac13114a92e360f18b8c935307d44d445bd8dc216f2713c639290d205e023881693131b4c4c4459f8c7a167a525c6eb1495244686089111e9d373e8188e9c88b345040ee9148881f373c8e4439788b2103c1cb83911979388e1c6991e9c430e9c4234e1fa00242240af8f1484af095c8674e1d9d2205947d74e1b9ce205947984e179d86086c853494da1c6433c81791172216078c4a64e158a5e384e92d96c29037036c40d4de3a3fe54a48c64c199bc647ec793843b23bd2e765ce90a103be42f25dacc1921bd2eae5d58bb49c234b749718a209bc7378c78784391e35378e21f844123b137762fb85fd05052d6614c829d16b10ab60798de285570ab4155807a85a33f346ee90ec83e307c41684e0fadea33123f0c7e10a651f563ea8e0f1d5e05947dc4e0f82c605847404e0daaa2199a6edc60f0c2a0402121c24302010b4616881b89ac305846ed45e7804e066c2f34d5bb04e44aa5dacd611ab52986a8e852e8f671ecc53046ad976a33ac0b186ac9bdf37bc8f34a05940a4d6c99b4e0b81ae03747bd4e098c5655c2700d6792255297e817912d02f63d92437ca5f10dd05260a48dfb8a9a14b430093449bf3036406d91869bef1fe436483809beb00b41e747f98ff20e026f9c6112dae6612069ca5901a537c6bd197a102ca3f626f7c46d1f4137b657b8deb893a2be26f3d0992016057c7954de3abf201ea182ca250609377e16d80309bbb058482e4dd19ba2463a4f9c9f320dd376e0b28eb29bb3057c7824dd5a0ae40dc330904e9ba3457c2cb91829b9f19848e94dcb9ec641b40b6902c9b931b0c39d4dc79f46423c0b6904e9b772df48974923924642626d4c27325091d3e3a7911a99e341bc817816f220533ae7788f2f0cc23c7a243c48719e12ed68fe918b0cc248223a7c74f1fa52d1611c979095070a641314a6f8c0214ca52ed0591e9e05b480c4a1ba04a3d6c0b69064924f400c78c815f21191d4693c90ce85e30bc4a2b41498ab20522317d02902f23d7a1dfd0f9204a05bc83242438b722aaa0a4c3bf0abe090c0a497530a5d132e1678214829305242af84ca834306dc13e80f2829306842678149251a14bc0a4928d0ea24d7449343d9a9aa2df20d0c1a1077f157c98f41a18abe0684b2c852e8343157c906856d04861d9c1c38cc50abe286c1df87570cba15a40d083d921d10efe1c3975a83430684b3f8029005e0efc317985e9437157cae143d9a1de43b476090e707b240724fbc5f90c0a115226dc3a9217d0b46168929c883f136c87842fd883e27dc1e042d185a20bf248ec3610705216e14c829315411dfe166929c8e9f05848324607808e2972114c23b045113ae0fc891c848715641214319a05243f40b790688487147c12142eda19233ac7e4424985f6092216cd731263e6352121c55f04850af6c5a8532845708ac11e860a84870af412182d9099e0bb4a8a824509d61ba418c44eb8bf2181c125431982924ad418c83da85db15b415e82d9029259ec1218a19251a040c6cf808b05da082c959875310b50af616c8149099e0af49569274857b14742b482d9029213ac2b682d92cf6090c3bf8a190292147494681030e9e1d4c42d801f2cde286c53081f10579216e0ae852d0c0a57a23a7d46b0e9e1ece00f815c8eff59ec02f8a1902065f9c530474fa8d6298216cc2d90a5d16aeb5780b085b3090c5da965905b20684296931f15061abca8e86a70d561b349cf95771b19136e85f866121d10b665da851d0a420684121865d01d25c1c115823d168a29bca8e85ab05b2596422584db10b60c140ce877f00cd0b66074951d011615a4300874f0cae5abc96787b307960b625dac243176a367e2968d578bf65202677c5f73105331676097a51f992ed62b68bb50486147429081f1123a5964bd34bb584865f042964bab8b8a16fc6ab42438abe090a5bec65d2c1a57ba204c40907d9249e0a49426848714bc12195c30c563614c8b86c90eae1d4c2d097e085db046439e424384860bb4265d6132aed0bb6290928d0a5d090e0d08cc50486132c5da82ed034214744938bab16f92ed62b483811b1a1ba498b8fe905aa1804a8e87b308a9279632e85d68997331411f8d770a3a33140d0838113ca132c5be874f24892df6118844b176916aebe2983f16fa16aa4f2c3811fd2216c26d81a113ca36a2662ccc50a42367c6dd8cee9b7b18b422d4dbb8d9a2a0a677c38106a2082c98b81f319dd367e66281a10a4255dc3bf4d79812a033a6bbc2cd060533be2fb8248998b0684abb8cc51fd20e02662c1a1198a136c42d8cef13cb276c4f2830299df331442d8da8998b068466283630dd21eca675c1651d7933160d095770701306686583a921fd156e2ad8c0a95074c7cb9898d894e72a0c14e8a7295072a0c5c942e58c6a0b925a8c29d05322d4253cca79180e0a4c5c447db85321f6a60bd4031a212aa65548fcc97f71844adf952297cf33bcbcc8d9e9793012c02480451ed90f6621f83d894bb012c52e4bc197824eec69244eb81c6247415580c7019a00a404a83eb19d50f6627583d895272a4c06e80d91d8d2f1e86090cb02fa40625e2cf63205a05e48804bc39f5e) (q (ReplayFast.packedGroup 6 0xc9498881d09c37386c8e381791c3a18ba70dce1b1ebd2d6e8728b5b203944c68438f570872286a88ec6730451444eaae8edaa1b3033cc8680cc9f7b436489145dd8bba1a4a742c027036135866b08e8502c63ef2885c68f220f1a4c32385dca1eb169c2eb50dba8fe104426a4a6588020ffc5324edb8d925132736cedb1cda436a870c0270056642c05850df8b06109ca6e50dd82061cf286cd06702c63b221f4d29707d1209641284ab0e61179e2f381d0a15f077c0f39158a1430d841be4fefab225a1a77dd1a11fde059477d508fa11e46ea84fc20b28d1423e78281651fed41fe8418ff702c246ea82fc1d9026632827f9c1611e8d096612c917d22be097c7bd4ff18bfa4f127f6c5030956134a0cdc19b306537862d48de09fab04ec09b8ff08dd713fc28086eb07d13f3e84f90af03aa42827b3c6051ecd29ce53987629f771a9c2804f019e023fcc83f4eb19faa0eba741cfed1d62058c0b08e829d633ac40b28fba9dbb3b748764fc5a0be05847e74f5b8c5618a4ba94def9eb637ba7d7d08f21853e6e01a80371f893d6e23284691f3529465288f5b026a3eba86ac6f52d4d089611285a90e2d273e86386f5219907ae4e781ea9fbf00d401b8fde9fab486c96d41eba1b604dc7ea419dae0e07ac0ce50cb808e011479e50c99f62403c0af8e9a8bcf06542f34c358b7e171461a50c5b17e5fca85ec3ff0b5942ee5a898029fe7057c7f950b7828a509a85ac1452cd1409688684e72049401e0af9006a1630cdc3688e4aa15b1b4419b82c7071e61f4a96485f80c601841a8885ea14737dcb2d406b8ede191c035509d8dda16dcb564d859a260f5c698441d8c9610743b787d31b0a08a49e74455a9c211544f9508fa1ee0ea486b4455816a643405b4423a8aa1154211910700e6499a82cd0592192058c75e5085a1ba421482d4fcba0b643740b08fcaa11331ec4ad8d5ca10b058c75f507b8b0e2e82836c7d506c2471a835c39330b64b049d74871872621c2832c02f07d5413e36d86d51b6d40ce36293ac8ef71bb43bd5031897e189422d502b8c3a2e1a810c39326b121ee43d872d29922e8a80bc64107ae275c12d8474a013194cc095005a9da487a801c2931811156e2ad8c0ea00338045648d5a9ffb188cb004dc98d8637227fcc6c90ee237227f4d4452fd9199eabe8667013a1064c7c4fe784060e64a8747198d9a1c627eecf0b239e05947fd4da597ce36927ecc2990c26389a541c20307162a0a37bc6b70ded1c661a687189faf46a42b390e49fa71b8c6764fc9a40e4b5c39649b7873226da7e0d8bd2b826612492c6e3297a2494a124463871e21743f38203053260e4c68846304c53ee60b08ff49f4b184496e85d31f4722cc999895290070e2c4014fa1aef25e727cfc1bb29e93e662dc8a8490c321841734f6987323da27cbc6c909a50cbebbf832e9f2b1714a594f93a36e410427291bc9f1f608cc1e4f878ca61176309845c8b3f0f5c2cf4dc98ff237227bfc86b32cd3de60dd99769eef4fe4395861f02011fee2df87fa8e431afc390484d8dc621327bac3c315093dce32682af2e953dc61bc8a809edf0e3caec9326936f26dcc5c4f6dadfa03a4ad6951c9ed3616c4dbd239136d0b6e10982db0339298698f8a608f0f01143c3498f8bf6180434445358a6a263cc14440f881e45f27b3c5fb0c021084bca4f63a03640641d4901e9eb729447ea4f4583b2078c8af4197832e2672112c40b044a06da7a0d0dd1fae0b848554bc19782348ccb487629e7707cc1924f2f83c607948c84f29877a560a793c2f906a1021604080851cf93c762fd86010d1905ce0b99068881b1354206947e9e335da487d4f1787360e546564f1584d20e9a789c70b0e061aca788c5fd0c061a32787d06f1eca05cc88144dba1ca136c86840b381d208ac05941ab8356067277ad47d006120c604588309dc3040c3d94edf8b8a260a317c62f21f93b76760816320b907c611a81f09db704d476d444981d61124b4f4edb8276406a224d46908913b66c7285329daf492c0474ed582321f82769c62930593ade35396b88e0b0244ca38cc48dfb1c1437e86b29d6703aca8e4e8780e663fa740c5bf15d939de0e783249ceb16dca7843f987f247922c7c0330b1e164a736c133204d39aec8494649c7b187c71e4e678d6e52ea142c5fd0509399636895530df1398eac195f30d193986814911109ce448a72ec6e330c127be36284d2923f187c48f434fa46e4ccc4f7434d869e0d32261d54b0e29087610e9430897b130c25e807a9cb708240184e59861a649272bc103311539561eb91ae9ca71af4ad94e519ff2465417091469c9f3d840bc902a8fe31fc4a174e4d8bf618043474e4b87264f9cc2e4e4983ca07740eb9132827b17fc2fc813d0d113916368838f058e632c90f4e43a19203647654413882e104c3494e4182ba211a159c2b1056601ea15ac2b5056e01ea1a6c34d00f538fe71f838f0732303271fccb707262ff271ec617020138ee01398a084eb09d41d3426ba7e209aa71cc4672f09025604a853486bb0d741c0426984d209d430543278d560c9a12cd16704b209747b84e379c6e38e40b781731e8938e67a68179202938de7c8904902da421271ad453170938c679c825b202d38be7ac8e2da04605b48314e2b9e3e05948024a55a56238023cdc79b0f46) (ReplayFast.packedGroup 6 0x1cdcaae894d0c563d6c22a494d91361b2416c873b0b3a0ddc800856128c5167636482d90e6e18ac2fd873b2aba1e3428e85210a3e14543fc852d24b614cc047954931b215842ae967f298e0f3cb2f82fb1c52181c2ce8a8d14264484817944b220a253487181332f0a5c14857489ba62a145428f92610d920b6439b862b0c1a1cecaae878d20f6226c5968b130a8a1d8c31a8b37155e2c0c3a28433053a0e5445b8af11c221f741bb85b716fa2b74a6a9727086d226e83d85150a3e498436482d90e6e18ac2fd873b2aba1e3428e85070a5a496c299808f0a7e15742fc8153249e226c3a28377116a22cc347954910aa48dc1e7921b14266504586489ba49e265c45a8855243e401492e8ad711362b6a83dc5150a3e498436482d90e6e18acaae878d0a0e2d345a48ab3162e2cec583889b8b8a0a74ad8907b113617bcae6524f96022c0cca08afca00b2abc54e9005249d4996b8d8b0ca4c326fc59886d516994976568921f1625486e3b18aef243e220c56d84511559458e2288aa6a0f756c4ba7889a85b3157c364851d05b240ae29685fb0a5e2b2408189a30f65396e70580db2c4a3bc261cc6df2fc930d661a8935187a171461f4c35987230d461b420d841a396a53ac61f2055281e26384c5140d0d9e1b3921a884b189c8b143e1884a0f84018437f8b6e16fc1bf45878b0e29d483d5251a5ba616c606524f9542265c557524da6d2227a923d78f1dc949169178c0ca4733b04bc890bea4670e041248382a4635eecc3f52239b36150c6c043678a8a151c684427f84fe0d9a503ca070e394876993889f0a8e2c8290dcd1f0a86344a8a8d0e522a243ba90bd9071a0d4826072941880bb0174944466f80ba19ba6bcc05d1af10cf602e833ca23b017488e520180ba612285ac05d216942de02e90b6a3ff0174a13492580ba2492059c05d01653c5602e8f149477017451d51fb80ba64c2735c05d1cd51bf602e86fc9cbb017472e422b80ba08aa224c05d089110a602e84288d030174340470980ba1c22699c05d1a6547d602e988a86bb01741ae426980ba09a28f6c05d2d01295602e8a54a3d70174bca422980ba08a2243c05d090d0d9e02e836682130174084412d80ba04b2046c05d011908b602e822c8897017422551e580ba4ac2120c05d0481478e02e9926844f0174113430d80ba0c321edc05d07b51a1602e868488ef017423b51e180ba65f28efc05d29c5477602e96dca3b7017492651d980ba5b6a529c05d14a5475e02e932ca3ab0174c3051c780ba614a2d0c05d0b4146be02e9282a35b0174c2651a380ba5f628d0c05d2501466e02e9720a333017498d519580ba4b7a009c05d0025464602e95e8a30b0174b3447cf80ba1f3a8bfc05d2d510c2602e83088af301742bc517d80ba52e28bdc05d248945c602e9530a2df0174abb516d80ba48c28b5c05d27ad229602e88a4a2d3017495a516780ba4aea8b1c05d2525458602e921c92ef01744bb460b80ba182a359c05d0d65457630898e0a2b70174ad4472d8e5a55943b151598e8a1d2c36c8b28a2ab184430e8b109b6b36d41eb8d98a2a71934c71427780ba09da8a8c17d2039140e02e86e128120c342558502a29f4ff4590513b8a8a2bec9fe8b18a0d718ec2dd95c8a007187c30e8aa29fd323c41ee4fe7b06a55622e1c6d30672170c37c4fa181b602a2789c39d181d09263138207055e0924a5348178e9252bca6888169cd30b341954c238c8218ec6114e5f8da616fc7d0995e9cb33fa4719c6d31a81383e37795c89c0f017495890d91515381636286dd0b0214641114e0380ba4f6228cc05d028e14647894dff80ba57a4a134dfd80f24dda6a1d30907b909ae942805d01c609aa6a0c633312d336602e8e58985f151ca084bab951636a46784b5996b2400c5c549f79ad612746c0423b80ba08ec13449bf8da264fa4bfccd7093a333240bc6d9185d1a3e711839b15c51a2602e95ba8c0b151c2a28b188bff0174a4d45f98c6a190458f458587123c3a2c1c6431fcd09b6321906a800f0fec0034017859e005a0d0c26d0341123e2728816837b035c4df408987ee02220d4ce0f05a100060b28000831f077c0d4413d873625fa02ec13d037a01741e189f70ad6063a09ec583037a01742ff85f9031e15b42b5813d0d12397c2474583831e06f42b68e68827b44ec2c185d7037a15b42b584170279123e89d868f312506f60de818f0aba584a0dec18f0b06161466c81bd1c0601741e189f7031e44ec2ff86050bf2160c7038dff1bfa10e434786890abe123c70284651a8635042dd8d448d1f44ec2c18bab1ab224d46af41bd831e44ec2ff86050bf2160c0de85d71c661a3a66cc51519b1453621c84aea29307eca7c5141a4fe0c0a0fbc1f729f1397e21c8e5ea27b07d4acd513b8a3e063a89cd393070144dea5e8380a26b3d6c39f5133820e1cf24eec2352b2d27364e689dd0b76274a848c0331d751fb616692af0fda0c92803cf0b2296086c8be4459a28211645c691709caf60b41e746798a6e6532337c66f0cf11fb637697f9060512f625e8ff0867b180c2fe8e56854f078c15387ed06790fce7ab83fd07e6443a790cf21200e42427a2c3a7063e62da51acf451469416e0388d8d03a106d60da82449af3182c1208d78a04f04cc09d90269c3b416c7a8816d20350cbe197832883a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ec1ff843f027e143441784dd1395003e07085310191001e867847d230e001c7058df916d1001e23e800f2316068c8c48571000e461c09a9079023e2a6c1e4843f16d10f261ff850d10861e5405484612a2a61d4778807d02c6028a1e2c797108a1432003d18707fe04d483c84dd09ce460c1e48ef11bf2058c040843f01461e7441e83c5095212bc8c084611046001c1da971d231d0f262739183023e5a4c54d43c5ac7605b47bd41a3801e41e42b081712319003e23e918703463dec8c5800f1fd604c407b8c14801f496c8c581a31ef6003c8c0847d230e13348c485711bca3bc421f81bd23061524a2a41a388fa461c07091712d863bc423096cf1bf23fac09880f70346460c1fa918b087e0594254982b0221068eb6184891c29003e5d48feb01ee04c423e918718e2003c8b88ef10002462a007c47d230e2ea47f5813101ee31c45cd83fb0072011c70584a92f0a20e441b81d30f4e208422f83c9078a0b7c0d1800f227e125c3894c7188c25b0c7bd918b182b0634389cef10e2649aa0c6c165031a5a8a5d4c3c3028a2ea48c6856105112ea629f8e1502f63dea5cdc42f0876169223ec56501de15ac8c69189231611f48c083fd17511696b438ef088fb15948c6856b2312462c60a83bd05c63fac0b88b9b20f2100c8c7954308fa16840bd85a51ef530562b2918d0ad646248c580ef23060fdc5d4cb9b2d9e3faa5cdc4e501ee59140bd816516d23dea23dc47b28a92da68b88ef0940f03e4b224713827e40dc7bd8713230e15940bd918c8e2701d409f9037029a46240a2814b025e039c7bd871323062a6cb43842f03791c4e8c48feb07fe382c01a9173206e0c6c196913f140e1c4c217951d1535281e22f82df22ee49cc11f8e848e270ffc8b987a90f5a209c9a6884b095e28d40f3892b0cba463c3788224865b03dc19682e12ddd0a4e0ff82931c4d1916c0c90868a071914a4844d98a361dd426c871d0e26052c281976f0d251c4e28d87750af6140e28d86e10eea13646d68a0689b31b8428d870b0eea1b1467685030d8a1b8428d851909b11c2e5b48b9b173e1c4c38583470dc642d426b4b9f8dc61dd46764b9b8eea147c08b4b778a3e15ea5b4c6e308ad277607489dc96ab0e641c58b0696172f0414e886e958f146c2a88574958b146c0a44ac38b7e16e4672482586760eba274d1e51049137e27484df20a113868f784e120952afe239883332752ad61c785f093cf184cbed49c395020402452c6330ff50a0e14e829916aa270c5d38909241a1ba4983828316ee0844b8788a50e6a46441c34283853a270c5d3828322de2da2141c38d053a270c5d3829916aa483429f83a5260e1ba432b828d13ce26bc0fe85ef0be6551c14382832b8e594c5cf80b903761d7c5cc83d7315e65da4f3c29d13862e9c40688ad2a461d9c5d249c3853a2a8c14e89e716ee270c3af86850c6a2da4163815531123dbc36b853f0a8e2e7c1f28b9893cf270c3af829d05322d544f386852ab1279e4e191db0ebd270e4e1829d16ee0a7492d8b9925d622cc551838f11761e0c45c87bf246e150431a829916aa05541d798471ede060c19885f3058a047cbe98987173d270e14e839524b62e6497588bb0f0622e43df88b710d6150414e829916aa0e7c9c9892905aa054c5cf8183317a0ebc08f8ba30662577a2f8ce450a0e0b1c2f887f50d760cdc43048718b6e16fccaa475f938635543af8d5310e21dc46a886d119fa1dcc6a79567072a2e6c44f88bb0f0648a42288c7090e31d7c6a989e718e252b45cd86cd1386355492d8d3f0c82633c7fe8cfd06ee353c4388ab519820a7455bc2012a260ec24f3cab7157e279c6a84abf956e33044e18d550da2496c69f82c713863554c468b0a956f496c69f89c31aaa2adc6a88cfd157b0cdc2a38b7e956f1d7c6998d5293cf1d7c6a982df1b9121c66a78c150ebe354ca568b9b0526270c6aa8cfd057645dc4388377074d270e3af93151aa51d7e3af89e722de35523afc75f1a9e088c6608c712a46228c92a8cfd330e2c2a3afc75f13ce1ba46aa475f93ce4f7c6aa422393ce355411195dd1a9d088e67e89e71aaa088c4e18d5084471d7c63895231152215411183372fda353449497eb18291d7e4f38d550ebe229c69f475f8c6e0b3c308822313ce3554cc288ab115a21743c197f5182a195cc2083a306ea1d7c5cd8d51053a572cbce85b7156d088e4f38d550d6e1afc6a88c71068e088a4f3c9e716152aee35b86d130a92ae676f889e93cf352c67e83951572330455d93f90baa228c4568d4d24321e0c49493fd076234fc8cc89e69577353c55c8cc105aa2aec2a3925b1a7d2aee31a86112af6477c6a84ab982aa33f4c9c8d4a956f53546a64ab5871e24bc66049c38ed64c1c60a82e90a9a4c546a789c31aa605246608933297a31c2509c6ed300d21ce2be85c510e525362a6852f060210de77084d687bb56dc5098acb0a9a25341ee86e9158e5624ac28ab5158a6614455886b157e150cc5e8ac30c9e117498f8aba87bb2ad4562894d14262b2c0a48437157e0f743b588d9157a150c2a6913723792ad6509801b1595284e55c9589129a2afcaeb933a929b1a1455c8ab7156a0b1cac49585080e1524ac898ef0a5e2aec56581530c3a0e3ca29489b8ce6182a2cec5450a8e2ea222ac89b0d920b6439d859d06ee) (ReplayFast.packedGroup 6 0x18c00e88f50cae238c3a988cf03160e54c9a88b32666548c4648197108e0574a3588bf05860a744884197919e195c4718753003a23d41ca993511664ccca9188c900be01840c587270042007c026804f032e057454582cd23be1dda0cbc8cf0cae238c46883610ff6065c91788c291a3233c32b88e30ea6007447a8395326a22cc99995231192017c030818b009a013c031979f117e0b0c14e8a5c8ff7195c00e87270eee233c471875311ea0e54c9a88b32666548c46486cd0d111d4e00e88f50a8a151c46b924311a9195e029804d0cae4fa446a804f034628644cc8021003e057400e88f500a2013416093b711be0f7436b8c448caf068c29f801d11ea0134b97854911aa235c16088df0cae4cec467465787ae007447a8641116e20cc32b88e70e161dd4468841b08de12645bb4657916e21accb388da867f014c026804f1c5d0b060298051036f191ca7a401d8a9a017c030818b003a238c3b6804d009e297a00ec1b711ce1adc8d988df0da616fc031865d00ca177c319861100be0144026804f119e0cfc1ee82c10532065c01e9595003a1d4c46483311cd10cfe0db88e70d6e46cc46f85bf119e0cfc45f863300a2013432b98b7051a1fea0dbc06100a2008400f804d009e1dac46c81b71196233c4c688bf032e230c32b98b72ede05745d541978cba017c03182510532065a0dbc8d911aa1dac36e804d1a8603040db498d80c2017c0c5898d0e4e0d4c10c8383003e0084026804f2f4e05745ad875921e5263647a891f0c6218ec50988de92cb190448f48878c3e174c1ee44e98aae4c7c274485baa6a135425584fc90871db4cb68575322654d241ec10b1bbe0572417cdef23e120b636895a5113d11ce0608472892b0aec24a800690470a44556482190b60f72406c6cd144a1aca3f8ca730e2500ee2a692cb332e15343b5876d24b64c7c406803b1afe35a467b87630c2612749068c4b0d5f60ecc1c403b8a9a203498f925b0eda1abc62d8cf319aa332c19b8613093a483460097b930720a6401d46af8a9a14b4406852f02a64c7c92d876d241a5ee441083370fe250bc0cf925510220eb4146941f07021aba410cca3190a31e45f6983b199d20362a6931f24b61dacc7b8d391a0a32ec688920d18221f1c69347c98a56466a324c64923411ed6321998c88e7333c44386370836127423944e989d21c7a3d1c5470c82030455f467588c219d2396c207055e529ca8a93628ceb033c4b242d98cea33ba14bc427194e0b6414b92c8884f109c635447f893a6384998830b03ca0f544ca4427931a11fc2a69231084d11fe4c68c5915ba05541c68ca9261e48d2213c98d18b22b740aa872707020b6414b854d08fe2084a30880d193622b439698ef084e32341f78c830a86395223fc98d18b20b64bef930717d5109e213972f0c9647749f1435b901222dca7f42d995ba1f24654930f06b61ed440888a30f46329c364925b05b21dcc64182bf09a631ac3b18407021a4794a2a93fd072a22e41d883af0f7e0a7414f8b71322e316422781550ace158c0b38185204e4a9c23f961e8f931f2445187a326311f2656e87c910434c54c798ca70a6e31da3e4c35b19524864c798c6b0f9231da1adcadd261e0d6a3e4d25b19064ff4654854d0eda1d8c203849d2fde32323d1d3f91929199e31a8615053a0804242882d10fa199a1add21924aa1e8c62c815506b51e8ea57874b17d624a464d44ff89fe3eecc6184d28f3b3c5c683838d19991e568228e9d02ca3eca3c7d30707b919960f181e70cc91c4e15d80068be31bbc35945a58da22ad229ed20123e9125e36885f088fb65bc395444f8d9210de21b852e888339741be43c98c2e122a191c1cb23ad0bce1c7980e84830bcc00941d58d4e134a0e1c1651f5106de030805f03163d920d1c06100be062a0cbc2c1000d02a61ff813b0f1d01562058de10b524192003c055000e462409c80a91fd5001e86785610a5e0154003903723ca3fac09c91890a2a001c81b8493219d015686780552312145402a91890ac2001c81b80c9892614ba054c00723ca40da02ac007206e01548f28fea80ab433c0d1850700aa15c4077927e80ab001c81b81a3231600d42b2830d230e0ffc054907902c25be407c96470f461e9406484dd0f9a3bc418895cf00560c548af804900aa589c53481d5231e267489f4055a2be015472d8e0b04a23774a8a9693134a070c120913f032e3742054c565230e001c81b81a314fe02a42a783228347462c2838007206e068cb7c9079219e124c0db85650a9e02a48c38323ad86382a0dbc57101de001cb0b90368153001c81b849309ba04fc083918b0aca59b42a791872d86283c054842f087e16920d1d0cf22e6068c77887ad10965a548c787a90f92001c81b813f01ce0f241918415145606dc0e981f522be44fc02482e12c6e53ac8c08219089e5c22191c3c9000e40dc8b981a31de21eb442587a9006a461c1ff850d09ba573c8b8831b269a28d44fc89490646459a1e4d17303463bc4003903723161eb4425880f00ae143426e849320f205841e4918722e2382a1e4d18b0aca463429d842f2cfa05d47bd41a38f5a212cb4a880f0f521f24064918f082a462c0b28007206e433c09f80ef145606dc0fa915f227e14ec29e82e12c7e110454240c98f5a212c3d487990a0e462c0039037230e)) (q (ReplayFast.packedGroup 6 0x23dc3bb40438086112c1ed82c10a7e065c2a49191149e290452686cf0c6a1d14459933327f228da021c44b03460074030805f00a2008400f804d009e0474242961b085e069454b82d1006a05840579273201a3d1c52e8fcf17a6035454581a3067e0b040298043009a013c2b1855f14364a9c71c41a5ac360194030805f00c60d24316909f07b60b0429f81970a5606943058a4f148225cc52686310d7e18444e895b307121b3c3b24485803a013402787d5198a0d8470d444b83460074030805f0042007c225848509221e144809267023a1f52248c44b090a1244b6981a3009e0134423838907b6568c160853f032e00745278a41148e267c31a86d1312a49644598915246e1144b78897289230f6c0d18197003a018402f8021003e02c43ea811d2b4624042288a4f148227c44e3899f08662452242c1a30582065c010801f009a013c0ae85490a962844520848513e21274486836121d11216160854b0a922844010801f02ba068c0308053009a018c31496d31346291c4e38351123225ca225c2c1032e017c03285630a96557426443db8a9a0b0692d82c1032e017c032931f0992068c2b942c1a63e068c92d8021003e013c0268a1902ba22fc032819700be13241ed801f0162112c266902b0a0a0b042788c188897007400f804f009a017c0588df087b70074027804d0a3e280c1ed8a190042007c0ae819713fa017c05880611be2133c6ff902b0a0a496c3678a090ebe05244f686110d6e150c50686372b650f6e029804d0ada15ac2488a0513d90b0602680530922007454c8a310a6e20ba0cbc1a3032d088e1ed929c832f065c296819708960b0421085050445112e029804d27d1065e0cb82c180420b0400f815d06bf013402786450c5d065e01082c1003e05742a4804d2e5e14ac29f835f032e233c11191e332ba0f0c2258a2712961adc36894b1116e285c9d38617090a162a225c0210582007c0ae805f0a5614fc026972f0a92233c1119031213e6574225864700ca0184031834923c6065c1af885f147a291c4a786d70cae52c41678375131228da42fc01d00420b0400f815d00be14ac026972f0a92088c818806500c2018c1a4809d06be054c42f919128d60dd41c483130efe62e408688b30f6e059a42fc35f0db20084160801f02ba14ac026972f0a92233c11191e302a6195c622895c8caf0084160801f02ba017c295853f009a5cbc2a488cf044640c484f995d0896191c31891e306be054c3a288b7117621ac3c1885f0cae48a4622893c8caf274c4e68656844700740cb853700420b0400f815d13da0d7c0cb801d0a6e088c36c82c102a6014402693b7188a251a467c02300ca1c2c28f86c528990d7e160801b00c2017c0298021003e0134031806506be4c0431284bf14620574ac88421149e60b48f1834912ce4654060864714fa0f5c7ac435f803a065c00d8a0d0a6e0b040288021003e01340ae972f14624edc4b380c106be154e1b08f5286bf0134027862e8583006c0cb801d009a013c84385370582492c50642c1832e0074026804f0582154c1af82d506e60e24843853700a24edc030805f0042007c92580b11376251c836811d1b260dd4484435f8aa60b04026804f06be211a2a9c2c105aa007402f8371213e3b72160c2c10036065c393804d009e211c1d388cf07050b0600d801d00c2017c026804f00c6019442383a71dba233c1a441978f1a0074010801f009a013c46a89b10346235c0ae833f108e610c1c188cf074e0b042a88553032d235e0d188d50042007c026804f02ba286246ac06100be062c3c68051009a235c0a9972f145a237c46d85490a9a293454c86d9188a235246fc78d0a8e150c54c98ef1499236e3c6801d00be007c02688eb1ec212fc06080b11412258c76688cf013e24c246bc04d009e2864423853f07122a2c3c689e300a201343ba876d151e2a644cb88bb0f0648a44c9979f1262408446ad3b712c5199e31a8e0c832f065c52644e18c52199a26fc4df09c12346368970c919f081c157864d2825065e0cb8a2c91971adc464c2991be5231e4c088b6918716fcab048bf8dd20e843b2485f873a0e544a147fba392119c8e2448580a601442db85bb316212123b2c2d5270d19ae366830910ad195e2a58549138222844e344858a962872179c48510fa27120cbc3d714ed0076030805f03160bcc0cb801d11da1b0c3b8873a832f233c0cb838900be0134027806311ce195c465839f07420f7447a86430da24b6c45b87e70eca22fc15c8291298a19ac2a588d48ecb195c46582d505e60074476806100a2013c031845115020d44c43465786a60bcc00e88ed0042007c0ae8ed885e7065c010801f24da0074476804d009e0cfc17988e70eca1fec1be8657003a23b4315819700a60e9c103921111be468c46a83d711ee235a3fdc197003a23b41bc839f117e233c02f804d009e018c1ee82b9052229723b2c2f311ce1d4e028804f0dc60d1c73446578eca2a2a179c04f009a28640cb82f311ea1d6454542f3803a23b432b83771196013c0268a190a7e233c0cb838929a22a2c45d878308a222fc179877311c5195e37888cf00c2017c026804f00c601944638351066e38720cbc1a3032e008400f804d009e39020cbc01d11da065c69988e6832f007447696cb0de2217a00ec06100be008400f804d009e) (q (ReplayFast.packedGroup 6 0x1c9432e8219057613a423586551652200c3b38b2e8cab185414c983b2f3911ae30a82990c72195432787570eaa2c645948e2522f216fc72f846b2ea11f3e8b78ad48a6b2cb431a89bf0a6a2cbc3bd82f32b162ba4440892f10aa64a456a4535853a1854ab488ab10ba5e74594980d1e0d0e8e5968535165e0e8c5988f070ef716dc2df94d516510e8e35b83a328d62b54a91833711522154bf68b290ef654ea111c8850ee213a455340178d9a2bec46d82cf28d60dd4bcf8389044622dc96e86cf0f9e4c9400b422392122bec46d8b270c1e0dd4167885d068e1b8c91782231f1e0f72484cafb11b62c9c307946b07120dd41678741165a498455c48db91b62cbc574838f059a2aec8ef8b2c91b72ba457d8451154e10cc270875e90872be41eb8afe8c7f2d345a78b2516622d2441e85c38a4a2d0a2b4cb07169e1a1428a8ae116761adc19b93f9150a22a41e187f510aa1354c94810d0d3d11f627f95bd10b50ee6c9494392441021e31385210a3a15a415a868c802b4fe445192552fbe22a442a88ab274e1af41c5861708fa080c31f85bb0b8626d45429739010e0ee400a437b86f61f4a398c2af040e620238fc4bf0e16441cc7d4557910216422aad76320b256f4b2b8a5c8a9f0ddc16789568a2f1a0456643e581ce49fa1f1d20520ae139490543df8b7616fc67143c99f463382055c0ab17e104ae96b8996815704ac5fe80ab0036300a055c3e502562ff43c68c0101562fdc2a2899711664ccc1f283c917f104ae09583e501562fdc36a83dd07be300c2a289972ace22cc5a9933308a2254c60043dfa2de04ae1f28bf107be300c98a8c010a9a2f740558bf70daa14bc98f8bf3244222a442a9929243e141c421812a87bf0f945ee8bf1066e1aec0558bf724b60f7c5fa994917e615049038e65116e16dc5fc886b0b8a659c5fe8aed0dda6574a2a96ac87bf2fc41f28bdd066e1aec0558bf724b62fd4ca48541240e3994459933307be488460043df87ca1e34095c12b17f902ae0558c0107be300c2ab86c90dce14121efc3df01561e3460043df87ca2ff436880ab18020f7c45b88b5274e215436498cd17f10f7e1ef83e50da261ea1efd25b17e902ae5f883e50a9e2ff40558f07025717145fc40ab87ca153c5fe86b71806154428a97f307a22fc428b8e5915da02acc7a8bf48157153c5fe83e50d6e300c5f885170aa21454bf983d10de23964576953b071255d45a983e307be193c37393470c6e1494095831d17ba0834be288db0b6e5c14b998bfb149612740558bf28a9f0f94c778bf9079222ac45488a310d6215490c8bf107ca300c2a793fd17e9153e35b854f31ea2bb4377906a8a2f0f9419b916f17b913a632e829d0e250f965ff84e9072e0e9c28b84e918060f941d3839718021554385877517e6473c29b83dc8aab2fd42a3932111664ccc38f43e597e213a41d38c03072e0f945fb85450a961554600933b23a222cc99984e918061dd438fcbfd12a60f722aac4e918060f945fb8545074e0e5c2a589088a2f2fc43c6877125922ff43158b53057655ba1f2c55509d2300c1cb86c50a2e1cc438f83e507a2336473a8aec92131dc48e844e98a9a13a43b48bfd02920bfe3b582fe80c3056c03041c5b22e23d20d5c1c5035508c6118954091ef0e541cd8cb891eb1b24aae845509ae4c7c925856321ba3b4a476c3a7072e440a475cfc521f9239e5838acb15ea2d34b898ae091bf237c1ee48e3a4fe0c3442342bf88aa0afa46fc20723450c3e187885691b7193cbe2992f29e9235ea6a870f1ced1aae1ca94be80cf1aac35397d300cd23560f48f3a919f082416b97fb048d22fe0aa9847071a25e2445c395121522163b894cc8a37146c2b942f38c6a0bca42fc337071a54bccc3483d8d6e3f02406d20d0ace4c1a3f0c6bf0c3a51623b2c5b70ea753541ee471987fe100c8f446578c0617f4072916c8c8b0b5c1af453586f248ba282d7310a5e14b4359809900390b76925815b05ba0072180c299000d0bfe180857505fe135a00ec01d107913c600e880c841b007410643e1803a0f82267c01d0a69130e00e8718897b007425e4491803a222a242c01d1da9112e00e98a487b7007477a421d803a08721e0c01d09850d3600e834c8567007415942b5803a0ad2155c01d05550d7e00e87e0855b00741564305803a0c121a4c01d07810bf600e82fc812f007404b410f803a043a19fc01d1bd1005e00e8016858300744d641ad803a06b20d2c01d14b5068e00e8a56832f0074529407b803a2912032c01d147d018e00e8a2e80c3007450f405f803a5952029c01d1429014600e9354809f0074500404d803a2212021c01d13f500c600e89f4804700749504021803a00c200fc07b003b0b0400e806100be008400f8023009a013c03281a3008601440cb85630abe018c0ae908700a62a5c08e86c908a2499c76e87351cae134a029c01d00a6013c0b0942c80c70b040cb855f0ac60144011806500c63b4c76d406380c2017c0318065322e0d22028c2c100a2157c0cbc1a30042007c026804f1516171c93690f280a301441ed81970eee018401084f70ea60472028c0430346014c02794408087068c026804f0086421c010801f02ba068c1af80438042007c028804302b90146225801d00a2293429b924b0ebd014622581a307b6065c026804f1516) (ReplayFast.packedGroup 6 0x5c4428ad52a462cba050c3a305e610cc094887f0fca18d41ca889f26164b6c36780a107ba0a64c1c85e30bd6183c2db82610376598c59940a18a8a118412880a122b620d21d1c433025221fc31a841d07b20e541d14433872a64d220ec6130a7e4ff420e42f3825221fc31a82f306f60e3c993930b0a7e4ff458e931f07b2184c584441da63e2c221ecc66330721d921bdd3fd15cd0bce92186350e820dea094c6350e820bcc094837b839e1b6434792da8253490c094837b07474c2c9fe8b1c86f70e3c573849d2b222b92094c74102521a3cc9a4129a7fa14fc24c8ae7071e227c590868515a6016455299010a3604a40c5976f0fb6038493e83dc85e7204c1ca93fd2616496c58e89292fea0f72111c51f0d8d016602c86350e820e541798811083a48649fe930b25b6663405092610732088c59742f3872a603a02cc059074616545be80590b6e0e8c2dc82f30b7a2ce2179c39507464c2c45d878300b20dec2db803f0c2a0a749f983ad0d6a0cc4179924316410e8e1ca837b00b216dc14e83d907460ec420ec6351026204499992193322517a1ecc0590b6e00fc1bd85bd164252d459f43a3964652d45a0437b86f60f741c5d3fd258253121bdc37b00b216dca6a829d072a4ff445988bb26661e0c2de838b05e61ad4a2f8b390b722d021c5c33107590dee02c85b729aa00fc59f86d70c2a0a742a38667093a564458942f38dc265c202cc615053a288443e921927fa0e5402c8615053a288443e921905e64c2c92d8ae712522c72050c399163223c459440598c2a0a7451088890f0640841ee403f80b202842e286f1007d0886a6a8b408143086432e87410de21ddc27485bf0b6e53545a083951575016630a829d0da20e54708403f807e2bac21984e1161900fe3688615053a086401f8331066e2b5c16a83772d961dfc42b838923ca4a7c708832b0dda2df201fc6d10c2a0a7431a803f15ae1aecc34959507ba16dc1ec403f8da218d44d196cb0c520e2458692db116e2174998925b1635003600687710ece1dcc1bd8b49007e2acc30a8b4d160e0cdc570805915ea24bc59d83dd0b8a153c2ab40598ece1dc43b9803f15662d345a48b0716760cdc57086851662185414e8059162e170c319979d2f2622041e192d526ae659c59240598b8a15f41008725066e2b8430a829d0a4a2d0c319979d2f265d4443f8435044100363b387710ee62c1c5a4803f15660a7430a837b0142003402c437b8d9e4984340840681431dc43b38b4d0d722cea01fc6c9169a2d24583932b08a20de401f400d969a2d240068b3b0b8a0284aca400d801a1494570400d969a2bd45a48b0705be239c00699292b2a22542f792371c4626ba050c6370c723fa45924059969a2d24c378b430c66565201fcae1066e1aec22a8af511ce0b1c01f8b432fda22543f98860807f0df420394d52422102c4ef84550906113a006c5b729aa61ba005c04703be0b84005803f00b21ea400680a0839f01ac59881cf00362caa0e7c1cf00d62cc4574837b165a0e8c57d846b07162a9a1d1c06b0ea90dee0358afb06f60f7459881490cba0a643ab437b90022cc20e7c7e300d70e6459581cf0ee62bec1bd8b2d07322cac0e7862315d201ac39c86cd215a2b52035c06b039e0e64595837d0c461b3439b437b80d60e6459581cf08821f4a035c39916562ba40e785a50c962bec1c783a300d610743b7837b16521d7c25c8ad50dae4c2c59384770b8222dc30c86c107ba4e9c95e94ab0e610e8e23086231006237a0e7c3a3039e0e6459591c715d22cbc1ee85d30c2e2c9a1d1c3991656073c3128b2f15d22a9c30f88870c9a2bec1c1891f12ca18ec58c8b2909660e8c2e893f70d1a099c8d043a395d20e3c2f6869d165a26fc35b848b0d4a1c84a6a88a9058a2b5429a8b26839f2cbc3af8b270d7a2ba40e78aa728be228c92a9219115208041d183dd0c3a0e645958afb07060e3c48f930d0f56660c1aa8b2915aa1d0c16293e529aa2cb429ac5b712ad073e3af83a307ba2c9c35e861d07322cac5748afb071e4c349fc8b2911564f94a6a81cf274e2cb42db88e1033e63121d1c61d0ba62ba21ccc53515aa2ba41d183dd0caa2cbc32e87cf16320b1c1cc82030b8263a436786d7137e202459496d30ca22bec7ec875e8cab0e8c1ee8ae90c22174a1d1c53515aa2ba41d18b2d0caa3fe4597465595f60e3c16386110d7e19544e894532432054c298913a87470e8c574877b0d622b5457d86bb071e0cdc4aa46b1874614d646d8afa87471bc457d83a30a6a2a9a2d2cb190b4a2bec35889bf114e1d7c8b18909871e0804c3148a795f60e3c32092db116648dc2288421154e602429945a586a62b542d28b2d0ede428a2d2c6c90b4a2bea401cb19137e200c2288ad490072becc2e88b3246e1d1c8cc8ae88f9f1f8c595880308c209443e7860515f60a640038473057627a43af48038ee22bec5969743164d1f3e3e78b2f15f603045748a830fca48dc3a38ad511b61f8e98a8b308f9f03045748afb0caa1f8c54141ada32a06b23abc76b000e03c6a6995392ede03c42bd465591464fe4593446b96621954574846b0eab5efc5984655965e1954999887f1152215435b861104165fc41d088a715aa2c6419b86372fda2ca4b9297eb07b91956308848a88d70f74b8987ce87171ba41ee82030716)))) (q (q (ReplayFast.packedGroup 6 0x5a3217fc06f2d690986130817502e23cfa130cf4b02f64042095c12b2ad102567d59429012a033a110c6350c6e360a094c8211601028642a88530d9a6332026c26105fe04a40508637009a184c1df8b4f16962c1400b88b710ba198c66783dd0b6e16fc1104427aa925c7a1dfc3bf025210d422e842708662c0a22ec3bf086a04a4050804d0d0a2cb49558525167d110622088b2886b0efc05086370c26151cabd43bf82520bfc5a682610cba028430983992fb621fc99985692a4618fc5704399b1e22d321aec5470a862cc2094c1290d8a1b8c282412985fe0e6428f80a1009a14fc1ae84f713de1524a2a8b310a3e1b1420d8b0708e60f740948b430dbe402428c8cec82531b6c094859e86bb159c2b1851f09ee1b8c13086c5009a45ac1df868106ba43a21ccc42f0732147c21a439984c2028402684b307322cbc97592ab116e2d0442e86df08ba194c1ee8ccf160912ce2a380a08733028402686e309660e648c88ad508662bea259c51f0d8a4bac45b885d22ba16dc235c71b22d613dc0a382ef23fd10d637084f70d8a47947f6441da2d250c217fc41d158a153417f43bf820a479448683bf283202440378dff02b910762a682610142013420e846b16961b4c21a83d107ae2cbc28a97f288d701340508261083a16542358b030966495c59644b38a8611ccbfe446b8b2a1d0431b86130b7e1b4c35b84352fb60f441eb888110aa1bdc28384b32daa5fcc2358aa68967495c57d44358c2616fc6a097792fb5107620e95ab09662bfc239854324ae2ca220ec41d096618dc21a8b3f1682232c57f44358dca193ca9d8389086a0a6458187c715f910d61018725083618dc30993311c4e21fc40486a0883b18dc5798af115c65efc35b88c907b910562b8857507474d3c6e9426181960d5c3b3965a81970d5c0658261169a4cac1d143d980b22aba1d1caaf00b22c0a130c3570196028402683d9082a1b241308059002e219c1d144158d922a041308059071e553408043d9801a596a1bdc53f31cd0d5e36482f386f6032c050804d05e60d5c98a8b4c86af106c31b861300b2005c55788b7116611447b8885d246e0a5c5788ccf0cc60b1c1c785b706ae054c3a98b3f2a36568c59642f386f6028420d8637009a184c1798415002e160c45b83dd10ba198c2db85bf07b2114485694d515b10f6600b88b710ba01641ec8aaa882b106c31b8613001a1cdc3158415156604043e3878e882b1c94274820110e64c1c59d42f386f602840268415001a1cdc315841d15ea0bcc54f441d801a1cdc2fb8377083a10d498a8b3a886b256ca608ae0883b1cdc31585f729822aca20ac6370c26016400b88b710ba333c998866307ba0a342db85bf082a2a7c5058aaa882b3dc4caa43a395d63dc4080437b809a0284065931504c32c1c2a38b03160e1b4420d8613240e199c45b826110ba63842db85bf29aa2bfa130c82107ba3dc42c18ae28197098436187710e76147c26b857b028a257cbb580cb2225098632e842f269e1b0c28f8771085e135c39d89ef12be57cc065d919251902860508b2301964c5459240cb81422c8c0658b2106f62be2065c0cb164a098406580a116462be45928451083a2b4a065c0a116462be4026841507460e84c228aa50c42220496a8741086a032c49481bb2fee2c7221ac00d09d10e8e57c804d0c262b9c1d186af07b90e8e0508b230e820e8a20ac0a1164618d431c8b2507ba0e8e0069306814302845908af9082a10d459283a30c7212ce90683dc8747028459083a3009a028459086130cc621fc220d333244110d61d18f06882b028459086b70c2614fc2a68b250c6a1b44ad940a181422c9457c84330869028620a80a10ed62b14a3086c51c0a431220ac0a1085e19740a4876b0ae215d407784c9082a1602050c54d014214fc592934111664ccca91843584ee2b4a094c5b710d102862a48b18809b12740508b250a9a10d4026849d02521264309848b0ae2147c5904435809a12740508b2502521dac9108b20809b12740508b25025210bc24c88ab10ba10d40a4854d0ae601343b58b211bda110440683dc88835d0458d404d893a22ac21a842f0932028459281490a9a04a4a308b1d0ae621746f693070cba0f7414c96b12fd2001c2db8b212e02013438e4435893a028432e8b25080e1b9c3404433aa464b5c00b40a1814204a624e8499164604a4590843508662c9221ac7710eba2b142bd4433885e12745918129164237b41bdc77100b2582c5524129893a2c8c0948ad306f62be420ec6d1002e22d442a99290747171458d437b893a10bc5928ded1c122b4c552895b163504a624e8b23085e04a40068b25295a2a946f682f3a60e13a2094c49d164610bc0944261954a00fc57c412988a22a9401f8dec814312740508deb2a462b4c2928277163a1de459040a1893a228c999921901422be200bc01707ba04a41ca863526164b6c36c81cf12522ca2094c0a1266618d4094839525b61a54cc24129872a4ff4985801707ba04a45919323168104a644f930b09ba005c41a8635264e14fc37780a1246e1b0c34297772486133c573980b15a5005e0509237002e490c094874727fa1a1456941298252005c921837a8253005c921839301424ccc31a921d27fa1a146998ad32a462c8a00bd85d0db20e4c44f80a1266601640e78b2d154e) (q (ReplayFast.packedGroup 6 0x3a40ce408d81c6121a040c08d08910196912922f03a1014e08780530ae1016e353832680af35847804025a2e2009202ac51509fd009602a868b20d2015402d80571dba019417b9431004a041404087090d8a1a243fc40819b1a0c2406386c9227101963be852f00b6019413f848080cb015c842853100b636a4721805523ca446c032808101920cac13e868121b1032608286448103448c1ff9029063e1b8c37686ef217214cc94a8081007200dc019858f21565c54786408181fe398482f406580ae157c6ad405b80aa1a2c02a91e50631015e34580558faa12e402b80e11bce016c7448fb5006603fc780856d1e4229b40c5927f001e3a0c2b3856f111e249c27280db07fe328482f81df03c63f947f0805508a5016e02b815f0faa12e47538de70ace05c444740578faa03840c587d51d6a02040a58e831e02016c032805681031f540a68f21027e404c03b84dd09ca139c84a87911c3d019603a81e303b2077c83b907520e201564a4805480b7036c846856f2131015e09787d5027e404c7df8eb501ee04943d88047029a3c840a58e8300ea00cc65090d52c6e0ffc1fb90971ffe423470f869b09ad015611982f12eaa5ebc7fe87f6801f01c43e1400baf6a1b8c85a4001a1e6002c0008f8501ae0322000d17100163c1402b80db236a00048db8081001e41047fb80f70aca3e4c22e400b800246dc00790410016016c7c984e72362015403290f301023fdcb49886d0259015600091b7001e410427391b11f2613741ff83fd00a90196005805b09ba00040078f9321e63e148db904109ce46c40408ff7026200d4023806523260cb48a2816d2106423cb4396b7128a10bc316822f000e226494881e328aa4ddc8d5986d14860ed4b8e4065801602041f2908e80b7002c02d8001236e003c82080811fee04c428687af1081016e00091b701020ffc1fe8403077a46d48d591bf14d6423a005c00b001e4104040879b1fed002e00091b7001e41040408ff701ee04c402384dd1f26139c8d881110f52002cb2e963700ab01948da400b801e41040408ff701ee04c408887ad10961ea44138001236e139c8d88f9309ba016c28986f121e6002c8c9986d03c60764205917722ca120c02a822504ce19ba005c05b03a6052c00591bf03ca17248bb80ed080a15948d591b5229a46ea005c14b001e41040408ff701ee04c4248840b236a1e4402f8f851e0a06348dd4001a1e6003c82080811fee04c401a8047029a15ac2b091b5237a46ecc25817102fa038484191a90cfe45c4b61811504fa3c148478461000e459406d843f0002075cbc291ab07ea10048d891bf2a7e391c8c9914513c2002a040d0f3010203268da856503810206879800f2082020484180c901c205b47c2408181020326b6790f2810343cc0e491bb32261b34064807301a203b407080e7000e3e147828033087e15840079041008e46dc09a83ff037a46c49af83eb07ce11840409784839343cc0e0d1bd001e41040bd8e151f0904ee0738a60819343cc06485150276079cc89413b801e4104841854902e246f2064c4cd001e1524a95408183ca075c8df85a922c9019623d91aa801f43cc8f28065236a02048de800f1f0a11a4064400f801e3fdc8b8813b025b376484140c9819246dc7fb813900ca46d41ff813f03165dbc07080e7000e3e14782812d235209743c381e303ae0b4c8c9412d800e0c4418e9165146a096c3c3400f8192003c26e91b700ca46d41ff8ff7025a281c841412d819201948db8ff7027246d41ff800f09ba3fbc782813b078a04b209dc67f245e33a2096c065236a036c06491b7027200d41ff8081237a003c26e831b1f0a01fc0bf9675235246ac188812d0b59019600780c9027e020409d908323ca51247f78f05211e46dc7fb813909aa216c2268447079610bc03284b109fa0fa40e996c30b2a07247c291652d421e5c3d387d1022200440e0413b82a61324040800f237603248db813b076d079e36684d282770434b7c87ad10b6203c217853a801f124c8418081237a003c0ba8f84801f573c0128493001d03d692d8af88193020428a80c8810343cc2b090f3010203d478280db0aca46d207ac08121e645c42b28f8501ae46d2040d1b701023c148f283bf21063fdc07c825f232604ec26480f52362012c1fb962703c6077c8bb81f1228903d61df908301f243cc073825f232604ec264813f2d2612cc18d962703a6079c4f591be8103097c8c991b702760efc264908321e604fc04091b109f212ccb36967b005a03d47fb951f236a07e421d91ab086a04b4b13408184be464c8db813b07ee00cc0258081269a1ea41df90832a4a0ede8f28ff681030efc84180810992097c8c990f3027e078c0f3812d22ee46fc1db805323690efe87984931fde3c148f284f92362097c8c984f31faa46dc26e91bb0aca46d421f83bf1f41097e879825f23ca13242498fef211d13268f2907e84bf13247c290f3027e0c448d4831522ca097c1ee976f0501132687984b9827e58ba1dbc3b7235504b68c981df025a4512259c3ff077a547c8da445d9fee423cb22412da32607640f181e722ca45dc09691be886b012c18d963b23610efe23084672d863e12169c31522c904b6c6b812d05a6046494e43bd87ee0ff48d883bd235507e640d952480a307e402842418822215c12081f50dc6) (ReplayFast.packedGroup 6 0x50ca0e1c1c31e690bfe003831b1e3e39f417f8f2d0002276c0bf8f0a85ff3a3409b803503c615848478f25070e276c1ff82191e1609741d4943285e70bcc6f3816302c23a32179cfc31d7205946f342f1aed60a2408e802d2b7a644c0c580ef01c20344007805f00165dbc178831b000e371c80a907d1e9a3ae409981e302f600cc84d85612132424c21f83ff011242f4bc2969721150bc6178816d2b7a248c0b18e7c85e356f482a81631d590986130817d02fe05dc79b42d39d6e135a147c17f02fa3d0a144c5670a5e159c142d9130ada5dac13fd73104bf4c7ca3f4255a3723fd40b28f02848317dc142400b80160904297400b801e0d44005856109ed090e8e6817b1f190906120800f06a2090c1b191de849b0e441ce8d3684873fe41c04241801e0d4436286e30002159c282413b8276367a112cc8f0a8a32aa110cb7d2bfe1d8a10ed83721d508362b398e6815b0514bb799132d6e5a1c09d8561015907be06c825d2afe61420dcc5671fa6064e27b87750e1606e40f786c50326146422b41938eea1c2c381819283df1b140a3877501da07ba104c627049907e63ba81d783ae07e45bb41d783ae2e7c28f84c7098a112c27b41f9973e075c28f86c50eea03b40a581ef8dc60f020edce9b1dfa139c77f41d7973e147c36281d703b61c0c26b90b705de45aa0edcb9f0a3e1dd4385819383261a4a0ebcb9f0a3e1dd438581b98af6064e26384c5032506be8929115011240b20d1d0190112431a0c9c34d0d8a135c0a39185043a37d40ea412386c22a2a051c0dd01b23c7a04bd31f0842492c29f80970202153492d959115662a9455380a3155a1c2c25f98310f1a2abcb7a8ab10d72481c71e88b7274e21ac4c899670c8e2aaa051c097263e1534559925b154a1904ac88aa7020214fc925842101462a7c0ad8123155e099c36f8aab048623f2091c60f312a24842e29941116e0f0c283885d0512198c03784992d5d028e04b931f0a9a2acc080853f06a60e6c47a8ab10d7a274204bc07d32460f341e586250cba63cc98f853f24961084217925b0e1612fcac898310f1a6274a2a97652dea5ad4b5b8a7100e201bc38f94c70abe181c05186cd09e2135c08190dd05fa478c04b83dd234219b409192a50346064c736831304aa48920d1c28f12220c2418f8a3883271e243c5881f107214ec25791e723ee02248264123919a2394474812b11dd028e037807100120e1c6c681b9251a2aa203ed24b08424c7c03e86292aba56b447a89a3057e48042b1928d05fe54ca03ec19331e6068cac8925b263e14fc09180010ac6159c2af87772b22496c925842f0de213dc4f7810323ca4374a2a8cb502ba2a34876807d0a76213c42888450f32028c77e8eff0a223a6a091c38504ee073c9308123169207e45a341238d9a075c2928b7d05ca06bc0918b2311fa2d020d7cb4f169a4fe4a1c98cc832763cc0d1959124b64c7c29f81db041206bc9308193169e0e6459286bd0c6e572c58341938c6a064a0ebc85910a6486445493f9169e08843a241af8412492c1b2815b02b20b740d186c50a3e099c27b81af28860f6c36f965f03ae4e7494685db05f607ba104c1a324b64c7c29f842f0411076ec7981a324b64c7c29f842f03b60826c008b49168e1b640fcc5f90245076e0d180010eee06be98f855f24b614fc13389ef0d9e1b7c1e182e503262d3c7cc8b42832701640c941a396762cd402c8afc83272c14091c61b1ca502b6366947d0d9a02b4106811909ad02b63168247049606bc05681a28013496c0048adf02462b44026878d15b5048e0048adf03f22b840c98adb159e0164091419380121e3456f4123838a2a72004c00915aa56440048ad50a92145423e400995a607e457085410012048c385995d3062492c98f82970796022c56b920704be007445b86b310d60902091c1f915c22b4c3208ad10c3a150400481232af60a5a091c1f915c22b4c97588b710d620cc20d854109ba190439188c50eea1b1428f890709a6135c56c87ff078656f447e92ab07ae5f74cbb84df0776127c2db8a9508ea412c0ed8193017e048a004cad315b60134112829703f22b84568959115aa4bac45993330d6e629c45b885d0a821844320853b15ae213c1048471124255344a8850b0a12128c3328008844b07e45708adb15a60134568959115aa4bac45b886b274e184492586c5044a147c2698ad709ee0f0cbea858b020650c461c8ad884cf0b748b541f984ce2b6c3b681f884cf496c2a6804d04cd07e63a0801b15b611140fc827d9bee0002133d31f15a1097e56b98f315c214fc90388b326661b249fc8ade84831bbc3768ad532ce2b62112c6bd15ad08261ca8ace83f32b8414b86e929820e849838d430c9e2b6432e8acf02520a6496888a515bd07c687d901f09ce43da0eccb15009a2d1a0ebc07500ee1ca44cd41d388aa15ea0e4d913057d0706c6783772a921b2c366845509a6444caf9976b0af506f610088be8357496c179419d8a4a2cf2094c2bb0252001a01fcb1315ee2c44551803f162d04a61ee8821104604a20c6c6cd06121dfa0afc0cd0c9645b209cc1390a1904b6120877e80774c5401d412582660cb208ac3fb229904468368cc4821f19f4735408d891a0232030c03100c104161c6947a81ef1dac56340db87ee1c6206bc209035503262a09016818f))) (q (ReplayFast.packedGroup 6 0x32c2131c07d0ee2098a0ffc32d08a21dcc3b883772d96268c49783890bee18342ad81ff04c71a1468d41ff859a1b4444f88b71dbe217468a81010dde16441498bc080fb0cb431a82cd08a21dcc3b886d90a8a1d1445b87e710ba01f41bb96cb134624bc1c485f70c1a156c0ff8edf0202530c43c85911a1606ec2db87a1178107fe36c86350a8a1d1445b87e7172629cca6181ff0cce098c6878499017256d203ec33f0db20cb431a85450e8a22cc91b8451069201f492488f5170d01f62288773154201f457b4349867e23d4656433f8db20cb431a85450e8a22dc43584dd0ee20cfc65c852524b63a04334433f865a11443b8833f0692496c02643498db218d42a28745116648dc45b886b2492149492d8b8f317a2e2219fcb9312c22c0a196c77316021dcc1968cb704be34dc3b887630da20cfc63482c7311a496c686433f8ee60cb465b825f1a6e11445c889610d0a3462196c2d5067e4d2c3b983491a0218a419f984517220d4c12f89a7065a31a469b87710ec61b440ac84210d220f0c1a68745296218c429e9244869b22dc9d3922b1a450d263b9833f308a2e44580835304be269c69b87710ec61b44217809f06865d4c1a4988f073a07fc45b8dcd1e1225ac2a58d0c8693097c3b98d370ee2303449481cb1a5622bc92d8d191a1a0d165e088fc86870b549a5433f8ee62c041a9825f134e1dc43b1832d18d234dc1c4839f29a2303445b87dd067e1e145c883431a021c346914343a4960cfe1a9877304be269c3b887631a6e0e24a6888b70fba0e7c606832d18d20d8419f95ad1a010cfe6918b010e1a645c5c8432d85aa097c3b98d370ee21d8c36883772d96268c49783890c1a348c92889830a4a2f02193d3690e910c6e12f87768633097c2a6865d263e0ae492d841485ff5f54b19895885e30e7446387b4858750a42a98f5483475dac00785de807f0b5c085807a80771a143b0803a804f0a2c12f86f10eee1b241c68027007e2d2424b8008807f097c3788777071a1b2422a835310be05546528c8b130a1b642a2874906b62dfc7b48961116622ec419833906762fa45b78f9711ea113c92d84d70f6e1e0c4dc92b918ea158c2b38c81123604340b383b1254e127c17f402784be1bc43bb838d0d9211541a982cd08a23e5c47a844f24b6149404784d722fe158c2b391d523ca009c01f82f1034643b4760843f21d1068e12f877708aa4a9c8f2811902ba02443038a8d01321cd417b82fb0a7a39b432d8251058609d45ce81a305fe3b147488ebb1d9200dc04442ff8066027c3f741a3a1863af401981a285e32d245568909163d00fe01f875f174225846b342c39cda181c486862f064a43d41388a6508b23b0c48888bd087e214429c40279db2121417d8027041e033c71042bf8d6e1c942f2925f09150ae628a814884bf1534b98920d0dd209cc3b3925b0a5e14143d994290d9a040c08383812f4e15b4bb5825e85475efc055428b8d0a101a144d0bb31d909ce37483a12531097616791e506050966b4281b3804e06ca129c70f2ced08b62db8ac332a907be36287090dc61bf438d415f8cda19dc305414b803e0cfc89e41318262052a072c15f0d0a0b3c0f7822d245e03944a08a5f062259ec4d040e581ca50f432b8370845b03bc93f82e3134107be0af856521e5057e2b1856f0cf61a140f789a12cf65e9c23c80e523ae057a0f7c4c7098a07ba0f6c119099a0d220f4c1ed03d2566a0f7c343068a007a0e1d171151506fe189868082df0e0c000414b808e00d45334139850209641ee4113a3ca27ca07fc2b52e9503f636f903280ab14542a4805523ca216a07dc775032633b2005c14b0015012e8c8923109e10126c64871e802300440a5813f1d32051473f80ff1d1e01bc03a82df05c23a6c749823305720b0c85083872b3e275432686230516468cb614011827e03fc7478011008a384c73740118092053409f8ea5028a39fc7538e9702723a8c06e83ff02963a640f180351b8a370c09780772e064d343c585ad26ee1f343d4883909ba1b5437986f502263ab4755801101f603f42b3888d1d525cc42718ea107ce5a2423085950b5212a42568e95087a10c432f81bf04a617d2024c13f025e051473f814b1d323a5c0a68ea502723a8c1ff80dd00ee3a9c74d81e3006a03fc74782df05c23a4c024878b0b5a4ddc41c84dd0dea3ab475585671d525cc42718ea107ce1184254842f08723ca474f4049809601240228ea11d2a39bcacf822d2d8504e609f856f1d5903fe09c816d02e203fc0b7806f0ade054c73c8f1b2c8614ca0b7cf1f0aca3cb207fc13902de05c407f816d008e054c0a58145029a01d40f7856703863a2a0f7cf2b029a3c9409c817102da051473e8e8d2df21eb44258f2d027e0534097807707fe143426e87910fad070e4478f231df239ec78481ef1dda078c06e965c827304fc0a2814d1cfe3a940e18ea72df21eb4425880f1d5a159c754853b0ade3a8c21783ff087204e474f84e309563a820f7d2632c3a09cc31391d883873a9c0b08e7e80ff11a42328f8880bf0bc415f82f10512062cbb5800f00be002cbb7807e826f34e429b8d0281873c4c69d407f9df60bcc00380e1063603bc06882ff038601fc01981e3211e0e1c4ed82191fba09741d482a303de1fa43cf80c3026e10fc715413783c6402c8fe81370936) (q (ReplayFast.packedGroup 6 0x1d8c0e2862b00fa028466480a901964bdc45b80ab10ba081c8d18cd3045a279a054c54724b6334a050c07d00061dcc3b8876308a21ccc14b8635058e0554c448f6f0d9e14fc282400380064cac0508773000607fc368807d0ee204040548b81020a2d74c2e88b502d22dbc4d196cb059e17dc30689570b6e0c3c5e541698da201f40ff80a10ee6000c054810516ba617445a8855170264a45e586ed0d9245ea082d22f170102a63b980a1052601f2050c1ff00fa04140b4838f113e040445a83530da20284054416980064caa082c003265601f40ff8101020a0e5414480a8820b000c0ff81011bb61b3439f85fd0da20b3476f9895113e563447f400383fe01f43b98735000611444d18105170223fcc4a88b725ee21ac0c8868516f6149457688a124b62de2082c77300fa1c9c013800308a21ccc0ff8105012e06ac5514105820a01f41c7889f11761e0c4599237116e21ac31a800308a207fc36886850a4a05a4489890f176e38cca3d954f0d320a8414f8825018a20b20b4c7350006268c22a807d071e227c45987b7116e217443584510e6607fc0d388a124b6135c47a8b99021a0554309816702d210fcc7041a78c6a000c39a89a308a207fc368807d2a9e496c47a828313ce2eb2082c00308a207fc2e2810080070884001807d0ee61c9c136802705e1000e110873300fa000c1ca8104832316dc2df8200820b1aec19b924d12aa0a642db85bf092e0802001c07d072a227c45d8783116e21740c881c504421cd403e97f5000602ac62882072346314c43889e6800701f444f88bb0f06064400483af067618d4368954f053e0a84bfa88b3246e22dc42e886b1066097c0e287350e6604140aa8699058a0b2416583590be207f42f585f3034e468c4dc8599000608143af8c890b7e279a102c54710ba20cc4c3859308fe31ca001c89f11721efc45b886b18fa31fc2a285bf1c66060c001882c834f2f8449b893b17ca151423f925b17c50646110837c815304046ed86b90b8a201c1ca889f2aae5534b8d8951116e22cc150829f066e4e9c91b8b6511f6163405487cb040a069c0c8835484431ccc0ff807d0ee63dc41ca835304420404144c89f11761e0c45a8855116e21ac9d386d10d72183c2e295572a9a5c6c4a888253252163414682a107fe25f45a88a0b2fee2db2110c2f116dd085e35c86bb192507fe368877303fe08841448e3f065a085c19f92db116648dc924433f8c8624143208c2531ea25846164217851201f410b83dc865b088414486d100fa20140554289844207fc03e87730512496c1968cd127fa22dc435868519b61494576877307be2282196c1ff00fa1dcc149c727004d0a26144822103fe1b4403e87730e4e0e54136930b116a22cc42a923732521eac1ef4289844207fc03e87730e4e09b401383950da22bb4a6a85b73252224c90c829284db009c62b422183fe01f43b98771044209b4497835312520bc464c426d86a609b414482f117d10a2613682190da261a4321828884db0b541a982190da2268c1bb96cb0bee1834314838904da0a4c45b89830fba16dc1878d5f187a5ec459e430f8dda16c4cb9830e8527269ca68426d843230dc6ce826d0dda06eccb985b50b625d34acd422185aa07fc10c86d100fa1dcc3b885950c760a4c15d832d13460ddcb65860d0c520e2496d88b5044222dc3ee85950bae0cfc49a8c352f62356219fd17513060a4461b4221966a08842a7432d843218ec1a986d105120bc64d38c5485130a24aa742938c7607fc368807d0ee624bc14992cd066e0e547584293a726054c1cf835305260a344d383950e96225c45c81bb0f7e0a0405c8184852718ec368954e84c7072c2964201b2aa02aa0ffc07d0da2559a065d935312a23da03ec349067e0cb4178825f0526625445b826307860d2419f82f1040201f419693a710ba2b040ff80cb18c907fe92d8d0928aa127420d89e70f4616fc60492111a2d032e1a483c3065a4e9c560886b05e218d4065813d24b607fa1a4c33f065a0bc431a82010c26032c03e8771052e346c09e86d90a8a32e43a288b710561154c8b925b1f2e2e4c68783c3013e12749c5433f80fa0bfe3b9840685e3496c12f87711a7608041968d13093a18dc6948dd70786098e22a8f96840301f4196877304be1dc41008d3b18de341c31481c52b22496c3488b971a3e344ca2a98eb1a524f2417f8c13242234c2100c25f0402151c13195910527496c1b34263a4b633ea100c07d0ee6101c03e832d0ee208046318d1b0ebe62540e288b717164e9c7ca8d148403496c19686350db21d1445b93a700fa1dc410082971a0618a40e2869117260f0c9158d2484030cb431a86d90e8a22dc435807d0402317c6308629038a62f43488b6718ce5154178921117bd080619686350db21d1445b886b019604f41008cad19f61b24c5e917b0dda33fa100c32d0c6a1b643a288b710d618a40e28691078624840ffccb31a161b24c5e917b0dda3482065c32d04be496c0658af7038a025a03ec2cd04be114419687730ee201f469d8b970c2a07fc1bb892f31d634a42ad85911102255c8ed86d51a3d07fe03e825f0d0a347c2288b97197a0804392832d24b6149447a8d1306ce34c42bf8d0680fb1144196807d03fe098c14988b3246e1a146588b8b2492073a149c6d125ba61ec1cd8caf2486) (ReplayFast.packedGroup 6 0x3854296931f1e7e182430096871d3a1e540a29913020640ecbb787b305f640d4143946b05c6373c431843f208508b680f90472092097c2b6952b04430d7492d86051649085e29681cb2851058e130901122e2058c74e421593b21922106d00d02c63a42102c003070d08067a381631ce107fe06880cd29ed07f6339867d0b4107867f98f3083b74d84a6f857a83a7009484341c9826a4e320e2cfb702da3cd20e0d59124b601520b7c00302dd06f602681a6835720643a441a7812e2a8a0cfc89b049506661f3882e83232c945a183d7166104161c883dc816f361468f40a9873a2c1a03fd1c300fe3e2c23691c081430e541c68cf880fb097c6fd40538b8e50a4678403f807e5dca028d01b1ea205e4869402785062e82009c5770ae239344c7814d00a50036026800c8023013457b40038006070422a878d0d9255744af925b09ae0724946934f03a5003658b8af700b22a8a001c72704be1dcc03e80030142004c006802719e90036001800d0022004c050807d04be11543648051016e07140548ccd05fe337c92d84d3086e335c4bf94550a7e106c23986a92d9902a612f8003001a01f405080130022014405b81c50ee61b2422a825f10be31ec92d84d709a610dc2038c872b7a51542b385631922127405440b7970a217c5ba405180060044009825f08a2014447a8ba680a3097c22880110202000c364845503320282008c0110d9a01f414e8003001a004c050877304be1dc40c88ce708aa1714082805111ea3332028c219085e027c0cf8051168a02dc74390cc80a30864217809f033e3af476785d91d0e0144269419faed6003cbb894e10bc23bba082c07d0006097c009800d03220a7410c95ad199a027c1069238802301f414e82190006003400980a10ee6097c3b8837d2b5a4224c888191013e115490a8c5d13660042009c003020a0ddc1bc8733014201f43b9825f08aa069c0cf8455020a0ddc1bc87350e66028403e8013053a496c26b931f24961084ade85670ac66274850815b08b602bc4884013a4b6135c26982dd263e492c21095bd002604042b3989d21420d9402e81e10b8a2f120cfc455000604141bb83790e66028403e877304be067c0d3cda717ae32941a58217066e135c269810d07861bec175419f88aa000c006810506ee0de439980a100fa1dcc12f8771033e0a748449911013e069c64b8a63066e004475f87811d79069e14e895b24b6134c0d38c86833f000c082825f06f2115439980a1174e04040ccd25b09a62ecc1e18637093a375a082c003014201f43b9825f020a0664366845108aa067c4e1978b24b6134c5d981a78786288a0cfc25f00fa000c050800d0ee60414ad6819908a25b2c1c48ddb09960a740cf8d5d013e491a0cfc29d059e17144b8819f2b360cc41d688150a9e1b3c8be4199800600343b895ad0ee6028422a82d5322e1b24b64821503923314943928d2f9a05a610e90d0820b1dcc001800d014201f412f99172b5a2f5c6b3809f020a32941a58337125a0664af582151de50416001800d0ee6097cc8b8bd72b5a359c04f86c908aa0b3c265925b09ae134cc73854922fe47940ed8d9681431dcc3b8876300fa097c00186c901423dc45ec829d001a05a408281a72cae64440d5924b21423db4b5a85ff122201bca2441ab8006003403e87730ee21d8c12f86c901423dc45ec829d02d2069cc888567263d069e3b8825f0ee601f400186c901423dc40068169020a1cd422a81a71ad606ac2b7982c83571d8c12f8bd9053a06ac2aa82ed214247945e38563305906ae14b825f17b21d8c15d8dab2ef624a46db41a7852e1d8c12f8bd9053a2a4404f80111d7a0aec2ec999d09ad00462b785672ee25ed402f8ee71dda3b8c7748011094a129c199848e820b2f643b1829d2b5a35acc88810482d31b247b88bd90ec60a741bb89012b5a44d46b58105813e4854bb88ee481431dc4001825f19f201f43b98763020a02845ec41058ee6000c3b8825f08aa1b2426984d724b61d8c22884072b7a10dc47a8d9b28aa159c2b189f70153409488c40a183220032001c07d072a1dcc3b880030ec6028414e81a7020a1cccab386cf0762204490c993522f602a2050c1a7020a1cd439980a10ee61dc400187630c6a01f45c181ab175e06f453981692a9d06f610891a283570e542a393fd25ee22dc45c88bb16be21ac3df878327260e7c16a892907620ebc0a98bcd051a0cc40c281830172047c140832903761bbccbb8bba834f01f41c787730ee2000c3b18635034e2adc05080030ee2069c3b987631bb601f41c781050e6605a496e8e11117616dc437878329aa262c5af41a780fa0e3c1a981050e6602843b9877100061d8c14e8a73020205a496e88b7034e496c14e8bbb10d62ebcbea84271799069ead18549007f00fc2f841698dae1b645e68bbb291e568c2a4803e820b1dc403e80030ee61d8c05083d924b656b403e81050ee602843b880030ec618d40aa819117462ebc0b493fd0a8e22dc7b7885d058e279c14b85251615064614e81bc82d32e8c5d7933125c64ff2082c7710ee601f400180a1020a1d8c1ca83b1102248641bd9934820b1d8c14e8a73245e2e0a050c0a12655032e0268b1281431dcc3b880030ec60714228829700fa0de4050801716262bc44598357071e48dcc05853081430de43b987710006))))) (q (q (q (ReplayFast.packedGroup 6 0xae210ac09515e2156410a81cf07ee2bd4577837f0791085604a8aef0ab22bd431a8af10da20fdc30886b70a8a56ca04ad25b15e2025457a86d115ce61ec459933307ee08549108ae4812b2b9c12f98ef039e150c15197bf0182153404a42158962085457a44b1b1322b9cac884ab839e0fdc97588b3266612a69fc8aea894f45bc00443e386364c1a1e4cf0715c50c6649f88b329fe4bd491d410982122c0c14c83dc8213042414c831907b218441e482731a76030c2548375052e1afcc2a89d10db21b5c2a382831a5a63d468743c987b232e42e9807d1a75042632e83190636303c25483c901560a7c25386cd059a31342f886e9050605249e1854d0c9e15d461a810903460f8a1e4c3bf0c220dd414b86bf2a46228c90c8273189a0f249fe93f30506309cc7a8c3e8953197418d8000894f0efc1c78fa50db21a141414405a47e0a5a1e4cc4d07920efa1dcc3bd0a6e4c7c6b543198cba0ee2141d25b1ade0c641418d9a8633101418c8762880b006c6cd925b1ade0a0e68d840527fa22cc99993f91b11036e532828301b647e2252ca1906c25e9a251d6c32836095a21bd1971efa05e481c43b986361fc2173d6b7211d0a4620b942906e503be102800080ab06440038b4d160e03bc00483370002081414f983507ba2c1c1c8805481df0644148816f00020b341dc82e701de039c7f8988087730f0417a82fb16760ee44b742e7852206440b786270d9a003cbb5818b029a442c2b28436852306440038b07059e0b9c1ba8ab305220f74108939308b64d8c99a929f01c25b3c8a042e78322000202ac3c1160e2d3435b82e71566064414682991692189c24d88a910aa4f8c02a92610df20ee62db98a30c8e62a202ad59100a90b9ea2f829127b5076e9c981da83230c6c5a68b070782496c59283b92b22492c98f80970c4a65742108b3b02a662748e394550c2e0b9c1ee80c132662bd48ca86470322628c7ce43b9962e496c1dc805516610ee692d8b2508360c6c5a68b070782137436a826d09461bb429280090772126c2db88ab29aa5ab441983dd07a2140a251d25b164a2d0c25188ab0935128e5a6886b32ce2cea178c52531460bc224dc3c127f22cea24bc31b04f90bc692d8525164a22845a140fd967603f42dc8b4281fb2cec2db83990b8a088c07e42e785ce1dd45a683c10d7a16dc9fc8a8511520f0c3fa885505e2145426984d50d9a04340049929066e1a7a178cb4d0b6e0f049fc88a910aa2a141e192610dee64a428381e700110b9e18d86f104470f045a687751692147c36284f709a604341e1822300121afca9188a90fea1b8c3448af5058e0b9c19882f10e35088e5a6851f0d8a134c1e183c104460bc62db8a851675088e1118b4c85730bc465682b9199a125c342875f267622cc99993f91985125e65682b9199a125c6638c5103821d7c2a281f918aa332224bc49705723334178925b197e151c13b8c510d7e1e744e8449785e2332415c8ccd0da2496c65f987b11664ccc24d875f0d0a125a24dc2b9199a0bc466486d124b632fcc3d88b3266622dc43598bd15da149424bd52318a1124632397b7228616cca2a81d48573124466482b90ebe0bc412f801b198e1ba497c8497197e193c41e8aec892f097c9e144918dba097c24893df198d0ae6c7782b9198d124632e8ac50a9a4e8c2ba80ab195a0a6400380ed2a710ae612f82b91299123e01282890fa91236297852d0582644a005c2f700150af617989f301ce0af2243d1e505e5114e229871289071974378831a88ff05ec7aa4417842251b2205d25b2c8650642994347a3ca18ba0a7c417029e007a127c40b049d0a268f29086816719cc33e80b2826f0d1c1444003800604da112c0030449076600181d888fb000c7f3447b800648ca238c003185d11b60018db488d3000c6d244658006305a22ec00317cd116e001891c86db000c1b644598006276a22bc0031181115600198fc88a7000ca0f44518006502a18dc0030635113e0018d268707000c1c1444d80062e52225c0031a0911260018c40888f000c608444580062fb221ec003186110ee0018a48886b000c66a4431800635c2213c003190910760018b4a882b000c6b44407800635fa202c0031b31100e0018cdc87fb000c62d43fb80062ac21fcc003165d0fde0018af287d7000c58243e980062d021f2c00316450f7e0018b4687b7000c65143d9800634e21e2c0031a5d0f060018b4e877f000c62543bd800637021ddc00319750ede0018d10876b000c61443a18006313a1c3c0031b1d0e160018d1c8703000c6dc437d800636521bdc0031af50de60018c4686ef000c69e43638006360a1aec0031b7d0d6e0018d3486b3000c5ed4357800633ca1aac0031b610d360018caa8697000c647434980062dca19fc00319390cce0018c6c865b000c6a3430f8006307217fc00318f10bc60018cca85db000c6b142eb80062e9216ec00316c10b5e0018bbc8597000c5d842c980062f3a15dc00317a90a860018b38853f000c1c04293a07a469c0bc8f8085131c043838711083a135a141c40108060fe20bbd0ef21ca05dc82e426d8c0a0d74592426185ae5fea06bc2d701ad08b612f86e70aa263bc99e93970bee180c28a826122de000c1c0822c84c3097c3b0422daf2e05bc280824b01ce585a0b1d045208e407c116816324b6) (ReplayFast.packedGroup 6 0x70470a97311b025dac0cc4025852e0ef46b58b4d0a6e43b4c0e90fd040a009424781d3051208fc1888f40848f159c0004243aad2009a0ded1e509ed040697588b3266622dc42e883310561504308849d25560c2c99889e70a6e240c1e983d503ca110ca3786b7078e20742e540fba726073a04ac2432089009e08081c1048e06f41118001012a054c07d809701ee498401340fb81f6091c0e08101037a088c000809502a6496c2ce9821072a48d418d853704ce2ebc5dd8ba317061b64210862523ae31145af426781f60e5435b94d111664ccc7bb410181f60704123822300021dd492d859d05d20402123c6cf01f60e540e0925b048d025692580430a5e023c04a85671db9091e2ce874911664ccc9fc8100804f03ec0e081bd004e400c557822124b655ec3208aa4804f03ec0e08395048e151499d81ab116622e414693330f7e1cbc0c280270172496ca0a8862848f0a0c3af925b0d6e187429b859d292903ee0de826717ae0bc41238bd90a3e03ea123c2f1037a099c5eb925b1766091c5d3841b03822efc91088ab115220cc435885504fa1b542a1852516ea64a42db96ad29aa0f442818b6285e306f41238ba70382496c5d986e317b2488445586ed10d62f645df827d97a2659c080426784ce1b8c13381bd03822efc92d8bb317b220f43768bd084cf06f492d8bb3048e2e9c0e08bbf0a8611cc5b1826717b2488441e88ab1f0e2f42133c6c50a3e134c23583c30b6e2a140804247837a07045df925b1766492c71e810102a61af49fc88ab11524e9c435885505e22f5cbea8bd1069e091c8b58267058a09f471a434f8d4e1b3c36f98cd17b10bc60de810127f222ac43581c1177e496c5d9870b32ba2f641e1945532ce2a1484e8bd085d30e5435e93f913a2228c5dc921926750afe45688bb24750a861c48395072209f49168b6284fb0e541c68b848447088c1c1424786360004111831b02dd06f613981bc8447464410241cf81ea073a101c037212100b627c966d005a5a920ebc6110c1e0a820ced4bd0a52249207ac19d00762c1c0eb854101e9075e01d81d707ba013c0ce8b0716aa17b401d819d160e1b640eb83dd009e20ec45b864304060fac1118af712da03d2111c03b03ae0f74027819d160e1b6421092131ed1075e0eb925b00762c040ce8b0715f2004404b92eb116e21acc6e8aff2faa2bf20ebc14924b6067401d8b0715f24bac45b886b16061374aa4971f15fe210cca98afc833b00ec0ce801b1601067601d81d704461b74cb2819d0021088e0eb865d07c5075e01d83eb009e0f7449984a6833b46b404b40fd87d600ee04a825f01ee03f41f2803b0a9a073ca3083e907ae073c918854307de47ca07ec559012b03dc04a804f0382073c1e0841d054203f41f485bb11fa067207ec41d078242b42928008812b025407b877501fa496c0ec40fd81ee0a8407b80fd033b496c1f240fd84be03dc3ba83df0782005c4599237009e0e3c07e800931a650ba07ec51f0d8e03dc12f83c10eea0f7c02c83fb002e22dc027860f0afa118c1ee82070c5a21749d385b72fc60a3413b8009053e1b04a5b824681ef005437880f7033a03dc00a827d01fa075c5a440fd84fa088c07b80150a3e2cec07e8f752db109f68b78223853e005407b8001034f1bc40cec25f044503de0d3804f071e03dc0ce80090a8e0c620cec04f04fa2cd41c785d5033909f600b88b326664fe40d38461009a2c34027801711664ccc1c7923731a622c20d3c0f7034e496c58f801711664ccc10fd3f91635069e07b80150de2069c46c82230129069e58f8b25158a097ca5e827c81ef07e400ac1a7009e0054103821f24b60ba41c7869d15761b4415f82c7001203dc58f868523f6073c5848441267503de027821f05d21b441c786b70c82151ca2c987302a603dc925915481ef087c35b82e90da2013c1c7864128b218742a39493002a03dc0d342e98546000414f868505460ba4000829f039e126c455886b05e10ba698380148547097c0c8421f843e2d3417487630546005a174c1a7002a081c214821f169a453c151c8b326664fe459b421faf7e005603e804f07ba069c10c821f11e606445a68001053e2cec00a85c2843f013c1ee85d3043e1b447b481532496636a10fc04f07ba174c30b8b36834f069c0dec25f02dd069e027821f156607040e7854530e6054c29881a7037a2ab20d3c21f156607040e7933b11664ccc0b78775155e48840d3421f82de0a8c0278e23069e22cc3ba821f03210a8e0278e23069e22cc0b7831b0de2088c10fd33b0382073a0a4c775012903de8e38b0c812b09dc13e404f812a0a8c57a82e9012a0a8c57a86dd04be03dc1fb804f24b62b9c10f8aef009a18dc0a482b90e2a15ec26084bb0b6e12642618bfb00110a8e92d8ae7095603de57183f7012a1364577804f01ee2bd437084330a2d013e04a804f15c6097c57a877515de005c459933309520fda027d25b15ce02541fb8ae3001e5dac151804f15ea388c3208547264e22cc0fc933315de548c2938008809f2b8c04a821f0dba4e8c3b4804f07ba0c0457742a38546153457a42a38ac202540dc8aef15c60fdc21994bd0011085632e8496812b085457383f7012a2bbc57886b7330a228c90c82a3039e4bac57a88ab10d662f4576864f04be1b949e142a3812a2bbc10a804d2b22)) (q (ReplayFast.packedGroup 6 0x6e632e81b8874719741d140f18cba03c209ec65d02790c8e191807c80c7018c03e4049809201f2059c0b300f91246248807c89571cb403e405580aa01f20a4c14900f9114e32e84528037006c03e41fd83fa01f2254d15300f906de0db807c833f067c03e44a78cba5e5a0d1c65d03451276885807c8027004c03e41f983f201f2072c0e500f9057e0af807c8327064c03e40a7814e01f2104c20900f903fe07f807c893760c403e41298cba04a20ecc65d03b1126632e9770892f620403e4087810e01f223ec47d00f91096212807c892b197424a42d985b201f223dc47b00f90926124807c89173dcc03e4489a06201f223fc4bd00f911dec17807c88e7177403e4471a23a01f2235cff100f9031e32e80c688d361e403e44638cba161a221d6ad00f911064c7807c88533c7403e44179e2201f2209d1fb00f91016726807c821f043c03e43f78cba3a1a1f1c42900f90f86731807c856b0ad403e43df882601f208bc11700f90f6ec2c807c87ab478c03e43d38cba1c5a1e4d41500f90f1e32e986e878711dc03e428b8cba0a2a1dcd4a700f90eaecae807c834b069403e43a58cba63aa0cbc19700f90e3ec77807c871b471c03e437fa34201f21bed72f00f90dee8cd807c86f3466403e436fae5a01f21aed6f700f90d6e2bc807c86af1974a694355a48201f21a7d2a900f90d163ba807c86771a0c03e43358cfa01f218dc67300f90c66338807c862b19b403e430b8c9a01f217cc64700f90bc6313807c85df189403e42e98cba176215bc2b700f90abe157807c85cf1a1c03e42c5897e01f215dc4c700f90ace346807c85631a4c03e42978d6e1afc14b429baad2101212fc33b066a0a5a0dcc28b04e6097c61985430371097e2a2854724b630820dcd25b1855029e0dc80a6828f097c01240f582fa11fa016c147005901ae07a806a83f71b64827414f83f6053a126d3390842182a09bc2510ce901f60e0807c81ef0e34914407d81ee04dc68c925b1ada01f46cb93fd11664ccc9fc8d8681ef01f412682e701ee33d41c6803b1b4e04dc30b86bd27f262b445582c5058e21ac8ef8ca50ec614946d999671b5d03de09b80f7026e151499d88b326664fe4159424d85aa477c18d813705ce00043b18353134e0934158812b132e0a6c459837526664fe462a8c9285630b548ef876324b635f41588ca5245204dc40993330a46122a158c46105aa477c18d80010d9a14941ba8db3092a0f5c1cf87ff2389093616a91df063604dc17380010ec61adc1ca824d189224a46d9925b1afa0f5c1588375057622ac7bf8da685630c6c3b18ca505620cdc88b97b523390b9e69b854524b6343417382d523be1d8c90388b3266604dc9fc8d2285cf151465b86ab026e0c64634852504ee0d1469542bb9eee04da159c1371b46338a158d25b241e4ae41f684090a6601dc94684d4853704dc0138b90819b033454541378382496c09b413d8636152c8e8413786fa0dec09e835d0a821b6409b829b02a60d6c1ca8c4531720de445c88bb12520e7c3df878306aa06140c189d70172047c0dd832505020cc414683aa827b09cc09bc35706f60a6c1ad837d0a860e341ef97bb0f7a0de4159971f026e0d541ae86db0c7a62e4c46813d116e22d435183db10d620fc13b88a109da1d8c37a8b7e826f0d6c1c6837d0a860a6c0a99307074a0c6c09b916f07b650bc404880b10d61efc0c1811f11ae2dac7bc835485370df414d835d0dd209ccae2825f06ae0e9497c837906f6150c3de83de8537496c1bd82b106ae19041be82bb05360f6a15dc37d0c82150436c835b072a1d3445b886b04ee14941aa846911410ace1be83d107ae48441aa42b18c820df42a086d906b60e543a688b70fce0b549c98379298a0aecbcf83db18aa477c3b142a18a6226ac299429b827a0f7a13ed0e51ea605fc87741d583aa13548c8811c84d71b4436c828284cf3f1c7ed8fd127fe2a220c7c7a50f8a063a122d1cb2389066626e99450a1d05de3f688d51aed04961ff812482831afcabd95b30dae24a459f408d811a09aa098c5c709e63c3a083c2e720fd0366238836281a705f46f140a195265bec0694005814200ec00280a121ca136c917923d2e463b0485f901d072205e40be8f5321de105c32b836f091243a46c690e707ea036401382dc81b30b7c06c821b0536429409882f91f9900b60f98f26800b439485f84db000204dc000831b005a43bc0bb817f14fe3d4c3428091020e05046c68351287a0014a0c81f3041e12dc1f0402d80020c6c7608141061a0c5435386cd2166094c6c5835121e200b4b5681f311ba439c85285970436009c16441218dda16ba050c4db014233140a3928d1db9028687290bf1d82136cae28cc505f20bbc12290a504360a82031c2b10566018c28e857a804b066405082670abe158c18d85490506152c6c0802505be1b3429284d71b6e1ffc8f283d7221a443c873902305ee0bec09090d7215224ac0ef9348804b360469d847d189a0e4406080250586492a133cb4d077202840cc8263189a34ec1c8981d0a5d055632e831a81430c6c69d8b4d077a33e40cc81550142099c2a4855f0ac60a0c13e85371ad6492cc17995d24b636ac899945532c607c45ec91c7074d09f6876906921fa0e0c3e483a684cf2d341dc912924b607049114199969a159c1dc856f24b6) (q (ReplayFast.packedGroup 6 0x14fca5788b71066082c17882d506e6017418d831505f2159c2b18549073a0f8c91e815b015e0864486862f178a2444200808101ca020c761905b2a39020e21f938516122c3c3af8083019103962b38bc5122207942b1890d080218bc53882f1043200bc1f7860701ca066c7618019087e597c52887fc81cb4384a9a4081a44e0ca41978d8d0162066a01ed0ff01ea058a018c63124c200c43a288b32666548c1f5841d07260a6419b832680632c1c1e08399007900aeb91820b08d20dbc178808106ba03940fa8425006200ac414819512ee04ec2b9960321be1bb40db89ab09ea233a018c20b26a200c421240e5884a02bc6c68f66815f0dd405789a104160dd40df92b2815f06c41ba80af02aa03940c0820b08d245c4538979f25660dbc0bc82f128ce022c08188771476065c018868500f606b40af855f05f20c7c0b281dd81b605a651c8a871cda05a46fe90ea836302bc0aa82f1063606b20c0c3750ace04ec3dd976f028a26820bcc31123ca2682057c375000101f60f992c680db60f41ee40198ac6105c03e83dd150e29c41a2855f1cda28e4952896900da00647a789cf018223949d040199472157c7368563082e01f41ee853f068a0a8ca5788b90f7e2a1c53892a51c62006403681790a9602ba0bcc3dd073a2a1c0b68f5d0dea0f6c03c85cd083a17542e740af873a061405780c10da22c820b2d27707da01cc2d540af94e225a462288d3274102b6057854d01be00842b380ad0a5605541bd923d05aa0bc402e82f906365bb43ef815f24b654542a4853f04321354a9a8a51031a515419580db1b1a54742178a8721e2031c07fd0bf14e2079407f87ee818f031c03c40ff94e21e2c41c84af12d1031e2c985bb12ea272462a8a62815f022c105822f21ba013cbdd8304815b037c36284f70d124372010c0af01be15ec045852b2d0e650c1e5801d0a9218b407396c101fe02b426b95350d9a013c0ac820b28ea008493f80c7119d03fe073823f24fe5b3c07e82d2815f037c2bd96870a56650c1e6862d0116029c00080af001e127206fc0ff01be15842af90f281ff15842af80ff02ca43ca07fc5610a42147c28e855f0a0e153492d85332496180407f8d5b02f21614065804d24ca2c5a0bcc55f0ac214cc6ad842d0a92496c07d80ce82cb037c2b085210a3e14742af854d24b614ac0b281790816506c1fb875082f344840988361074e0aac103800701e6198400f912f038e0904156416581fe0bc41bd82b50562180ca1482ac81bf15842af925b2a2a037c11f84f30b8e03f6432845902061b341848d7681bf496ca8a85610a42147c28e855f0a9214cc925842d01be2a2c787811306420c7415089e51b75037e300840501fe5eb205ac705039d0286a8a90dd108d019e0d490e480af4c7cb98840d0ae1013e02b80671c26013cc89829f00be04fc12380a1263e5a1a050c255014202d40bd8fb102ca3a6a05acf3302ca39ca050cf8302f640fa04cc40f0561025604a828f1f4e05e4829406780ae38ec027829f00ce03f406f81dd016a496c0da95bd250e4a34564810321ba060473684db00ea32d405090bf19de432c86880990362078c1499533214a128401b800109060d020eec1dd00ae013c14f806701fa5eec0da95bd250e4a34564807705d20c9475b827109a646bc1e741dd80ae013c14f806701fa0d5c94681b481fb03f418580b500ce0a7c08540fd80ae03f429580b500ce0a7c02781b51592040c19e818102ba0d6c0fe857a836b3314872913322e206a6ae9901c8303019c14f805702060cf465a828702170e5c87240fd80ce0a7c02b80df84fa33a48a840b5ab8a019e14f805700ce44cc8b897a701fa037c02b806722e244cc14f97a70a561cf4085808b21ba5eec71d83a706160dec8b096f52efa02d4038806f01a242fc177841308fe06c41598279214a3f7c12981dd0656496c2af824f0301037e02b804f053e019c89991712f4e14ac39e810b21ba037c0da8275045606a20dad7a721e6055437e8563083d037e02b806722e244cc14f80fd2f4d019e14f804f198a019c04cc05702060a7cade8cb52f4e0a7c2b190f280cf015c0818cb52b7a0a7cbd3815d01324a1c86890cb251a01d403b8ac91cda0cf4bdd8e3b151a43a403381b1214a077c06f90bf0a9a496c45781b5074e1984b8f884921e106d601b854d24b622bc2bd83a707ce057c12880db0fde086c76040df80de01d406f81fd21e5019e03a80771b7a06d40f0820906ae0f3c03384d283c308dc113875b1e29060687590e7011240720bfc0f502fe3ce20bac1e11ebd05ce0b98f5e829300d40b081e124de418a02bc29f00ae013c1688057009e56f451491711db9015e0278149053e015c840805f237205147dc4057809e015c0ba8171827e017a02bc04f02e23d248b88181028a015a0c0c1712c5e3d220b8c04f02e2017c09f81451e7a45c4864417582ea05ec807414d829a017a0a4c29f048d03f63ac8000808f011c0228180809f08540e7838f009e002410a80fd0d7e0524163803b160e2c0c1cd88d0842b073c10a99012b4622bc04c941681b314fc06c931f0ebd036606c853704d912de295854d096d12f61fd805907d50c060dc826e81e30944078830089770a7424c8006896f0dec1d340878a3e055404344b3840a48ba258c331023e4c4203ed8c100f9) (ReplayFast.packedGroup 6 0x9cc05784a7000e00f4925807e807b042400483dd007a0a640234081806e0554030c361000100fe01f852e80af00241ee81d901965c44008403fae620a2c0aa925b006e0e7c057820b06c250a40ac806100ae02042ba803f14bd0206253813a80af035c353931f0a5a17ecb1a80810aea123402b4081acb24b1c130407f80be051403782bd2a3a0d84847404795760faa01ecb4d160e5c441e04037a4b600f4128803705aa082c1b98273015e02041ce81c1012a0d9c02399132f6a5dac007814d092601fc19281d12622342463087df039a39442b38244808f09cc01e8081038202541b3839d21fe02bc105923d05aa0dcc0a9803d04a20a44040839d04e6070404a836729320554a5788b90f7e086429585630abe11c40af8a7102a601fc0238183012643ec8609101137a04d41544095815e082c16a8373007a02041ce8273006e070403f864304a2054c04c97b52ed6003c02f849303a204bc1928329032a0734367988f2a9e22cc45c828d05320a543db87bf092e0274b43816702d64c7c1628035012a159c8e4818524de471204cc2d506e60e740e0807f0c86094414881530586024c88180450176055413590fd311e553c72588b9051a0a54198825f0f7e02540c18bb5023e14ac2b1931102be43e45e280c7274102562a280d88103070401e82d504160dcc13980af01020ddc1b1839100fd020601e820b05aa0dcc13980af01020e4403f8d81190e48a4409933327f235ca03fc2d504a20a440608f551f225ed4bb584930ace15bc98883ed00fd02061398d1305aa00f41288291010209cc16a820b06e600dc69d8d1f007a030429b8d07232a34a49fc88ab10d6659c69886ed05f2489c0aa83a50b463eb2040c27305aa082c1b9803d04a20a4468980c106ce62ac7d385671ebd00f601e80af0416020404a8099088a111c1df888b07c5026604a803d0102082c05782970132303c1f186d10601026601e80950102082c1ca83e3037204f204ac03d01020b54105837302a602bc04c8095015202dc1ca82bf0f821e0c0c184b1075d02a604a8037007a02bc0408099052e301c60785471f921b4429b826f180a0be48ca4095806e00f4057808101320b54105837304e6308c04a80a9180e303c2a3957b0c2e302a054cc23015202de2a2854703823082054c39502a6086499382bf11661ee43e08783266606140c183af07624fe406a811f0662078c1468325054a1f7c3f58497013a059c0c790a7228e159c8a54099888a111c1da8abd077d025661181b9012a1114223888b077d025614b861113a20254abd80c2812b661445192190c220e549f993fd157635d2040c263010202bc139854b0a7e0a5c494847d0c220b9413789d12af61b5c1ca8d2c810324a416a820b06e6054c91e8273015e020429f854908a211f42a582e50e8a22dc4358095076e0f141ec98bd070902560aa83952a9e5264146856503460262040c0810cb224a4105923d06f205540e591a3045212d422e89e523a6482c0be912f0972415a040c273015e11f4494815501020f6420383950a8e4742040c2e501020ccc1db83c50d76151c90385bf116e22d447e886b10aa383c1c24081872a222c8e881c1044900f610582d506e609cc057803d17de304c1d08c4d01020bc404a805d05f2310c70c8c3a812b00f4139820b015e02041f18c2b012a150c0e08c32812b4b2c16a803d041602bc139803701020f8c1488c4d18262fbc19b83a1232a307c29b8095233e44a46c6961681030e846098c4d052e2fbc19b99851152215404086f90b8a30ea040cc4d0daa0a2c619403d84160b541b98273015e24a423e8155007a0d341bb8381077a0cdc2df86bb2fda5d6444e81bb0f060ecc14697751b1a0fdc8d2403d839602bc23e892904e60a5c308872b115621ac01e852d1b6e15242a582831b025f546d5403d815e0a5c105827308fa184439588a910aa055449482d506e6098c2a4854b007a34c464f8d91066e07ecbc186f8807b184439588a910aa22ac43588a52fee38ccbf6828d037602dc19884a3050100de10582d506e609cc057815b006e00f41ee81cb24a602a201ec2510102033ca1e96f30cfe0f8c6c6815504ae2c1c1f58abb160500de13980af0012082c16a8373006e00f429f80a907ba02047c880c101ca52bc4599333020a548c09e83e4820b0f8c57c90b1164103960408f9101822d3458383c1164a5c441be40a9801224a423e80a9169a2c1c1e08b43078e1aec19b95230da65412054c0a907d610741f486bb066e230a054c6350c22050201ec9412f6a00f4040826307b902061288105015100f64a09913001247447c88ffb232e05ec1709049229629ec1838138806f0b54105837304e605540c8835507ba0e7401b856d0abe00f40e09658806f09cc0c8815506aa0f74321839d04160f8c91e80af05aa0dcc0a98081085e126c1d591952b220b1411c823f28aa0be418a860522b222e43df931f0ace00dc041c11f030500de53880db121a2f1448890a70c0e12bc0f2803710721e2c097928d14a10206139819102aa0d541ee8643073a082c1f182d506e6056c0578009010204dc1f28b2116121b443f0408184e606440aa835507ba190c1ce820b07c602bc00482d506e6054c29f8549295e498445c87bf0102047c0c480c107ca1f84584408184e606440aa835507ba)))) (q (q (ReplayFast.packedGroup 6 0x442b2853308561104b6790da81870044070840a810b07e401880110a92496c2bd8085039e006403081db00862a2c1908222810b00dc87983612a92013c36695f309a500c628f80110aba15842af854924b60214018813101765064a0d807300e211acaa3847281770d0c01b81ce806300442af855d010a122c018807d016a14ca05bc1191c0102d622d8000810b00442ae85610abe496c00d804d080a015c018813080af496ca148532806300442af855d00361584018804a809b4a1402581310063021c00080bf1515004e5cb802706b1004600880310a5a4c7c2979731009a004c02b99130a5a0044018931f2e620134009976b0d9a15b4a26404d8ad60b8c206401180625dac98f80110a3e27bcb9883ce802314bc008931f009e1b34bdd87b302066362008d31f002200c400c849904e614bc249925b00f605541d1800d000e01341cf8b5908a61254231810114f1013600c849902aa14940d180b6802300c4342807b0d0a5644116925b320205c4004804d002101ee027801902aa03ba025c085009d00c60e080bb0062496c2979515012250a424d973100f602d4025847b0d4e636205dd25b006214bc90485730122545403d81cf2f7632d402784f10206380437f815480f714bc92d8217006302ec01880bb2f4e286422d836100f608fc07e40bf88b60d8424583a680f7286471d81cf1be2040c03d40bbacf614bcb2c94c700ee09fa05bcdd501a6103a056c26b0a8a0614b5e8748815314ac00c9549009e1b3406f80210af6134c6de80a5aed60f3a02cc03b00b210cc0048375004d027625d80268133101c06083be812b139c0c340378226070c6ad4031806e00c2025c04b009d01f62fd808d00f9024e01383fa810f050c3668685064247b2042c01901dd020e0e78685009d01fe8b7804e80fb11e4202405f82aa171a023c13f0316039c2498487039d00de0bf8036807365ac87d403781ea407a018ce4f21fd00ae70e9171210900460ec801108662c5a00cd25b006e0e7c1c482730072006401582a32b4609b440b88b3266600c458183eb2442492c57b403184e600ac01c82a30032568c01b8389073e496c136881711761e0c45a885524c202bc0048031008e107419b9929075a16dc146852f0a66158c2144047806e0e7c01c83dd24b602bc0048273003200acad1926105460e24136881711664ccc02380c1116e20cc3f3864300620a5ca2c94850fc217ac2f494830f4611d406e83f5095e20dc40f853a808f087c1f2402b806e0e7c01c83dd04e602bc004925b071200ac0608b2516420f9457c9503245100ae16a820b00320dc401c80af001200c492d8037073e0d4c0238e070056363418880cc80570b541058371073e0d4c0158589019d00ae0158f4c808f0024bda94df1e9a00ac0a282e3007b5dbc202853280570864ad08f351ed603e411f82331cfa02140038da10f26055a00cc03706c2000400c976b006e0d840a9839f00720f7401882f124b609cc151856d0ace15bcb98813b06360adc12691eb2c2e0f3c375826d24c230646228b08803300dc92d839f28520d8401c8031015e00acade8ac9250e4a3403a806f007a0064296857314c20b9c6ab401985e2082c02e852b06360be418a819f0bce006201eca5f0af6045c01f402b806e0d84000803105e2082c015831b05ce0cec02e80870ae500ae01b839f00720f7413982a30c86496ca14836102a602bc01882f10712082c125802b06de180417c8319062a1f7c457826d22b222e43df803d062201f40568572807b020c00c97a6807300c4178925b006e0e7c057820b007a01fc02f85490ace158c2af803906c250a40ad805d0a560c6c17c83152dda067c53881650fbe036c049804704ce42fc12d8fe2808f02bc01b839f24b600c401e805f0a92159c2af803906c250a40ad820b05e2017418d82f9062a14ac0cf856314e20594b7687df01b6011a049cf33008f56f49438168807300f402f856724b600dc1cf8389015e00e405c9171008d00e616a820b06e200f402f855f0ac6159c2a4803105e2496c01b839f071202bc10c80932b7a0a2450d85330c0200e419d823303ee47847368e1d1f7a011c546820d16ae447c0228dcb040605b451993a11d5e1e5c05f843f014900e629984292b7a29745388a1b062a057c8a4837f085639b470e971d03c6181c04a913107e63d5c257803926dd025618a83e081270b541058371007a017c2af85630ace00c401b8389022208e426a924b0a6610acac1842880bf14bc92d8037073e02bca14809300be0e2408895bd0949024e01e80af05090206086814880ff043401a803d0062496c01b839f0712082c10c81c100ae0444a7e805f0ac6157c26a953528aa01fc7b3815f084a14cc22180db06360d84a8e9673015a43c421787df06222f240f580fe80ff01cc037956d2d7e14cc1b080ac80bf00c401b8a610a5a14bc074860106c200aa02bd76b0ada159c13f40478222123c86c8200807f0bc4105836100ba3acc16c403d8002496c01b839f015e116401e97b529be053402f8145027e00fc2b282f31246371c11f82391c16011c83e9015212641cc0928fc2808f05840e2403f815e00dc22c852e807b381c4f9403182aa496c01b839f071209cc057803f0a7e1524040803d1c0e27cc00483dd00ae00c48ca403d8102055401b839f0712) (q (ReplayFast.packedGroup 6 0x2244193840301922bb2012c34b07ae0cfa011c2f90a4a53d409081bb0b6e0994c9483fc801700440028395003e004c2a4834504d661ec45d8783116648dc45b88330c8214fc92d8023004a11d400580ab08aa149407b8444801700442a4834500460014320853f04d661ec45b8833003e22cc91b8395004a11d401483d1002622d442a886b0abe158c92d830b0016100c48482d724220dec157820709520e1c21585b70b36436cc9481bb06964b84124400b802215241a28023000a190429f826b30f622dc419801f116648dc1ca802508ea00a41e8855f0ace158c92d921107ae0f441ca987b11721efc576890905920dec254842b21b659ec005402987a21d7c18783d70051009620c841b0a660c3c15c815306f6220c1754023802200141ca801f002615241a2826b30f622dc41986410abe159c2b1853f24b6006401186cd09ae134c047967b28aa009423a8419083614cc3af815301590096320987b116e20cc45c87bf072a0094015875f08760fe416b849f013e061caa78b7f1d92078c044402b872a61ec45c87bf07ae002c014d21105d9002e0c38e6109ce002a012c43d061e0b741ee841b013e11d404a8ec88047007c0098011000a15241a2826b30f622d442a88b71066190429f925b08fa0c3c222841b122e11d42db83d108aa1bb4221401f802600440028549068a09acc3d88b510aa157c2b3856324b6007c89191190016119c225910f243e51540f382fe803f004406080b90a920d142af85670ac6496c00d801f088e0c2c01186cd09a65154012801906f60abc1aa8f45058100961f5844b089a023c04f8ec708ce3b1200fc011002600142a4834504d661ec45b886b00220e542af8567068a14fc00f804f0032081402190e516fe0874295836902bd007e00880c1017a011405c855f0ace158c2a4925b0d9a135c269967b28aa41843408525061201a437a801f087622842c9401f8d9a0c2403483391cda4a9c2d686cd0a4a0c2418f80690dea0ce445081af08920cec18a812d073e62dc1c14013802200142a4834504d661ec45b88330c82157c2b3853f24b610541ec841b072a007c237847501720264185841d002659ec01186cd0232134ca2a911121ee38b421f86810a5625dc762831f01660902011c47d009d007e92d80110a9200142b183450ace157c1358415003e0a0c1e8846d09ce008c9088098804700441ec839530f622e43df853f030d007e891800ba23210fc21c8ec922125454a2a87d8800b002c1a282a30036009400885670062152401180132cf600bc366811909a6001418d83350676023400f868112ee14ccab68dcb00e60f0c1898fbd0dea00aa00fc8470a5614f40334005802200c400583450ace0a8c009801f0009004e26b86cd009e006404782051989001601183450546006c00885670ac61524b3d802f002600a42058347108e244402d951d07520014b2f8050805300442a4925b0d9a134ca2a811905be59ec00d80d100825454014852b285232d4128974506f6597c17d8e6d00c2485c02d8eeb054e3bda030cf631e322e7410180891f5d016e683853706ed00a61a18edd08f60e5a009c0110a92496c1a28567004600bc36684d328aa0464b3d8563003600a40398041002655b429940138022159c92d95152182006c2959429196a5d141bd82fb1c2e004a020c0f3108e5d4c05780a0805300442a4967b24b6102c1a3890d108e5474761843f20c2352200fc0310016008c1a282a30022159c1c48029005e1a040208313003d01061a2802f0d9a134c03980412a920f3a020c07300220d142b3802f0ac6496c00c808f01e601041cf94288083496c008827b023214cc1af80430bf6180421482fb1af2068416d402f809e4a3400c8205008500a626b86cd009e00640478110803f004420580310016008c1a282a30ace006c017801f00b600640478029251a0102014c0110a92496c01886cd09a6002c00d85630046102c017801f00b60b3c2b3967b14e255b42998361029607a4952802880b7552402783a70d9a0c2c0e3805a805f0044205801b005e552402783a70d9a1a04185831f00b7134c12083e0805f008c1a282a30022159c00c808f005e056408c8041840a3b72017c011068a159c00c83f10a9259ec2b18a7124b6075408e8411059e10a429983612b364a7c014c49102d1008e1a282a30036009400885670a9201dc03a806f005e0e24014967b00460102014d47f005255240588110808305440278019011e081476e90eb21a214ac1b486f502be43c2017c01100de102c03a8077005e211ca8e8e1b0046046c0278019040a0192017c06f00ea01dc00885492cf6010426b947f024e1b3402d8029005e552418380b106be006422b8cc4801700c4008854924b60184005857b01760aec75994190b8e59ec52a81f909ae073c02ac019008f1b34077400b808e5a1c00885490926496c0188565014e030c030801b00961b3426b84d3028a5154bb7846b0562001c02a808500324acc4d480130016401c8ab84370752344c90b89fe810b5524ac140478022030c03085490686011c71b4061802202142b28061017e14cc15e8405018f0514bb740bf818e018404280110aca006cb4380bf2d9e423a063c0850022159400d80ed080a14cc05f800080c302140088565006215240e780610a66031c0768404818f) (ReplayFast.packedGroup 6 0x41845e281e52f09008602782c10a65007e00f80170032004402786cd006e5dac2b085332ada134a00fc01700220054054401784ee380c027400d8d5a0ac2003c007014637542078ceb01b604cc01984fa80133314b1281a88007003410c81c1039e002404b8002801b00840e081cf001207e400c40098382073c139802500120fe41e083eb097a151436c83950416007c8e882d506e600348e480170cc206aa00bc1c1039e09cc00483c1097a082c00f83f907d6005c16a837300521b8c45b885d10d618d40cc83e91252075c036401f801207040e7827307820fac00b839f07ba0a6445d8783072a0ec2004c1c1039e0094000800906c2007c1ba80fb0251007e01281c1039e09cc00f8b07000200241b0804b27260f7428f80f0801307040e782d50382073c139801f160e00ac012802f0012012c1b695230a3e22ac078886b07ba1b8c4949033168616dc3198198805f07040e782730442007c583802528d604a4010809d04220a741b9800705d2531c89685c701c6102a00fc02b0a8a4d044599333003e4fe457e402b8382073c1398b3115f6007e012801e80530fac25e8019007500960aa8277009e009400c82d50a3e07ba012c025001200ac219802907ba2a84b8c8afc8057069c03d40298966013a012c04f04e612f41e040238826002a00ec57b07be0ac40a7804912f5003600e800d0aba06f200ec0150aca158cb7d85c7003a000200fc0590001003600a8083003e09cc00c8097001900860498aa0801b496c006401f858a001200ec3610a92073a00ac5630aca005400f80211c02022c075927306c25eec02784f1003a0c4c18140218a92005400f83612f765a2c027854d0ac65bec2ae856523ca597c86e82fb00423b4452c828d1cda181c0198b9d224e51040629116804314ac1b0800711da08ec22d401f8ac6000200ac5632df6159400a91e50b8d00562ae88310ac61594700401388ee002a002c011000a1584001804f2a921b3405284d2800b004c001800b000a00442a4806b006e00547598021011d005600d90f31c0229542e3847b074d004e001800b000a00442a4925b2a2a01f40618533012201ac02780b702b9000e001800b000a005401180250026030cb678395073a03b41e48446802b000428f80110ac2012c00a8361010e14cc03e801e802b00442ae85610a92496c05d81312836005415840138006004400580050a9214fc92d80230aca029c13580190e9222e43df80252d9e03b4025846b080a0ac4366853309a6054ca2a89a9030a009c1b080130ff610c2013c2cf0cd60daa012c0110046159405380190016011c26b40238022002c2a4857b0576102c011967b09ee015426b40238022002c54585c7007e02d2001c00b000a000c0fc800100220e542a4853f04d600643a48027116a22cc095861f107e4ccc141872b05361ad434b80130a0e15842ae84ef023e007c205801501c60ac200fc1230261004e008854924b6135c269967b0236515412283610a6617ec300807d15165dbc1a740038016004492d801b002615842ae851f0a42000c15880630099000e00280110a92004c28f826b0ac2141c005853f0b6e44ac00a813107121d2445a88550dee000c58140158a3a00442ae80df0a42147c03e840b09d6015c2998071061611cc02580b52322169c04d40138016004c0c9884c8027004400580050a9214fc135801900261904c3d88b32666005400c8a75003d004e00c925b19f62e2457c808f0cf1002e00280110a7e496c1a285670016004c0118d0f19f600946578019171233ec57c808f0a6e027c76540258c3a0e6c733853715f1008e0058005002215241a2826b0a7e61ec4599333004601ac39782b91e2e3592011c011000a15241a2826b30f622cc99986410026002c29f8019002a29d4320853f003f55ec581401594ea21ecabd80028027002c00280110a920d14135855f0ace14fc92d83950e9222cc99993f90026005400c802704860e2ca2f82830d6a135c269967b28aa2cdc39781f1073e306a00ac3950e9222cc99980148027004429f80050a920d1413583950e9222cc999800b0026006400ac015072a1cbc6b282b88027004429f80050a920d1413583950e9222cc999800b24b6090c43d8d450a6e2c82005c011068a001429f925b00160cb41db8407132e22dc45987dd246e004c1da801f086a006416597b107c9007ec3883e48027496c00583b7000a004429f8345080e265c45a88550a9210c4135855f0ac6004c21a801f059625841f2401f86160bc41bd82070952017421585b721b664a421397490909004e92d83b700220d141ca854908620e7c1919393066a12d40a980b90159002e00280110a920d14135853f24b61904c3d88b71066007c005844b083611d41e8846500264844223401385f21904419847507a21c8c0098019089a480c227401387763e7c132400b802200142a4834500160e2c0098419083614cc3af82eb02a600644db82b880270014008800b0716007c0098549068a09acc3d88b510aa22dc41986410a7e11d41e8802300320b5c1eb82c905f200942928348804b245c2db81208047001432080110a7e15241a2826b30f622dc419801f08ea0f440058251072a004c4599237116a21542af856700360e9c0148023004900a61ca86cd09ae01acb3d987103e2100a012c025066e))) (q (ReplayFast.packedGroup 5 0x2c18e842105de108c0db815f01023f1c12d826680130064000852f000e0b4410282cd0d9a0b7c3ea965702ea074c54b8161201a00240aa855f0ac6043c833874f29f60ffc22f81c90f5250ac41384ad022a11848bf8f56800f00042978549003259ec00383831dba595c51440078002006400396571ab600042978019000e595c9c984810041001e00080191dae001a004c001006d001e000852f0a9259ec0e98201041a05b483780010a5e05542b18012800300040084005803203ba000c549002a006c00c852b02b6496c000800502aa002c2af8567002610bc1ea82ef2d6a595ca32842300e201bc06894c714a2181c00390bf001243941b4818d034a057c1a882f921e24a948688f2f21d61bd4161814700f2173c2e685d50131001e3038a510032081422d8365044605dc01c8bc3122224340af82f5062e4a8c01a8e4926e50016000801b02b214ac00a8019000a081422d80070af6593c00f8e0102b65d4cb2b946507aa00740bb401f8032017cb2b8e00800f0064002822300021584a9a40058002006408390f28003006400d80150a92007c00091e524b614ac102845b05ee0b7c29280232ed65b0c2b096b7028a5dbc1f68607000a068c0038436800b12240024023840a149417d845b23ca496c0ad857b081207b41078052803f479492d801b02b614ac2a4801500320554005855f0ace0bbc009995b313a108cb5a94650c0e01c403780d1251a149426892a5003e116c17d82f700a200e45e28e6d171a1bd46fe401f803200540aa80130a92002c92d82ef084614acc4e855f0ace4794cad96b500e201bc94685250036056ca3284d102b20bf410980d1004e065401681dc8037004400a801b21ba007c010c1550025007e00c816e8037013c00c8383002206340da856702dd0066011801b21e6008c00f8017003200442958021003605541bd84b70215008e008801b048d008600d97e700fd007e00d801f29ae01fa00fc01b26a6006c00f852f072e0e9c7eb401fa4b6006c9c9804f003e14bc34280211dba5cf42b38565033a068c84780c70d590086a8a9393009e1b3400d802101d208d411e8f6710ae09a44714021aa2a008453794a4804324e49c9802114de3d12010d3930041007e9c9804f040e006c15783b90616007c25592e1063e0b041bd401f840e0f8a00dc017003e055400d82070045006e00b801f02aa0094297801b0ace158c2a48019074e0e5c475967b108e45c40094025802e007c0aa82f10032013c00d80050022005492d842f09360eac118837f084262741c685670abe1a0425b8239047e44cc86e88f9062a24341cb92a5122207fc7cd8a510c0e) (q (ReplayFast.packedGroup 2 0x429780070ace003c00c82f301ce49fc12c8d76800f000400389f3000214bc003801905a20e0c10286cd00120c343ea825d2cae15240aa800b02e623ac19091ed00ea01bc0d992668017496c29785630e9e00641688383040a1b34186855f03d63f2c9c987d504ba2774bb181e32cae05d42a488750686) (ReplayFast.packedGroup 1 0xc00b80010a5e001c2b38565000a00240a28de503165dbc006800b0a4a0f4a005c0010a5e001c2b38565000a00240a2803c8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37439 : (runProg 6 (evenMask 217) (s37439,get4 s37439 0) p37439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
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
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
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
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5963 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h30 h64 h78 h79 h91 h96 h106 h109 h112 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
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
  have good : Claims4 f s37439 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3586,(R Z7154 u110 110),(R u1 Z4 1)⟩,⟨(R u53 Z1032 53),Z4502,(R Z7842 u64 64),(R u53 Z1032 53)⟩,⟨(R u4 Z1837 4),Z5233,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R Z6330 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3828,(R Z7359 u30 30),(R u1 Z180 1)⟩,⟨Z1176,Z4712,Z1176,Z1176⟩,⟨Z2012,Z5369,Z2012,Z2012⟩,⟨Z2902,(R Z6733 u16 16),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z415 65),Z4136,(R Z7459 u16 16),(R u65 Z415 65)⟩,⟨Z1337,(R (R Z4834 u78 78) u96 96),Z1337,Z1337⟩,⟨(R Z2238 u105 105),(R Z5594 u96 96),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3085,(R (R Z6844 u30 30) u110 110),Z3085,Z3085⟩⟩,⟨⟨(R (R u15 Z727 15) u16 16),Z4297,(R Z7666 u64 64),(R (R u15 Z727 15) u16 16)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5111,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5751,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3337,(R Z6995 u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,(R Z7194 u16 16),(R u65 Z25 65)⟩,⟨(R Z1100 u30 30),Z4540,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5259,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2763 53),Z6450,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z249,Z3868,(R Z7399 u16 16),Z249⟩,⟨Z1202,(R (R Z4755 u78 78) u96 96),Z1202,Z1202⟩,⟨Z2036,Z5412,Z2036,Z2036⟩,⟨(R u57 Z2927 57),Z6757,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4170,(R (R Z7478 u16 16) u64 64),(R u15 Z500 15)⟩,⟨(R u91 Z1386 91),(R Z4856 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R (R Z5638 u96 96) u114 114),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6874 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z871,(R Z4398 u114 114),(R (R Z7729 u64 64) u110 110),Z871⟩,⟨(R u91 Z1592 91),Z5134,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2645,(R Z5856 u114 114),Z2645,Z2645⟩,⟨Z3384,(R Z7023 u110 110),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,(R (R Z7256 u30 30) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1120,Z4608,Z1120,Z1120⟩,⟨Z1942,Z5305,Z1942,Z1942⟩,⟨(R u53 Z2820 53),(R Z6542 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z3982 u78 78),(R Z7425 u16 16),(R u15 Z301 15)⟩,⟨(R Z1233 u96 96),(R (R Z4778 u78 78) u114 114),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2071 112),Z5523,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2955 57),(R (R Z6783 u16 16) u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4202 u96 96),Z7513,(R u68 Z580 68)⟩,⟨(R Z1419 u27 27),(R Z4896 u78 78),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2418,(R Z5657 u114 114),Z2418,Z2418⟩,⟨Z3211,Z6910,Z3211,Z3211⟩⟩,⟨⟨(R Z941 u27 27),(R Z4428 u96 96),Z7776,(R Z941 u27 27)⟩,⟨(R Z1706 u105 105),(R Z5178 u114 114),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2674,Z5872,Z2674,Z2674⟩,⟨Z3467,Z7065,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3782,(R Z7299 u16 16),(R u68 Z161 68)⟩,⟨Z1151,(R Z4686 u114 114),Z1151,Z1151⟩,⟨Z1977,(R Z5341 u96 96),Z1977,Z1977⟩,⟨Z2878,Z6678,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z365 68),(R Z4034 u78 78),(R Z7442 u16 16),(R u68 Z365 68)⟩,⟨Z1302,(R Z4798 u78 78),Z1302,Z1302⟩,⟨Z2193,(R Z5572 u114 114),Z2193,Z2193⟩,⟨(R u121 Z3028 121),(R Z6814 u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z659,Z4246,Z7586,Z659⟩,⟨Z1476,Z5071,Z1476,Z1476⟩,⟨(R u112 Z2487 112),Z5699,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R Z3260 u125 125),(R Z6943 u16 16),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4462 u96 96),(R (R Z7814 u64 64) u110 110),(R u4 Z986 4)⟩,⟨Z1802,Z5196,Z1802,Z1802⟩,⟨(R Z2718 u114 114),(R Z6130 u30 30),(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3534,(R Z7091 u110 110),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,(R Z7167 u110 110),(R u1 Z11 1)⟩,⟨(R u117 Z1056 117),Z4508,(R (R Z7851 u64 64) u110 110),(R u117 Z1056 117)⟩,⟨(R u68 Z1853 68),(R Z5238 u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),(R (R Z6346 u16 16) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3832,(R Z7379 u110 110),(R u65 Z202 65)⟩,⟨Z1180,Z4720,Z1180,Z1180⟩,⟨Z2021,Z5385,Z2021,Z2021⟩,⟨Z2906,(R Z6744 u110 110),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z427 65),Z4144,(R Z7463 u16 16),(R u65 Z427 65)⟩,⟨(R u91 Z1368 91),(R Z4838 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2250,(R Z5599 u96 96),Z2250,Z2250⟩,⟨Z3092,Z6853,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z731 15),Z4302,(R Z7681 u64 64),(R u15 Z731 15)⟩,⟨Z1553,(R Z5116 u96 96),Z1553,Z1553⟩,⟨Z2576,(R Z5804 u114 114),Z2576,Z2576⟩,⟨Z3352,Z7002,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R (R Z7198 u16 16) u110 110),(R u65 Z30 65)⟩,⟨Z1104,Z4545,Z1104,Z1104⟩,⟨(R u117 Z1913 117),Z5266,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),Z6469,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z254,Z3876,(R Z7404 u16 16),Z254⟩,⟨Z1208,(R (R Z4762 u78 78) u114 114),Z1208,Z1208⟩,⟨(R Z2052 u48 48),Z5416,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2932 121),Z6761,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4177,(R (R Z7483 u16 16) u110 110),(R u91 Z529 91)⟩,⟨(R u91 Z1390 91),(R Z4871 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 Z2287 112),(R (R Z5642 u96 96) u114 114),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3179 u64 64),(R Z6879 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z888,Z4409,(R (R Z7740 u30 30) u64 64),Z888⟩,⟨Z1611,Z5139,Z1611,Z1611⟩,⟨Z2649,(R Z5860 u114 114),Z2649,Z2649⟩,⟨Z3417,(R (R Z7033 u64 64) u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3730,(R Z7264 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1125,Z4613,Z1125,Z1125⟩,⟨Z1954,Z5309,Z1954,Z1954⟩,⟨(R u117 Z2834 117),(R Z6558 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z3988 u78 78),(R (R Z7430 u16 16) u110 110),(R Z329 u79 79)⟩,⟨(R u57 Z1253 57),(R Z4782 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2079,Z5529,Z2079,Z2079⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6788 u16 16),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4210,Z7537,(R u68 Z587 68)⟩,⟨(R u91 Z1429 91),(R Z4900 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 (R u109 Z2428 109) 112),Z5662,(R u112 (R u109 Z2428 109) 112),(R u112 (R u109 Z2428 109) 112)⟩,⟨(R Z3234 u64 64),(R Z6922 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4445 u96 96) u114 114),(R Z7786 u64 64),(R u91 Z952 91)⟩,⟨(R Z1738 u42 42),(R Z5182 u114 114),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2684,Z5974,Z2684,Z2684⟩,⟨Z3493,(R Z7070 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3787,(R (R Z7303 u16 16) u110 110),(R u68 Z165 68)⟩,⟨Z1157,(R Z4692 u114 114),Z1157,Z1157⟩,⟨Z1986,(R Z5348 u96 96),Z1986,Z1986⟩,⟨(R Z2884 u64 64),(R (R Z6698 u64 64) u110 110),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4041 u78 78),(R (R Z7447 u16 16) u30 30),(R u68 Z372 68)⟩,⟨(R Z1313 u30 30),(R Z4817 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2204,Z5577,Z2204,Z2204⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6824,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4257,Z7606,(R (R Z675 u16 16) u30 30)⟩,⟨Z1487,Z5076,Z1487,Z1487⟩,⟨(R u112 Z2497 112),Z5705,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3295,Z6953,Z3295,Z3295⟩⟩,⟨⟨(R u68 Z999 68),(R Z4468 u96 96),Z7821,(R u68 Z999 68)⟩,⟨Z1814,Z5204,Z1814,Z1814⟩,⟨(R u53 Z2724 53),(R Z6194 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3545,(R Z7114 u110 110),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,Z7179,(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),Z4520,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),(R Z5245 u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),(R Z6362 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3854,(R Z7388 u110 110),(R u65 Z212 65)⟩,⟨Z1184,Z4725,Z1184,Z1184⟩,⟨Z2025,Z5389,Z2025,Z2025⟩,⟨Z2910,(R Z6749 u16 16),Z2910,Z2910⟩⟩,⟨⟨(R Z462 u42 42),Z4154,(R (R Z7470 u16 16) u110 110),(R Z462 u42 42)⟩,⟨(R u91 Z1373 91),(R Z4845 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2267 u48 48),(R Z5606 u96 96),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3097,(R Z6862 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z819 1),Z4306,(R Z7695 u30 30),(R u1 Z819 1)⟩,⟨(R u15 Z1561 15),(R Z5123 u96 96),(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨Z2584,Z5810,Z2584,Z2584⟩,⟨Z3359,(R Z7008 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,Z7206,(R u65 Z34 65)⟩,⟨Z1110,Z4552,Z1110,Z1110⟩,⟨Z1926,Z5283,Z1926,Z1926⟩,⟨Z2806,Z6482,Z2806,Z2806⟩⟩,⟨⟨(R Z276 u78 78),Z3881,(R Z7412 u16 16),(R Z276 u78 78)⟩,⟨Z1215,(R Z4766 u78 78),Z1215,Z1215⟩,⟨(R u112 Z2058 112),(R Z5512 u96 96),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2943 121),Z6768,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4184,Z7495,(R u4 Z548 4)⟩,⟨Z1394,(R Z4875 u78 78),Z1394,Z1394⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z5646 u96 96),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R Z3183 u30 30),(R Z6886 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z911,Z4416,(R (R Z7753 u30 30) u64 64),Z911⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5146,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2661,Z5864,Z2661,Z2661⟩,⟨Z3427,(R Z7043 u30 30),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3746,(R Z7286 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R Z4673 u114 114),Z1129,Z1129⟩,⟨Z1966,Z5328,Z1966,Z1966⟩,⟨(R u117 Z2844 117),Z6594,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z334,(R Z4004 u78 78),(R (R Z7434 u16 16) u30 30),Z334⟩,⟨(R u121 Z1270 121),(R Z4787 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2182 106),Z5538,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3000 57),(R (R Z6792 u16 16) u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z595,(R Z4230 u114 114),(R Z7548 u110 110),Z595⟩,⟨(R Z1446 u96 96),Z5057,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2433 112),Z5677,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3243,(R Z6935 u16 16),Z3243,Z3243⟩⟩,⟨⟨Z966,(R Z4450 u96 96),(R Z7795 u64 64),Z966⟩,⟨Z1765,Z5186,Z1765,Z1765⟩,⟨Z2697,Z6022,Z2697,Z2697⟩,⟨Z3501,(R Z7075 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3799,(R Z7316 u110 110),(R u68 Z169 68)⟩,⟨Z1162,Z4698,Z1162,Z1162⟩,⟨Z2000,Z5354,Z2000,Z2000⟩,⟨Z2893,(R Z6716 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z379 68),(R Z4046 u78 78),(R (R Z7451 u16 16) u30 30),(R u68 Z379 68)⟩,⟨Z1319,(R Z4823 u78 78),Z1319,Z1319⟩,⟨Z2220,Z5581,Z2220,Z2220⟩,⟨Z3052,(R Z6828 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z718 15),Z4278,Z7641,(R u15 Z718 15)⟩,⟨(R Z1498 u125 125),Z5085,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z5723,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨(R u112 Z3302 112),(R Z6970 u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u68 Z1008 68),Z4480,(R Z7827 u110 110),(R u68 Z1008 68)⟩,⟨Z1818,(R Z5222 u96 96),Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R Z6298 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3563,(R Z7132 u30 30),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R Z7190 u16 16),(R u65 Z21 65)⟩,⟨Z1076,Z4533,Z1076,Z1076⟩,⟨Z1871,Z5254,Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R Z6398 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3861,(R (R Z7394 u64 64) u110 110),(R u65 Z219 65)⟩,⟨Z1191,Z4732,Z1191,Z1191⟩,⟨Z2030,Z5408,Z2030,Z2030⟩,⟨(R u57 Z2918 57),Z6753,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4166 u114 114),(R Z7474 u16 16),(R u106 Z476 106)⟩,⟨(R u91 Z1377 91),(R Z4850 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u112 Z2273 112),(R Z5621 u96 96),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3101,(R Z6870 u110 110),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z845 65),Z4312,Z7706,(R u65 Z845 65)⟩,⟨Z1568,Z5127,Z1568,Z1568⟩,⟨Z2634,Z5814,Z2634,Z2634⟩,⟨Z3376,(R Z7015 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3691,(R Z7247 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1116,Z4601,Z1116,Z1116⟩,⟨Z1935,(R Z5300 u114 114),Z1935,Z1935⟩,⟨(R u53 Z2810 53),Z6514,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z281,Z3885,(R (R Z7419 u16 16) u110 110),Z281⟩,⟨(R Z1229 u96 96),(R (R Z4771 u78 78) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2066,(R Z5518 u96 96),Z2066,Z2066⟩,⟨(R u57 Z2948 57),(R Z6778 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4190,Z7503,(R u4 Z561 4)⟩,⟨Z1412,(R (R Z4892 u78 78) u114 114),Z1412,Z1412⟩,⟨(R (R (R Z2369 u42 42) u45 45) u48 48),(R Z5650 u96 96),(R (R (R Z2369 u42 42) u45 45) u48 48),(R (R (R Z2369 u42 42) u45 45) u48 48)⟩,⟨(R Z3206 u125 125),(R Z6902 u16 16),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R Z916 u114 114),(R Z4422 u96 96),(R (R Z7763 u30 30) u110 110),(R Z916 u114 114)⟩,⟨(R u1 Z1666 1),Z5161,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2667,Z5868,Z2667,Z2667⟩,⟨Z3458,(R Z7053 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3775,(R Z7295 u16 16),(R u4 Z156 4)⟩,⟨Z1134,(R Z4681 u114 114),Z1134,Z1134⟩,⟨Z1973,Z5337,Z1973,Z1973⟩,⟨(R u117 Z2848 117),Z6646,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4026 u78 78) u114 114),(R Z7438 u16 16),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4794 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z5554,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 Z3011 57),Z6800,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4241,(R Z7566 u64 64),(R u109 Z644 109)⟩,⟨(R Z1471 u30 30),Z5064,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u109 Z2441 109),(R Z5694 u114 114),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3247,(R Z6939 u16 16),Z3247,Z3247⟩⟩,⟨⟨(R u4 Z978 4),(R Z4457 u96 96),Z7805,(R u4 Z978 4)⟩,⟨Z1787,Z5191,Z1787,Z1787⟩,⟨(R Z2714 u114 114),Z6077,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3528,(R Z7079 u16 16),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3806,(R Z7342 u64 64),(R u68 Z173 68)⟩,⟨Z1166,Z4705,Z1166,Z1166⟩,⟨Z2007,Z5361,Z2007,Z2007⟩,⟨Z2898,Z6725,Z2898,Z2898⟩⟩,⟨⟨(R u1 Z392 1),Z4125,(R Z7455 u16 16),(R u1 Z392 1)⟩,⟨Z1328,(R (R Z4827 u78 78) u96 96),Z1328,Z1328⟩,⟨Z2233,Z5585,Z2233,Z2233⟩,⟨(R Z3074 u64 64),Z6836,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4291 u114 114),Z7657,(R u15 Z722 15)⟩,⟨Z1535,Z5104,Z1535,Z1535⟩,⟨(R u112 Z2505 112),Z5747,(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨Z3317,Z6980,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z1015 68),Z4497,Z7835,(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),(R Z5229 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),(R Z6314 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3570,Z7142,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z7159 u110 110),(R u1 Z5 1)⟩,⟨(R u53 Z1038 53),Z4504,(R Z7847 u64 64),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),Z5234,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R (R Z6334 u16 16) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3829,(R (R Z7361 u30 30) u64 64),(R u1 Z182 1)⟩,⟨Z1177,Z4713,Z1177,Z1177⟩,⟨Z2014,Z5370,Z2014,Z2014⟩,⟨Z2903,Z6737,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z418 65),(R Z4138 u96 96),(R (R Z7460 u16 16) u64 64),(R u65 Z418 65)⟩,⟨Z1338,(R (R Z4835 u78 78) u96 96),Z1338,Z1338⟩,⟨(R Z2239 u105 105),(R Z5595 u96 96),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3087,(R Z6845 u30 30),Z3087,Z3087⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),Z4298,(R Z7672 u64 64),(R (R u15 Z728 15) u16 16)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5112,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5752,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3339,(R (R Z6997 u30 30) u110 110),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R Z7195 u16 16),(R u65 Z27 65)⟩,⟨(R Z1101 u30 30),Z4541,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1907 117),Z5263,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2781 117),(R Z6454 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z250,Z3873,(R Z7400 u16 16),Z250⟩,⟨Z1203,(R Z4756 u78 78),Z1203,Z1203⟩,⟨Z2040,Z5413,Z2040,Z2040⟩,⟨(R u57 Z2928 57),Z6758,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4173,(R (R Z7479 u16 16) u110 110),(R u15 Z506 15)⟩,⟨(R u91 Z1387 91),(R Z4857 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2282 106),(R (R Z5639 u96 96) u114 114),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6875,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z879,Z4405,(R Z7731 u64 64),Z879⟩,⟨Z1594,Z5135,Z1594,Z1594⟩,⟨Z2646,(R Z5857 u114 114),Z2646,Z2646⟩,⟨Z3412,(R Z7026 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3726,Z7259,Z88⟩,⟨Z1122,Z4609,Z1122,Z1122⟩,⟨Z1945,Z5306,Z1945,Z1945⟩,⟨(R u53 Z2821 53),(R Z6546 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z304,(R Z3984 u78 78),(R Z7427 u16 16),Z304⟩,⟨(R Z1234 u96 96),(R Z4779 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2072,(R Z5526 u114 114),Z2072,Z2072⟩,⟨(R u121 Z2973 121),(R Z6784 u16 16),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4204 u96 96),(R Z7521 u64 64),(R u68 Z581 68)⟩,⟨(R u91 Z1422 91),(R Z4897 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u15 Z2419 15),Z5658,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3228,(R Z6913 u110 110),Z3228,Z3228⟩⟩,⟨⟨(R Z942 u27 27),(R Z4433 u96 96),Z7779,(R Z942 u27 27)⟩,⟨Z1712,(R Z5179 u114 114),Z1712,Z1712⟩,⟨Z2675,Z5961,Z2675,Z2675⟩,⟨Z3488,(R Z7067 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3783,(R Z7300 u16 16),(R u68 Z162 68)⟩,⟨Z1153,(R Z4689 u114 114),Z1153,Z1153⟩,⟨Z1981,(R Z5343 u96 96),Z1981,Z1981⟩,⟨(R Z2880 u64 64),Z6682,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4036 u78 78),(R (R Z7443 u16 16) u64 64),(R u68 Z366 68)⟩,⟨Z1308,(R (R Z4813 u78 78) u96 96),Z1308,Z1308⟩,⟨Z2194,(R Z5573 u114 114),Z2194,Z2194⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6818,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z661,Z4248,(R Z7587 u64 64),Z661⟩,⟨Z1479,Z5072,Z1479,Z1479⟩,⟨(R u112 Z2488 112),Z5700,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R Z3263 u125 125),(R Z6944 u16 16),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u4 Z987 4),(R Z4464 u96 96),(R Z7817 u64 64),(R u4 Z987 4)⟩,⟨Z1805,Z5197,Z1805,Z1805⟩,⟨(R u53 Z2721 53),Z6145,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3536,(R Z7097 u30 30),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R (R Z7169 u64 64) u110 110),(R u1 Z12 1)⟩,⟨(R u117 Z1058 117),Z4510,(R Z7852 u64 64),(R u117 Z1058 117)⟩,⟨(R u68 Z1854 68),(R (R Z5241 u96 96) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6350,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z206 65),Z3833,(R Z7382 u64 64),(R u65 Z206 65)⟩,⟨Z1181,Z4721,Z1181,Z1181⟩,⟨Z2022,Z5386,Z2022,Z2022⟩,⟨Z2907,Z6745,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z430 65),Z4145,(R (R Z7467 u16 16) u64 64),(R u65 Z430 65)⟩,⟨(R u91 Z1369 91),(R Z4840 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2252,(R (R Z5602 u96 96) u114 114),Z2252,Z2252⟩,⟨Z3093,(R Z6855 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4303,(R (R Z7684 u64 64) u110 110),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1555,(R Z5118 u96 96),Z1555,Z1555⟩,⟨Z2581,Z5807,Z2581,Z2581⟩,⟨Z3353,Z7003,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R Z7199 u16 16),(R u65 Z31 65)⟩,⟨Z1105,Z4546,Z1105,Z1105⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5267,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2788 117),Z6470,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z264,Z3877,(R (R Z7407 u16 16) u110 110),Z264⟩,⟨Z1209,(R Z4763 u78 78),Z1209,Z1209⟩,⟨Z2053,Z5417,Z2053,Z2053⟩,⟨(R u121 Z2934 121),Z6762,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4178,(R (R (R Z7485 u16 16) u64 64) u110 110),(R u91 Z535 91)⟩,⟨(R u91 Z1391 91),(R Z4872 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2336 109),(R Z5643 u96 96),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z6880 u64 64) u110 110),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z891,Z4410,(R (R Z7747 u30 30) u64 64),Z891⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z5142 u114 114),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2658,(R Z5861 u114 114),Z2658,Z2658⟩,⟨Z3418,(R Z7035 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3732,(R Z7277 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1126,Z4614,Z1126,Z1126⟩,⟨Z1957,Z5310,Z1957,Z1957⟩,⟨(R u117 Z2835 117),(R Z6562 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z330,(R Z3996 u78 78),(R Z7431 u16 16),Z330⟩,⟨(R u57 Z1254 57),(R Z4783 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2176 106),Z5530,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2979 121),(R (R Z6789 u16 16) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4212,(R Z7538 u64 64),(R u68 Z589 68)⟩,⟨(R u91 Z1430 91),(R Z4901 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 (R u109 Z2429 109) 112),(R Z5674 u114 114),(R u112 (R u109 Z2429 109) 112),(R u112 (R u109 Z2429 109) 112)⟩,⟨(R Z3235 u64 64),Z6923,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4446 u96 96) u114 114),(R Z7790 u64 64),(R u91 Z954 91)⟩,⟨(R u106 Z1743 106),Z5183,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2690,(R Z5990 u30 30),Z2690,Z2690⟩,⟨Z3495,(R Z7071 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3789,(R Z7304 u16 16),(R u68 Z166 68)⟩,⟨Z1158,Z4693,Z1158,Z1158⟩,⟨Z1988,(R Z5349 u96 96),Z1988,Z1988⟩,⟨(R Z2885 u64 64),Z6702,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4042 u78 78),(R (R Z7448 u16 16) u30 30),(R u68 Z373 68)⟩,⟨(R Z1314 u30 30),(R (R Z4820 u78 78) u114 114),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2207,Z5578,Z2207,Z2207⟩,⟨(R u121 Z3039 121),(R Z6825 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4262 u96 96),Z7620,(R (R Z676 u16 16) u30 30)⟩,⟨(R Z1495 u125 125),(R Z5082 u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 Z2498 112),Z5706,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R u112 Z3296 112),(R Z6958 u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u68 Z1002 68),Z4470,(R Z7822 u64 64),(R u68 Z1002 68)⟩,⟨Z1815,Z5205,Z1815,Z1815⟩,⟨(R u53 Z2725 53),(R Z6230 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3546,(R Z7117 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R Z7184 u110 110),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),(R Z4529 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),(R Z5246 u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),Z6377,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3858,(R Z7391 u64 64),(R u65 Z213 65)⟩,⟨Z1186,Z4726,Z1186,Z1186⟩,⟨Z2026,(R Z5404 u114 114),Z2026,Z2026⟩,⟨Z2911,Z6750,Z2911,Z2911⟩⟩,⟨⟨(R Z464 u42 42),Z4155,(R Z7471 u16 16),(R Z464 u42 42)⟩,⟨(R u91 Z1374 91),(R Z4846 u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z5607 u96 96),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3098,Z6863,Z3098,Z3098⟩⟩,⟨⟨(R u1 Z823 1),Z4308,(R (R Z7696 u30 30) u64 64),(R u1 Z823 1)⟩,⟨Z1562,(R Z5124 u96 96),Z1562,Z1562⟩,⟨Z2585,Z5811,Z2585,Z2585⟩,⟨Z3372,Z7009,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3684,Z7209,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1113,(R Z4597 u114 114),Z1113,Z1113⟩,⟨Z1928,Z5284,Z1928,Z1928⟩,⟨(R u53 Z2807 53),Z6486,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z277,Z3882,(R (R Z7413 u16 16) u30 30),Z277⟩,⟨Z1218,(R Z4767 u78 78),Z1218,Z1218⟩,⟨Z2059,(R (R Z5515 u96 96) u114 114),Z2059,Z2059⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z6769 u30 30),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u4 Z554 4),Z4186,Z7499,(R u4 Z554 4)⟩,⟨Z1405,(R (R Z4889 u78 78) u114 114),Z1405,Z1405⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z5647 u96 96),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3197,(R Z6891 u30 30),Z3197,Z3197⟩⟩,⟨⟨(R Z913 u114 114),Z4417,(R Z7756 u30 30),(R Z913 u114 114)⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z5147,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨Z2662,Z5865,Z2662,Z2662⟩,⟨Z3441,Z7044,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3749,(R Z7287 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1130,(R Z4674 u114 114),Z1130,Z1130⟩,⟨Z1969,Z5329,Z1969,Z1969⟩,⟨(R u117 Z2845 117),Z6622,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4005 u78 78),(R Z7435 u16 16),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z4788 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),Z5539,(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨(R u57 Z3001 57),(R Z6796 u30 30),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z599,(R Z4232 u114 114),(R Z7551 u64 64),Z599⟩,⟨Z1447,Z5059,Z1447,Z1447⟩,⟨(R u112 Z2435 112),Z5678,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3244,(R (R Z6936 u16 16) u30 30),Z3244,Z3244⟩⟩,⟨⟨Z970,(R Z4452 u96 96),(R Z7796 u64 64),Z970⟩,⟨Z1770,Z5187,Z1770,Z1770⟩,⟨Z2709,(R Z6026 u64 64),Z2709,Z2709⟩,⟨Z3505,(R Z7076 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3801,(R Z7319 u64 64),(R u68 Z170 68)⟩,⟨Z1163,Z4701,Z1163,Z1163⟩,⟨Z2001,Z5358,Z2001,Z2001⟩,⟨Z2894,(R Z6721 u30 30),Z2894,Z2894⟩⟩,⟨⟨Z384,(R Z4047 u78 78),(R (R (R Z7452 u16 16) u30 30) u64 64),Z384⟩,⟨Z1322,(R Z4824 u78 78),Z1322,Z1322⟩,⟨Z2222,Z5582,Z2222,Z2222⟩,⟨Z3068,(R Z6829 u30 30),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z719 15),Z4280,(R Z7642 u64 64),(R u15 Z719 15)⟩,⟨(R Z1499 u125 125),Z5086,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z5742 u114 114),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨(R u112 Z3304 112),Z6973,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4489 u114 114),(R Z7831 u64 64),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),Z5223,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),(R Z6302 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3564,(R (R Z7133 u30 30) u110 110),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R Z7191 u16 16),(R u65 Z22 65)⟩,⟨Z1088,Z4534,Z1088,Z1088⟩,⟨(R u53 Z1874 53),Z5255,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),Z6402,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z225,Z3862,(R Z7396 u64 64),Z225⟩,⟨Z1193,(R Z4751 u78 78),Z1193,Z1193⟩,⟨Z2031,Z5409,Z2031,Z2031⟩,⟨(R u57 Z2920 57),(R Z6754 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4167 u114 114),(R (R Z7475 u16 16) u110 110),(R u106 Z482 106)⟩,⟨(R u91 Z1381 91),(R (R Z4853 u78 78) u114 114),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 Z2274 112),(R Z5622 u96 96),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3102,Z6871,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z849 65),(R Z4370 u96 96),(R Z7711 u64 64),(R u65 Z849 65)⟩,⟨(R u15 Z1569 15),Z5129,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2635,Z5815,Z2635,Z2635⟩,⟨Z3378,(R Z7018 u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3692,(R Z7248 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1117,Z4602,Z1117,Z1117⟩,⟨Z1937,(R Z5302 u114 114),Z1937,Z1937⟩,⟨(R u53 Z2817 53),Z6522,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3886,(R Z7421 u16 16),(R u15 Z289 15)⟩,⟨(R Z1230 u96 96),(R Z4772 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 Z2067 112),(R Z5519 u96 96),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2950 57),(R Z6779 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4191,Z7506,(R u4 Z566 4)⟩,⟨Z1413,(R (R Z4893 u78 78) u114 114),Z1413,Z1413⟩,⟨(R (R (R Z2370 u42 42) u45 45) u48 48),(R Z5651 u96 96),(R (R (R Z2370 u42 42) u45 45) u48 48),(R (R (R Z2370 u42 42) u45 45) u48 48)⟩,⟨(R (R Z3207 u110 110) u125 125),Z6904,(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩⟩,⟨⟨Z917,(R Z4424 u96 96),(R (R (R Z7765 u30 30) u64 64) u110 110),Z917⟩,⟨Z1680,Z5162,Z1680,Z1680⟩,⟨Z2668,Z5869,Z2668,Z2668⟩,⟨Z3460,Z7057,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3776,(R Z7296 u16 16),(R u4 Z157 4)⟩,⟨Z1135,(R Z4682 u114 114),Z1135,Z1135⟩,⟨(R Z1974 u110 110),Z5338,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2857,(R Z6650 u64 64),Z2857,Z2857⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4028 u78 78) u114 114),(R Z7439 u16 16),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R Z4795 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),Z5555,(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨(R u57 Z3013 57),Z6801,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4242,Z7567,(R u109 Z645 109)⟩,⟨Z1473,(R Z5067 u114 114),Z1473,Z1473⟩,⟨Z2444,(R Z5695 u114 114),Z2444,Z2444⟩,⟨Z3257,(R Z6940 u16 16),Z3257,Z3257⟩⟩,⟨⟨(R u4 Z980 4),(R Z4458 u96 96),Z7806,(R u4 Z980 4)⟩,⟨Z1790,Z5192,Z1790,Z1790⟩,⟨(R Z2715 u114 114),Z6094,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3530,(R Z7080 u16 16),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3823,(R Z7349 u110 110),(R u68 Z174 68)⟩,⟨Z1169,Z4706,Z1169,Z1169⟩,⟨Z2008,Z5362,Z2008,Z2008⟩,⟨Z2899,Z6728,Z2899,Z2899⟩⟩,⟨⟨(R u1 Z395 1),Z4127,(R Z7456 u16 16),(R u1 Z395 1)⟩,⟨Z1331,(R (R Z4829 u78 78) u96 96),Z1331,Z1331⟩,⟨Z2235,(R Z5587 u96 96),Z2235,Z2235⟩,⟨(R Z3075 u64 64),(R Z6838 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4293,Z7658,(R u15 Z723 15)⟩,⟨Z1544,Z5106,Z1544,Z1544⟩,⟨(R u112 (R Z2506 u110 110) 112),Z5748,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3324,(R Z6981 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u68 Z1016 68),Z4498,(R Z7837 u110 110),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),Z5230,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),(R Z6318 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3581,(R Z7144 u64 64),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R Z7162 u64 64),(R u1 Z7 1)⟩,⟨(R u53 Z1041 53),Z4505,(R Z7848 u64 64),(R u53 Z1041 53)⟩,⟨(R u68 Z1848 68),(R Z5235 u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R Z6338 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3830,(R Z7369 u64 64),(R u1 Z186 1)⟩,⟨Z1178,Z4714,Z1178,Z1178⟩,⟨Z2016,Z5371,Z2016,Z2016⟩,⟨Z2904,(R Z6738 u30 30),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z421 65),Z4141,(R Z7461 u16 16),(R u65 Z421 65)⟩,⟨Z1339,(R (R Z4836 u78 78) u96 96),Z1339,Z1339⟩,⟨(R Z2241 u105 105),(R Z5596 u96 96),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3089,(R (R Z6847 u30 30) u64 64),Z3089,Z3089⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),Z4299,Z7676,(R (R u15 Z729 15) u16 16)⟩,⟨(R Z1551 u78 78),Z5114,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5802 u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3341,(R (R Z7000 u30 30) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R Z7196 u16 16),(R u65 Z28 65)⟩,⟨(R Z1102 u30 30),Z4542,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1909 117),Z5264,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2782 117),Z6457,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z251,Z3874,(R (R Z7401 u16 16) u30 30),Z251⟩,⟨Z1205,(R Z4757 u78 78),Z1205,Z1205⟩,⟨Z2042,Z5414,Z2042,Z2042⟩,⟨(R u57 Z2929 57),Z6759,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4174,(R Z7481 u16 16),(R Z517 u27 27)⟩,⟨(R u91 Z1388 91),(R Z4858 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2284 106),(R (R Z5640 u96 96) u114 114),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6877 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z882,Z4406,(R Z7732 u64 64),Z882⟩,⟨(R u91 Z1597 91),Z5136,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,(R Z5858 u114 114),Z2647,Z2647⟩,⟨Z3413,(R Z7030 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3727,(R Z7261 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1123,Z4610,Z1123,Z1123⟩,⟨Z1947,Z5307,Z1947,Z1947⟩,⟨(R u53 Z2822 53),(R Z6550 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z323,(R Z3985 u78 78),(R Z7428 u16 16),Z323⟩,⟨Z1235,(R Z4780 u78 78),Z1235,Z1235⟩,⟨(R u112 Z2073 112),Z5527,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6786 u16 16),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4206,(R (R Z7530 u30 30) u64 64),(R u68 Z583 68)⟩,⟨(R u91 Z1423 91),(R Z4898 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u15 Z2420 15),Z5660,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3232 u64 64),(R Z6916 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u91 Z945 91),(R Z4434 u96 96),(R Z7781 u64 64),(R u91 Z945 91)⟩,⟨(R Z1734 u42 42),(R Z5180 u114 114),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2677,Z5963,Z2677,Z2677⟩,⟨Z3489,(R Z7068 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3784,(R Z7301 u16 16),(R u68 Z163 68)⟩,⟨Z1155,(R Z4690 u114 114),Z1155,Z1155⟩,⟨Z1982,(R (R Z5346 u96 96) u114 114),Z1982,Z1982⟩,⟨(R Z2881 u64 64),(R Z6686 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4037 u78 78),(R (R Z7444 u16 16) u30 30),(R u68 Z367 68)⟩,⟨(R Z1310 u30 30),(R Z4814 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2196,(R Z5574 u114 114),Z2196,Z2196⟩,⟨(R u121 Z3036 121),(R Z6819 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z670,Z4250,(R (R Z7596 u30 30) u64 64),Z670⟩,⟨Z1481,Z5074,Z1481,Z1481⟩,⟨(R u112 Z2489 112),Z5702,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3291,(R (R Z6945 u16 16) u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u4 Z989 4),(R Z4465 u96 96),Z7818,(R u4 Z989 4)⟩,⟨Z1808,Z5199,Z1808,Z1808⟩,⟨(R u53 Z2722 53),(R Z6166 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3538,(R Z7103 u110 110),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R Z7173 u16 16),(R u1 Z13 1)⟩,⟨(R u117 Z1059 117),Z4512,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1857 68),(R Z5243 u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,Z6354,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z207 65),Z3837,(R Z7384 u110 110),(R u65 Z207 65)⟩,⟨Z1182,Z4722,Z1182,Z1182⟩,⟨Z2023,Z5387,Z2023,Z2023⟩,⟨Z2908,(R Z6747 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z440,Z4146,(R Z7468 u16 16),Z440⟩,⟨(R u91 Z1370 91),(R (R Z4843 u78 78) u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z5604 u96 96),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3095,(R Z6859 u110 110),Z3095,Z3095⟩⟩,⟨⟨Z811,Z4304,(R Z7686 u64 64),Z811⟩,⟨(R u15 Z1556 15),(R (R Z5121 u96 96) u114 114),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2582,Z5808,Z2582,Z2582⟩,⟨Z3355,(R Z7005 u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R Z7200 u16 16),(R u65 Z32 65)⟩,⟨Z1107,Z4548,Z1107,Z1107⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5281,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2789 117),Z6471,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z270,Z3879,(R Z7409 u16 16),Z270⟩,⟨Z1211,(R Z4764 u78 78),Z1211,Z1211⟩,⟨(R Z2055 u48 48),(R Z5509 u96 96),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2936 121),(R Z6763 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4181,(R (R Z7487 u16 16) u64 64),(R Z541 u79 79)⟩,⟨(R u91 Z1392 91),(R Z4873 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z5644 u96 96),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6882 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z895,Z4413,(R (R Z7750 u30 30) u110 110),Z895⟩,⟨(R (R Z1628 u30 30) u64 64),Z5143,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨Z2659,(R Z5862 u114 114),Z2659,Z2659⟩,⟨Z3420,(R Z7036 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3743,(R Z7279 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1127,Z4616,Z1127,Z1127⟩,⟨Z1962,Z5311,Z1962,Z1962⟩,⟨(R u117 Z2836 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z3997 u78 78) u96 96),(R Z7432 u16 16),(R Z332 u79 79)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4785 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2177 106),Z5531,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6790 u16 16),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4218,Z7540,(R u68 Z590 68)⟩,⟨Z1435,(R Z4902 u78 78),Z1435,Z1435⟩,⟨(R u112 (R u109 Z2430 109) 112),Z5675,(R u112 (R u109 Z2430 109) 112),(R u112 (R u109 Z2430 109) 112)⟩,⟨Z3237,(R Z6931 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4448 u96 96) u114 114),(R Z7791 u110 110),(R u91 Z958 91)⟩,⟨(R u106 Z1749 106),Z5184,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2691,Z5993,Z2691,Z2691⟩,⟨Z3498,(R (R Z7072 u16 16) u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3791,(R Z7305 u16 16),(R u68 Z167 68)⟩,⟨Z1160,Z4694,Z1160,Z1160⟩,⟨Z1995,(R Z5350 u96 96),Z1995,Z1995⟩,⟨Z2890,(R Z6710 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z377 68),(R Z4044 u78 78),(R (R (R Z7449 u16 16) u30 30) u110 110),(R u68 Z377 68)⟩,⟨Z1315,(R Z4821 u78 78),Z1315,Z1315⟩,⟨Z2210,Z5579,Z2210,Z2210⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6826,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4266,Z7635,(R u15 Z716 15)⟩,⟨(R Z1496 u125 125),Z5083,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u112 Z2499 112),Z5721,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u112 Z3298 112),Z6964,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u68 Z1004 68),Z4472,Z7825,(R u68 Z1004 68)⟩,⟨Z1816,Z5206,Z1816,Z1816⟩,⟨(R u53 Z2726 53),(R Z6234 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3547,(R Z7124 u110 110),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R Z7187 u64 64),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R Z4530 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),Z5249,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2757 53),Z6390,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3859,(R Z7392 u110 110),(R u65 Z214 65)⟩,⟨Z1187,Z4729,Z1187,Z1187⟩,⟨Z2027,(R Z5405 u114 114),Z2027,Z2027⟩,⟨(R u57 Z2914 57),Z6751,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4156,(R Z7472 u16 16),(R Z466 u42 42)⟩,⟨(R u91 Z1375 91),(R Z4847 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R (R Z5619 u96 96) u114 114),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3099,(R Z6865 u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z840 65),Z4310,Z7702,(R u65 Z840 65)⟩,⟨(R u15 Z1563 15),(R Z5125 u96 96),(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨Z2613,Z5812,Z2613,Z2613⟩,⟨Z3373,Z7010,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3686,Z7229,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,(R Z4598 u114 114),Z1114,Z1114⟩,⟨Z1931,(R Z5298 u114 114),Z1931,Z1931⟩,⟨(R u53 Z2808 53),(R Z6494 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3883,(R Z7414 u16 16),(R Z279 u78 78)⟩,⟨Z1221,(R Z4768 u78 78),Z1221,Z1221⟩,⟨Z2060,(R Z5516 u96 96),Z2060,Z2060⟩,⟨Z2946,(R Z6775 u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z555 4),Z4188,Z7501,(R u4 Z555 4)⟩,⟨Z1406,(R (R Z4890 u78 78) u114 114),Z1406,Z1406⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z5648 u96 96),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3199,(R Z6900 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z914 u114 114),Z4418,(R (R Z7758 u30 30) u64 64),(R Z914 u114 114)⟩,⟨Z1659,(R Z5159 u114 114),Z1659,Z1659⟩,⟨Z2665,Z5866,Z2665,Z2665⟩,⟨Z3451,(R Z7049 u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3756,(R (R Z7289 u64 64) u110 110),(R u4 Z153 4)⟩,⟨Z1131,(R Z4677 u114 114),Z1131,Z1131⟩,⟨(R Z1971 u110 110),Z5335,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2846 117),(R Z6626 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4008 u78 78),(R Z7436 u16 16),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4790 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),Z5540,(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨(R u57 Z3002 57),Z6798,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z602 15),Z4234,Z7554,(R u15 Z602 15)⟩,⟨(R Z1469 u30 30),Z5061,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u109 Z2438 109),Z5679,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3245,(R Z6937 u16 16),Z3245,Z3245⟩⟩,⟨⟨(R u4 Z973 4),(R Z4453 u96 96),Z7797,(R u4 Z973 4)⟩,⟨Z1776,Z5188,Z1776,Z1776⟩,⟨Z2710,(R Z6042 u16 16),Z2710,Z2710⟩,⟨Z3506,(R Z7077 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3803,(R Z7328 u110 110),(R u68 Z171 68)⟩,⟨Z1164,Z4702,Z1164,Z1164⟩,⟨Z2003,Z5359,Z2003,Z2003⟩,⟨Z2895,Z6722,Z2895,Z2895⟩⟩,⟨⟨Z387,(R Z4048 u78 78),(R Z7453 u16 16),Z387⟩,⟨Z1325,(R Z4825 u78 78),Z1325,Z1325⟩,⟨Z2224,Z5583,Z2224,Z2224⟩,⟨Z3072,Z6833,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z720 15),(R Z4289 u114 114),(R Z7650 u30 30),(R u15 Z720 15)⟩,⟨Z1531,Z5087,Z1531,Z1531⟩,⟨(R u112 (R Z2503 u110 110) 112),Z5744,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨(R u112 Z3307 112),Z6976,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4490 u114 114),(R Z7832 u64 64),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),Z5224,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R Z6306 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3566,(R Z7134 u30 30),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3627,(R (R Z7192 u16 16) u30 30),(R u65 Z23 65)⟩,⟨(R Z1097 u30 30),Z4536,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u117 Z1900 117),Z5256,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2761 53),Z6425,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z228,Z3864,(R Z7397 u64 64),Z228⟩,⟨Z1197,(R Z4752 u78 78),Z1197,Z1197⟩,⟨Z2033,Z5410,Z2033,Z2033⟩,⟨(R u57 Z2921 57),Z6755,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4168 u114 114),(R Z7476 u16 16),(R Z487 u78 78)⟩,⟨(R u91 Z1384 91),(R Z4854 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z5623 u96 96),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3103,Z6872,Z3103,Z3103⟩⟩,⟨⟨Z859,Z4386,(R Z7717 u64 64),Z859⟩,⟨(R u15 Z1573 15),(R Z5132 u114 114),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2639,(R Z5853 u114 114),Z2639,Z2639⟩,⟨Z3380,Z7020,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3696,(R Z7251 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1118,Z4604,Z1118,Z1118⟩,⟨Z1938,Z5303,Z1938,Z1938⟩,⟨(R u53 Z2818 53),(R Z6530 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z290 15),Z3966,(R Z7423 u16 16),(R u15 Z290 15)⟩,⟨Z1231,(R Z4773 u78 78),Z1231,Z1231⟩,⟨Z2068,(R Z5520 u96 96),Z2068,Z2068⟩,⟨(R u57 Z2951 57),(R Z6781 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4192,Z7510,(R u68 Z574 68)⟩,⟨(R Z1415 u27 27),(R Z4894 u78 78),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R (R (R Z2371 u42 42) u45 45) u48 48),(R Z5652 u96 96),(R (R (R Z2371 u42 42) u45 45) u48 48),(R (R (R Z2371 u42 42) u45 45) u48 48)⟩,⟨(R (R Z3208 u110 110) u125 125),(R Z6907 u30 30),(R (R Z3208 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4425 u96 96),(R (R Z7767 u30 30) u64 64),(R Z938 u27 27)⟩,⟨(R u65 Z1689 65),Z5163,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,Z5870,Z2669,Z2669⟩,⟨Z3462,(R Z7058 u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3778,(R (R Z7297 u16 16) u30 30),(R u4 Z158 4)⟩,⟨Z1137,(R Z4683 u114 114),Z1137,Z1137⟩,⟨(R Z1975 u110 110),Z5339,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2859,Z6666,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z353 4),(R Z4029 u78 78),(R (R Z7440 u16 16) u110 110),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R Z4796 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z5557,Z2189,Z2189⟩,⟨(R u121 Z3026 121),(R Z6802 u110 110),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4244,Z7576,(R (R Z646 u78 78) u79 79)⟩,⟨Z1474,Z5069,Z1474,Z1474⟩,⟨(R u112 Z2485 112),(R Z5697 u114 114),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R Z3258 u125 125),(R Z6941 u16 16),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4460 u96 96),(R Z7807 u64 64),(R u4 Z982 4)⟩,⟨Z1796,Z5194,Z1796,Z1796⟩,⟨(R Z2716 u114 114),(R Z6098 u64 64),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3531,(R (R Z7081 u16 16) u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z175,Z3826,(R Z7352 u64 64),Z175⟩,⟨Z1172,Z4708,Z1172,Z1172⟩,⟨Z2009,Z5364,Z2009,Z2009⟩,⟨Z2900,(R Z6730 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u1 Z396 1),Z4133,(R (R Z7457 u16 16) u110 110),(R u1 Z396 1)⟩,⟨Z1335,(R (R (R Z4832 u78 78) u96 96) u114 114),Z1335,Z1335⟩,⟨(R Z2236 u105 105),(R Z5589 u96 96),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3083,(R Z6841 u30 30),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z724 15),Z4294,(R Z7659 u64 64),(R u15 Z724 15)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5109 u114 114),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5749,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3331,(R Z6991 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z1023,Z4500,(R (R Z7839 u64 64) u110 110),Z1023⟩,⟨(R u4 Z1833 4),Z5231,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R Z6322 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3583,Z7146,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R Z7163 u110 110),(R u1 Z8 1)⟩,⟨(R u117 Z1053 117),Z4506,(R (R Z7850 u64 64) u110 110),(R u117 Z1053 117)⟩,⟨(R u68 Z1851 68),(R Z5236 u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),(R Z6342 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3831,(R Z7373 u110 110),(R u1 Z193 1)⟩,⟨Z1179,Z4718,Z1179,Z1179⟩,⟨Z2018,Z5372,Z2018,Z2018⟩,⟨Z2905,Z6742,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z424 65),Z4142,(R Z7462 u16 16),(R u65 Z424 65)⟩,⟨Z1340,(R (R Z4837 u78 78) u96 96),Z1340,Z1340⟩,⟨Z2242,(R Z5597 u96 96),Z2242,Z2242⟩,⟨Z3091,Z6850,Z3091,Z3091⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),Z4301,(R Z7677 u64 64),(R (R u15 Z730 15) u16 16)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5115 u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5803 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3351,Z7001,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R Z7197 u16 16),(R u65 Z29 65)⟩,⟨Z1103,Z4544,Z1103,Z1103⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5265,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2783 117),Z6466,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z253,Z3875,(R Z7402 u16 16),Z253⟩,⟨Z1207,(R Z4759 u78 78),Z1207,Z1207⟩,⟨Z2046,Z5415,Z2046,Z2046⟩,⟨(R u121 Z2930 121),(R Z6760 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z522 91),Z4175,(R (R Z7482 u16 16) u64 64),(R u91 Z522 91)⟩,⟨(R u91 Z1389 91),(R (R Z4870 u78 78) u114 114),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 Z2285 112),(R (R Z5641 u96 96) u114 114),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3158,(R Z6878 u110 110),Z3158,Z3158⟩⟩,⟨⟨Z885,Z4408,(R Z7735 u30 30),Z885⟩,⟨(R (R Z1603 u79 79) u96 96),Z5137,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2648,(R Z5859 u114 114),Z2648,Z2648⟩,⟨Z3415,(R Z7031 u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,Z7262,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1124,Z4612,Z1124,Z1124⟩,⟨Z1951,Z5308,Z1951,Z1951⟩,⟨(R u117 Z2833 117),(R Z6557 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z3986 u78 78),(R Z7429 u16 16),(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),(R Z4781 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2076 112),Z5528,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2976 121),(R Z6787 u16 16),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4208,Z7536,(R u68 Z586 68)⟩,⟨(R u91 Z1424 91),(R Z4899 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u15 Z2421 15),Z5661,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R Z3233 u64 64),(R Z6917 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4436 u96 96),Z7784,(R u91 Z948 91)⟩,⟨(R Z1736 u42 42),(R Z5181 u114 114),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2679,(R Z5970 u16 16),Z2679,Z2679⟩,⟨Z3491,(R Z7069 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3786,(R Z7302 u16 16),(R u68 Z164 68)⟩,⟨Z1156,(R Z4691 u114 114),Z1156,Z1156⟩,⟨Z1984,(R Z5347 u96 96),Z1984,Z1984⟩,⟨(R Z2883 u64 64),(R Z6694 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4040 u78 78),(R (R Z7446 u16 16) u30 30),(R u68 Z371 68)⟩,⟨(R Z1311 u30 30),(R Z4815 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2198,(R Z5576 u114 114),Z2198,Z2198⟩,⟨(R u121 Z3037 121),Z6823,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4252,(R Z7604 u64 64),(R (R Z673 u16 16) u30 30)⟩,⟨Z1485,(R Z5075 u96 96),Z1485,Z1485⟩,⟨(R u112 Z2490 112),Z5704,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R u112 Z3293 112),Z6947,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u4 Z990 4),(R Z4466 u96 96),(R Z7819 u110 110),(R u4 Z990 4)⟩,⟨Z1813,(R Z5202 u114 114),Z1813,Z1813⟩,⟨(R u53 Z2723 53),(R Z6174 u16 16),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3540,Z7112,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R Z7178 u30 30),(R u1 Z14 1)⟩,⟨(R u117 Z1062 117),Z4518,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1859 68),(R Z5244 u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),Z6358,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3841,(R Z7387 u64 64),(R u65 Z208 65)⟩,⟨Z1183,Z4724,Z1183,Z1183⟩,⟨Z2024,Z5388,Z2024,Z2024⟩,⟨Z2909,Z6748,Z2909,Z2909⟩⟩,⟨⟨Z461,Z4153,(R Z7469 u16 16),Z461⟩,⟨(R u91 Z1372 91),(R Z4844 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2266 u42 42),(R Z5605 u96 96),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3096,Z6860,Z3096,Z3096⟩⟩,⟨⟨(R u1 Z814 1),Z4305,(R Z7687 u64 64),(R u1 Z814 1)⟩,⟨Z1557,(R Z5122 u96 96),Z1557,Z1557⟩,⟨Z2583,Z5809,Z2583,Z2583⟩,⟨Z3357,Z7006,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3682,(R (R Z7201 u16 16) u64 64),(R u65 Z33 65)⟩,⟨Z1108,Z4550,Z1108,Z1108⟩,⟨Z1924,Z5282,Z1924,Z1924⟩,⟨(R Z2805 u114 114),Z6474,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R Z275 u78 78),Z3880,(R Z7411 u16 16),(R Z275 u78 78)⟩,⟨Z1212,(R Z4765 u78 78),Z1212,Z1212⟩,⟨(R Z2056 u48 48),(R Z5510 u96 96),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2938 121),(R Z6764 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z546,Z4182,(R (R Z7488 u16 16) u64 64),Z546⟩,⟨(R u91 Z1393 91),(R Z4874 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z5645 u96 96),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6883 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z901,Z4414,(R Z7751 u30 30),Z901⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z5145,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨Z2660,Z5863,Z2660,Z2660⟩,⟨Z3422,(R Z7038 u16 16),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3745,(R Z7282 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1128,Z4620,Z1128,Z1128⟩,⟨Z1963,Z5312,Z1963,Z1963⟩,⟨(R u117 Z2843 117),Z6577,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4000 u78 78) u96 96),(R (R Z7433 u16 16) u64 64),(R Z333 u79 79)⟩,⟨(R u121 Z1268 121),(R (R Z4786 u78 78) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2178 106),Z5537,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2999,(R Z6791 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),Z4220,Z7546,(R u68 Z592 68)⟩,⟨Z1436,(R Z4903 u78 78),Z1436,Z1436⟩,⟨(R u112 Z2432 112),Z5676,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3242,(R Z6934 u16 16),Z3242,Z3242⟩⟩,⟨⟨(R u91 Z961 91),(R Z4449 u96 96),(R (R Z7793 u64 64) u110 110),(R u91 Z961 91)⟩,⟨(R Z1761 u114 114),Z5185,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2692,Z6018,Z2692,Z2692⟩,⟨Z3500,(R Z7073 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3794,(R (R Z7306 u16 16) u64 64),(R u68 Z168 68)⟩,⟨Z1161,Z4697,Z1161,Z1161⟩,⟨Z1998,(R Z5351 u96 96),Z1998,Z1998⟩,⟨Z2892,Z6714,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z378 68),(R Z4045 u78 78),(R (R Z7450 u16 16) u30 30),(R u68 Z378 68)⟩,⟨Z1317,(R Z4822 u78 78),Z1317,Z1317⟩,⟨Z2212,Z5580,Z2212,Z2212⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6827,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4270,Z7637,(R u15 Z717 15)⟩,⟨(R Z1497 u125 125),Z5084,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u112 Z2500 112),Z5722,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3301,Z6965,Z3301,Z3301⟩⟩,⟨⟨(R u68 Z1006 68),Z4478,(R Z7826 u64 64),(R u68 Z1006 68)⟩,⟨Z1817,Z5207,Z1817,Z1817⟩,⟨(R u53 Z2729 53),(R Z6294 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3550,(R Z7127 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z7189 u16 16),(R u65 Z20 65)⟩,⟨Z1070,(R Z4532 u114 114),Z1070,Z1070⟩,⟨(R u68 Z1864 68),(R Z5252 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),Z6394,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3860,(R Z7393 u110 110),(R u65 Z218 65)⟩,⟨Z1190,Z4730,Z1190,Z1190⟩,⟨Z2028,(R Z5407 u114 114),Z2028,Z2028⟩,⟨(R u57 Z2917 57),Z6752,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4165 u114 114),(R (R Z7473 u16 16) u64 64),(R u106 Z470 106)⟩,⟨(R u91 Z1376 91),(R Z4848 u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2271 106),(R Z5620 u96 96),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3100,(R Z6868 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z843 65),Z4311,(R Z7704 u64 64),(R u65 Z843 65)⟩,⟨(R u15 Z1567 15),(R Z5126 u96 96),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2623,Z5813,Z2623,Z2623⟩,⟨Z3375,Z7013,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3690,(R Z7237 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1115,(R Z4600 u114 114),Z1115,Z1115⟩,⟨Z1933,(R Z5299 u114 114),Z1933,Z1933⟩,⟨(R u53 Z2809 53),Z6509,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3884,(R Z7417 u16 16),(R Z280 u78 78)⟩,⟨Z1224,(R Z4770 u78 78),Z1224,Z1224⟩,⟨(R u112 Z2064 112),(R Z5517 u96 96),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2947 57),Z6776,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4189,(R Z7502 u30 30),(R u4 Z560 4)⟩,⟨Z1407,(R (R Z4891 u78 78) u114 114),Z1407,Z1407⟩,⟨Z2368,(R Z5649 u96 96),Z2368,Z2368⟩,⟨(R (R Z3205 u110 110) u125 125),Z6901,(R (R Z3205 u110 110) u125 125),(R (R Z3205 u110 110) u125 125)⟩⟩,⟨⟨(R Z915 u114 114),(R Z4421 u96 96),(R (R Z7762 u30 30) u64 64),(R Z915 u114 114)⟩,⟨(R u1 Z1663 1),Z5160,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z5867,Z2666,Z2666⟩,⟨Z3452,(R Z7052 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3763,(R Z7292 u64 64),(R u4 Z154 4)⟩,⟨Z1132,(R Z4678 u114 114),Z1132,Z1132⟩,⟨(R Z1972 u110 110),Z5336,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2847 117),Z6642,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4016 u78 78),(R Z7437 u16 16),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4793 u78 78) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),Z5541,(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨(R u57 Z3010 57),Z6799,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z624 u45 45),Z4238,(R Z7556 u64 64),(R Z624 u45 45)⟩,⟨(R Z1470 u30 30),Z5062,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u109 Z2439 109),(R Z5693 u114 114),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3246,(R Z6938 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z976 4),(R Z4454 u96 96),Z7800,(R u4 Z976 4)⟩,⟨Z1782,Z5189,Z1782,Z1782⟩,⟨(R Z2713 u114 114),(R Z6062 u30 30),(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3527,(R (R Z7078 u16 16) u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3805,(R Z7339 u110 110),(R u68 Z172 68)⟩,⟨Z1165,Z4704,Z1165,Z1165⟩,⟨Z2004,Z5360,Z2004,Z2004⟩,⟨Z2896,Z6724,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z389 1),Z4122,(R Z7454 u16 16),(R u1 Z389 1)⟩,⟨Z1326,(R (R Z4826 u78 78) u96 96),Z1326,Z1326⟩,⟨Z2232,Z5584,Z2232,Z2232⟩,⟨(R Z3073 u64 64),(R Z6835 u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4290 u114 114),(R (R Z7651 u30 30) u64 64),(R u15 Z721 15)⟩,⟨Z1533,Z5103,Z1533,Z1533⟩,⟨(R u112 (R Z2504 u110 110) 112),Z5746,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨(R Z3312 u96 96),Z6979,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u68 Z1013 68),Z4493,(R Z7833 u110 110),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z5226,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R (R Z6310 u16 16) u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3568,(R (R Z7136 u30 30) u64 64),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z7193 u16 16),(R u65 Z24 65)⟩,⟨(R Z1098 u30 30),Z4538,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1903 117),Z5257,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),Z6442,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z248,Z3866,(R Z7398 u16 16),Z248⟩,⟨Z1200,(R Z4754 u78 78),Z1200,Z1200⟩,⟨Z2034,Z5411,Z2034,Z2034⟩,⟨(R u57 Z2922 57),Z6756,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z493,Z4169,(R Z7477 u16 16),Z493⟩,⟨(R u91 Z1385 91),(R Z4855 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z5624 u96 96),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3104,(R Z6873 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z864,Z4388,(R Z7727 u110 110),Z864⟩,⟨(R u91 Z1590 91),Z5133,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2644,(R Z5855 u114 114),Z2644,Z2644⟩,⟨Z3382,(R Z7021 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3719,(R (R Z7253 u30 30) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1119,Z4606,Z1119,Z1119⟩,⟨Z1939,Z5304,Z1939,Z1939⟩,⟨(R u53 Z2819 53),(R Z6538 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z296 15),(R Z3980 u78 78),(R (R Z7424 u16 16) u30 30),(R u15 Z296 15)⟩,⟨(R Z1232 u96 96),(R Z4775 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2070 112),Z5521,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2953 57),(R Z6782 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4198,(R Z7511 u64 64),(R u68 Z577 68)⟩,⟨(R Z1418 u27 27),(R Z4895 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2401,Z5654,Z2401,Z2401⟩,⟨(R (R Z3209 u110 110) u125 125),Z6908,(R (R Z3209 u110 110) u125 125),(R (R Z3209 u110 110) u125 125)⟩⟩,⟨⟨Z940,(R Z4426 u96 96),(R (R Z7768 u30 30) u64 64),Z940⟩,⟨(R u65 Z1698 65),Z5164,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,Z5871,Z2671,Z2671⟩,⟨Z3465,(R Z7064 u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3780,(R Z7298 u16 16),(R u68 Z160 68)⟩,⟨Z1146,(R Z4685 u114 114),Z1146,Z1146⟩,⟨(R Z1976 u110 110),(R Z5340 u96 96),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2869,(R Z6670 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z361 68),(R Z4032 u78 78),(R Z7441 u16 16),(R u68 Z361 68)⟩,⟨Z1288,(R Z4797 u78 78),Z1288,Z1288⟩,⟨Z2191,Z5558,Z2191,Z2191⟩,⟨(R u121 Z3027 121),Z6812,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z657,Z4245,(R Z7577 u64 64),Z657⟩,⟨Z1475,Z5070,Z1475,Z1475⟩,⟨(R u112 Z2486 112),Z5698,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨(R Z3259 u125 125),(R (R Z6942 u16 16) u110 110),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4461 u96 96),(R Z7812 u110 110),(R u4 Z984 4)⟩,⟨Z1799,(R Z5195 u96 96),Z1799,Z1799⟩,⟨Z2717,(R Z6110 u16 16),Z2717,Z2717⟩,⟨Z3533,(R Z7085 u30 30),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3827,(R (R Z7358 u30 30) u110 110),(R u1 Z176 1)⟩,⟨Z1175,Z4710,Z1175,Z1175⟩,⟨Z2010,Z5368,Z2010,Z2010⟩,⟨Z2901,Z6731,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z398 1),Z4134,(R Z7458 u16 16),(R u1 Z398 1)⟩,⟨Z1336,(R (R Z4833 u78 78) u96 96),Z1336,Z1336⟩,⟨(R Z2237 u105 105),(R Z5593 u96 96),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3084,(R Z6843 u30 30),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z725 15),Z4295,Z7661,(R u15 Z725 15)⟩,⟨(R Z1548 u96 96),Z5110,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5750,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3335,(R Z6994 u30 30),Z3335,Z3335⟩⟩,⟨⟨(R u53 Z1027 53),Z4501,(R Z7841 u64 64),(R u53 Z1027 53)⟩,⟨(R u4 Z1836 4),Z5232,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),(R Z6326 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3585,(R Z7148 u110 110),Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37439 ok37439)
