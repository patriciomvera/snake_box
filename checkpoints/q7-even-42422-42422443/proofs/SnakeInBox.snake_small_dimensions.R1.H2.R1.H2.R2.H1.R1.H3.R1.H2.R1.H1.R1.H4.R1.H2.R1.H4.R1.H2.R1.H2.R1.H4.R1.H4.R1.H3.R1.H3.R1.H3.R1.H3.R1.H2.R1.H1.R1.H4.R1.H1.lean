import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s37733 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3416479) (lf 1130525562998865952) (lf 155655)) (node (lf 127005875314855) (lf 100064484048942) (lf 8191327227616722354196) (lf 127005875314855)) (node (lf 14161584323) (lf 810742494416715820) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800609) (lf 9150566947541339553850) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1138699) (lf 3359031) (lf 891816086956720188) (lf 1138699)) (node (lf 8707709976289488437388) (lf 102263507550266) (lf 6936804518712649908250) (lf 8707709976289488437388)) (node (lf 13893214411) (lf 9372062976718496792620) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 9372062995410194464846) (lf 892971) (lf 892971))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7010501415318493364236) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1144039658738401380) (lf 7010555472807673069606) (lf 1499191)) (node (lf 51132995625029) (lf 7896026217641687826484) (lf 51132995625029) (lf 51132995625029)) (node (lf 958547) (lf 9298276031209849946212) (lf 958547) (lf 958547))) (node (node (lf 6375612443) (lf 12080021509) (lf 7969822180245194080270) (lf 6375612443)) (node (lf 94905178124557991190806554) (lf 139650191573046) (lf 8560289170271767347292) (lf 94905178124557991190806554)) (node (lf 122610245066955) (lf 9371783759039157452854) (lf 122610245066955) (lf 122610245066955)) (node (lf 2039929) (lf 1022407285298987028) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597579) (lf 3195157) (lf 1022413883576811558) (lf 1597579)) (node (lf 7046832169) (lf 136348368306222) (lf 7010483406417541988374) (lf 7046832169)) (node (lf 1026930679425286276) (lf 8043591158634331406380) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280612) (lf 9298086866831360507980) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887652990688889487364) (lf 3506491) (lf 990896378270679102) (lf 9887652990688889487364)) (node (lf 11879686313) (lf 112159112200268) (lf 7010501426313609642016) (lf 11879686313)) (node (lf 100344827939107644646129676) (lf 1144014369366392878) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958091) (lf 1117018059967332436) (lf 1958091) (lf 1958091))) (node (node (lf 84023517546404981246148614) (lf 3260777) (lf 8117234003248553295886) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 102266124582956) (lf 8191345251910836518950) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 9371783757939645825076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023635) (lf 1022408384273760268) (lf 2023635) (lf 2023635))) (node (node (lf 6375858191) (lf 14630469637) (lf 8191327224318187470862) (lf 6375858191)) (node (lf 68723570810925) (lf 125358016593996) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057749) (lf 1135007169977679926) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121531562716496056) (lf 1022405086409916438) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 188423) (lf 3277089) (lf 1022418282294476848) (lf 188423)) (node (lf 3959808043) (lf 98965106982964) (lf 8191147084731138834454) (lf 3959808043)) (node (lf 127007486173379) (lf 8043618180232095678508) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563297027211302) (lf 9371972922318135263308) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1187857) (lf 3375437) (lf 1130524466037358662) (lf 1187857)) (node (lf 12550856883) (lf 9060483156) (lf 8117423164328507850784) (lf 12550856883)) (node (lf 100949364644899552838074382) (lf 1117005965339246638) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2072813) (lf 1144031961552781398) (lf 2072813) (lf 2072813))) (node (node (lf 5972893717) (lf 3252619) (lf 6936669404126758780942) (lf 5972893717)) (node (lf 9076626847213796245654) (lf 14362001454) (lf 8560145035292481929272) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 98962489638964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566517) (lf 1022399588314824718) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013854883) (lf 16644104312) (lf 7969714097152671875092) (lf 12013854883)) (node (lf 4228341807) (lf 15301640276) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701911) (lf 8486529194683838267446) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852565098911132447113276) (lf 1022439171270885398) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1106053) (lf 3457325) (lf 846777891659677752) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 981884783385329718) (lf 7969876227838769135638) (lf 90673421238057828838834188)) (node (lf 1646791) (lf 1144008871808499756) (lf 1646791) (lf 1646791)) (node (lf 13282128667113555558440) (lf 981897974907617358) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1450129) (lf 3408215) (lf 6124958620587021942796) (lf 1450129)) (node (lf 93091568025196665124454420) (lf 1144034161180262490) (lf 7231952429390097743908) (lf 93091568025196665124454420)) (node (lf 1679561) (lf 1144034160575987758) (lf 1679561) (lf 1679561)) (node (lf 1958119) (lf 9371972930014716657754) (lf 1958119) (lf 1958119))) (node (node (lf 3959644171) (lf 3383707) (lf 6125057700878335901710) (lf 3959644171)) (node (lf 16711622839) (lf 125356405981236) (lf 7969876249829001691198) (lf 16711622839)) (node (lf 136354006220952) (lf 1144013269855109172) (lf 136354006220952) (lf 136354006220952)) (node (lf 8523800679) (lf 1130507969604599822) (lf 8523800679) (lf 8523800679))) (node (node (lf 125906229502117) (lf 837764097751072812) (lf 8117396136133673811988) (lf 125906229502117)) (node (lf 12819308705) (lf 139652607492186) (lf 12819308705) (lf 12819308705)) (node (lf 140202699612375) (lf 9371864826031473524794) (lf 140202699612375) (lf 140202699612375)) (node (lf 1148555360443678942) (lf 1130493677161185312) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 846766896543399972) (lf 548899)) (node (lf 8486322021408760414342) (lf 102263641554990) (lf 6493947550754970746902) (lf 8486322021408760414342)) (node (lf 8338874188302428700867) (lf 963864884029014060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 1116994970223116346) (lf 827491) (lf 827491))) (node (node (lf 1812062219) (lf 3506487) (lf 1130522266342981692) (lf 1812062219)) (node (lf 61026184060943) (lf 1026922976333217797) (lf 7010609509406131847194) (lf 61026184060943)) (node (lf 13893198019) (lf 927840484519739438) (lf 13893198019) (lf 13893198019)) (node (lf 909355) (lf 1035945568885194836) (lf 909355) (lf 909355))) (node (node (lf 10182981044251920580612) (lf 3424613) (lf 7010591487311040937996) (lf 10182981044251920580612)) (node (lf 65425170178103) (lf 1135033558995271782) (lf 7231952430489609371686) (lf 65425170178103)) (node (lf 48933972254741) (lf 9150404814656219037748) (lf 48933972254741) (lf 48933972254741)) (node (lf 974899) (lf 9372063008604333998182) (lf 974899) (lf 974899))) (node (node (lf 4228128783) (lf 12214902838) (lf 8117414147233648443406) (lf 4228128783)) (node (lf 105015911276699) (lf 117660227125306) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675162) (lf 9150503894947532996662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8120901689) (lf 846758100450377748) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 1022420480646676518) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 139646903238702) (lf 8191075027137100775446) (lf 12416524455)) (node (lf 56629748359235) (lf 9371756731943835041836) (lf 56629748359235) (lf 56629748359235)) (node (lf 134705812644005) (lf 963882476886474828) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 774698310208405636) (lf 3547567) (lf 1044959920871243838) (lf 774698310208405636)) (node (lf 11879686289) (lf 1144026463994478597) (lf 8191147090228696973344) (lf 11879686289)) (node (lf 14832738501) (lf 1135009369000722478) (lf 14832738501) (lf 14832738501)) (node (lf 2056395) (lf 1135043453861691476) (lf 2056395) (lf 2056395))) (node (node (lf 819738705199775878) (lf 3391851) (lf 6493929531958414721038) (lf 819738705199775878)) (node (lf 101717107859607) (lf 119858310889516) (lf 8191210149419573297200) (lf 101717107859607)) (node (lf 122610110881991) (lf 918833286473154612) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 846753702403866636) (lf 2056371) (lf 2056371))) (node (node (lf 10551960982613844475918) (lf 1089632) (lf 6124994653782087483412) (lf 10551960982613844475918)) (node (lf 16980091067) (lf 139651667968076) (lf 16980091067) (lf 16980091067)) (node (lf 138553297944780) (lf 8486466144289054965814) (lf 138553297944780) (lf 138553297944780)) (node (lf 1040507) (lf 1130500273559961622) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1237127) (lf 3178789) (lf 1022421580829409328) (lf 1237127)) (node (lf 12550774955) (lf 1035926879402246196) (lf 8191183113528157863958) (lf 12550774955)) (node (lf 8486466154191170060422) (lf 9297996777246626889772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 9298276018015710412876) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731789) (lf 3359055) (lf 1022438076188426328) (lf 2214731789)) (node (lf 12550824083) (lf 136348368306260) (lf 8191327234213792120864) (lf 12550824083)) (node (lf 16040714439) (lf 6443139118) (lf 16040714439) (lf 16040714439)) (node (lf 15906676941) (lf 9371972927815693402198) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268893333) (lf 3449251) (lf 8117261024846317568014) (lf 10268893333)) (node (lf 31339772813353) (lf 15435874350) (lf 8191327247407931654200) (lf 31339772813353)) (node (lf 1777753) (lf 1144013269855010868) (lf 1777753) (lf 1777753)) (node (lf 16980582645) (lf 1130491476929937422) (lf 16980582645) (lf 16980582645))) (node (node (lf 55528894275619) (lf 17046683653) (lf 7010501419716539875348) (lf 55528894275619)) (node (lf 69823216672815) (lf 17046683732) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523620447) (lf 9150620988537844842550) (lf 8523620447) (lf 8523620447)) (node (lf 1139548161054703836) (lf 1130491477735243802) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1646727) (lf 3440943) (lf 1022425979412856888) (lf 1646727)) (node (lf 103915460059277) (lf 1026920779659116598) (lf 8117540252421261557782) (lf 103915460059277)) (node (lf 14564270277) (lf 9298140892434703007788) (lf 14564270277) (lf 14564270277)) (node (lf 136904835916005) (lf 9371927887421373104206) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3422724115) (lf 3539287) (lf 8191020978444014092300) (lf 3422724115)) (node (lf 103916265447589) (lf 126452897726560) (lf 7010609514903689986084) (lf 103916265447589)) (node (lf 5839167571) (lf 1035953265466703918) (lf 5839167571) (lf 5839167571)) (node (lf 16040911055) (lf 9298276025712291807322) (lf 16040911055) (lf 16040911055))) (node (node (lf 10404369013426299748362) (lf 3506559) (lf 7231862345302922264590) (lf 10404369013426299748362)) (node (lf 12416622745) (lf 139650057355316) (lf 7969885257028256448574) (lf 12416622745)) (node (lf 1794139) (lf 9298194940028278063156) (lf 1794139) (lf 1794139)) (node (lf 7986798647) (lf 1130512367651176462) (lf 7986798647) (lf 7986798647))) (node (node (lf 8412526040113556504708) (lf 94566926254124) (lf 7231970434992514236436) (lf 8412526040113556504708)) (node (lf 12685025441) (lf 16912449632) (lf 12685025441) (lf 12685025441)) (node (lf 122610177982670) (lf 9150512904345811009594) (lf 122610177982670) (lf 122610177982670)) (node (lf 9408965512754617893054) (lf 1130500274231050272) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 1022424878559035428) (lf 1335429)) (node (lf 2751782949) (lf 117656804573230) (lf 7231817313704694988822) (lf 2751782949)) (node (lf 55531042086981) (lf 1135001672419229740) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876195) (lf 9371972912422530613306) (lf 1876195) (lf 1876195))) (node (node (lf 13624254603) (lf 3227961) (lf 1044938474623098940) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 1035930177802911802) (lf 8117423161029972967450) (lf 91277957943850287122169870)) (node (lf 14698504331) (lf 1116991671687872558) (lf 14698504331) (lf 14698504331)) (node (lf 109412288176133264657432618) (lf 1035947767908483156) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 810731505810817156) (lf 3359079) (lf 8560145011103226118156) (lf 810731505810817156)) (node (lf 30239992635415) (lf 1135043454599921784) (lf 7010609516003201613862) (lf 30239992635415)) (node (lf 102762974726246480931749908) (lf 7600896326860307644468) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111830139851395718072385586) (lf 124807724097604) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4228079639) (lf 12483354682) (lf 7969849201842958352398) (lf 4228079639)) (node (lf 9224227824150620029082) (lf 126456320278586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 8486430115492035936310) (lf 1810525) (lf 1810525)) (node (lf 136905641238745) (lf 1022424877485293588) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 303109) (lf 3277083) (lf 1022424878693253158) (lf 303109)) (node (lf 15637749925) (lf 837768495663366196) (lf 8117306065240637866006) (lf 15637749925)) (node (lf 98530627489893313900199942) (lf 819749696624312364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 9298140910026889052236) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 918828891648401540) (lf 3260741) (lf 972885279906660420) (lf 918828891648401540)) (node (lf 3691421747) (lf 1026933973664432206) (lf 8191183119025716002848) (lf 3691421747)) (node (lf 121509793800333) (lf 981896874993221678) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 8486484176279750525014) (lf 1941613) (lf 1941613))) (node (node (lf 963870385950048390) (lf 3285391) (lf 7231799294908138962958) (lf 963870385950048390)) (node (lf 105015642841239) (lf 136350985551916) (lf 7231970454783723536440) (lf 105015642841239)) (node (lf 135804250415255) (lf 7896134304032744914996) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056518695862450) (lf 1022425976460066828) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805772432) (lf 15301910628) (lf 8117243013746342936596) (lf 10805772432)) (node (lf 12685058221) (lf 13825212494) (lf 12685058221) (lf 12685058221)) (node (lf 138553297944780) (lf 981884780768084022) (lf 138553297944780) (lf 138553297944780)) (node (lf 2089211) (lf 1022421579084578838) (lf 2089211) (lf 2089211)))) (node (node (node (lf 204805) (lf 3326245) (lf 1022425978875985968) (lf 204805)) (node (lf 837764100167843978) (lf 1144013270325116980) (lf 8117414151631694954518) (lf 837764100167843978)) (node (lf 4899528773) (lf 7896134299634698403884) (lf 4899528773) (lf 4899528773)) (node (lf 8781695141208057757862) (lf 1117005965339295822) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10805715087) (lf 3490127) (lf 1130525566756962392) (lf 10805715087)) (node (lf 33538661834773) (lf 139646903238740) (lf 7010510435711887654948) (lf 33538661834773)) (node (lf 122609439694991) (lf 117654187327534) (lf 122609439694991) (lf 122609439694991)) (node (lf 15906480301) (lf 9372062999808240975958) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805780629) (lf 3375485) (lf 6493974567954688507918) (lf 10805780629)) (node (lf 11511025036863824265240) (lf 100067638165556) (lf 8191210156016643063868) (lf 11511025036863824265240)) (node (lf 66526963769429) (lf 9371909858729212428340) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549813) (lf 1022413881966198798) (lf 16980549813) (lf 16980549813))) (node (node (lf 88255274378863047984037892) (lf 94566925844524) (lf 6936723450620822208532) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 136353804124246) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451407) (lf 9372062982216054931510) (lf 69825364451407) (lf 69825364451407)) (node (lf 9335178535360133824700) (lf 1022418280818081818) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1646725) (lf 3211569) (lf 1130524465097834552) (lf 1646725)) (node (lf 103915728511117) (lf 1116992772206690358) (lf 6493974574551758274586) (lf 103915728511117)) (node (lf 15638143177) (lf 1135001672419639340) (lf 15638143177) (lf 15638143177)) (node (lf 16712016101) (lf 1135020364117311566) (lf 16712016101) (lf 16712016101))) (node (node (lf 10403094675) (lf 3277145) (lf 8191029985643268849676) (lf 10403094675)) (node (lf 134702591025301) (lf 139647037456480) (lf 8191201135623248773156) (lf 134702591025301)) (node (lf 6107619411) (lf 1135033558256893998) (lf 6107619411) (lf 6107619411)) (node (lf 1958065) (lf 1135032458745249888) (lf 1958065) (lf 1958065))) (node (node (lf 119857170497674) (lf 3342721) (lf 7010510423617259749390) (lf 119857170497674)) (node (lf 16711622809) (lf 12214501430) (lf 8560262132181328658494) (lf 16711622809)) (node (lf 104576584825608357357961242) (lf 9372080995515052818484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 1022438071222370318) (lf 16712130775) (lf 16712130775))) (node (node (lf 56628540153895) (lf 1035922481221517356) (lf 8560136008302017871892) (lf 56628540153895)) (node (lf 104466222612640) (lf 138553766936676) (lf 104466222612640) (lf 104466222612640)) (node (lf 1144036915530088654) (lf 1116994970223018042) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 8389599329) (lf 1130506871300915232) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1130522264732368932) (lf 1335431)) (node (lf 3288670245) (lf 125353251864622) (lf 6125039690877872898070) (lf 3288670245)) (node (lf 125907840311491) (lf 7527082324569524437036) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 9372080998813587701818) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3359035) (lf 1130512370872401982) (lf 11476885643)) (node (lf 26941189365777) (lf 1135009369739460666) (lf 8191345245313766752282) (lf 26941189365777)) (node (lf 51132458688525) (lf 927841584031383598) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941707) (lf 136347495694420) (lf 1941707) (lf 1941707))) (node (node (lf 98966248267908) (lf 3506535) (lf 5903624714399380570126) (lf 98966248267908)) (node (lf 93696104730989123407855638) (lf 1144052852877934716) (lf 7969849215037097885734) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 837768493180338228) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 1022399588180606988) (lf 2007251) (lf 2007251))) (node (node (lf 6375858203) (lf 13825531982) (lf 8191237152325639897102) (lf 6375858203)) (node (lf 1548349) (lf 13690896460) (lf 1548349) (lf 1548349)) (node (lf 51133398294605) (lf 100062001266742) (lf 51133398294605) (lf 51133398294605)) (node (lf 1121531563521933528) (lf 1022438071625023508) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1351813) (lf 3490079) (lf 1022438072832983078) (lf 1351813)) (node (lf 1400875) (lf 927840488210939956) (lf 8117315072439892623382) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 7527109346167288709164) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65427989127207) (lf 1135019264605683788) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 927820697673220230) (lf 3211591) (lf 1130525565414785092) (lf 927820697673220230)) (node (lf 12282405043) (lf 119855693643860) (lf 8191201133424225517600) (lf 12282405043)) (node (lf 52232104501263) (lf 1135019264605519918) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389501005) (lf 1026938369496318038) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825410071) (lf 3424627) (lf 8191029986742780477454) (lf 3825410071)) (node (lf 135801968320663) (lf 12214255662) (lf 8560136028093227171896) (lf 135801968320663)) (node (lf 135804653068439) (lf 9150512901047276126260) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131093) (lf 1130525561656688652) (lf 8121131093) (lf 8121131093))) (node (node (lf 11208532131) (lf 15436144742) (lf 6051252713483388846100) (lf 11208532131)) (node (lf 1564735) (lf 139651802185806) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 1026920777310273590) (lf 53332690034767) (lf 53332690034767)) (node (lf 8389566557) (lf 1022435872735952918) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 335897) (lf 3309863) (lf 1130524464560963632) (lf 335897)) (node (lf 26941055082509) (lf 918834388467810358) (lf 7969849206241004863510) (lf 26941055082509)) (node (lf 7047028805) (lf 9298086849239174463532) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 8412679181188222074958) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456909) (lf 3473749) (lf 1044959922884509788) (lf 11879456909)) (node (lf 31339638464533) (lf 119855827910746) (lf 8117360116132747804708) (lf 31339638464533)) (node (lf 8781650092016033906830) (lf 119853210615854) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 1135026961187078234) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563942553) (lf 3473789) (lf 7231844330904412749838) (lf 14563942553)) (node (lf 12416639157) (lf 12080283700) (lf 8117459208518689669180) (lf 12416639157)) (node (lf 136903762043081) (lf 9371927873127721943092) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523817079) (lf 846754801915494414) (lf 8523817079) (lf 8523817079))) (node (node (lf 125906229436579) (lf 810742499986800684) (lf 6936804515414115024916) (lf 125906229436579)) (node (lf 12819341497) (lf 125358956118106) (lf 12819341497) (lf 12819341497)) (node (lf 6376054863) (lf 918836585008037946) (lf 6376054863) (lf 6376054863)) (node (lf 69826975227999) (lf 1022424877887946778) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1384601) (lf 3375413) (lf 1130507972691607612) (lf 1384601)) (node (lf 8707709976289488486564) (lf 1144014369970962486) (lf 7231844337501482516506) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 9150620983040286703660) (lf 6107553867) (lf 6107553867)) (node (lf 16712016041) (lf 9371972923417646891086) (lf 16712016041) (lf 16712016041))) (node (node (lf 12013723795) (lf 3440987) (lf 7305631306099873546252) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 1117018060974129252) (lf 8560145024297365651492) (lf 9002857885867424759956)) (node (lf 14698569923) (lf 6863008549512073887796) (lf 14698569923) (lf 14698569923)) (node (lf 1908913) (lf 1144052852273938528) (lf 1908913) (lf 1908913))) (node (node (lf 981886983751221386) (lf 11543814188) (lf 7969786151448175050766) (lf 981886983751221386)) (node (lf 94905178124558541550665770) (lf 125356540198966) (lf 8191345268403510935620) (lf 94905178124558541550665770)) (node (lf 122610379350227) (lf 837769592691966006) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114783927) (lf 1044959917650018318) (lf 17114783927) (lf 17114783927))) (node (node (lf 88859811084653856798556166) (lf 1135001673158066220) (lf 8191210134026410508308) (lf 88859811084653856798556166)) (node (lf 4765294659) (lf 139653412798566) (lf 4765294659) (lf 4765294659)) (node (lf 6510338137) (lf 9150548933142830039098) (lf 6510338137) (lf 6510338137)) (node (lf 3162371) (lf 1022425977802244128) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155659) (lf 3482023) (lf 1044959918857977888) (lf 155659)) (node (lf 127005875298467) (lf 100064618266670) (lf 8191345242015231868948) (lf 127005875298467)) (node (lf 13624729795) (lf 819749693805674540) (lf 13624729795) (lf 13624729795)) (node (lf 6510321697) (lf 9298140900131284402234) (lf 6510321697) (lf 6510321697))) (node (node (lf 1006739467) (lf 3408183) (lf 1130512370738184252) (lf 1006739467)) (node (lf 34637904994343) (lf 981886982274367546) (lf 7010591495007622332442) (lf 34637904994343)) (node (lf 13758980291) (lf 9372080991117006307372) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 9372081009808703979598) (lf 909411) (lf 909411))) (node (node (lf 1220629) (lf 3514795) (lf 8191093036038052151308) (lf 1220629)) (node (lf 31339772796951) (lf 1117019160351539302) (lf 8191147093527231856678) (lf 31339772796951)) (node (lf 46734814781461) (lf 8043600170231632674868) (lf 46734814781461) (lf 46734814781461)) (node (lf 958515) (lf 9372063007504822370404) (lf 958515) (lf 958515))) (node (node (lf 2214780943) (lf 12080685108) (lf 8191183109130111352846) (lf 2214780943)) (node (lf 105016045559963) (lf 112162668904506) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 7600977392753112088630) (lf 122610245066907) (lf 122610245066907)) (node (lf 66528440295481) (lf 1022408384810631188) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1335443) (lf 3227925) (lf 1130500274633703462) (lf 1335443)) (node (lf 7046897705) (lf 136348502523950) (lf 7231844335302459260950) (lf 7046897705)) (node (lf 1026932878448541828) (lf 810742497369554988) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076771388835266596) (lf 112156629172300) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887797105876965343236) (lf 3522875) (lf 1130524465500487742) (lf 9887797105876965343236)) (node (lf 11879686313) (lf 112159112298572) (lf 7305649331493499338784) (lf 11879686313)) (node (lf 12249124504285601103884) (lf 102261024309294) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1958059) (lf 1144039658134208596) (lf 1958059) (lf 1958059))) (node (node (lf 118207768879251) (lf 3309929) (lf 5682272792713718054926) (lf 118207768879251)) (node (lf 105015777091751) (lf 112161729380396) (lf 8191183127821809025072) (lf 105015777091751)) (node (lf 103367511432038389123694614) (lf 7600977391653600460852) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 1022413881831981068) (lf 2023603) (lf 2023603))) (node (node (lf 10551960966120767406094) (lf 14630821978) (lf 8191345238716696985614) (lf 10551960966120767406094)) (node (lf 1423171021246464044) (lf 126457528238156) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 68725987057741) (lf 1144014369366638646) (lf 68725987057741) (lf 68725987057741)) (node (lf 1121530463204868280) (lf 1022407285433204758) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 319495) (lf 3293473) (lf 1130504673351368752) (lf 319495)) (node (lf 3154468875) (lf 1026919680013271092) (lf 6936804516513626652694) (lf 3154468875)) (node (lf 127008023109831) (lf 837764095133827116) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777095) (lf 9150621000632472748108) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1140973581) (lf 3391821) (lf 1022439174492110918) (lf 1140973581)) (node (lf 12282388643) (lf 125353251864660) (lf 8191210140623480274976) (lf 12282388643)) (node (lf 13893198023) (lf 1135020364117164078) (lf 13893198023) (lf 13893198023)) (node (lf 1941709) (lf 8486529212276024311894) (lf 1941709) (lf 1941709))) (node (node (lf 3825475609) (lf 3375481) (lf 7010456380421731205134) (lf 3825475609)) (node (lf 9076653869361651826838) (lf 14630469678) (lf 7969876246530466807864) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 1026919677798547508) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564565) (lf 1130485979371716622) (lf 7852564565) (lf 7852564565))) (node (node (lf 8338730055520019054755) (lf 16912449541) (lf 8191075026037589147668) (lf 8338730055520019054755)) (node (lf 69823216705583) (lf 15435874388) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338135) (lf 9150611981338590085174) (lf 6510338135) (lf 6510338135)) (node (lf 139104664527069) (lf 1130525562327777302) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1187975) (lf 3522861) (lf 1022420481854636088) (lf 1187975)) (node (lf 97318390292645) (lf 100064484393014) (lf 8191237156723686408214) (lf 97318390292645)) (node (lf 14564270279) (lf 963864884700430380) (lf 14564270279) (lf 14564270279)) (node (lf 108807751456828358694338600) (lf 8486484171881704013902) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1204243) (lf 3424599) (lf 6493893502061884063756) (lf 1204243)) (node (lf 101716973740197) (lf 125353251864672) (lf 7969822192339821985828) (lf 101716973740197)) (node (lf 1679505) (lf 125351037239342) (lf 1679505) (lf 1679505)) (node (lf 2089199) (lf 9150621008329054142554) (lf 2089199) (lf 2089199))) (node (node (lf 6107389979) (lf 3408255) (lf 6789140487533087719438) (lf 6107389979)) (node (lf 136901614297257) (lf 126455917625396) (lf 8117450202418946539582) (lf 136901614297257)) (node (lf 1117012018962432152) (lf 9298185932829023305780) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523800663) (lf 1022424877082640398) (lf 8523800663) (lf 8523800663))) (node (node (lf 6641602578041397330052) (lf 927836090164428844) (lf 8191183112428646236180) (lf 6641602578041397330052)) (node (lf 12819243169) (lf 15301640288) (lf 12819243169) (lf 12819243169)) (node (lf 140202699612367) (lf 927843783457488954) (lf 140202699612367) (lf 140202699612367)) (node (lf 1148555360443678910) (lf 1022408385615937568) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 1022420480512458788) (lf 77978150488493595035746308)) (node (lf 1035927981128999046) (lf 113258757996590) (lf 6789095455934860443670) (lf 1035927981128999046)) (node (lf 1613893) (lf 981879282806931500) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 1135009369001033786) (lf 843875) (lf 843875))) (node (node (lf 9597722763) (lf 3522871) (lf 990895278759051324) (lf 9597722763)) (node (lf 34637770711055) (lf 1026922978548154426) (lf 7969840201240773361690) (lf 34637770711055)) (node (lf 14698537163) (lf 981883680853491758) (lf 14698537163) (lf 14698537163)) (node (lf 811083) (lf 1117010363385823316) (lf 811083) (lf 811083))) (node (node (lf 83418980840614172431630340) (lf 3457381) (lf 8191183108030599725068) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 1144040758115811430) (lf 7969822193439333613606) (lf 31339772698647)) (node (lf 51132995510293) (lf 9297978767246163886132) (lf 51132995510293) (lf 51132995510293)) (node (lf 811091) (lf 9372081023002843512934) (lf 811091) (lf 811091))) (node (node (lf 6375612431) (lf 12214919222) (lf 8191201123528620867598) (lf 6375612431)) (node (lf 105015911211163) (lf 119859250413626) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029609626) (lf 9298077847537477845046) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66527500640313) (lf 1022420479438716948) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1089541) (lf 3162391) (lf 1130506871703568422) (lf 1089541)) (node (lf 15637749927) (lf 139647037456430) (lf 6125057705276382412822) (lf 15637749927)) (node (lf 47834058006599) (lf 6863008545114027376684) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474179749) (lf 981896875395989580) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 918813498284261508) (lf 3359043) (lf 1130531062570352702) (lf 918813498284261508)) (node (lf 1450153) (lf 1144026464464650316) (lf 6936804522011184791584) (lf 1450153)) (node (lf 13758931085) (lf 1144016568389681198) (lf 13758931085) (lf 13758931085)) (node (lf 2056363) (lf 1144050653250650196) (lf 2056363) (lf 2056363))) (node (node (lf 963853893275631750) (lf 3457387) (lf 6789077437138304417806) (lf 963853893275631750)) (node (lf 135802102669479) (lf 11543511084) (lf 8560145030894435418160) (lf 135802102669479)) (node (lf 135804653084887) (lf 8486421107193269551156) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 1022420478901846028) (lf 1859795) (lf 1859795))) (node (node (lf 10551960982613441822734) (lf 786439) (lf 6789077440436839301140) (lf 10551960982613441822734)) (node (lf 103916399665325) (lf 13825114190) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832845004) (lf 9150548930943806783542) (lf 14832845004) (lf 14832845004)) (node (lf 1007707) (lf 1022418280549646358) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1368199) (lf 3195173) (lf 1130507971886301232) (lf 1368199)) (node (lf 11611234443) (lf 1116991672560844852) (lf 7010609507207108591638) (lf 11611234443)) (node (lf 8486466157489772093574) (lf 9371783753541599313964) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 9372062994310682837068) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 3408207) (lf 1130524467245318232) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 138547391594580) (lf 8191345248612301635616) (lf 6863008549520194945170)) (node (lf 13893165199) (lf 136347495596078) (lf 13893165199) (lf 13893165199)) (node (lf 15906676909) (lf 9150621006130030886998) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805780631) (lf 3539321) (lf 8191048001141289992206) (lf 10805780631)) (node (lf 31339772813337) (lf 16643981358) (lf 8191345261806441168952) (lf 31339772813337)) (node (lf 53332287348821) (lf 963869282746941492) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114405) (lf 1022407284896333838) (lf 16712114405) (lf 16712114405))) (node (node (lf 55528894308389) (lf 17046741118) (lf 7969732111551181389844) (lf 55528894308389)) (node (lf 8523341879) (lf 14362083414) (lf 8523341879) (lf 8523341879)) (node (lf 52232909938767) (lf 9298194941127789690934) (lf 52232909938767) (lf 52232909938767)) (node (lf 1139548161054703804) (lf 1022407285701640218) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1187973) (lf 3457327) (lf 972878681226281016) (lf 1187973)) (node (lf 103915728511141) (lf 1035927978779656246) (lf 8191327228716233981974) (lf 103915728511141)) (node (lf 15638012101) (lf 9371927868729675431980) (lf 15638012101) (lf 15638012101)) (node (lf 16712016103) (lf 1026933971449806926) (lf 16712016103) (lf 16712016103))) (node (node (lf 5570207763) (lf 3178841) (lf 6124994649384040972300) (lf 5570207763)) (node (lf 103916265447573) (lf 136348368306272) (lf 7231970443788607258660) (lf 103916265447573)) (node (lf 6107603027) (lf 1135032458745249838) (lf 6107603027) (lf 6107603027)) (node (lf 17114718415) (lf 9372063002007264231514) (lf 17114718415) (lf 17114718415))) (node (node (lf 120409073868947) (lf 3539327) (lf 7305649321597894688782) (lf 120409073868947)) (node (lf 16711622837) (lf 102266795671606) (lf 8191246185913173721150) (lf 16711622837)) (node (lf 52233044189211) (lf 9371981916323250487348) (lf 52233044189211) (lf 52233044189211)) (node (lf 7986667575) (lf 972855591482097678) (lf 7986667575) (lf 7986667575))) (node (node (lf 8412526040113757855876) (lf 94567060471852) (lf 7969840197942238478356) (lf 8412526040113757855876)) (node (lf 12416589985) (lf 17046683744) (lf 12416589985) (lf 12416589985)) (node (lf 139652943790294) (lf 9298086856935755857978) (lf 139652943790294) (lf 139652943790294)) (node (lf 8523849849) (lf 1022418281220735008) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 1130511269615927332) (lf 1597573)) (node (lf 3288670247) (lf 119855827861550) (lf 7305604289999667413014) (lf 3288670247)) (node (lf 97926090784102505085681668) (lf 1144008871808188460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 9298194943326812946490) (lf 1892579) (lf 1892579))) (node (node (lf 10403045515) (lf 3277113) (lf 1044959920737026108) (lf 10403045515)) (node (lf 91277957943850287122137102) (lf 1035930177937129530) (lf 8191210137324945391642) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 1135006070465789998) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 1135026961187029076) (lf 1958125) (lf 1958125))) (node (node (lf 83572884127876) (lf 3408231) (lf 8191345237617185357836) (lf 83572884127876)) (node (lf 34638307581975) (lf 1144050653720461432) (lf 7231970444888118886438) (lf 34638307581975)) (node (lf 1761367) (lf 837768492375031860) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 1022395190134030348) (lf 2023669) (lf 2023669))) (node (node (lf 6375563287) (lf 13690830853) (lf 8117423154432903200782) (lf 6375563287)) (node (lf 9224227824150619963546) (lf 136351925076026) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555817045) (lf 9150512902146787754038) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905641238713) (lf 1130511268542185492) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 565253) (lf 3408159) (lf 1022425978204897318) (lf 565253)) (node (lf 12416589993) (lf 837768495797583924) (lf 8191093041535610290198) (lf 12416589993)) (node (lf 98531217785703672605851654) (lf 9150404810258172526636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8707908163813707907236) (lf 9371927886321861476428) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3154255887) (lf 3293509) (lf 1022438074846249028) (lf 3154255887)) (node (lf 3959857203) (lf 1035941173053407310) (lf 7010609512704666730528) (lf 3959857203)) (node (lf 8707854107422429315212) (lf 112156629106734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501029) (lf 9150566962934502342742) (lf 8389501029) (lf 8389501029))) (node (node (lf 1253401) (lf 3482023) (lf 7305586271203111387150) (lf 1253401)) (node (lf 100617327796375) (lf 138550008840236) (lf 7969840217733447778360) (lf 100617327796375)) (node (lf 122609976631447) (lf 8043708256622689763380) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 1022435872064864268) (lf 2007157) (lf 2007157))) (node (node (lf 2617548835) (lf 15301927012) (lf 8191029990041315360788) (lf 2617548835)) (node (lf 16980091061) (lf 126457662455886) (lf 16980091061) (lf 16980091061)) (node (lf 16913244364) (lf 9150566945342316298294) (lf 16913244364) (lf 16913244364)) (node (lf 2056411) (lf 1022424877619511318) (lf 2056411) (lf 2056411)))) (node (node (node (lf 204817) (lf 3162407) (lf 1130512369932877872) (lf 204817)) (node (lf 1417261) (lf 1144013270459334708) (lf 8191201127926667378710) (lf 1417261)) (node (lf 5973286983) (lf 8043708252224643252268) (lf 5973286983) (lf 5973286983)) (node (lf 9076843046387410583718) (lf 1135020364117213262) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456911) (lf 3539279) (lf 1044959922616074328) (lf 11879456911)) (node (lf 29140480991253) (lf 1026938371845161046) (lf 7305658340891777351716) (lf 29140480991253)) (node (lf 122609439662223) (lf 1026938369496236078) (lf 122609439662223) (lf 122609439662223)) (node (lf 1957999) (lf 9372081014206750490710) (lf 1957999) (lf 1957999))) (node (node (lf 12416393365) (lf 3391869) (lf 6789122473134578204686) (lf 12416393365)) (node (lf 94300641405253634983526424) (lf 102266661453876) (lf 8560145037491505184828) (lf 94300641405253634983526424)) (node (lf 66526963769417) (lf 981883681256456244) (lf 66526963769417) (lf 66526963769417)) (node (lf 16443547829) (lf 1130500273023090702) (lf 16443547829) (lf 16443547829))) (node (node (lf 88255274414891845003001860) (lf 94567060062252) (lf 7010510426915794632724) (lf 88255274414891845003001860)) (node (lf 17114325175) (lf 138552827412566) (lf 17114325175) (lf 17114325175)) (node (lf 6376087631) (lf 9372080996614564446262) (lf 6376087631) (lf 6376087631)) (node (lf 2089087) (lf 846761398985261082) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1253521) (lf 3244337) (lf 1130525564609478712) (lf 1253521)) (node (lf 130304007577741) (lf 1135007170581987382) (lf 6789122479731647971354) (lf 130304007577741)) (node (lf 1663051) (lf 1144008871808598060) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 1144027563506270286) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013707411) (lf 3293529) (lf 8191048000041778364428) (lf 12013707411)) (node (lf 103915996881045) (lf 1035953267547095140) (lf 7231979450987862016036) (lf 103915996881045)) (node (lf 14698602707) (lf 1135043453861691438) (lf 14698602707) (lf 14698602707)) (node (lf 1941737) (lf 1144039658134208608) (lf 1941737) (lf 1941737))) (node (node (lf 119859250946194) (lf 1105925) (lf 7305658328797149446158) (lf 119859250946194)) (node (lf 9150418326558640242840) (lf 117659958689846) (lf 8191345265104976052286) (lf 9150418326558640242840)) (node (lf 104576584825608357357895706) (lf 7527109351664846848054) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130743) (lf 1130524462279262222) (lf 16712130743) (lf 16712130743))) (node (node (lf 56628003266595) (lf 1035922481355735084) (lf 7231979442191768993812) (lf 56628003266595)) (node (lf 104466222547104) (lf 139653278580836) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332690051161) (lf 1135009369000935482) (lf 53332690051161) (lf 53332690051161)) (node (lf 211114689265784) (lf 1022421579755667488) (lf 211114689265784) (lf 211114689265784))))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 1022438072698765348) (lf 1597575)) (node (lf 3825541157) (lf 125353386082350) (lf 6493974572352735019030) (lf 3825541157)) (node (lf 125907840344261) (lf 7600869300864496861228) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930430971941) (lf 927853679062138956) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 13624369291) (lf 3391803) (lf 972881979761164350) (lf 13624369291)) (node (lf 11215841098488869093392) (lf 1144016568860000314) (lf 6125057710773940551712) (lf 11215841098488869093392)) (node (lf 51132458639373) (lf 100062001020974) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941675) (lf 138546787385428) (lf 1941675) (lf 1941675))) (node (node (lf 1237015) (lf 3539303) (lf 6051198666989325418510) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 11543101484) (lf 8117423167627042734118) (lf 93696104730989123407757334)) (node (lf 52232641372183) (lf 8412553066105004310580) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 1022401787203895308) (lf 2007219) (lf 2007219))) (node (node (lf 4228046863) (lf 688133) (lf 7969885230639977381902) (lf 4228046863)) (node (lf 33539064504365) (lf 117661435084876) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605909) (lf 1026920777310175286) (lf 68725718605909) (lf 68725718605909)) (node (lf 1121531563521933496) (lf 1130525562193559572) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1613957) (lf 3522847) (lf 1130524463889874982) (lf 1613957)) (node (lf 3154485291) (lf 98964972666932) (lf 8191102048734865047574) (lf 3154485291)) (node (lf 127007486189767) (lf 7600896322462261133356) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273252903) (lf 1144026463994642508) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 927820697673220230) (lf 3293511) (lf 1044959921273897028) (lf 927820697673220230)) (node (lf 12550840499) (lf 119855827861588) (lf 8560136014899087638560) (lf 12550840499)) (node (lf 12322920488879339946054) (lf 981897974504865838) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8389500973) (lf 1035945568885276758) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972893719) (lf 3473779) (lf 5903651735997144842254) (lf 5972893719)) (node (lf 7010591510958326464662) (lf 12482723886) (lf 7231979461982978293816) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 9298086853637220974644) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131061) (lf 1044959917515800588) (lf 8121131061) (lf 8121131061))) (node (node (lf 11476967587) (lf 16643981317) (lf 6789122476433113088020) (lf 11476967587)) (node (lf 34638576148527) (lf 14362001492) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 1035927976699232310) (lf 69825498701915) (lf 69825498701915)) (node (lf 8389566525) (lf 990874388038123542) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 598041) (lf 3326247) (lf 1022439173015715888) (lf 598041)) (node (lf 33538393350157) (lf 927841587722567734) (lf 8117423158830949711894) (lf 33538393350157)) (node (lf 7047159881) (lf 9371873825534146887724) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498697) (lf 9150548944137946316878) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187981) (lf 3490133) (lf 1044959923018727518) (lf 1187981)) (node (lf 33538661720085) (lf 1035947770123173978) (lf 8191147092427720228900) (lf 33538661720085)) (node (lf 1695949) (lf 1026940568519524398) (lf 1695949) (lf 1695949)) (node (lf 8523735119) (lf 1144034160576036954) (lf 8523735119) (lf 8523735119))) (node (node (lf 14564139161) (lf 3506557) (lf 7969714093854136991758) (lf 14564139161)) (node (lf 136901614297269) (lf 117659824472116) (lf 8117540273311982485564) (lf 136901614297269)) (node (lf 136903762043033) (lf 1026919677798645812) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147495) (lf 1022420479036063758) (lf 8121147495) (lf 8121147495))) (node (node (lf 99517413531813) (lf 819749699107340332) (lf 7010591491709087449108) (lf 99517413531813)) (node (lf 12819341489) (lf 126458467762266) (lf 12819341489) (lf 12819341489)) (node (lf 8523604055) (lf 8412634134196832010298) (lf 8523604055) (lf 8523604055)) (node (lf 115457101795695841518534718) (lf 1022438072027676698) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1646745) (lf 3424565) (lf 882808887701962812) (lf 1646745)) (node (lf 8707655931444491223180) (lf 918836587491065914) (lf 8117288053041151606810) (lf 8707655931444491223180)) (node (lf 5302214667) (lf 9298194935630231552044) (lf 5302214667) (lf 5302214667)) (node (lf 9150634525732254580904) (lf 9150621001731984375886) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14161207443) (lf 3473755) (lf 8191075021639542636556) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 1135032459349426276) (lf 8191237164420267802660) (lf 9002839869819446395028)) (node (lf 14698569875) (lf 7527091336166825705524) (lf 14698569875) (lf 14698569875)) (node (lf 130857723297968) (lf 9150621013826612281444) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 2214813719) (lf 11543830572) (lf 8191147080333092323342) (lf 2214813719)) (node (lf 94905178124558541550665754) (lf 126456051843126) (lf 8191345279398627213400) (lf 94905178124558541550665754)) (node (lf 122610379350219) (lf 8412553067204515938358) (lf 122610379350219) (lf 122610379350219)) (node (lf 16577781975) (lf 1022399588717477908) (lf 16577781975) (lf 16577781975))) (node (node (lf 88859811120682653817520134) (lf 1144008872278605868) (lf 8560145015501272629268) (lf 88859811120682653817520134)) (node (lf 97322144410151951708749891) (lf 138555109113976) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332690018337) (lf 9298122885732774887482) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195139) (lf 1022435873407041568) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 286731) (lf 3514795) (lf 1022408385884373028) (lf 286731)) (node (lf 819747502366670982) (lf 102258474074117) (lf 5903651740395191353366) (lf 819747502366670982)) (node (lf 14161600707) (lf 837764092583591980) (lf 14161600707) (lf 14161600707)) (node (lf 6510288929) (lf 1026922976333529146) (lf 6510288929) (lf 6510288929))) (node (node (lf 1812045835) (lf 3424567) (lf 972880880249536572) (lf 1812045835)) (node (lf 26941189316623) (lf 102263507648570) (lf 8117396139432208695322) (lf 26941189316623)) (node (lf 14698520779) (lf 819754091852234798) (lf 14698520779) (lf 14698520779)) (node (lf 1007727) (lf 117654187327572) (lf 1007727) (lf 1007727))) (node (node (lf 46732801155093) (lf 3375461) (lf 6936723446222775697420) (lf 46732801155093)) (node (lf 34638441930791) (lf 1117019160485757030) (lf 6936804525309719674918) (lf 34638441930791)) (node (lf 51133264076869) (lf 819754094670823476) (lf 51133264076869) (lf 51133264076869)) (node (lf 974947) (lf 9372081021903331885156) (lf 974947) (lf 974947))) (node (node (lf 4228128791) (lf 12080021511) (lf 7010609502809062080526) (lf 4228128791)) (node (lf 103916399648923) (lf 113262180548666) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245001371) (lf 8043699250522946633782) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121032793) (lf 1022413882368851988) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1597587) (lf 3277077) (lf 1022418281623388198) (lf 1597587)) (node (lf 11342766245) (lf 138547391594542) (lf 7969714098252183502870) (lf 11342766245)) (node (lf 1026932878649892996) (lf 8486313016404165951532) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307766132933) (lf 1135019264605585484) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9887797121270329483268) (lf 3309885) (lf 1022439173955239998) (lf 9887797121270329483268)) (node (lf 11879686289) (lf 1035940073407561804) (lf 8191093047033168429088) (lf 11879686289)) (node (lf 14832738507) (lf 1026922976333217838) (lf 14832738507) (lf 14832738507)) (node (lf 1859787) (lf 1135033558256894036) (lf 1859787) (lf 1859787))) (node (node (lf 118209782161559) (lf 3342697) (lf 5903633721598635327502) (lf 118209782161559)) (node (lf 105015777091735) (lf 11543412780) (lf 7010609521500759752752) (lf 105015777091735)) (node (lf 122610110882003) (lf 918833285667848244) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056419) (lf 1130500272888872972) (lf 2056419) (lf 2056419))) (node (node (lf 10551960982613844508694) (lf 14630838362) (lf 5682272796012252938260) (lf 10551960982613844508694)) (node (lf 12685107381) (lf 136353133035596) (lf 12685107381) (lf 12685107381)) (node (lf 68725718556749) (lf 8043744286519220420662) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056315) (lf 1022408384944848918) (lf 2056315) (lf 2056315)))) (node (node (node (lf 581639) (lf 3359011) (lf 846773493613166640) (lf 581639)) (node (lf 3959775267) (lf 1026919680147488820) (lf 7010591492808599076886) (lf 3959775267)) (node (lf 7896134315035445444742) (lf 8412553061706957799468) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 9298194953222417596492) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214731791) (lf 3457357) (lf 1130525565549002822) (lf 2214731791)) (node (lf 12282388627) (lf 126452763508820) (lf 8560145022098342395936) (lf 12282388627)) (node (lf 14966972619) (lf 117653516222510) (lf 14966972619) (lf 14966972619)) (node (lf 1941677) (lf 9150611998930776129622) (lf 1941677) (lf 1941677))) (node (node (lf 5972959257) (lf 3408249) (lf 7231817309306648477710) (lf 5972959257)) (node (lf 9076653868811560468630) (lf 786478) (lf 8117450199120411656248) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 1035926877187506228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564533) (lf 1022401787338113038) (lf 7852564533) (lf 7852564533))) (node (node (lf 1351717) (lf 16912523388) (lf 6789140490831622602772) (lf 1351717)) (node (lf 8523341883) (lf 16643981396) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701903) (lf 9298185933928534933558) (lf 69825498701903) (lf 69825498701903)) (node (lf 139104664395965) (lf 1044959918186889238) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1253511) (lf 3359023) (lf 1022421581366280248) (lf 1253511)) (node (lf 97318390292621) (lf 100064618610742) (lf 7969885235038023893014) (lf 97318390292621)) (node (lf 15638012103) (lf 9150548925446248644652) (lf 15638012103) (lf 15638012103)) (node (lf 13282196222757233557544) (lf 9150566958536455831630) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1543675923) (lf 3473751) (lf 6051198665889813790732) (lf 1543675923)) (node (lf 101716973740181) (lf 125353386082400) (lf 8117396144929766834212) (lf 101716973740181)) (node (lf 113263389507728) (lf 138546787385390) (lf 113263389507728) (lf 113263389507728)) (node (lf 1958095) (lf 9298194960918998990938) (lf 1958095) (lf 1958095))) (node (node (lf 50031738707987) (lf 3441023) (lf 6936714440123032567822) (lf 50031738707987)) (node (lf 136901614297241) (lf 136351522422836) (lf 8191237178713918963774) (lf 136901614297241)) (node (lf 1117012018962432152) (lf 9371972909123995729972) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523800631) (lf 1130511268139532302) (lf 8523800631) (lf 8523800631))) (node (node (lf 8412490009117514285188) (lf 94566926155820) (lf 8560117993903508357140) (lf 8412490009117514285188)) (node (lf 12685090993) (lf 15435874400) (lf 12685090993) (lf 12685090993)) (node (lf 140202699579599) (lf 927843784262795322) (lf 140202699579599) (lf 140202699579599)) (node (lf 1148555360443547838) (lf 1130494776672829472) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 1130506871569350692) (lf 1138821)) (node (lf 1035927981061849222) (lf 8926167086) (lf 6936669408524805292054) (lf 1035927981061849222)) (node (lf 55531042021443) (lf 94564442816556) (lf 55531042021443) (lf 55531042021443)) (node (lf 811075) (lf 1144016568389992506) (lf 811075) (lf 811075))) (node (node (lf 10403029131) (lf 3178809) (lf 1022438074309378108) (lf 10403029131)) (node (lf 91276186993368266130636814) (lf 1026922976333217799) (lf 8191201130125690634266) (lf 91276186993368266130636814)) (node (lf 13893197963) (lf 98962489376814) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 1135024762163740756) (lf 811051) (lf 811051))) (node (node (lf 10182981059645284720644) (lf 3506533) (lf 7231979437793722482700) (lf 10182981059645284720644)) (node (lf 34638307680295) (lf 1144040758250029158) (lf 8117396146029278461990) (lf 34638307680295)) (node (lf 102762974726248130400632900) (lf 9371765743541136310324) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811059) (lf 9372081032898448162936) (lf 811059) (lf 811059))) (node (node (lf 6375858209) (lf 12482723845) (lf 8560136005003482988558) (lf 6375858209)) (node (lf 102816351084699) (lf 12483035194) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224362949183415074970) (lf 9371864823832450269238) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 113643491687329514818043960) (lf 1130506870495608852) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 106501) (lf 3211543) (lf 1022421580158320678) (lf 106501)) (node (lf 11879653541) (lf 819754097153851444) (lf 6936714444521079078934) (lf 11879653541)) (node (lf 56630687899719) (lf 7600878308063751618604) (lf 56630687899719) (lf 56630687899719)) (node (lf 134705543946405) (lf 8412697194487219961932) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7527046280383705464964) (lf 3178821) (lf 1022425980218163268) (lf 7527046280383705464964)) (node (lf 1450129) (lf 1144026463994478599) (lf 7010591498306157215776) (lf 1450129)) (node (lf 14832738445) (lf 927853678659469358) (lf 14832738445) (lf 14832738445)) (node (lf 1663147) (lf 1144052852273938516) (lf 1663147) (lf 1663147))) (node (node (lf 7896026202252887867526) (lf 3506539) (lf 6936651389728249266190) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 125355869110316) (lf 8191345257408394657840) (lf 135802102669463)) (node (lf 122610110881943) (lf 9298077846437966217268) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 1022424876948422668) (lf 1859763) (lf 1859763))) (node (node (lf 1318945) (lf 1106016) (lf 7010438369321756573716) (lf 1318945)) (node (lf 139100906021045) (lf 117661569302606) (lf 139100906021045) (lf 139100906021045)) (node (lf 16913244378) (lf 9298122883533751631926) (lf 16913244378) (lf 16913244378)) (node (lf 1007675) (lf 846759199962005526) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1630343) (lf 3260709) (lf 1022424879364341808) (lf 1630343)) (node (lf 12550758563) (lf 1135006071070359604) (lf 7305757412386998288406) (lf 12550758563)) (node (lf 8486466157489704943750) (lf 918828888426643500) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 9372081008709192351820) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288604689) (lf 3440975) (lf 1022439175700070488) (lf 3288604689)) (node (lf 1482805) (lf 138547525812308) (lf 6789149506826970382372) (lf 1482805)) (node (lf 14966972559) (lf 138546787287086) (lf 14966972559) (lf 14966972559)) (node (lf 16980484301) (lf 9298194958719975735382) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416393367) (lf 3187075) (lf 6051252710184853962766) (lf 12416393367)) (node (lf 66524279136309) (lf 16912449582) (lf 8560289150480558047288) (lf 66524279136309)) (node (lf 66526426882133) (lf 9150548929844295155764) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114357) (lf 1022408384407977998) (lf 16712114357) (lf 16712114357))) (node (node (lf 55528894341157) (lf 17046683655) (lf 8191093040436098662420) (lf 55528894341157)) (node (lf 8523341871) (lf 125358687682646) (lf 8523341871) (lf 8523341871)) (node (lf 69825364451415) (lf 9371981917422762115126) (lf 69825364451415) (lf 69825364451415)) (node (lf 1139548161054572732) (lf 1022408385213284378) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1253509) (lf 3506479) (lf 1022435875017654328) (lf 1253509)) (node (lf 97318390243469) (lf 1035927978913873974) (lf 8191345243114743496726) (lf 97318390243469)) (node (lf 1777865) (lf 1026915279752134700) (lf 1777865) (lf 1777865)) (node (lf 15638257865) (lf 1035941170838765646) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812127763) (lf 3211609) (lf 7010438364923710062604) (lf 1812127763)) (node (lf 101716973625493) (lf 138547391594592) (lf 7969840206738331500580) (lf 101716973625493)) (node (lf 5704933443) (lf 1144039658134208558) (lf 5704933443) (lf 5704933443)) (node (lf 1958121) (lf 9372081016405773746266) (lf 1958121) (lf 1958121))) (node (node (lf 120409073868939) (lf 3244417) (lf 6789149494732342476814) (lf 120409073868939)) (node (lf 136901614280857) (lf 112162400469046) (lf 8117540274411494113342) (lf 136901614280857)) (node (lf 51133398278171) (lf 9298276004821570879540) (lf 51133398278171) (lf 51133398278171)) (node (lf 17114800375) (lf 1022435872199081998) (lf 17114800375) (lf 17114800375))) (node (node (lf 1368103) (lf 1026915281966759980) (lf 8117414150532183326740) (lf 1368103)) (node (lf 855787295642878112) (lf 126459138850916) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 139652943790286) (lf 963872580610719802) (lf 139652943790286) (lf 139652943790286)) (node (lf 8523849825) (lf 846764697520144416) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 1022425978070679588) (lf 1138823)) (node (lf 3825541159) (lf 8926265390) (lf 8117261029244364079126) (lf 3825541159)) (node (lf 97926681079912863791333380) (lf 6715425585324827770924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 9298276008120105762874) (lf 1859779) (lf 1859779))) (node (node (lf 11476787339) (lf 3309881) (lf 1130531062436134972) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 1116994971095728186) (lf 8117540254620284813338) (lf 91277957943849737030778894)) (node (lf 51132458688581) (lf 1144013269854748718) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941731) (lf 125351037239380) (lf 1941731) (lf 1941731))) (node (node (lf 810731505810817156) (lf 3424615) (lf 5534689832924518449166) (lf 810731505810817156)) (node (lf 65425170161703) (lf 1144050653854679160) (lf 8560136018197622521894) (lf 65425170161703)) (node (lf 52232775721031) (lf 7896044232040197341236) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056437) (lf 1130481581190922252) (lf 2056437) (lf 2056437))) (node (node (lf 4228079631) (lf 13691297868) (lf 8191210130727875624974) (lf 4228079631)) (node (lf 9224218816401005428890) (lf 138550948364346) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555817037) (lf 9298086854736732602422) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905641107641) (lf 1022425976996937748) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1155205) (lf 3440927) (lf 1022435873809694758) (lf 1155205)) (node (lf 15637815465) (lf 918833288956182580) (lf 6936723451720333836310) (lf 15637815465)) (node (lf 98531217821732469624815622) (lf 9297978762848117375020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003056068993060733092) (lf 1026932871938179148) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5301985295) (lf 3342661) (lf 1130524465903140932) (lf 5301985295)) (node (lf 3557187619) (lf 1135020364721520718) (lf 7969840204539308245024) (lf 3557187619)) (node (lf 1695823) (lf 1026932871938015278) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 9298140915524447191126) (lf 7315693645) (lf 7315693645))) (node (node (lf 1677910037) (lf 3359091) (lf 7969669057857863204878) (lf 1677910037)) (node (lf 105015642742935) (lf 139649520484396) (lf 8117414170323392626744) (lf 105015642742935)) (node (lf 118211661586583) (lf 927840485727911988) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 1022438071088152588) (lf 8389599349) (lf 8389599349))) (node (node (lf 2885984291) (lf 15435874309) (lf 5903651739295679725588) (lf 2885984291)) (node (lf 16980091053) (lf 136353267253326) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 9298140897932261146678) (lf 1826911) (lf 1826911)) (node (lf 2056379) (lf 1022425977131155478) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335889) (lf 3211559) (lf 1022435874480783408) (lf 335889)) (node (lf 26941055131685) (lf 837769595174993974) (lf 8560136009401529499670) (lf 26941055131685)) (node (lf 7047028807) (lf 927836087681400876) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 8043744299713359953998) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187983) (lf 3375445) (lf 1022439175968505948) (lf 1187983)) (node (lf 33538930286629) (lf 1117010363385823237) (lf 8191102056431446442020) (lf 33538930286629)) (node (lf 131405532684431) (lf 1117010363385823278) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735143) (lf 1026940568519573594) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563877013) (lf 3416479) (lf 6936696425724523053070) (lf 14563877013)) (node (lf 11511308765289750265880) (lf 112162266251316) (lf 7969876248729490063420) (lf 11511308765289750265880)) (node (lf 103971162662587912732344344) (lf 8486484157588052852788) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1135043461982748852) (lf 1022418280012775438) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 88255274414894044227608580) (lf 810742499852582956) (lf 8191102047635353419796) (lf 88255274414894044227608580)) (node (lf 140200551866551) (lf 139652339056726) (lf 140200551866551) (lf 140200551866551)) (node (lf 8523604059) (lf 7600977394952135344186) (lf 8523604059) (lf 8523604059)) (node (lf 8523800687) (lf 1022420479841370138) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1384593) (lf 3260721) (lf 1044959920468590648) (lf 1384593)) (node (lf 103915460010125) (lf 1135007170716205110) (lf 6936696432321592819738) (lf 103915460010125)) (node (lf 5302231115) (lf 9298185928430976794668) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 8486529207877977800782) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161191059) (lf 3359067) (lf 6051252709085342334988) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 1035953267681312868) (lf 8117423166527531106340) (lf 6936804533563976614036)) (node (lf 14430134467) (lf 1144050653250650158) (lf 14430134467) (lf 14430134467)) (node (lf 15906709681) (lf 1135033558256894048) (lf 15906709681) (lf 15906709681))) (node (node (lf 119859250946186) (lf 100064484048903) (lf 8117315068041846112270) (lf 119859250946186)) (node (lf 1531963) (lf 119858981978166) (lf 8560280146579838173246) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 837769591886659638) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783975) (lf 1022439170734014478) (lf 17114783975) (lf 17114783975))) (node (node (lf 56628540203047) (lf 1116987274514333740) (lf 7969849205141493235732) (lf 56628540203047)) (node (lf 104465954111648) (lf 136354877866086) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510338141) (lf 963872581281824826) (lf 6510338141) (lf 6510338141)) (node (lf 1729451534465302624) (lf 1130507970812559392) (lf 1729451534465302624) (lf 1729451534465302624))))) (node (node (node (node (lf 1204363) (lf 3293453) (lf 1130525563267301412) (lf 1204363)) (node (lf 7046766629) (lf 126452763508782) (lf 6789122477532624715798) (lf 7046766629)) (node (lf 918844288368394372) (lf 810742496564248620) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731139018789) (lf 927853679867445324) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7453250302387237781643) (lf 3440955) (lf 1022435875420307518) (lf 7453250302387237781643)) (node (lf 1369121227842846736) (lf 1144016568994218042) (lf 6789140497428692369440) (lf 1369121227842846736)) (node (lf 12249124504285601153092) (lf 1116992771199516718) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1958115) (lf 139646433230932) (lf 1958115) (lf 1958115))) (node (node (lf 3691192343) (lf 3178857) (lf 6124985643284297842702) (lf 3691192343)) (node (lf 93696104730988573316399126) (lf 98967589650476) (lf 8191210143922015158310) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151174) (lf 9150422829054728552500) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 1022405085738827788) (lf 2056439) (lf 2056439))) (node (node (lf 6375530511) (lf 1089620) (lf 8191246159524894654478) (lf 6375530511)) (node (lf 68723570860085) (lf 119860458373196) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605901) (lf 1035927976699134006) (lf 68725718605901) (lf 68725718605901)) (node (lf 1121531563521802424) (lf 1044959918052671508) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1105927) (lf 3211553) (lf 1130525563401519142) (lf 1105927)) (node (lf 3959791659) (lf 98961684070407) (lf 7010555464011580047382) (lf 3959791659)) (node (lf 127008023060679) (lf 837764094328520748) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798918) (lf 8486529206778466173004) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 113259362508934) (lf 3342663) (lf 1022435875957178438) (lf 113259362508934)) (node (lf 12148170915) (lf 6443139077) (lf 7231979448788838760480) (lf 12148170915)) (node (lf 12322920488879339945998) (lf 113256140750894) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7315497005) (lf 1117010363385905238) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797333) (lf 3506547) (lf 6493947546356924235790) (lf 2214797333)) (node (lf 9076653869361651925158) (lf 13825065006) (lf 7969849224932702535736) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 9371873829932193398836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566565) (lf 1022398488803180558) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013838499) (lf 16644087928) (lf 6936696429023057936404) (lf 12013838499)) (node (lf 4228341815) (lf 14630469716) (lf 4228341815) (lf 4228341815)) (node (lf 6510338139) (lf 1135007169977778230) (lf 6510338139) (lf 6510338139)) (node (lf 8389500989) (lf 1022438071759241238) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 598057) (lf 3375405) (lf 1130525564072607792) (lf 598057)) (node (lf 33538124849165) (lf 963870384741597238) (lf 8191210135125922136086) (lf 33538124849165)) (node (lf 12101532535098123534404) (lf 1035922479140995116) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66527500738633) (lf 9298122896727891165262) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879587985) (lf 3539285) (lf 5903597691702104670220) (lf 11879587985)) (node (lf 64324987297813) (lf 1135026961791287386) (lf 6936804524210208047140) (lf 64324987297813)) (node (lf 1695945) (lf 1117012562409111598) (lf 1695945) (lf 1695945)) (node (lf 8523735087) (lf 8486529214475047567450) (lf 8523735087) (lf 8523735087))) (node (node (lf 7969822190145161576596) (lf 3539325) (lf 8117288046444081840142) (lf 7969822190145161576596)) (node (lf 12416639145) (lf 119858847760436) (lf 8191327249606954909756) (lf 12416639145)) (node (lf 136354006221000) (lf 1035926877187604532) (lf 136354006221000) (lf 136354006221000)) (node (lf 8121147479) (lf 1130506870092955662) (lf 8121147479) (lf 8121147479))) (node (node (lf 125905692598437) (lf 819749699241558060) (lf 7231952420594004721684) (lf 125905692598437)) (node (lf 12819341473) (lf 136354072559706) (lf 12819341473) (lf 12819341473)) (node (lf 8523604047) (lf 9150503897146556252218) (lf 8523604047) (lf 8523604047)) (node (lf 140204310257855) (lf 1130525562596212762) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1646761) (lf 3473717) (lf 1022424880169648188) (lf 1646761)) (node (lf 8707709976289488486540) (lf 927843783054671877) (lf 8191075029336124031002) (lf 8707709976289488486540)) (node (lf 6107521091) (lf 9371981911925203976236) (lf 6107521091) (lf 6107521091)) (node (lf 893027) (lf 9298194954321929224270) (lf 893027) (lf 893027))) (node (node (lf 12013756563) (lf 3490139) (lf 6125057699778824273932) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 1135032459483644004) (lf 8191246171619522560036) (lf 9002857884217955877012)) (node (lf 981902380672499858) (lf 7600878312461798129716) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974965) (lf 9298194966416557129828) (lf 974965) (lf 974965))) (node (node (lf 2214813711) (lf 1089582) (lf 6936804512115580141582) (lf 2214813711)) (node (lf 94905178124558541550600218) (lf 136351656640566) (lf 8560280160873489334360) (lf 94905178124558541550600218)) (node (lf 122610379350171) (lf 9150422830154240180278) (lf 122610379350171) (lf 122610379350171)) (node (lf 16577781943) (lf 1022401787740766228) (lf 16577781943) (lf 16577781943))) (node (node (lf 88859811120685952419553286) (lf 1144008872412823596) (lf 8191237155624174780436) (lf 88859811120685952419553286)) (node (lf 13356277955) (lf 139654620758136) (lf 13356277955) (lf 13356277955)) (node (lf 6510338081) (lf 981886979791339578) (lf 6510338081) (lf 6510338081)) (node (lf 3227907) (lf 1022438072430329888) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 286739) (lf 3547567) (lf 1022418281489170468) (lf 286739)) (node (lf 1035920284480454790) (lf 102263507337262) (lf 6125012669280108625942) (lf 1035920284480454790)) (node (lf 14161633475) (lf 927836086473179180) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 1035930175722487866) (lf 1859683) (lf 1859683))) (node (node (lf 5033271307) (lf 3473719) (lf 1022435875286089788) (lf 5033271307)) (node (lf 34637904994319) (lf 102263641866298) (lf 8191183115727181119514) (lf 34637904994319)) (node (lf 13758980235) (lf 837768490630152238) (lf 13758980235) (lf 13758980235)) (node (lf 909387) (lf 1026938369496236116) (lf 909387) (lf 909387))) (node (node (lf 10182836929063844724740) (lf 3391845) (lf 7010510422517748121612) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 1135033558861054054) (lf 7010591501604692099110) (lf 34638441930775)) (node (lf 51133264076821) (lf 8486322028001467220020) (lf 51133264076821) (lf 51133264076821)) (node (lf 974931) (lf 9298276032309361573990) (lf 974931) (lf 974931))) (node (node (lf 6375612439) (lf 12080701492) (lf 7969840194643703595022) (lf 6375612439)) (node (lf 103916399583387) (lf 12482936890) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 918834385984782390) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121032761) (lf 1022418280415428628) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1597603) (lf 3293461) (lf 846767996055027750) (lf 1597603)) (node (lf 11879653543) (lf 138547525812270) (lf 8117288050842128351254) (lf 11879653543)) (node (lf 1630279) (lf 9150395803058917769260) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 1144026463994544204) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 112711552835723) (lf 3350935) (lf 1130525565012131902) (lf 112711552835723)) (node (lf 1450157) (lf 1135019265209892940) (lf 7010510433512864399392) (lf 1450157)) (node (lf 13758980237) (lf 1116994970222805038) (lf 13758980237) (lf 13758980237)) (node (lf 1859755) (lf 1144040757645852756) (lf 1859755) (lf 1859755))) (node (node (lf 118209782145171) (lf 3359083) (lf 6051207674188580175886) (lf 118209782145171)) (node (lf 135802505339063) (lf 117659287601196) (lf 7231979457584931782704) (lf 135802505339063)) (node (lf 119311441748119) (lf 7896125296833490157620) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 1022418279878557708) (lf 2056403) (lf 2056403))) (node (node (lf 10551960982613844508686) (lf 786437) (lf 5903633724897170210836) (lf 10551960982613844508686)) (node (lf 12685107373) (lf 138552156323916) (lf 12685107373) (lf 12685107373)) (node (lf 139103053766861) (lf 963870382258569270) (lf 139103053766861) (lf 139103053766861)) (node (lf 1024123) (lf 1022413882503069718) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1171591) (lf 3522851) (lf 1130506872374657072) (lf 1171591)) (node (lf 11611234467) (lf 1035926879268028468) (lf 8117396137233185439766) (lf 11611234467)) (node (lf 8486430125394151096454) (lf 9150422824656682041388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288167) (lf 9371981929517390020684) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473615) (lf 3490125) (lf 1044959921408114758) (lf 3288473615)) (node (lf 12550824099) (lf 126452897726548) (lf 8117540257918819696672) (lf 12550824099)) (node (lf 14966972615) (lf 119852807913518) (lf 14966972615) (lf 14966972615)) (node (lf 16980484325) (lf 9298185951520720978006) (lf 16980484325) (lf 16980484325))) (node (node (lf 5973155865) (lf 3424633) (lf 7305604285601620901902) (lf 5973155865)) (node (lf 1515577) (lf 15301640238) (lf 8117540271112959230008) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1116991671688134708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852433461) (lf 1022405085873045518) (lf 7852433461) (lf 7852433461))) (node (node (lf 55528357404707) (lf 16912539772) (lf 6936714443421567451156) (lf 55528357404707)) (node (lf 4228309039) (lf 16912449620) (lf 4228309039) (lf 4228309039)) (node (lf 6510338127) (lf 9371972910223507357750) (lf 6510338127) (lf 6510338127)) (node (lf 139104127525053) (lf 1022405086678351898) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1384583) (lf 3408175) (lf 1022424879901212728) (lf 1384583)) (node (lf 103915460059301) (lf 1026920779524898870) (lf 8191246163922941165590) (lf 103915460059301)) (node (lf 1646789) (lf 981879283209945132) (lf 1646789) (lf 1646789)) (node (lf 15638257893) (lf 9298140911126400680014) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812111379) (lf 3490135) (lf 6789068428839538032652) (lf 1812111379)) (node (lf 103915996995749) (lf 126452763508832) (lf 8191183121224739258404) (lf 103915996995749)) (node (lf 1728595) (lf 139646433230894) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 9371981937213971415130) (lf 17114718439) (lf 17114718439))) (node (node (lf 50031738707979) (lf 3473791) (lf 7010501416418004992014) (lf 50031738707979)) (node (lf 12416622761) (lf 138550545711156) (lf 8560172060188781084734) (lf 12416622761)) (node (lf 136354006106264) (lf 9150620987438333214772) (lf 136354006106264) (lf 136354006106264)) (node (lf 7986798679) (lf 1022425976594284558) (lf 7986798679) (lf 7986798679))) (node (node (lf 8412526037914533249156) (lf 963864887183458348) (lf 7010609506107596963860) (lf 8412526037914533249156)) (node (lf 12685090977) (lf 16643981408) (lf 12685090977) (lf 12685090977)) (node (lf 1144036915530088654) (lf 8412643141396086767674) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 1148555359906676926) (lf 1022413883174158368) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1130507971080994852) (lf 1204357)) (node (lf 1384489) (lf 9060384814) (lf 7010456384819777716246) (lf 1384489)) (node (lf 55531042054213) (lf 1116987273641312300) (lf 55531042054213) (lf 55531042054213)) (node (lf 811043) (lf 9298185936127558189114) (lf 811043) (lf 811043))) (node (node (lf 11476770955) (lf 3211577) (lf 999902478013808700) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 1026922978682372154) (lf 8560136011600552755226) (lf 91277957943850287122169894)) (node (lf 14698504387) (lf 1035926877187244078) (lf 14698504387) (lf 14698504387)) (node (lf 614443) (lf 119853210615892) (lf 614443) (lf 614443))) (node (node (lf 99516071190675) (lf 3539301) (lf 8191210129628363997196) (lf 99516071190675)) (node (lf 34638307680279) (lf 1135043454465704056) (lf 8560118003799113007142) (lf 34638307680279)) (node (lf 102762974726248130400632852) (lf 7527109350565335220276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 679987) (lf 138001326563388) (lf 679987) (lf 679987))) (node (node (lf 1812127759) (lf 12483338298) (lf 7231979438893234110478) (lf 1812127759)) (node (lf 9224227824150620029098) (lf 125356808634426) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 927841585239539766) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456473) (lf 1130507970007253012) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 172037) (lf 3326231) (lf 1130507971215212582) (lf 172037)) (node (lf 12416524453) (lf 819754097288069172) (lf 7010501420816051503126) (lf 12416524453)) (node (lf 56630687948871) (lf 819749695819005996) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 8486484170782192386124) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 918828891447050372) (lf 3195205) (lf 1022435875822960708) (lf 918828891447050372)) (node (lf 1466419) (lf 113258758144078) (lf 7969822190140798730272) (lf 1466419)) (node (lf 15906480269) (lf 112155823800366) (lf 15906480269) (lf 15906480269)) (node (lf 9224444023323630321834) (lf 981902372954128470) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 963870386017198214) (lf 3539307) (lf 7010438366023221690382) (lf 963870386017198214)) (node (lf 105015642841255) (lf 126455380754476) (lf 7010609525898806263864) (lf 105015642841255)) (node (lf 119311441649815) (lf 9371864822732938641460) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 1130511268005314572) (lf 1728691) (lf 1728691))) (node (node (lf 1297089471455625232) (lf 15301640197) (lf 7969669061156398088212) (lf 1297089471455625232)) (node (lf 139100906021037) (lf 119860592590926) (lf 139100906021037) (lf 139100906021037)) (node (lf 138553297944780) (lf 9371909859828724056118) (lf 138553297944780) (lf 138553297944780)) (node (lf 2072827) (lf 1130506870629826582) (lf 2072827) (lf 2072827)))) (node (node (node (lf 204807) (lf 3309861) (lf 1130511270421233712) (lf 204807)) (node (lf 12550758539) (lf 1135006071204577332) (lf 7969840199041750106134) (lf 12550758539)) (node (lf 1646665) (lf 9371864818334892130348) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 113256140800078) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9731956877) (lf 3457359) (lf 999917872787210328) (lf 9731956877)) (node (lf 31339638579221) (lf 139646433132549) (lf 6936723459416915230756) (lf 31339638579221)) (node (lf 122609439695047) (lf 981902372551442478) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980484269) (lf 9298276023513268551766) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563877015) (lf 3219847) (lf 6125039686479826386958) (lf 14563877015)) (node (lf 66524279119897) (lf 17046683694) (lf 7969849227131725791292) (lf 66524279119897)) (node (lf 66526963769431) (lf 9298122882434240004148) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549861) (lf 1130494775464869902) (lf 16980549861) (lf 16980549861))) (node (node (lf 88253503491431971867082756) (lf 17046757502) (lf 6789149498030877360148) (lf 88253503491431971867082756)) (node (lf 12819325111) (lf 126458199326806) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 9298276005921082507318) (lf 6376087639) (lf 6376087639)) (node (lf 1139548160517701820) (lf 1022413882771505178) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1384581) (lf 3522863) (lf 1022438074040942648) (lf 1384581)) (node (lf 130304007577765) (lf 1116992772072472630) (lf 8560289131788860375062) (lf 130304007577765)) (node (lf 1908937) (lf 1035922479141093420) (lf 1908937) (lf 1908937)) (node (lf 15638257833) (lf 1117005965339394126) (lf 15638257833) (lf 15638257833))) (node (node (lf 10134659219) (lf 3227993) (lf 8117243009348296425484) (lf 10134659219)) (node (lf 134702591025317) (lf 138547525812320) (lf 8117414159328276348964) (lf 134702591025317)) (node (lf 5704933395) (lf 1117019159478976558) (lf 5704933395) (lf 5704933395)) (node (lf 16040927409) (lf 1035953265466703968) (lf 16040927409) (lf 16040927409))) (node (node (lf 102264984453258) (lf 3277185) (lf 6936723447322287325198) (lf 102264984453258)) (node (lf 16711622825) (lf 113261912113206) (lf 8191327250706466537534) (lf 16711622825)) (node (lf 104576584825608357357961290) (lf 9372062981116543303732) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130791) (lf 1130522263255973902) (lf 16712130791) (lf 16712130791))) (node (node (lf 56628003282983) (lf 1026915279751708679) (lf 8191201126827155750932) (lf 56628003282983)) (node (lf 104466222612656) (lf 136354743648356) (lf 104466222612656) (lf 104466222612656)) (node (lf 139652943757518) (lf 1026922976333430842) (lf 139652943757518) (lf 139652943757518)) (node (lf 8523817057) (lf 1022420480244023328) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1022435873675477028) (lf 1204359)) (node (lf 7046766631) (lf 9060483118) (lf 8191048005539336503318) (lf 7046766631)) (node (lf 97926681115941660810297348) (lf 6862999537914772619308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859747) (lf 9372062984415078187066) (lf 1859747) (lf 1859747))) (node (node (lf 13624270987) (lf 3326265) (lf 1022424880303865918) (lf 13624270987)) (node (lf 1450033) (lf 1135009369605242938) (lf 8191327230915257237530) (lf 1450033)) (node (lf 42336231399437) (lf 918834384642424878) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 126450683084884) (lf 2056429) (lf 2056429))) (node (node (lf 98966046916740) (lf 3457383) (lf 5682263785514463297550) (lf 98966046916740)) (node (lf 93696104730989123407855654) (lf 1144052852743716988) (lf 7231979452087373643814) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 8043618184630142189620) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 1022398488668962828) (lf 2007267) (lf 2007267))) (node (node (lf 6375563279) (lf 13825515598) (lf 8560145012202737745934) (lf 6375563279)) (node (lf 9224227823600260169882) (lf 139650460008506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057755) (lf 9371873831031705026614) (lf 68725987057755) (lf 68725987057755)) (node (lf 136904835801273) (lf 1022435872601735188) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1220741) (lf 3473695) (lf 1130522264866586662) (lf 1220741)) (node (lf 15637881001) (lf 918833289090400308) (lf 7010510428015306260502) (lf 15637881001)) (node (lf 98531217821735768226848774) (lf 9371765739143089799212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074083391570215076) (lf 1035940071327137868) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 79174434898054) (lf 3162439) (lf 1022439174357893188) (lf 79174434898054)) (node (lf 3959873587) (lf 1144027564110495822) (lf 8117414157129253093408) (lf 3959873587)) (node (lf 43435743043599) (lf 1117004865827602478) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315693613) (lf 9371927891819419615318) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214797335) (lf 3391859) (lf 8117243010447808053262) (lf 2214797335)) (node (lf 135802505322663) (lf 12080021550) (lf 8191201146618365050936) (lf 135802505322663)) (node (lf 122609976533143) (lf 8486430114392524308532) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 1022439170599796748) (lf 8121131109) (lf 8121131109))) (node (node (lf 87650737709102135901454371) (lf 15436128358) (lf 8191048004439824875540) (lf 87650737709102135901454371)) (node (lf 1135011022429913260) (lf 138552290541646) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690034775) (lf 9371927874227233570870) (lf 53332690034775) (lf 53332690034775)) (node (lf 2072701) (lf 972859989528608790) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598033) (lf 3227943) (lf 1022438073504071728) (lf 598033)) (node (lf 33538393350181) (lf 837769595309211702) (lf 7231979443291280621590) (lf 33538393350181)) (node (lf 5973286981) (lf 8486430109994477797420) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 963883576398102606) (lf 1908841) (lf 1908841))) (node (node (lf 10805715085) (lf 3424597) (lf 1130525567025397852) (lf 10805715085)) (node (lf 33538930286613) (lf 1117010364258517078) (lf 7010555471708161441828) (lf 33538930286613)) (node (lf 131406606491791) (lf 1135024762163740718) (lf 131406606491791) (lf 131406606491791)) (node (lf 7449927759) (lf 1035947767908532314) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416458905) (lf 3441021) (lf 7010483402019495477262) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 113261777895476) (lf 8117450201319434911804) (lf 11511308765289616048152)) (node (lf 103972048137830297584074776) (lf 9298140896832749518900) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023543) (lf 1130504671069667342) (lf 2023543) (lf 2023543))) (node (node (lf 99517413499043) (lf 810742494416699399) (lf 8191147083631627206676) (lf 99517413499043)) (node (lf 139650796044470) (lf 14630518874) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825364418639) (lf 8043699252721969889338) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523604031) (lf 1130507970409906202) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1646737) (lf 3309873) (lf 855787289937690684) (lf 1646737)) (node (lf 6936768500368374268044) (lf 1144014369836744758) (lf 7010483408616565243930) (lf 6936768500368374268044)) (node (lf 6107537483) (lf 9371972904725949218860) (lf 6107537483) (lf 6107537483)) (node (lf 16712016073) (lf 9298185947122674466894) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403111059) (lf 3391835) (lf 6493974566855176880140) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 1117018060839911524) (lf 8191210142822503530532) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1144052852273938478) (lf 14430134419) (lf 14430134419)) (node (lf 1941681) (lf 1144040757645852768) (lf 1941681) (lf 1941681))) (node (node (lf 981886983751221386) (lf 11543085061) (lf 8191102044336818536462) (lf 981886983751221386)) (node (lf 34638710399003) (lf 12214599734) (lf 8560289153779092930622) (lf 34638710399003)) (node (lf 104576584825607806998102042) (lf 8043618185729653817398) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783959) (lf 1130525561790906382) (lf 17114783959) (lf 17114783959))) (node (node (lf 88858040197222780681601030) (lf 1135001673023848492) (lf 8117423157731438084116) (lf 88858040197222780681601030)) (node (lf 103366442483872) (lf 138553901154406) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332690051105) (lf 8412679170193105797178) (lf 53332690051105) (lf 53332690051105)) (node (lf 211114555015264) (lf 1022424878290599968) (lf 211114555015264) (lf 211114555015264))))) (node (node (node (node (lf 1335435) (lf 3178773) (lf 1044959919126413348) (lf 1335435)) (node (lf 3825606697) (lf 126452897726510) (lf 6936696430122569564182) (lf 3825606697)) (node (lf 8412634141899923931268) (lf 7896017206044386557996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280644) (lf 8486430127586663841868) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1155085) (lf 3473723) (lf 1130522266477199422) (lf 1155085)) (node (lf 1369121227708629008) (lf 927853682350473292) (lf 6936714450018637217824) (lf 1369121227708629008)) (node (lf 12249124504285601153036) (lf 1135007169977434158) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2056431) (lf 1035953265466703956) (lf 2056431) (lf 2056431))) (node (node (lf 5838921751) (lf 3211625) (lf 7969660050658608447502) (lf 5838921751)) (node (lf 105015777091763) (lf 100067101294636) (lf 8560145025396877279270) (lf 105015777091763)) (node (lf 103367511432038939215151126) (lf 9297996781644673400884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 1022407284762116108) (lf 2023651) (lf 2023651))) (node (node (lf 6375858199) (lf 14362402902) (lf 8117540248023215046670) (lf 6375858199)) (node (lf 68723570860077) (lf 13690994764) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555767885) (lf 1116992771199762486) (lf 53332555767885) (lf 53332555767885)) (node (lf 9187586568371679461560) (lf 1022401787874983958) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 122887) (lf 3244321) (lf 1044959919260631078) (lf 122887)) (node (lf 3154468899) (lf 98964972765236) (lf 8117360108436166410262) (lf 3154468899)) (node (lf 118211393151171) (lf 7896044227642150830124) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798886) (lf 9298185946023162839116) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113259295359110) (lf 3375433) (lf 1022438074980466758) (lf 113259295359110)) (node (lf 12148170899) (lf 8926265428) (lf 7969849211738563002400) (lf 12148170899)) (node (lf 12322920488879339913230) (lf 1026933971449659438) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1941733) (lf 1135024762163822678) (lf 1941733) (lf 1941733))) (node (node (lf 3825410069) (lf 3539315) (lf 6789095451536813932558) (lf 3825410069)) (node (lf 9076653869361651925142) (lf 688174) (lf 8191210153817619808312) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 963869282075836468) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566549) (lf 1130484879860072462) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476983971) (lf 16643981319) (lf 7010483405318030360596) (lf 11476983971)) (node (lf 69823216705591) (lf 786516) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690001999) (lf 1144014369366736950) (lf 53332690001999) (lf 53332690001999)) (node (lf 8389369917) (lf 1130524462816133142) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 79791760605869320014184452) (lf 3440941) (lf 1044959919931719728) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 981884783251111990) (lf 8560145016600784257046) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 1116987273641623596) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738601) (lf 9371909873022863589454) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1319057) (lf 3359063) (lf 6051171644292049518604) (lf 1319057)) (node (lf 93091568025198314593337380) (lf 1135026961925505114) (lf 7010591500505180471332) (lf 93091568025198314593337380)) (node (lf 1695889) (lf 1135026961187029038) (lf 1695889) (lf 1695889)) (node (lf 7449731119) (lf 9298185953719744233562) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269787) (lf 3359103) (lf 8191075022739054264334) (lf 1269787)) (node (lf 12416639129) (lf 12080382004) (lf 8191345264005464424508) (lf 12416639129)) (node (lf 119311374549144) (lf 1135006070466150452) (lf 119311374549144) (lf 119311374549144)) (node (lf 8121147447) (lf 1022421578547707918) (lf 8121147447) (lf 8121147447))) (node (node (lf 125906229469349) (lf 837764097616855084) (lf 7969822183543728963604) (lf 125906229469349)) (node (lf 12819308721) (lf 138553095848026) (lf 12819308721) (lf 12819308721)) (node (lf 122610245099727) (lf 9298077849736501100602) (lf 122610245099727) (lf 122610245099727)) (node (lf 140203773386943) (lf 1022407286104293408) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 7379454317793767374980) (lf 3522869) (lf 1130511271226540092) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 927843786745823290) (lf 8191093043734633545754) (lf 8707709974640019669132)) (node (lf 6107521035) (lf 9298276000423524368428) (lf 6107521035) (lf 6107521035)) (node (lf 893003) (lf 9298276019115222040654) (lf 893003) (lf 893003))) (node (node (lf 14161240211) (lf 3539291) (lf 6936714439023520940044) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 1144039658604183652) (lf 8191345250811324891172) (lf 9002857885867424645268)) (node (lf 48933972369477) (lf 819754093865517108) (lf 48933972369477) (lf 48933972369477)) (node (lf 958563) (lf 9371981942711529554020) (lf 958563) (lf 958563))) (node (node (lf 4228128795) (lf 1105966) (lf 7010591488410552565774) (lf 4228128795)) (node (lf 94905178115550791936065562) (lf 138550679928886) (lf 8560289168072744091736) (lf 94905178115550791936065562)) (node (lf 121510733373595) (lf 9297996782744185028662) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577650871) (lf 1022405086275698708) (lf 16577650871) (lf 16577650871))) (node (node (lf 88859811120685952352403462) (lf 98964972404782) (lf 8191246162823429537812) (lf 88859811120685952352403462)) (node (lf 13624713411) (lf 139654889193596) (lf 13624713411) (lf 13624713411)) (node (lf 6510321753) (lf 8412697184591615311930) (lf 6510321753) (lf 6510321753)) (node (lf 3260675) (lf 1130524463487221792) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p37733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b8c572807ea7cf286c50c94c6a06f2a3c54594c69edf53445f894d7046e19dc335879706e2538c1ec83e506c23dbc3f6903727ce2b8ca6c50378f6a018c06a94e120963d841058ce3050a40ba7b7c7b11602534c06a8ef30c0a082c6768f6f213e0a2c81b54e3a9a22fc43d887b507b20f9c1b08ff529c638446e383bb19d9538e7fa83610f6a1fb4a70ce05077e36e2a6fcf4f20460a1c81754d980fe53640238a1b29bb412c81782851ec1536e9cf8882a9b31ec41b894d30f6a4f5c54783c314350aa6154807ea9af1a7ca6ac3e50df5534e57f8b0100fd534638e869f0e2a19c437d94cf87ca1e6aa66c0d500fd532e0ad807e91fb1ecc3da817282eb1d8c2e684f10ae223f448188a112d20df434487da82e705d400e8172a993174472e54c7855a0aac03f54c5847a0e7c1be54c386fa238c2bb54c1a946163435784fb09f2092c1238028a97f1eac15b8163274e15c4471c8a3115223fa41bc4bf119a233c4a4893311c620dc2908605035152f63d887750dce1f8aa50c76b2941091611e8245039d5236a4687e2a977252447153bfa77e50da468c90311a152e60ad8233296f038403f54b59152228aa59c887296324cc48b54458d22511444f54418f5a0efca2054af8f5a0adc1de83788947182448288c10c46097425154ad88861932a55d3c112a152a627885b70add529e3d681630b7a15caa4ec7b529395296a2f86ae91932584464544b8c16512aa51c6a50e561632a50c11f0639527e217863ca93b0e3c38d87caa9371b043e554998f6a0b041e78396a92f16449db549588d601faa1bc8f7125250daa49c0b5271707d414a53898f6a4e241ca938b058e0b24a3453b78f6a1f343e7871b276d2046408805ea7131ed4356824d049e4e22448c941112152464948955119522564808894a91f13c428f45458f6a1b8c2a2548d8e460e3aa45c92b0d21522637187e0a90f1b14a42c48b28e9519e3da872f058e0b24a33858ea90713e40144d478a0e4dba4a9c73f1a8d20064008952891b123447148f592c223d2a40c6dd27a951fe3da824f02da0e52a3ec07700f606c2a3dc6e30fcd51e63729402a8ef03dc09845618a96147a2aec55d00f61582a17c3a90b592196a1788648a8b0f443f3453f8a8a1c8429f54758dca1aba246c94912c912262468489005119063058640a8e71ddc3f0547184560894318546f8c26185c10354378ade1c2c348449f893e50dc460870b101320244938690a8db1f04348895112c2249a402c80511f951ae4aa88f6a8d31244a33c48f0051121e2438483005151969df88f6a8c700940b85461a8a22592a2fc6150c2e00a2462c933118951763689402a8b713ac2cc856ea8b31b2435754578c221d3c363863090df182c34889291002219c4898963052a190425c87da9007182c44d889f1002200c433891312560a5432084b70d21201e403886ea8ab18fca29c86928a3252448a544f84820a3a9cad3950d2151361da93d8a89710bc3205449922e24cc47254478fb650ac1475445926624aaa21c2a704f1510615b8378a87f0a5434784bca87b090415b8380a877053c094543989d21472a1bc56f093e50d647a8961118150ce06a80bca86323d4a17c96112a150b6499886aa85721ac4998966a85302fc05e801d00e604aaa13c04b040950961aa805f112620464988810a8470ff422346458096191410342ff807208940dc81e685eb0bd438d82fea843012c1138204a83f13cc2c440f381ea03cc398541d85760e3aa0dc1290efe04aaa0cc2b9067d505e01b874d023114ae292852b0e61505601b815300fd192e309864b0d5d504e0dc81e503c61d4c17c541183720792a07c2310cf55036026840309021112a05c04b048e081aa04c4cf08061112a03c38b037e0942a02c461098e112aa01c7b504921abaa00c04b045201fa088c0f102214ffe10f8350a7fb05bc0b8838b0b0a1aba9fdc0f102a604429fcc4850d5d4fde026846500fd4fd613a80a8a7e703c41768110a7e302a405593ef8da209e29f6c38302dd02a601a80a8a7d72554489484b929e212a9f2c04b27c94fa6112804b037208229f3c04b04524f96104801100fd4f8e0258227041522de4a688b6a7c30e040d588339136255441953df8f4e4f742b9837b11ea1c0c40489510f814f763d3889911422024402895111fa15c42b987010cfe1f029edc3c1016a069a9ecc7af0d8e1d3c3e553d786de0dc403f53d58f521d941e587daa7a711bc03f53d18e7e1ea43b184e9279f4f3c3e089511012226449a83790d1a1c429e7c67d0d024f363888379279724e44a4889ca79303bc08b53c780e6157a9e2c8c70d22201449653c389d2152c28e53c192c222629dfc80112c54ef623a849ea7771dc43ce5387a70e163a9dcc6cf076a09f29cdc6090e8a1adc9cd53b78d360e3a9dac2bb05f94ece308862ea76307149d7c29704bd4eb63d984850b194eae1b582f8a75311a43cc53a782c60e029d2c7b309e6177c2458586a7471ecc27985df0916163a9d0c963273f255444d539d85660de29cdc1cd0c454e660b182410ae21c3c1c05397891613cc2c7539592aa24a29c9c7ab09d6166c2b7539187fa117c3a58420a71f1eac0b1837ca71b25844af538b8b1a1cbc1ca53898b1a4e1e27c84fb00514e163bc87e8897716fc23a842f09754e0e120823d181d) (ReplayFast.packedGroup 6 0x3bb42dc85f51dc23a0a7c6c6090f661e947c68ed91dca1d8431f8915129225943ed85c50bea399c770cee120753e363d987a51f1a3bd42dd903d1fe201fc06f84e31fc23f927f8c7b30f62156c0ac85e71fca136c7f0c6030b5240ea7c6c6090ec218fc48a894912ca17543ed4f618c1201240258adf16322c241a086d50ec2289c53a8aef03ea16ec7f8863e9e731c7438a879d15fa412c1fa815901be01fc023804b1ec240bc1428a2695fb0ee479c8afd00fe05641fa4afd8772037c1fa489b91360d843d887b515fa3e3470c83c919513e361df83bb19ed2bf63d887b51afe2bf46e94f3987721ec4394871d0f6a01240258b1915320d141df8a74913727ac3cb8e790cd619e432b849f0c322b94355836b06e20d8444d8f3927ae500400c8b0914ea079c513827903ea0f648174f398d56036c06f80d504fa09ec1ec82ff2096427c8178ff51ec218141428ce4913718640f58f3900fe037c44d4f398f6a2a644fc900d149d226e30c81eb0c121ec43d287270e3a01fc06d84df09c63ce4225900f1136046c80c8fe11ae23e346b4501998f63e34641500f8f661ec48078fe118d2320c2e88c589fc340347f0500f8f661ec46b88d570ba234ea79cc7270e3a3ce408d889b0b6a14f481b489b868e1ec43d287b5212a1adc7f0900d1ae235a43b0889aa01b0e6c0e6900d07b2403a7f0c7b51a3e382c0e690190c0a3f8284cc7610ed2374a44dd099047a1ec43d290ab0632220c44589551152226c4b58379073635c436a87daa1571ecc3d887a51b6a374c6de8d8b0daa1f6c2ca8477277d426615982b71a1542566248c7b186a320c3b282b70daa1f6c18c907f92ca40764a488849e731ecc3d887270e3a41fc2a185e7203a417486890011e7209643028c70a0ff1c9c38e85b50a8240da83cc7451273252449c871091df250447750378f661ec481b8eed1d06172c7695037a06e532475a50378b9a175c7334f8d8ec21b542a18f8d0a813fc6a3087da9f1b16d421387db28c218f2764d4b1113d39e637c89ea9c6b1d9c28e94490c79205e4a78816988b056406e807e95fb0f0c64f49eb893e2b94392871d0d3e1ed438a86fb0f36534411980e113d6311403f9401009a2a643278b0906d60f941538a4f15fa0e6c4fc4c458e2a1c743cd87b5152e0dac1f282a7149a38d41cd89f693d71c5438e879b0f6a27ac01c836b07ca0d8415383df1c6a31d46228a3113be07348074e35807200ec84a900d0c3a41fa622c7b5188a31d450383c914a931d61cf839d13a931163d887b513f60e7c54d49eb81c21c5438e879b046653443d887250d3e1ed403f940100320134327836b07ca0d8415383df188a31d457e8e3513d638fe53c8a9d077628aa4f5c7b50fda2a1c1cf89ea9c6b42ac817863b213131d65498b0d149229b44f981cd073a0efc974449f95ca1c9438e869f0e2a3b2424f86710df618bc3cd86310466038401d807f00323116119836b054e078a57ed095205618ec841449f95ca1a7c73c849f046619e437d4ae58e3a1c54522c67708da1e6224fce791d9238d424f94d90f621ed45229037055a4f9c1ef94d3078641e2522c2ad1489127e73c8ec91c6a1aac34f87b50df619ac3cb849f15ca291406d827d06d62bf46228d1a95fb0e745b04a4586d629149eb8a8b073a290a522ca8f073a2912572d08906c22b949f2902b15fa2bd453481f514352bf684493d7282a00ec7c6907f0a122b0a572c7b101be0fcc7f88ae50c0a3bca24fc7b30f621e9435587b51e0a3b7c7078afb15fa3bf403f836b0daa036c26f84e31ac609f47788e771c7e31d40f585bb08f2165435e823d0736403424f8259208d535e06f807e9cf33b2438a871d0f3619e433b94d71cf2536657d8afd298d39e63d882ad1cf1535ea6c8e351d921c5438e879b0cf219dca7094d7035a0fdaa70cafb15fa5382a6cce351d921c5438e879b0cf219dca7194d9073a2fc2a71c7b5151e2a2c81b94e1a9c201faa6cc7290e2a2d8417c803729b22bf403f94c729c3037c1fb54d9873e2cb401b82a707ee037c4d9807ea9a31c7438a879902b61e6a764ce351d9131161d08c449edf1be41fb4ec986e21c7438a879b0f3a1be40ac83f69c6b1ecc3d8871d0e2a53445f88f6f0f361e7433c866b1c6a53642ad81590df23b243f68ed51d723a542e6859b20023ffc2f38ee189b616a2764c71d0e2a1e740ac87b30f623b8477f8ef30b2e3b241dc83f4a9b338d47b794d117e20e64a6bc7150e3a1e6c33b86790f661ec437c94d701be138c1fa8ae51dc23bcc2cb85a91ffd2b963f68ae4a9af1ec473cd4d30fda535a71ac1ad0e2a1c747b7879b0cd619dc33c879d29a22fc41cc87b30f621ed471a8ee11c223bfc77985970bfa1be41fa83b91d92534c26f84e31cf2390423c86b929c53b263da87b11c222bfc1cc87a50e521c7438a855b029e05547648ea309d21d9c39f93cf05660adc6b28dc707620beca0883409c6b06b438a871d0f3619ac33b86790f3a0e643f694d907ea0ee4a708ae587721ecc3da8e0515c62b9476a807f09be138c7358e350ba211e435c94e58b3a538e0b193dea9c31ecc3d287b50ab6381476a8eb91d2a166c0b18174a9b30e643d987a50e521c743da83db29b2156c0a78e051dde3b546718eb9067e3a543b083c309d236e439f859b056e4f3aa6cc2ad29af)) (q (ReplayFast.packedGroup 6 0x1d8436d87a9079207d48b092d3096e21ba355c3610ee61e6a24fc611093d1aa648a89491199127e3a586710c5d10b62168035007200ec4f5866b0cae127c3d987b10f4a1aac35487b50df209ec49584db0966164449b87b113d21acc01b80390e521c545578a9386d60bea49bc60915ba2c5c54b8b0713ee2bb455a823d0ec21b5435b85bb08f250dc4aa88cb1226258c25e863f0fb60a2c512492b8cd618243d987b10f4a1ed455186b5126e2b7458b8a97160e27dc23b823d0daa1a44495893311f611dc57685bb28b62b2a49bc6b50cae18243d987b10f4a1ed439e893715252abe39e86090f621e9455083a1039a1f0444d8620954f24cc4854aa395562a9c3f68aa293d327ec3f689e8954329443f68a3e95272a044f28aa115a22b1455c839f047a1b5423b859d28d928ce1b082fa926f1cf43598037006a00e401d86090f4a1ca438a84110b4a187c7978f93202624244a489570f820e6412e82db05fa275231ec6d50c79203e4a0880f00bd226e484894912ad20ae0a6807e8e3b0d9403f469f929a20aa27fc955126e1c42216c49f113627ac33586790c322b9438e86ab0f6a1c5437c842d0f3a13fc55b801906d60d840f3869f07b209e45578a9313c20e845194a93873a0e7c4ec469f8096011c3da869f1526287c53683bb29b91a7e3d88e790096011c3d894df03ea1a7a557c72700921c7402685430096011c8448f5d2056411c8418aaf1f5d2ade38e871527ae1e72557c2850a322842410c94f104113fe38e871515ca127c4f5889b085a1e7439e866b0c321ecc3d887a50f6a037c26f84e3084a16a455790cb216a3ffc3028ab709fe104471b8e3b1bb21d841b583611a52361c159839d077e4f3a55bc7b30f623a3c7278e9d0ba217b455b4f3f8b3a38ea79cc39d188538ae6148d99873a312a578c81710192b8641f81ae885b1ecc21680df01aa137c27185a915c22adc5578f7303163ffa570c7b30f6217b255bd0d7155f2adc543c597155d10b63cb86f90cd619e432b842c8d3f29943f68a78885b1acc30487b3085a13942d48619084a1e0434f807f0266156c0ac814f15e22adc85a8fbf20b241c47ff8a87008203345704ab78f662adc74785a51c552ade3d987b10b461fb47194a878e3a1ca41a087b30f6242d45438ab70fda36da578c7b10e521c7457885970fda42d47df905920e23ffc0198041043e03345708341150e368c207942495e32abc85a8fbf20b241c47ff80cd156e0104570c21f0066082c1038301004e5094224845121812ade394871d06822a1c6c384111b312abe2ce859b1c452a1e81d8fbf061641c234fc7b10e521c74354869f0f6a0124023804b009a0d0426c8e790b6a0f5c5578ab715e22a1c5608a65078609042cd84eb297d2ade024871d0e52012c1a087b10b2e1fb4851903b20e20c1453c4aaf8f661ec455b442d8f661ec43d287290e4e1c743da84db085a0124025804d00ca0d042af85470b6a2abc55bcad90fda2b82557ce79156e2bc45748aaf150e29941e186dd0ec211e412081f510dd2ade2cb87ed161a29e454e8ab70db207d43b4824108f218fc9f594369cf328ac3f68a16885b1ecc3d8878100fe04cc2ad8159029e05542f3844b1cf241cc82e90011f863e6c8628f3907ea0fdc1dc842c9e733ce43f68eb71dce10bc7344f399dae39842178eae885b0e640178041019a087c73c87b30f62179c3da8f391e7e3d0c7278e571cda37942cd93d1085a0adca124f43805e11e47a18e851bea166c0bd93de9e870104217842b1c0e3a5ca12859b06064f4279fce731d8210bc77b4f398f66165c2d690d69cf31ec473c8ee19dc216dc2dc85bb1cbd3b867708e730b963b02770c5cd0ba2395a73cc7b30f6239e476d8e9b9cc2175c7574e798f661ec447b8e559d6e16fc73448f78b82171472a489b93d619ac33c8657093e2b9473c889b11ed38e67708f391c72166474d4f398b2616547124ee19db238c42cf8e9295fb224443948f78e3a1c543ce87290f4a1ec43d98afd1ec2186447b8ee101aa01fc2ad815902aa3ce481b84db0b523cfc2fe85f51ffd3cfe3d987b11df23b642e68ebe9e731ecca1984db099a10942d490011f3642e486b86030a163a6a47bc54919ee337c6728cf10b761b543b087db12be258c4b0895511aa23dc66685930e8613ac286856f082211e465c8f1589b6330a770c71d0e2a1e7479c87290f4a1ec43d98afd1ec23d3c30c8ee11e2a3cfc03f84df1e860a142f6905c9e871ecc3d885ed1eed3cfe02187b30f621ca438e87810266156c0ac814f02aa0d047b28f491eae3d4c7a18f771e7e033410a830b0bce131c0178dcb1b5a3da421694249ecb1ecc3d8828520863fa482e8fa9018a179c263830b09b610947c64f158e3a1c543ce8f4f0f621ca43da8f15206e137c03f814f1e4b0d041eb4f158f66156c03f80db01be138c21285a91e2a0a147f49059209e3f847924f159e923c547b98f651fc317f424d8e389f1b010c8218fe9209e414c10a814300661144a124f4f8f661ec4393871d0d521a7c3da820b066a081c013801f004605e47c685ed088e3d3c2a390369f1b137c03f855b0bd6112426c4f4f8f661ec42f68f771f86063c7ee4ee18e3a1c543ce87290f4a1ec43d98afd1ec2408c7a782891f1a3be4770903d1fe201fc26f80b51d053b863d88ef90f66) (q (ReplayFast.packedGroup 6 0x1e9c01d849f00c2004403783b912160c041028f77017627fc5218a31148e18243598241056e0de40fa87690db2227c4018933096e28e205dc06100de004421689c503de28744858301040a3ddc1dc87a70076127c44286bb017628645458af304763e3430581f50ed21b6444f880312662ac425bc86b122e1b941478fe10c7d02ee4e2842d03de2874485888505620ee43d381cd0176245450340bb885a27140f78a1d121622140e686090022003435d874100c201bc18082051eee0ee43d3806b006a004c01c803b00e208ec4f18f8d11322584482885d12a23f9431182610f821a8437186e50b22126c05d844709662a9454f84b71555278e0e682531eee271450e8039152207d41db92ce910b01840378011060208147bb83b903de1e9c01d849f110a286454589ed15e63e34153860b03ea1da436c889f125624cc32b89170c7d22164be806100de004418082051eee0ee40f788850a0227a4153892b0cae1b743b286090f4e278c7c6889f0fda24cc573891713cf07d431f49e38fda2a12442c06100de004418082051eee07bc3b694890d660ac43a083b90f4e263c1208f8d113222744b0894912a222143e08a5b13e207d43b486d9100652844f185e513cd296e2c8806b006a00e401d8071054e09ec35684b309ca178c52d4a1d806a00e41cc897518ea28c41d089de92eb0a9c140490b83de242c4c186bb07721e9c01d849f00561e043a08a1d14aa299c4ba8a0104820acc7c68609039a22644b0890510ba21e4310862304be0b7c170822108b20a6452fc13f284928761dc803b093e0f4c52f8aa11439245611e83791132258448a8a0c9543073401d849f07720f4c52f87ed0f4e2a147a782b31132258448a8abe94bf2bfc0e68f5c921707bc4af890a94bb1fb45734a5b932a16744d1495f8fda26a2485c90b14a20f4c516490b877214041e989888a0300ec24f8aff13f60a9c4958f650cae3d2458541ef83de1d3415d8a9283df0184037801100e201b47f882051eee00e401a8fff0076127c0f78fe912be140448583a113fe294452383c903ea4b4412e9106921700dc01c89d113f627544f883c903ea4b4416d91d28a0301840378011040a00d401c803b12f2296c3b2850113fe290c52386dd04760f2430481f5262e4b44883861d04b218fca29828e8a0301840378011040a00dc01a80390a02286457983c903ea4b44988910723a6096416c930107ca4c1a280c7650d7601840378011040a01b4035800f001a073405b812907960ac43a0803925d24b448b3922f06160b7c96f850107ca0a1496b45018c121e9c43e887f126622a4485895d127e188c3e087110a02283252dc0391452294457f8b0b039a07d41e392d092bf29dc3f68a6283df0184037801100e201b47f882051eee00e401a8fff0f4e00ec24f806b001e00343c083b907a202dc094900f03de1d944af8979074227fc52386dd047607d452d922b22c243f40ce825b288d296e11d86dd04ae0974a2390eb033a43824afc03b093e01c4037801100c201b47f88039006a3ffc1028f7707a2403c4af8a1d8fda2b8a4afc03b093e01c4037801100c201b47f88039006a3ffc1028f7707a2403c007812913d22a843b2800d00d6018405b83b900720ac40e6900d14b6287436e87a7158a24544b0895f0fb617245734a5b83ea25f2493c609120a21e431082df0cae0d1c3cd49158e7a1acc30487a7120a21e44a8862305c2142c3e041ef807200d47ff83d1201e003c03680610252003403580b700de004410287a7006e00ac009803b00e2299c4ba8a2d1402276c53586b30e7a1b741d0823b039a1d8480681ef124e1b9452d8447016a45948b4912722d6446c1ee83d9026a114448a942522c5249e1dc80391fca249c4b08fa31e96257c0ce87da924f18241dc8fe512c2249c4af86910fb611cc2da85db0baa17743578a5d14be296c1c59396a01f003c03680610252003403580b700de004410280391452294457f8a7713f62c2c1d081cd03ea40327bbc6131eed4036967922b22c20f740c1929a9fff0a9c124827a9fe31dcc1b082c1079e27ac19f946f040e19ac37087a10c9a14bc2af4fe98eda24da7f2c609120a2174310825f1fc3195c14b86fa9f5f4b74916830b259d3ea643e8861926621827cdc47927253e4e36c876903ea200a7c6c24127393dde335876f0e513dce7b281ed1ed30a5c1474f658cd63d8637086fa9ebb1acc30487410f4e28a454d824105660de444c8961120a21e44a88f578c460b843e0850b15a13d4e27885cd0ae1233e49988ce9e9f3d3c1598a849e9f2a1450a824106f13d2635986090e821e9c01a803b15363d24514824105660de4239889912c224144a8861f0f82164424a84b315553d2654d8a2904820acc1bc86d928892a4e01b803915253d0e165873094671d345194f2f8f5a09041dd83789d1f0b7c73cc90b126621f271dc25f1212252442f4af18c7e3b241bc4aeda85a227a572d1f305b24cea56ed3cb0e2128ce01b8039057228ca55cc6d90ed207d4a2a8292956f07348054aaf842240fa551c05f15e202924f5c361079e0cf248ac915006a00e486f80c92299245601a8039122924de37187e2925700d401c86fb0d4609ea48ac0c5018643d225bc23b0d6e073425b486f839a4b3a3d2c03900764b34987861d26111ca6370864e896f) (ReplayFast.packedGroup 6 0x54c9f94911811a4fb21bec7ad06f9187e304861e820f00bc08341d1806207420e9c03103a5073e01881ce882b00cc20a44138066104a20bc033082d028601680a0814700b405140a5805a0292090c0410241042e017810a83f3010c0fc41fb808607ea0fbc04303ed07fe02181fe821b00bc08641d5806207520fec04303f904260178108886701142194435808a10d2218c045086110e60228438886f011421b463f8c1618fa461c9551185241e4aa8906908b258442243fb92c20fea409c9611025240e4b0891091bf258446f488192c22202005c931001522c649888b0909b24c4426481b9262206a454c931124121d649888748ffb25043fe48579282215a411c941104506de45481b6911722a4445487f915221fa431c8a910c520ee454883a91cf240c47348db9206236a463c903118d20e64818838924b24cca4549099292251a43dc94910f5235e4a488d6916b252448448a7914e22d2491c8a7124924064538970917b229c45e48bf9202248a452c901114921de480887690b3240442c484f9202213a3fdc94f0ff522be4a788ae8ff325343fc4853929a214a388c93f0e2122ae49e8710908f24ec3884845926a1c42348c92f0d212056496869088bb22fc22e43fb91560fea0dbc847036d204e42281b680bf205402f480d9026017a405c80d00bd1ffe405805e80171ffc00547fd8ffa002a3fdc7fb0015128620886b50e86128404f827f038a188a451c8a3115241764b587da86f31eb41bc43818f5a0e021bdc7ad06f50dfe3d6837e8f831e9c3e047db8f521f6a2b9c7ab0ae515de3d585768adf1eac2b745718f5615c22bac7ab0ae9188630486208c4718243115059809250ea7f4c7b11fd124de3d8893695271d3454947298c261ca2216c7af0859414e3d8947aa09f1ebca4d504b8f625222823c7b128e5410e024941a8c8b089c322503d844a509a81dc61128e140de0269422a05f0124a3b502b8f66507a811c7b5283940660269408a0270894a08500f8132501a806c03727f5044601b81109fff02349fa42078096081a104c04b04110836025820c88930134224444d809a1132223c04d088d111602684448897013422547e58f621f923f1c7b10fc51f9e3d887e68fc31ec43f047e98f621fa27f8c7b12709082e025820a83cb00e40f2458b8f66162a2c4c7b30b110e5e3da83968b1f1ecc2c745878f66161a2c6c7b30b191f363d787cc815f00d405740ab806a02aa0e1c6170385102630a8408822f00dc08b4113806e044a05fc047017d195630986549fcb00dc9e4412b809204aa096c049025904c60248130825f012409740bd808e02f205bc047016d02e602380b8815b00d405640b1806a02c208ac037022904a60248128823300dc08c46318c2218c231ac6110c69194e30986528ca3184c328464f8c26193a326c6130c99078e01c81e283d700e40f541e78072079a0f4c03903d1107e01d841e883b00ec20e44238076108a210c03b0841109601d8424871f1ed41c743918f6a0e421c9c7b507250e563da83948c67184431946378c2218da3e8c7af0fa11f3e3d787ce8f971ebc3e547c98f5e1f22435c03910d5127e35f849e9fc31ecca514f5d809651ba7abc03b27213d3e1cf8af09e9352443484af182c64f749c74ae787a205ca3fcc7f900152b8e5768294956302dc04a8aa5812e1aba550c57d02e510162248615080a1cc254fc731020229ea548c6a7049e09343988a8589ea13dc0144a7b8d4e1a9404e945e94bb13142724a5b8daa18fa52ac7170e3e1e62523c6dd0bba02d49ea942b052928e63a586710f31287635b81cd04bd28562e485d51db127fe3b886e50c2619aca5649e98db21d843ed49e78c2e1a9c0f3827a86cb11d425e436386ca0d8a4f1d38125fe18749bc492986ca04941a0462f8e964ea431747a38f4617142dd8e668f4739c42e88ed88f431e8438987a2922f053c0a6879c922b156c2a1436386c601fa485c7730cf20d8c3cd4899a54a470c16c92b090d7019c00c81e68a034564911818f24f1081693d9227031e45720f7c015002e05c205dc36b05e901864e2803b093e00dc0308011007201bc21681ef01761d341b58a9314660bd41578723040a0e641d8879b1eee195c43583b91fd22214280889914020efc514489987860eec53b488593b627441dd89de90d71e9c25b8501047a0de444f8933122e25f44358a6715e6200e305880290d718244c489b710071b643b489e68a031aec3d3803500762a2c5038a551522182439e823b03ea1b643b4863f1222244c4b08955120a2544494890b0c3d12de4f889db13a2277c30586d90ed207d41208af08177260c21680bb1fd2271401d849f10d6271421681ef143a02ec25b8fe900c2004403781cd0a020c041028803140e28a41df88849007200c7bb81cd00724b440fa8a5d1615140621689c503de287405d84b7039a3fa42808a0714520f14442c253110914060e689c50d76094c2168fe9143a08ec44c850105660f0c53b8361122a097c14b83b707dd245630487410f4e217c43189491152242443d895d1ead242e3e086910b2211cc24a84b314f522660e689c504a62874442c039076e4ba2435c95f15fd200e1dd83c9153512de7f484b714521fb450a44b783de12dc1e08fe90a030f3454d44b79fd207bc4af85008177271421681ef143a)))) (q (q (ReplayFast.packedGroup 6 0xcb41908730ab5f18ac21055ad89521072ad5c0e7021156a626385370889569e2838bbeab4b023405555a3813205c2ad0c0950171567e0e9959d83f6214c424559b909e209aaccc30b036607ea312c6250841565e04580cf01715656396871f0681564e04780db0155564611681e6ab1f08bc0f2558d8ee60cf2a4ac03b2929562e31584249daf3b5c74b85971d213b5e2d0859b1dad562627884e91d25561e3ae854f0b6e1472ac2cadd1281560e85e90350c76434aac0c507021155fe192812eaafb203445f86649a931ce439d8d48aaf7090414855798366073aabbc26d03c94f6e7ce82db203d20ce1e0824127b620cc1be557583ea27a2ab9c155023155c60ac855f00ee06c29e5d55f056218249e5556f87525504124871b072955b61648394aad7035c0585569829604baab3c1cd22c9559606880bcaac71ba43575561819e02c2aafc3cd2abb1b743ed555b831e455aaacc751075a0aec3e5869b0729537e27482b129bd555e46488c0aaab0ea4aa9c2c1079e0e42aa8c4e929e14e1639f9384aa9f0e441c987230d461f8aaa6c6b52a31552e40d8824aa4b1dcca92554981ee04aaaa3c2b106314dfe1ad937eaa8b1a8c1cb554384824e3aa92c74d2a495506367953f876a1f2a839c6dd20e554f616083cf071d54ee374877b08861932a9cc1cd0e8a1882a9bc2b1127154d638487daaa670e744a0537f85724dfaa1dc3a7287554c63a887caa8e70f441d4947128e61f2aa97c3610e921e72a96c75107661f2aa95c2c3040d54a61e095278482253aa92c35b0f391a0634087c0aa470ae41ad82f6aa43058c1bf551f86c21e72a8ec5690b59546e2758570aa331044311551785762a44811551588f21b7c2605513870a1cc2a88c1f52941543e24486aeaa1b222c388550b816a11d414a9509900e1a42a83c39d293554165488394a8df1f943f3872328dd50263a59408aa071a2c2b754e18e821aeca7055018cae200aa7fc76d0fc953f60458028a9f71b54a6f896527a953e63b794eaa9ef1dc4a7554f58db64f52a79c76d29d553c608f94ef8a9a147aa76c6b9270d19f633e87c0a9d71d341b5879ca9d305240944947928e518440154e78ed2538e0fa8803296752cc18b54e187421f02a6fc60b0ed224e2a6ec2bb0721427e36f909ea9b3093c1c954d18cae193aa64c11f24b1531611e839f295d530e05a86df05215306098902f01f20e42a5fc2b7294152b603e80790acd52a605a86df06c952969f6851ea947047c3b5856189d215829d5c74d2755523e08f876b291d12f623c80b50dbe12f2a4fc2b706f5526e9ee837aa923053c097548d89e2090455c548b890217a2a44c229041551ee03a8079036151de32b8630a8e71a4c34d8960a8e31c4c38d87e328df1a8c1c7546d83ea4c42a2dc16d02d60e2ca524afd95fa0a7aa2ac2bb05f1514e1c18172a89349ac0c191a0a88f052c09454459042202aa1ec1e10d9618daa1dc249071d50de15d8730a867025405f54318492507aa15c08f015150a60eb8278a847055c03f54098ede5022a0fc3a520455076398941b88021072a09c7750dce1f82a08c74712711236246851e91bf2a9c30f48d98e8613a428688d911aa2a9c46f861f0a3a195c213864ca81319a43295407900a15c2329c64d0ca61a4c9fdd03b27f550160de81e2a7f7509c0dc8630a7eb0ff422253f38d6a152c3a184e90b3e4fc6208850d093a231446c53ed91ce22aa9f5c73709e2153487053e78252007405f53e58456509a9f0c0f720854f7e20988a700bd4f46363874f0f9118be339862e88371b2420d93b2a79f1ea41e282b30fb64f2e27f8962a7930e643e053bf900a22aa987c6c7261d438620890e0a753024c05b53a781ee05340945369804a111a932d26503364da29ced3870ae54e6604980bea72f03cc08a5391901a21dc14e534d8cb2432e35a90caa6931e243c2934ca2c7458c9a450e18b3243844935387a8621f029c2c6bb0f814e06111821512914dfe3a682f8a6f3048434f87fea61f1d3c9d95309812602e2980c76d0fc118f63b3896712ca52c4a5d863d0a3a195c2a487a09267165423b8932a5ff187c969c50d2537236c48652798d9a169c3e4522387524f628b5c0d5017945a63759046a2c71e1c9bf51618d9a1f3a8acc4f10b3a453623b856ea24f087ca12511b845a07aa87ec7490f3543d627590eb88f215ba150c2a5054201fa870c50d11ae23e286fc0f70251435e4068877053d43462798586a197104430f50c58d661f02860c0dd036142e61208380a16b1db4855c6eb0fc1428e06980bca13f08ec492509582865092496c7f90ffd249e23b892c910b1d1449344b7910a12da41bc5c7106d2a8e0168aa2a1131ecca6050838f5a530a251c6b7094541ce3d49446a0e31eb49f04f8d87824e627a9c7a7279d3d3e11e8f4e9563011c55849e78c22279a71ac60b1c692ae61de94be82eb1eb40ba4a5b8f664e1a523c039282527ae01a93f093d30f1c523462f8c2218ba4bac60b157125c63b3949e92c31ec4a464955809a50124a7c7ad274d12ee36b84ba929b129452e49498c16296a4a3c7a913d124a63b8892892831eb47c6463d8c1618f249fc6c512e924f616089ea92771ea47a949158ee22452122c031048924d63d694c492671eaca544931809250a2497c3bb287924b63d5945a9243) (q (ReplayFast.packedGroup 6 0xbbe006801500fd03ce079811285c70bbc1718730ab6f205cadb571d80e601dc2b3571b88da037c27243ff87fe107ab8cc4ff12261902a0bc115282e03ca9efc04507f24f7ab8bc2e303cd5c5611b867a85e3045417282f10e615c4e09e95aa811f023c04886aeae2314b4b82570f88da053c296855eae1b00bc0d7883d107e2084407800102115c2e315841eab5f11acad75661844a5982b84c07500fa02b4b83c02108395b3e01796ce88670fe431d8432ae0b053caa45703819e02a2b80c03501ae01fa8b4c45107f210c420988af117138e637587e8973b17948b444238802108a543ce39150e5c042d28b9cae032a1c5de56ff81ce5bf628595ceadf7039c16c8106ad7b0854b5e56f98c520bfab7bc14f0a5a04aab7ac85903f55bce29980fb02555bc607b9058addf055408953c780ee4f1ab76c2110366074ab75c237045e18c2b74c4e52dcf1b0c25953d381c24f4ab72c03308ae2042ad6c4672b595b8e3a8874f03cd54fe36787172a7d5b8628c8fc4adbf241c48940a581920292b6ec09328bd5b5e35396d6adb70d6cb5656d98092012caca500ba016401c83182db1f0d5b5e13f959104f95b567bf81411ff55b4e16b813f020d5af61828350955f5af4557901eada30b6cabc4f97828a04f47cb56cf90225b364128108ad9700e401a827ead9320443c5889306ad5b1e06496c5810a0282ac8c6110c2e5642b61c1550acd5b060a480ef0225402e8058f8b05aa3e02805c2d705b2402a7c1d02905ae3e0a0edc07903b60462b5fc4ad01555af610e821720095aaeb558be6ab6f2084adb4e879d0e3a2ab5dc2ed2d595ae6021803f1e995a1623196849f2b3e5428c8f7aad6f249444f837e9a7f0b6469f56b582a20462b59c0f1022d5ac60618810ad5f0444032966ead5b184430b90ccad57184430996a997ca19645f156a7a78221e2b52c01d01555a8e2658446ad4318747fb569f819a435ab4ec04500823ed2b4dc0ab003a0452b4cc60520053a260a696969d0f18443098e890cb23a1ab4bc71f0e56184c30a85430a82131c2235075a0ea1e143c3906ca0eb41d43c490d2ad2b1a3c2ba56938c22185c11881e6a5ff1ad420892fead233fdc2848ffaad1f1334acb568d9efe18147cb568b8b6e13c42b856898c221854210568780d601d406d80e113cd5a1630986150a5211224c3c983130e01fab41c97d12fe01fa151c2a3046e1beab40c30b1f4159be01b966eacff407c7ce82d920e959f60a98118acf70ad45ac5679a00e1874833567783ea2ddab3ac0db09c959ce38f872d0c26185c03c815b040e0d02522c71f0e2e2912b38c5dd1cad433611781e6a1871d1430e82de9d371f4c7708e9a856b3fac7ef82d91efd07ce86190cd0a323f020e4c227040d06de11f81f303920ad40db566f81e20234a2f566d8e2e1f22b35c8ff296a0deab34c6cb2765599e0a7852f025959961fe8420916322c4478453b8a6a14ec398566384520822b30c1b903c5561e2789586acbf0b043be833eacbb0b1c126838eacb719549f2864cacb318dc11893b2acaf05b4a6c56338eda58cab2ac0df01c20fcab29c0d12751594637b86f10d5d520e356824d2906161aa33c72f28cd593e356824d049e296ab26c4f10aed592e08f926cac934f5c03f86790f41591e208960cac8b12142c356438eee59063719632ac7f1b04a98c3ad2a6153b63b9833ea2b345642ce94ecac7b0f44a5e49718c1625c2b1bcb452c6e2d3c3f787ed16962d34b1dc3a92c731d248275637968a51cc1e88b4d1fd21fc45a55635829604aab19c3d10fc558c63a49278ac5f053409754678b1e1244a33562d89e614f2b15c1d72bed58a6221877b0a792b864078ae0ac4f0ea4a9e56258cd61aaab11c3b105ed5886103833c928b2514310561f81960a6c050961d902e21c2b0dc6c10f9d5866160838eac2f231424e56158dc6411ab09c1cd108e2a9c3105611924a211aa97c7732a5d583e55388faac1b187cb05c49d118f231c4865609846207aab02c46b084957ee15888448e0357ecb028b4d0d8e1c02b03c6690f3d581639f8b3eabf72d1c3a18b3e8e0357eca968b368dfb1c0c37e87010e664074a5d83190a3e0d1c2a4879cac0710bc71a560185721cc2affc23d06f157f6366952cabf71d1c59f55f9847a2c6aafbc2bb2bed493608f842f249951fe242947f0966036c05455f7a76a0bdc0a98112abeb07843658278928b241c4a255f38ee60d6ca0c55f182aa157aa8bc7b52a2d57be40181f51236222c18e55ebabd6053c09590590a4e0cc4af355ed8cf2018403f55eb81f203ecaf355e981be06c2af3c7910f1e1cc2af2c28b03ed578e07d80f90e61578604580cf016d577e06880b6ab6b053cada55dd858e09341ca55db820e0d4444a8826ab9f11441fc81092b9e104aaecc151022507e631d81f8abaf055c0689494abab1bcc37686aeaba70bb408a462588d61892417c8bd105d499e022804124cd5716ae28848aba3119422555cf914e20a2ae6c455101d563615c958cab971de43f244a78d321ab413c4343894e12bc357433b86861c8c19d55c98282039428c8120ab8f52c442355c590a607e2ae1c0fd0e61570606a84cb017156fe0728108ab7b06f40f355bb8c52079aadcc05b00ae01740e7884f104e2074adbc10700060282adac52f025556ce0788112ab63) (ReplayFast.packedGroup 6 0x5a1e34a9686adaf1a54b6b5673829e59caae9c1532ba556361ad958c92e31b5c4b855a988c256a2abbc22d2aed55fe0a6957ea7031d849c054f58bba53d24a4c761129124f63b9893c925f1eb44974921806e248259dd63716755c0e0459702accb0544ad9543d88be59929fac75328791a5e22f93f4885b1a5c216503d837240f281bc45f206d404e01c9012af9708f41df8378af931dd4b2d57c78306061c8c1577d857e5df225ec5d309795f163b6904aaf875cdc32657c18cce12a49d9496187a22582bdfc8e306fd5ef6a3287daaf7719c43a586aaaf731df432a57b7852a1a3c26057b588e2159aa65c23329955ece11681e2af6314c409657af89fe220c18b575f883a5d7c21057ad81b602c2bd5c2170c3a07460d981d0ab431d2c3184aa581a602e4ad08aa4af531924223530981aa1334984558b88d6562abd3c62b03cd560607381412b015e9606c9770af47034c9d457a185b20432bcfc0db095a5692bcec15903615e6e0ac95e8af331e5c1fb5797899a45aabcac1552eba044abc9c6930d4609e2bc8c18b2259006e01d80db095601fc00d841eaf1f5d8c5eb8bbd0b422f7abc6c7710a8d5e2e2559736815b036c05653d3846a4f4abc4d21f02fa44b2bc3c09b01321ababc0c2851635132632184c9088d5c9e06d9726a07740ec103577d857a00a2bb7c4cd01aa1392240c6e509021b0c357576594b6536e0b58028a9af052ca6b48b1856e0c74a6d8378882722c420956238eee24daa1bc7b5286d49ae0698ab0a4c311d424e51af8572588a8c8c7190e421e728bcc6150c261cac38f853d1a8f118422348339066397c2e98eb6906717642e78e688347068c4198bbe92ab0aec1d293aa895f1ecc257808d1fc2023a48ac66b0f4120ce0d191791a8e5d8c5eb8be9122a25545f38591232216340af85912ed246bc0d687bf2ef616d43b685e3168a2ec441996411719493e16083cf287546be2c391918e321c84af481570f3925560d1891517d245e4bb18bd71a8e2f2c2a697690b22138c0d8814b12aa46448cdc7eb17d546465e5893720960f4c5a285e316ee2ec405e811f016a44d24aac4e30362052c3618bcb0f661c8438f858d0b0e136c5d885ef0dc61f743ba86af17ca25548cd491583462fa4bb4859122f25d8c5eb8d472f062fac48a976aa3030e7c5c6491589e6161c2ef858d0f661dc406f81b10d8613840a58157122a28e43d096972cca19ac37684b3088e1abc04680a904925dda8bcd76317ae447e5f484852ed1351e0ac81b117d2138cbb441a3a49e16842cf8ba70346056493541a785820f3cbb741a38bfe493c2d08d472ec62f7c2c8859f174e5d948d781a317fe12142e484f30b0e177c5db858d09c606c40ab813302be03d40d69261169a4e641e69191223e46040d383dd07c6039441d918722f225ac16b821f29ea576abbad77d034d498624284f30b0e177cbba8bb6a35f052c93541a3a49e16846a3976317be16442cf8ba7090a13cc2c385df176e16340af976517fe03d48d7850b24c2068c935c4e30361068e03d815703461d5c3ac87610a862fec5fb96651eae581a0d1c5c9035a49ac4b4883903465dd605a8b4ca4d71b6c2e494f50fb62dfc3f783b90efe5dd45fd4d47a49e1684bb28bff0b92167c5d3957117a6152c6a384e30362052cbbd926a9a8f493c2d08bd30a9655c4bb28bff0b225d8c5ef859f174e121407a811f16fe5dec2d085c90b3e2e9c24285910b0e1c6439787211a8e0f843ce87ef17f5351e08d833f1a8e055c0cd81b101a24682bb2c591249e1684bb18bdf0b3e2e9c24281ad2f0655c4bb297812f0b1de449b57818b422f4c2a58b7f023e55a492c83c716995d96bc18bd30b860ee41e983d116fe2e545a6876b023e1eb42b088e111d24e7c41d892f0352057c05a858b0bc62eda927d7630b222f1c2d18bbd17321214bb2977f16e25e0cab88bbb023e5e041ee85ff0f7e55a4927578389e617842c357818fe23fa45e2577f8ef20f4c49b577d907225a2bbdc4db0bdd5de61ac941881eb054408995b301ea1632bbbc021004a13e40b7858caeeb0d8427181b10f3a052c932c71b067d464605a83cd2321466e04c842f017249948cd577381ae5dc604680a8aec75d8c2c98597178d5dbe1b0833eaedb092c04e576b8fd62f9abb4cbbf0b4a2e7a6a3cd4723f15d9e370864c9c6b10bc32c8e34aecb1fb45e4576397d2166c5df55bf826a56fa478c8f10aad5d8603e80790abd35363c582d91a9902b625580acab8719641ab40ff81fe570aba8c28b2ea15d7e3648630aebb005c007815508da01fabadc46300fd5d6625a9596aeaf1dc49e3575589a6565aba9c8bd00bd5afe06d96beaea318ec0fe574f88c60564294855eae9b0b641ab574b803a02daba4c827112a0d5a140c3010f020d4a13bc2770d360a02417c121105e10d2ba3c1592e015d162be85ac916322c42aa574382b61e5c1b9574188d61082b9fc1e32cd2079a258c0d7096202aab9ec15b0f2e11c42b1573b81ae02aab9cc0d701515cde1fe845f08395cd6234855eae67021405157318eee179471c572f846e01fab96c6710d7e1beab95d5e302555ca62318444819f022c06780aaae4f12ac055572581de04aa18fc327063e1cc29fbc23127ed5c8e37587e6ae4302344f556ef81e25bbaae6c0452b995c7e007801700fd))) (q (ReplayFast.packedGroup 6 0x40ecb60833ab17f106420458bd8d8a09f2c5dc6592a7162e65d8953b17c962de36a8640b05f59741035779a49e0b041d283592ef20cf4b60982eaf071214bc158b58e7213a42a6875d210a24e2c59c39f18cd62c69e09520b15f034405c55438782550ac15c2c330555b2e356848f09225b2c01458ad8d42627ac55c5e12c2962a63bb8730b14f2e7c2088be2b14b1b043e458a3a95624d2c50c2b7269213a4c2a88e0b13f13cc2f0858eb13b5da45f4589baf061a848235899807200dc17e589782be4e8abe1c6e12f8560764628aa70c121ad4c0e84a0b12b199ca9d58938b9a4faabe1c6672f864ecac48c5db1d5d585e493961711f5623e275860915b945862d39160b11b174487a588ba8d6540ac2ac7ad273e6152c44c77d0e5162161128206ace3176cb3854658dba6212875d46521d5621ec4385dd0baa3982c43cedb0ba639cac42c6db1979620e6a98d613103174469a587f82da05aca2f587d8eee17843f250ab8bc642aac3dc5b5282561e66af95371b7961de2708420b0eb1e3432b8728a08f17848235855b0aa13fac39c54d269d61c605a85d9234153262a694c891c7238ca8d586fa326496c0c192c09063002c418586d88ce10928f0c16323c151de0e2874f28ed0c461888938abf71d7cafd58618b266182c35c6e70c9961a62348424a78b4f1493058678e9e1b1c31b5865807600e431b586381a22ac2c30c5b921e9438627590e0b0bf11d4c18585d837209ea9d8c60b0dae11e44924631a76218c2c2dc7270e561202542c04d150a14ec0805737ae6e4ecac2cc6a50e61610615b873f308151a615e9468aefb5df439858578e7e1e9cc11c4e930456156346870d06f1614e245858ab08313a4c20585182c62f822e5c5cb1f35613e2cd951ab00b166cc02584d8e321632c25c41124c161263b7864cb06b1524c1a584788ea2492c22c18f2345610e36f8924b0831dac7a9583f8a9a4db2c1ec04b009a1952c1dc07d040d60e62e990f4852306040be856f0d1e0a42c1bc0e7020d586601780330a210f561ea9618b01f058cc0758238c16608a7a1c025004e3d0a94dd29b0c45548e3a69522b06b040c28758338a1a236c45558318c161b5c492582f948e0bd2c16c4f30e6160ae1628028b0431ce4c105829803a044abdfd7bf23c1609e44e8575304b1a2c49c58238ece24e2a68c1ed29a16086305875b2ffd607e37387750c9d607611c8924b0372bb4a6158098f5a23e447f8939296a1a341c0534388d210728f0c5993011420e0b19082a3bb4d0c8ee91e0b03300e401a8276b02f058c5ef5815804200940b7579188025e42a77c75d29dd5e46235841ca7f31b0c9fc55378ebe54da912c6bd1249456e912819d22b5487e8aa921f033a4ae29a1d1e10a0e142c9a15253a2ba489c0ce92caa317462cbc89252a317061c0c1918aaf8f5f1cc0a51dda3ba14148ef5815a56248740ce9152af8f5f1c924818b2255604e0a995b2b023092415d83ab0729603e27585d308f215daa33d64f28ce0e52c06c7210b1d60262759808b0172a9c46284a0b01311dc2ba5807811e02aac00c8451209036606c80b0a56f1dbc3275189a3124adc0c19250afcf5964c00841ca8c70084a3154098e9619a4a0486358c6218d422f83fd0d9210729a3c0db2ee14d16bf38586a3c34d1c8f08509268960162758574a8330be4b609418880f101c27e58038e5e0e142c64647acc2191c3185801acb201f423581e30c615866b0c86a31fe15d7e012975eafff1eac27584feaffb593ca338396ae331dac305842f2e3222ac18988e70a45596631b965903c55f5ea588640aab31d44aa095592fae5fea057c08d015d5fee15d97fb01e24ed4ac782f8aff70aecafb81e500f208bc08982f8aff3090415b81f52fef0c5c14797f5a85a221aa14c24728514e669cc80bf012a0e52bf9d57f025e052417c57f1856e058c2788add293d5fbe0e297eaafdb1214361945aafd71acc39e8620a8d31cbc15f94690b1d5fa627c848f0b0d5f9e39586aeaa1311e4a8494c2afcb1b14bf1c24904f15f86beb95dcafbf1b0449b87130f955ade3d696b6afbb1db43f154b383ea52ccbedc65910053dce7b98f76afb3119422254798d8a122ca3c57758dba177405a97750fb55f5e00f802302e14e7623b859d27395f461cd97d0afab1b3c124949cabff0acc1cd95feafa71d1444f889d154e21ec310878705bd5f46159823d06f2227c44e886110f61d140e68a1d05be0a5c1a383eeaa171b7ca8557198c165c62b86c13d2e1957b633b95ecaa0b1ed4a82545b8f6a516a209c45708254f7e22893de85e3054c1785483849e520aaedc13f2bb553c63b594f0a9f71ea4a7d4a918f6a2a42202c04d08093e363d68f8caf831b24be0575180e656caaf7c2172ea155463b495eea6931dacaa850e18e8643828b1d34922c5279e34a89e6948f089452357cb856e5f2abe4c6e72f915e8609f97a08037119c00d54d78092535a8d7c359235d5bee09f96fa895f12b4257443388b210cabbbc48f2eed5b4610896d0836f18240db42a38d8a0a8abe7c13d02115f360a895e8abaf08dcaeb41f9842e07e2a54c5c729510fee30683fa9027183c40957b1829e5ec2bd4c4652f515e9e11897a68993119426455bb846256eab8bc22f2e2d5c960a49724ae8708dcba1570b88d65c2aabcc2112af1) (q (ReplayFast.packedGroup 6 0x1e04735855d171a0efc15b87590dc2184c18687ad0f5e12142d3927927f2586c38c82390732161ca2085b5113a52d4c46896b31aa395a735ce6b171a1d6439c97188e231eb430488450e222414a5a90cb2bfe31328c7c7ad191a308c6ad8d2904821adc30484752c2139ae279877b171a0efc3708613061a1b04a9687af069e1e042e59465318e540cc369629052e0a9c155926b03d6463c69a8e6b18aa0d34be881cd07ca4b7a8c7c3bf231e0efca7a896712c650b49cf95ff181a02d4abd518f991a356c69480b50822463ab14c6e10df619b4337962909c9631e37086130f5e12142d393f90b1a586c04c83b504a262e6011816eb0ab0efc15b85d130a95c66c5c8bd6ac5301cc06f837307e935e61e58d78aa071b043a797c28b9713cc2ef962927450c36c63830d2a060d3c2e55503b18e0ef418654ef92ae254449c88f52a05172e1e08c9a861f0eec673430db18e0d3c7058d7931d20c346fe84eb20a6632cb1185b5061e37d4a7788e128d6172c4938de509b63762186c7a730fa0c346fa4e07abc604c2186c4e9069e35e43af873920a652f42da85e31c0e379436b842f2e3253c418697d7afae2392c74d8e91c1540ae279858f320240aac63c34f318e2e34c848b7730fa414cc7fc5b531fd641e3af9906b213466c5f4590783ea200c3c383168d034e7c400868106f1641649799039d92200ac80c4850b6563fe3c0855d0f5a1f145e55575847655d2c68c6bf31a163f623784e4b1f307d405a9170b11b1ce4c4658f78482633aa85c1f52a15631e5f487eb17d61e04b11855d318e2f2ac7ac34f16ed63a63f58e0cb19752f4703982111c213acb1190531bea16d4a7858c78a9a631ab4ad695070148963d6823d08ea4892c46c4e90a9a426c49c585589d61b6c3ed896328d66154c4683990b221f3a9a6c739269958a63bd84432c525bc42a358b98baa54c2bc2c22b041554c61de82b70f5a13ac0b1865f0aee525e347868b15ba253a9e4d5fb12a119fe2cd946b10024e4cc27867f02be4f24aa747c5856e1534274875f0e720ef4a78909b27d9197e1de82b702c660221d6c3ad20461a6ca98434f869e1f142759785171a51cc1e7955517d6057c5a28759292e2f2c2e6865f31d224eaa4bd41f16be0b045a2924f165655540af947317d6589c11c83cf135a26a43bf8a910e9e2f8c32f949711f617542b854978d6e18243d58aa7308654e4c5d86573171197e1d49496869f197cc7a87c509d61ce45af8bcb05661d741a783b907a62d145f585d530490d3ebc287c50ad213ac32f8bcb0a9a632c5f5875d31ea2d7c15989ab134e1e042ae8739069e13ac3d5874f27b255041cc8b2b047a4f341e18b448cbf63d43e284eb0e722d7c159865f07720f4c5a28beb0baa1d64c12465fb1ea2d7c15989ab134e1dfc3e284eb2f0a1ce4c7b8beb0cbe0d3e5f198f907320ed41a78b2ab1f363d45af82b30f8a13ac39c87ab0eb2182449c88f90ad25e14c7c988d1762586cc7dc4db0b5563e6bc285912c35197e39c97850f8a13ac3bf98f516be0accc7b8beb0eb21eacc7d865f07320ed4595823d06fe227445098f9127220143458574b1f7058c3e258f98b224f42c7bc7e5297a2d142da8be507821d6cc1258f5af0a63ce3a883b3209d63be0a881b0b10b06e4c4258e5a0260d02b9dc08d2e755a9e15982e0a83f0f3ca0f4e7987664f62451c1cd2a7239e417047c58f8a63bc5eb88a32d4e493c5c656a791465e14b5386c12a5a18645c68b2b16be629cb1383cf039a0934c368b3b03d20f3497956a791465e142d3961b07522e32451c8a32f0a0ed436787590e720a9cb0d952d0b4e1ea43048b5f173e2d1415986b531be0f0c120890527822114c67838109d22ec40af93a31795228ebc286c12a5a63ccb0d87c907321c644515519856608f40e6837f2d4e0b82451c7590f52182439c89a713562cac5af98e5047a1adc0e682b309d22f2c9d28bb10db6228c239848510122e7c482951891474e945d886db0b1a161c0af85b5078a228c1bf58f3af0a169c360952d0e722e7c5958b5f0d6a0734a8c98f1920a4f04c76c3c52bfd1f16c7698ef0f8a2f5ac23c74f24f11f16bc283a9171a5e141d983b507520e64c7885a70f8a2f8cbc286c10eb21ea43d7873916562d7c1599847179613a41e298f32bfe1a0c56e58f3878a176cc2a89630fb5611e595823d173e1af45af86110f521dfc27997c30e622f94161860b0daa5f9cc0a83c5274657fc5d89847113d63c6bc293d117c563bebbf8beab1db197c5f158ebaf0e05bac74c80512d2557ac73c6cf0f9d63961cd834eb1c71adcc6e58e1927223e42b758df8d6a546486581c50cae5e4c37d58dd85660e6caff81cd2fa5197e9ec9784869f0acc11e87590f52182435b81cd108e1c44553886110fe52d4a9c8a1d04c20b7c1bc865f0cba032c1a783c32721636e9e08904b04b058c3d6952930122274c128576b1b323ecc6bc8cf0979635636d87dab1a70e6c9e6578597d21facbc283d317d5634633386fab19f1b7c23a8808a79b426c9e658a3873e628c9c258cd91f6610e23c9842af0b1facbc28beab1971de43f187e50dd617a2c64c2a707e5631e2d6978f26d96316351827cb1871afc9d958c18d8a09eabbcc72f3056123c2c7541fa8620b04bbc83a506b2507c389877d2cba0e44bfd869b05f2) (ReplayFast.packedGroup 6 0x2ec27dbc8cf097d3dae3e9830d069e0f5a46cc54d0bb6236275dd7db2dbe4d3208ac017022939ae15b87ab02c6197cc1396949263238427f8f6b12623eda714c5e3091660348554d5b8d8a1bea637cc6f06f1352e1cf94c518df52ac3e04c6d8dc26342606c5cf2a612b76470860909fd19fea6883168c8f0adc0af902f125e3edc56e43ad90f60b7a186c30d31e90c4605a84be861b0c341d6947317d20eb4188854506190c461868311075a51cc323978f0b6a0e9c1d29623263631b2323c5b5061a0c441d383ad0bc2178c3238c6f10d258dc5958bb117ca08ec1e386df2925191ea5e83ac822b019408a4311861a0c441d6943b0e4624da188c30d075a51cc1a78739297a51bcaa794710b6a057c323978f0622339476c8ef50f5613aca8d860b11f238a4c3c4311861a0eb4a3986472f1e16b4aa7815f28de16d439c83112c46426c6a5984f100a256c6364311869e0c341d6954f28de191ca3890231d76530484d87a728e65e3c2d6815f0b6a5974a5e820d0ebe1ce46ad984f0cfe23e41e383108c8f0c341d6954f28e661f432383ad181a61f48504c6d965653845af4c0d861a0eb4a38954f28e639ac18683ad28e2553c811869b04725974bfd82bb313251bc2f1857d18da595ca5e89ad0052463c9e48c0ca637255c637d4bb189b4d245e54c0d8f4e30346268c6f18aa0f1c35c931aa7931e9c35d8b9f2c6e2ec45f293b7878e4c6e305950aa31f1064a3f4d4b8f4e354c6a58c66a1431e042ae830d2c6e2cac5e58b5f07420f1cc394d5b8f0215746ad8cd89d771a9c3da877701fe568a323c64719c939ae6728e29861a0aecc4c83ad28e62bbc32387772a2d357611994148c8f0c341d69473078e191a188d0a124b60c4498d467f861a0eb42a285b52c4651cc39c8ce519b2334433f88e12691356e75783c7307d0eb65f5830d32120ea4b2e875f0e720eb4bea93b727b207a4360949d047258dc1e48d5b30da2d7c59598a717c607349794d5b8dba0f241d4904f0e360e440af85910b4e2f5c6ad8d5d12c61f6c2e884db1761356e36e83c90f521c341588d5b0fb6136cc414d5b9846356c35b89673086136c69a4d5da8d613ac2ba868b2ffd0eb618683ad3211352e1d094e121164f2221fc43f081131b6164816b07211f163f58be88ca3055c0d84647869e1e042ae902f29923afa1bdc7190b0d0c361a78b7706f61e041a7830d0546191c360952d171a1d7c32893d907321f141a68d4a8f8b0adc3af8d61191a588c1dd918e8ca32e3415b875f0ca21e041a7830d0546191c3d6873918da1f14b11909b17ca2f8c595860b0cb21adcb0947c586f62faa328c34f16ee0c345c6837b0c8e1b04a96875f0ca20d343e293d90732352e5a282b707762504714889c8f8b2e343af830d06f61f145f59623077a3aea3e2d27917d61c4638989368ca31eb43c08d6120a6588c2da855d0f8a352a1bdc34f16ee0dec3ac8781069e0c3415186470d8254b45c68739056e0efc32893d9073239ac15b87ad1aba354c611860b09d62b74be54651971a0efc1bd87590f020d3c18682a30c8e1c4415b86c12a5a35746a98d5b3042244cbed8c8c86f70d3c5bb87590f020d3c18682a30c8e1b04a968b8d056e0efc328837b1d764f641cc8e6b231f1e042ae87ad0e72352c61184e90a9a08f49e64ebb971a1e041a7830d0546191c360952d0e221e042ae8d4b1aba356c8c7854d0cb258149b8437b8f0219442ae8b8d077e0adc3ac8647061a1eb424285a724f2586c38c83990b1a161c0af85b506f62274a5a988d12d63aec36a87da8ca32e341df82b70eb21e041a7830d0546191c32893d9073231b4735c34d1c522274aff8941181938a680e831717ca07d45a24c6d8d8254b45af4651861a2e343ac83bf0f020d3c15186470e221942151c6c12a5a0ed415383f307de055c1b9822f2f260a8a388c34d056e1c447778c6d19c657fc631c1f5113a407418b4711869a0adcc718c6f29663032328c30d171a1d6432886470d8254b46ae8d5b1a5219649a689051206200c646465189e60efc15b84850b4e586c9d2858d0b0e0e640af85b506f652d4a32905c8c8f52f45f5834f16ee0c3432386510e9e4f44be085aa8ca339ac323909b061a52f43288b8d077e0adc3ac86e10d8254b43d687391c522f5c49c889d0e2257fc26e84df09b6318c1da9541054e60641f983ef0e26055c151983d00fd318e6368c633126313284dc4eb09d23aba714c7810aba182484d854d1d711c463c0855d0eb2352c6a98c8d311a173436e89650fb519463c0855d171a0efc3ac830d0d821ce42f38e9b26de153475798551cad191e73586e10c260c34360952d0f5e1c4424586af0472136c714874f0cce540caa086472e6e1942714c7810aba2e341df82b70eb21eb439c986d2c22227c44e8aa7311a38a475c841121961e149b0561189162e341df82b7061a51041c0839902be413c38c98ff0b1d463e3c0855d1a9634a46ad854d08224d82388ce6b0dc20c34360952d171a0d3c3c096112c520a9c15687110e9e199ca8186472e311c463c0834f2c52519415682a7077e0adc3ac8739231e1c442748e291d72318c35a98dc8e230d343c0855d056e1eb439c87111d72338c636854d0482634a388c2b70dc21eb430487112f5e195c0f697198ca21184272518f9a9634d4274918eac23))))) (q (q (q (ReplayFast.packedGroup 6 0x5112a68c11f24894efe3d5893309e24efa1d6d4e1074207341d689568c631afc63686670c6151fe07296cea8cb11dc49253f9842251fa9fac6b731754f363d993f8a1971d8ca32506b8e865532747c761316d2c9e3a190ca92131adca9c4847808e575a0dec1bd2e2d0dee35b9539039a3a3a186c6c30df50a8eb9b837b279a0a8c3719047108e2e9c5e98b4d121216d42f19349061a2edc47288cf2951242642393cd05462d34371904717a613a41de87390ebe0adc3d6941329a254c45fb4847908e4f641da83990d8254b415193cd0dc6411c18685510e721d7c15b9613069a242444e8b27047a52ba423c781279a0a8c37190470aba1b04a96830d0aa20dec3af82b727ea211cb09834d2c220ef48355611ac222f32b09d7d50b862d6a423c6c12a5a1eb41cc839b2c362d845aa8b5b0b22211a9fac2a3279a1b8c823830d06f61d7c15b87ad27ea0e641da8b27adbe2c9a9fac6c12a5a1b8c823961b209e164438990ab27ea2cb45918b27108f13a442354778d6a612a151c8df17fe0c041ba878105461b04a96830d0aa21ce446f875f056e2da41a68b35047a0e6cb0994af113a242643d890905be51dc3c656df8b865b7aa98c78721415346a098bf717a6182ca684c63856e318c79753cdae6e0deca988bdf0d8254b45ae83bd0b564f32bc9c6c12c2b16ac3e7553189d61ce43af97c12f260dec39c875f2a6230342da961517355e4e46f8be10e721d7c27597932f831664735579386f6237c5d4550da7b22fcaa81c80711d1534615b87ad09d2047ca8653fba952234445053f5854e1bec2379675127e09f412395ba908f1ce44234bdb88da1392423c609189a104435a884686f75cdcbe893fb069a1ce43af82b70f5a5e4c371837b077a2f7c8238bd309d2047c18c8883273e13fcaff86090c16540c5f8437bafa21b8cbc993fb077a2f6c9fa837b24f245842da874f07320ed4b6f8bcd29a22c9a5edc6c3059a0adc9e697fb16525344aff8bd9113e22743a794b1203a5f045ed990716855fee36183b52a820a9c37d84ad127e4ee40dd95baa79b4f443e78bd9076a5344594506b89d20e6c11e87390f5a57fc9e6889d127262d41ec906aabf30904afc57db8eea61aabe8d73711be2ffcbc988df2fa2169c5f057d18d9a4fec9e887cf076a584e46f9612a7f74fecb9bc7f111b14fee9fd8b6727f65cdcbe88b5d27ea45841bd83990b6a5f56b6f8b5aafa34fecbe85737a7f65f4427587390ebe5cdcc3d9530afa3237c5b4437b890a1b342d3837aae6f1ce43af82b70f5a2d8c59b860b03ea42841dd87872f5d4feebc99737061a1fc439c875f056e1eb418095fd17be1b8c361904717a613a4a7888e109fe18243058bf117ee1d4c33393faaf270c3439c875f2f0713ac2c98e6aae6f0c343f888df2bfa2ffab93c4eb0b3639aab8cc24130363cbab6fc3bd0e721d7cc50550daa1a0c626a5c6bb1a955a561cd8c828c6b40f431a53fb8eea1b9c9fd864ea9e3170ca785657856e0ef40bd8380abeb1b1cc3253f58b4e5e0a0f0c2a707624fd40f095f5127e092cb9356298cce18cab09cbf3166a58461de94d0ab8f01cc27253c588ea4f12ae2c59f1c99568e23a8f48ab271b9c327986b03da109c14a84bf11a221b2735c3bd1cd53cbe15b8f2eaa9f09041bc549d8ef65272aa3c3fd083d545e2a78e8c97431ae43598ba0aa1f1b94a87550b8086010418e550397ee2ccc1538c6ca9a31cdc15b834d039a57fc1cd83ad113943aea3785d121d553263f587ef11b22f1aa55c6c5295553063a8904ea9570a9ca55827685470f5c15154abab2609e2a22d445021551fe0d995c503a5237e3f7947f177d211e423878511bd52762218546a927073435b97d2a8ff1fbc186546f8db617443ed54658db6175c3ed534d8dba4d329e5c6990d421bea9e4c07500e60dca137c26304de1aba9a6c6db19854c6e1eb83eea33750841fb50a18c16571c40150238cda1dec370843d887a19327b5c3d707e131363048411306524c60a4812c91b30c34c7a47c5869a551a323d8ad208d0d3e39087e0861b0c343e29023069e1d7c18683b90e7224c446c874f0d8e1f242c8864692631ce43af834f171a2f5c5f18b450f5a0adcc47952891b30d3c186873907721d7cbc78647971a2f5c2758e6a869f3dac1a792231ed60d3c363830d233654b49ec839907b262ac3c0855d0ebe0c341dc8739171a2d145af8bcb0f5a0adc4a0834d09d2153444e906b12710d3e186834f07a2466a1a7c8d90dc6411c3c0855d0ebe0d3c39c8be9171a2d145e587a7056e13a42a6811f0c8e38a45d880b50bb224c46264f6ba1421b047b5519b8f8a2faa8c7c24118dd42863e2830d20463dac3e2875f061a0ee439c8b8d17d62f8c3d682b70c122d14a968b5f069a52cc5f286e72826411c2da8bcb189a13a49f64f6b8f8a0c347b5902387a22faa7b5c8d90dc6411c3c0855d0ebe0d3c39c8be9171a2d145f18bcb0f4e0adc30484e90a9a047c455864711ce38a49a485d9176123663e2919b1df11f163e286c10f8a3dac1d493d90f8a23643af87392a5a1ea45eb8b4517c62d7c27585d5279523663e286c10f8a3dac1d4904f2c364f6438985910b4e1ea43af834f168a2f8cc538b9f0dba182435a8ebb17ca1b8446c8bcb204653d423a8967213e6074595437b86f61f22811cbe50b96) (ReplayFast.packedGroup 6 0xa4e0be9218851b0a4c344828cb11f1b64147486590ca0a52c41c3bf308152fe1de94bea9b302dc9d494d8b0f305f48ca58598dd61362c1cc6890fb560b62308448afb70acc3a08c6eaefb047c4584e358ece38d2b9bc3650f661a94248977cabef1eccc2c858eaadb1d843ed45838e42160c3f0551584065ee2a08c76918c54e3e275941095db0904a618aed271d3d4e38586ff0e0a1c347a9474d84821d32a38c6130c2219eaa25c959154e24229f5c6b50e7a16743e048158ec6176c3ed464f88f22052201c6550c9e100cbec428f87763cbc0fa8aed051d4d5611881e49f6f0d94afb4ebd85820d941ac83a505ed39568be818324851c1e47a938d0ae615c434387070fb538d636b944a9c4b045cb59956c92c31b8c4b04e2385ae4472709c08d005133063d9982c91cb0ed4c734753878a33023a8c365007200dc17d47119dc2395231ac7750dce18d4bed46538cce194c31ac6350c9d12f61e995ca86cb3894389875306ca51c425e8ebd11b216dc9f5988f0ad2144c3a8977f209617a438884db1b151c46c1c84bd1d7a623cc4143659d7a12f471287510e26623c1b296412efe54521b2c7131c4a42acc4783651d7a12f43a898391bd60a8cbbf8d9486cb12f475e973706c914768f5850b26a90d961b28ebd097a23647128713126e0f4c71287132c8212f4c3c86df0e261d447128ebd28e2144c82584b50bd21d4c2a684e90b6a38d449b83b90eba384c6bf80b5023e53c441b88e5084e233ca548e2286cb12d425e8ebd28e2153427485130eba38943a987510e261eb415188d90b7e38d482585e90e2261e46e580b50dbe09041b28e23084e14747db88e49c6b1b5c71a58838ea20a8c5ca55159c060a8c6da4e239c4a1b8c38b87132a2a195471181bf279961ee304987aa7df09241d593eeaf6f1b7c05a85c72f6d51c63888ebd1c4a12f43a89883311e51c4c38588f9d7a5cdc25e58839d7a12f4b9b8e2531061c4475e84bd0ea21c4c5ce86e3208e2364b20988f054636d4ad18d94b11f37ac701988db1b26182c41c7111d7a12f4b9b9878b0e361c46d658799d7a389425e8751193e0a8ca388ca8b0e30a8c6fd4cb78f5a32da388d8710e22389230fc40f0cba187ac38c3d31c493af625e8ebd0fe22efa2bbc4f102c615da65bc5d302c611e465b889f11f661e4a9455a38b8e61c21b2c6090d6a568c1b258718782058c23c98d7113e23ecc3858798e1e15dac38c5770e1e42e2c1cd4711c495456370965aa13f02d4c1c85d32a29367e304909e84ab1ad4593859f1b3d06d610c8255036a073ac32c1bb04a13a2e37d80e109c938967128e8b097a5cdc3f88e9cac7b153cc384e259d161d445ff4e23897a389446c8e231c4b38943f884bc9c4b12f43a88e252c7a377c1518d8b07a652f2b1ece8b2c7a2ea212fc2610196097ac19c8df1b954e562cf8ba6a727154446c5199816a466284fc6b7213d3a661d882789d1712f474588d91d313af63a88bc69d331d445e387eb09793a2e3f784bc9cdf4dcc0c491a29ca317b49b944bdb06661943f684bc9c13057ca8d4d9f918e612a3a6c3c106f912f63a684bc9b1316f4be844bd897a2ff2660c5dd0fb531963b28b7c98bf32741df8ca691ff08ec9ca44bd8e9a2f9c3a68bc50e9a5dfc5be8713209616d425e86e3208e31943a986090e9a1cccc358bd0897b12f43a68bdc897b1c4c3a687530c1260cc3d386b3311a23fc62f88ff0e9a60cc3a987132c82412c2da8479272623ec46786b30c12330425e8ca699831e9c5a58cb78482610a62fc4791d3259046f88ccb04826334a5348ff8e9a60cc47f8c5f311a2e747288e6f198213ac2de824115725dfc6c94c5f91fe1d34c3c8b9d1bd123fe47f8d9f09d61d3475e9833311a15a43a986b30e661c4c0b1857111f6201455394b112b61f041cc893720960ee42f48c5f0ea61b14389904b0dc61d34399977f09b60a9c26386fb2852637c32b965b1b1232dc4018e429b3f23fc3a68ebd0ea661e47048de91bf2152c26d90e11bb923fe3a68ebd306662343898e8b09e2620c0b1857111fe52d4665977f1b3d62362cb859b1d31620eb208df09d7b16f42e78ebc98cb1d34c3c8b9298bf3d3c62f8c65181a5dfc619587d9f36166c9c35809b01215dac3dc4110d6a167c9e258798e265902606c76b181954d63d486db08ea249444f89672a6a0de2b0bc4770b321ad42089616afaf5f5c29158738a963b3ac35c4e90a965292c32c74d17cd52963d682b7023e1daca5258338e9a1d445fd5071823e41c26cfc92f1b3d60762d28b2711361f023a9c753303a1d345f7581db0661d4cc0e87f11d296156242858eb07f1bd4357551591f6233ca8a5833ae6e6072c13c04500863a3aa38c3d1074a51c2c10c59b17b15ef6bf685b292771734bde893ab03b1d443a98bf09c23371c1518e10b01b383c8708ddeafff0fdc1b083d6aff71d2cbea53f388ea4fcabeac6e30eda18babe8c92711f6231423b84110d6a1272b07c9272c1e41aabe0c46308915e9624585e30b0d5cbe3b8879ea9730a9cc5e462f8d7e19c4b968a390c5e52e43cd571788de5cbab6fd3c717b55b3e1b087730f39584e158874709fd50f611381bf284d130646784c0a6d74daca1e9364ac231b04aebc7490f9155363ca85270e6154e613897a48223054408855318326491aa22c14101ce)) (q (ReplayFast.packedGroup 6 0xdeaca0d3db06d65a4c1f083710f2e184c1ae8617046e082430899413276636c23781f519da28a4609594186ba18446e393db0f2e1a9c34a836b07be0f641f096931a1a09e4c6d81cd186d64f630886131dfe3bdc6b58c7d039a636ac9dd0350c0a3f8ac6dd0170c0a3f7a609cc9514560734b24968718255fde59a8b97073e2ffa6cccbe718e63bdc7068ce71b7e1d6c15b823d0db207d41dd97f686bb1c5c1ae904f31b636641ae8717209e636c38f9919323a64f4c808917328264ecaf483f4b2830d74c9fd8f316d164f61ae98f30e2e413cc6d871f0e5a08ac19e8b6932771844c9e993b17e564f61ae953f166964ee1dc835d0e2e413cc6d86570d4e589c54e8b96b223218c13058db8d3a1a5437d901f32392a7648498db2bfd294e5299911153964de17780a8b24364845b4544388e231da9edc237320131de11a947086bf1844309835f18ed3c16308861732250d76782835d1b3308dc1b0990086bb3c141ae8d9928860d6480f93db2125510e782835d0d4e510c1ac901f212654f471554439e0a1a9c34a8359054e407cb5682789b333c146cc901f8d3a1a54a6a4d999e0a0d74353872d0c22424cc9b96ad203e3664b5783952886509671594251ae138aec9c8e2aa8871a9c34a9442b2730e841cf8d209b330d7478296ad203e424c35386951e7609fc12e8c83185254f46cc593786b23c129edd6ad27b635c2c9ac6b3303964ce7198ef89e8b3e7c7a281831f8d64c67e58fcf04b23c6ac97c47128e1417e03b807528e13c1682f8f050e3e1cb4c9598d987c60cf2782d05f1e0a1a7439686950e2e63641ee86fb05ee64647f2900b16d1636682f96d90e3e1cb419f833d02961a7430886950c261bec23780df045657b433d505fb1b2417ac91c3cf07e9647638f872d07b664ac19e505fb23a3c14396871720be0becc9183db162a5b04c8c592da0ae406c12c8f34a35f410480382591e4d417e8d78253323a5b641ae871f0d4e1cb452883b7079e526419f833d01ee517c049992b192a3d74115905eb257184c30b81c8a35f3c14c6c91af1669648e309871f0e5a185cc9151af8e2e46bc5b458d99e0a0d74c9598d917fd64ae166871f0e5a184c30b83cf067e0cf47f2967f325308ac10358d98e3e1cb4309861731b20ee4c91c33d03920fd2c6cd923169e2e5c35386951e0a0a9c13d861104822fccc8e83990d3a1a5435997db0b221bec1fa991931b2647c7f05923859a0edcc8ecf050e5a1c5c17b83f7324e0a9cc8e99231851647639683f7324e1a9ca9e87171e0a0bdcc9187171e0a1cb417b835d1ae234841cf86f921253c1630886171e0a08b415381e49e0b3c1458a823132013c1601c96d90e2e63fc78280df02b2633435558ff8e3e1c5c3ce4f058c22185c38b86ab2d261be49aa8e2787620fda38ec21f019a0a7a1aec71f0e2e195c1ae879b0e390aa63088617007208b415481e49603184c30a852f08912bfe802861d20612ade2d085a31c4d1c7632b869d0d2a1bec308871d1e062bfc1ae8657156d1c761ae86570c262c04782871d1e122adec8e90748e3b0d74782871d0cb21c7c39686110c26185c38b82ab054e07947ae835f067a0f3c1ed8e1705ee0e7c55b98feb23b649c0a796d908da531a782c657162b1a7434a86fa96032c2c32c8b1286bb195c34e869506ba1bea485c3a1156d0d7e640865918f90d761a3871d0cae184430982970466242c1ac835f07ca0fac15382ad31fe0d747ae8b151dfe2c04a698c7708da0e8477995831d1318147f74b159d1219645c88b1518f93a266408e17162b0e84c884b018c222c0457f80e104661c7c39687250c261c5c23094d329963a242024b0d961a196458a4eab9d4e1964755490b8cae647238ec6570e3e1a7430886950c261c5c7828b19162e3c2c32c8f0d0df6242c3cd8a4501c21c72c93c6130c2e0724aca56a1ad423f7a9dfc767277d64962ca8eecb2473f948055921966a07345f954259e0a07346414f3f819a5092719ce330b2e3cfa719cedb0b4638cac8fc0f71221647638b86aab2370ec40f25919b22a5652c8bc2b3073a0b7a7c2cf850a124132c8ac22b1eb909ae308861704d6644e11681e4b2230acc3a2823d039a28747d482deb21f406c30e90b2b21b12d405e56dd81ee5b7282fcf7921520a1c82f590b8c26185425a80b5085e11347b357b98dd2110cbdc52ef85ae0b6497759079d3a2f9a21ec66d08790d761ae83610d2a1a9c34e953d07ca1becc80c46f28e163fe6b78d650cb235aac7acbfd17e619645fc58e78d361a8c37d4e9d91b23a72c6fc46d0acd533623694ccb1bb23645f358d98f6e5e3ac6ac0270406111a3cac7950a55634e3f78abf91b22afac68cd9f11f51aa625d86a912e1633633b867900fd59162799644b16b1ddc27998b4b0b3122cc2c58cb80d201942af58c7885e2e42373c6e70eea60f2c5dc66b309123fe35d88feb16f056c2af53f780724fdac5ac049009a151a418c4ed106158ae4018b9085871dfc16187308c6b1d2c334863489f3517c3d983650e6213e4b158028b15b0f14aaf93a121715dd61e69774816302ac05886c5011d628618581faa9d303bca74575b809a5d6a9e4c0d107db4f241f6589387960f3464e57f58b7a172477554778b3e51da9abd4a12fea0a52838c2b720e148660a69548a3db4d5c8f6850926b5) (q (ReplayFast.packedGroup 6 0x2c66115990094f30d8480a490b8c22184c0388e890cf50a3e7c1817b02fa3d0200dcb4f00360f1c147435d86263eaa00dc35d0c22371c00d953f186e1adc655890b052e1a5438b87cb2a5a0e641d48fb11a1a3604484823d1c75006e485835d1632006c68683a51b020d7414783c11941006e1ae8ca11216374c1538c3704762c641cc82970c2637343088dc700361c7c38b81cd143a217c45a97eb27ea195c53c4cab86ba184c6e686111b8e006c38f87170cae196453cc79b1ba1242e14783b900360fd4485801b0e3e1c5c3ce81590f360d7453b8a7901be6332485c28f07720d7400d83ef0d3a1a546e886fb08de640403c82310ace242c7d8902c9217401c3c49016851f0d74308828f1b8e006c38f87171956242c3cd865720c63634a9f83b3075230dc6868a9d1b0136361478cab1216418c1cc801b0e3e1c5c3ce879b06ba184c6e686111b8e1a546e986b30e7a36fc6d78d8d1b2e244c4008da30b421f026d7c35d0e3e1c5c00d879b0c22371c6e9873d0d66195c7e84d978cae29e426d84e31b2e57b44b8855b1b5d418e38f871700361e6c3ce835d14f21a543e583f702b23f3634a80df2bd9242e655835d0c220a3c6e3801b0d3a1a9c39686950e2e3f343e58dd30df66404118827905ee30dc4858d0c9f9b0d741478fcd1ba13ec61ae86111f62371a7e6cfcd205b374c814c7f11b7d3f46c0e8da29f9b0d74308828f1b8e54fc1d983a9186e3434c718d809f6354fc1d98c37039a3432655c28f00360d7458c83db1f6232ac6e84fb180361c7c38b8fa58df21e6a58cc35d14ee29e400d871f0e5a184430b871716321e6c3ce82350cee0a9c156807f03ca055417b900b1a192c661ae87170d2a1f2c6e986131b9a18446e3801b0e5a185c6e8865916320a9c1558c3703ca0e8417b8d0c995741943c38caa9f3f184c30b822704110d7e1af8fea9f073e840c78f469e1300dc30b8615012603c40144eab82c616f42cb949a9d131a540304e2b856e384611e8c6e9b33633458a4c7d8c26185c115820898272da45ff839d172d2c367158e192d2a35c2147c28f169d294e7d28fc50c763ed2515cfcd1f3e0c2c7e8435fad023f8a147c6130c2e0d74106801b051e28ac5868c1307ee1cb435383952052408400d90250d2a31f413e835f14a531f6bb98b3504b63c82609c6110c2e0e941d381e932424012586c1f50c262fe2515c28f0c2628ac0fa8bf89457184c30b835d041a006c353872d204a40b460983db07c60e54bd18f4d17fa3f8c00d835d0e3e1c5c3ce96f103063e92147c28f0c26185c1ae820d14562c348164c138f021e1c3c4903f288640d2586c35d07ad294e39686a7072a006c38b8b6928aa273cb37435f859a5abc7c1428f86be0adc1ba86130c2e0d741068b0d051e0e64aa7889f2962200c63e8f0b1826294a63ec6952a7e54b463e4c138c26184477f801b0e3e1c5c3ce8241056e0dd41ae86a50e561cf43598c6f0b22304c2c38fe12e220f5c7d8830b20c9304e1ae86131dce166c609428f80360dd41ae931b0e2e1a543e5801b06be09041ba86130c2e0d74106872d0c220a5c1538f0505ee31f436c81f5051e50948024c7d8c22184c77f8c7d153a35aa655d06521521e2463b847121392c6683190930f1231dc2389086961b184c1ae8b0d1b320a8c6094b0d8c26185c1ae820d06ea294e1eb902c86bf184c30b835d041a006c38f869d0d2a1c5c32b879b0df60a9c1af8a53204a40b43c383db0f9640a41cf8f0c94a71c7c38b801b0cae1e6c1ae86131b320a8c7554a2b972207d4655401b9c2228ac00d90931d120f7c39686a7071e1c5c34a87cb054e5fda00dca2b0d3a1a5437d8b0d003527f63b486d907765fe200dc2330036056c1ae83730e5a384435383df071e0a5c38b86950f960d1c30882a7055a018423694c729a62c644fe993914a52c361198e110036056c39686110c261c5c1b59899055a11b4a638b0d29a53a2634a8a2b0d3a1bea708ca2b203d36667848dd103ea33d200dc7170e3e28ac3cc834706ba1a74353872d0d2a184c80f86fb052e0f7c153838f1b32185c3088a2b0d2a1a7437d82ab054e0794396901f0d4e0f7c1c783eb0e2e413c38f879906ba636cb4c835f1d563a2412e99351c2250941b4801b31b65a6430e96a1327b18148574e899d12421ac9acf1d0c0a3ccab4cd69921a5598eb318ff8ad23096455156639fc618ec801504988b2116c85750158c26185cb314f0397922ffc2d08bea9c2338447814ff3a15a187480a4f81a02e14247c04f859e5a3ccc2848f169d5718443098eab1d453d7eb488f7e85d70bacb3e4ef3ad42400a753c743326933b67c2905498273a9c0fa8da294574f6c3cb861306ba185c11b82090d2a1c5cc9e836b06e25a4c779846f0df2650c5159947213a412430282851fe665147af4a2b8c2233b45148a2b182601fc06f98dab28f1be41b887970d2a1c5c145828332823d44ca2c3e701be011c3e595ecb287184430986f927b60dacb49879706ba185c11b82090d4e1cb434a8717327640141f387cb071e09e4a1290289de70d7439686110c263bdc7798ce71b7e35840fa902d200a0eec0e68e0d287631caca0cfe70c0a4152c9ed3db0f2e195c1a3835d0d4e184434a871706d60f7c1ec83e12d261f2c13c993d32823bcc6df8d611df231cc15887450742) (ReplayFast.packedGroup 6 0x4c24b6e90b7030e3eca000c00920ce0014308861700020b3416c82d7202241f40f381e904ea01d41298f2d0116028404180028117206440e887701650016111821f055100060049067027e022c1a29097035e03a440c887300020014bd18f630316060c85b8fb32e2264f2002c00902061cb438b82fb2022419c09f904d021a00149a38f2c800b00bc12c80a12b6e275c00295b91015043635386952a7e09ecbcf90b316b216845b340018012040c30886171c76413400081e905fe094cb43903105360a14001d3a91ec50006004810320ce04fc017872d0c22185c38b82f901d60d44aed889301c6000400180e5102224447d98f511e5a42ec050825326a903ae30886130c2e0c049f4903106163ecc07b812900f2646a074c00920ce04fc448882306a20d5c083810d0602154407290af2de23eca045c00920ce04fc081802f1e22181c3088613107a20fc4208821112221d404590111c76413410f80b3059a041c1ab80010f021e1c40790bb089e503a059c00920ce040c71d904d043e04fc01786110c26185c30a969303d20bfc0f390bb04a640c403e95cd053642b4142844709963d8a045c83f112220f44258821027e00bc10d82d92f42041c1ab83510002001c07580e90ebe1ce440781cf03a6211435b89050c3d01de308861726aa0ec4b4940098012205c03b904d01663fdc06681f9053a1a5438b8377046e640423782e906e21f2c1d487c905de5c7c1ec81770afa022a1bbc07716290d160c68189216e4c247b142e98c2608dcc80846f12160d849eb8a791372262c81881f512fd07e606d80d51e5a3d8c0fc8083014102ce06f865080ef0a7400488210c22185c03b8f2d006a0234abb9539202241f416d83eb1fee04f408380e301ca517c0248fb280ef002440b834500ee3d8c04180a104a63c14059901080ef0d14174800900ee40441f58ff7027a56dc059c25d01650d160648dcc85d30b34b56901105b602ca14ec2e91fee002440b8fd9053a3cb41a283eb20990d1606581f92d890ba67ec829d1e5a002440b813d2d8e10dc0fc834520f90a767ec82e907d641341bb829d086f039c0048821020e0b3416d96ad20210dde0ab80db006a00244258141026a42bc7d9846d2802535c818822f20220f9c83e82572da10d161f2904c85d33fdc7ec82e902fa3d8a174cff71fb25a3c0c090b6853b0f9c83e41f98c22185c12982592b1e40420fbc0e71b4502ce1f2907c80ef011c1198009102e184430b80392d5a0794abb82cd04a63cb4adb96c5026a3f64b6e8fb2801300241148f5c8013002481880771f6604d4816802f008607dc405829d018222e4236846108de42bc85690bb0a3218ec0598437321a3d8a004c07703ee3ecc818885511720a74236846108de42bc85690bb0a3207e431d800908690a7681880771f6604d4816802f008620b40fb880b0e3e1cb439286130e2e0ba48579697080a42b414e95c885d340c403b8fb3026a40b40178043105a07dc405815b05d2144c2af42e981ca04d4090829d8626425c1ef829d209907de7d986130c2a113c0fb82e9217611548568447098e132c85b819d1ec50ba611b8797320107de227871f0e5a1c943098717215e114cb4b8d9680ef07dc84b807707be413203bc1f7212e01dc14ec0cd05d101de818821300ee21c414e42e987c23fda03bc14d00ee40c4174904d050a3d8c094801d01aa02da174c1f707be425a0fbc3b903ee0ba41e6801a85d31c7c34e87e283ef40c40fb904d04261a741dc88710e3e1f8c00d87d7216e5e5c7b180c7053907de1dc871f0d3a07dc3f1801a83ef0ee481888550d4e1cb430986150fae42dc1f2838f205a1be4ad490bb215a18ec0fe83bf172101de818871f0d3a0d14192909700ee32aa045d0b7212e1c7c34e87e880ef0c9484b830110aa18443098077027a05047fb90af2e9e5bdc856801d011642ec3cb84712e29022eaf795df1ec501de19290970602215401786110c2e01dc816808b21763d4474481f70366404401c96ad045e0794174943120fa0ddc7b180c7018641221bbc0490c261854b6e8fd906ee2e4431d90ad09a614dc22641f7abca07ec7b1863b017a134c856408b80ee0c9484b814d0602010c42a823720c640440d995e503ee3d8c14180b7209a003404582ef1e5a113c7d5880aa0c708dcb6d9900a0933cb4abb904ca05b084c10b82a9a09a1be485d4077829a012403b902d0422084c80882a9209940b60608077064a425c180804310aa1844309880b1ea242ecb8a96db202206ccaf280d51ec50d16180882d0e3e1cb47d98345026a03940908fd1216e40b41f08f6303063fda816c3e11fee05ec9848fd89fa3144c30986150a2e146c85797c121593a260218217101537361f58ff698ef3a2463b834703da1c7c39687171f621be47e8879b1b9a636485d861314de372431d90ad08c2531a7e8d011068e1c7c396871702b205440a5879f1f220becaca82d91a113ec61538f049f57030c7b1804727a53e0e04580c1016d3d46227904908aa2c048564e89860a0f8c84b4e3b8e5a1c5c13582f92b2136be446835098ef36bc3c08c7708e21e248574dcd8c2601a402696d914da31dc856863b217536be3c390ba9b4704f40834d97880a42b26c6c25d2af132ae85b87e98fd21f5c00d4ca1818a03347a84c378d3a1a54c9599150df5)))) (q (q (ReplayFast.packedGroup 6 0x1c7c39586111e8210c42368f6d0a8614645e64431818a3d0400083f90fae1be47bc861d00ae0304308861316023db4b4b851908623b0c56988b90c7622bc7a684171f3e089c284992700fe054c79e4b01818a3d04000861d0fae015406086110c262a847a684330c7622ec57a8859299656647aa4aa180963e7ca65992694f703147c1890b098e29ec06287d71f06000437c8f790c2e1844abb8f4b0c3a118448584c71eea2c047b685fb1eda000455085092d823cf2550c6111d2929ee7ba81871e81275e265890a922300042058ff30c762bfa485c6130c2a351a3ebc0cd19421f5c48581872b2e133482d490b9f4e0ba4b478fcf0302416a47bc0cd035d228e06497132a965cca420c69f0aa65a72416d8ff28e1208e11b949490372f04c108bf0839f01240e747f58e8a228a3f4c45315c11f5e06680c91e451a7e02280432065187e0a1906c8c0f23646a0456da1a65b84863435da04a0d74832456b8c22185ca3d81e68acb08dca0a42f385e65a4a0bbc21304b60a14b0f400182ee00022abc13528fd154e194901488fb432428c8fbc88bb0e7c3e0444d9a2234ec1cf8c1a886f23dc74d41f383e610dc28a85171f6910de85e851b1f7110a60a5954885d3012407b800282ef119cb4441218e3e1cac024804d0a85040e76b8ef51d4a164c7724005808e53f2000c0011f2205dc7fb815102060014174857d1fb206c406b80d102423d8c0c78fb287f7035c0d842e980023e440bb8ff7000a1a9407a417780023e44b608176850312b42d941f982aa11b42b241779f6600047c8817b03063f640fc8f62800b0ba414087d300023e4434a87172f9a3fdc0bb87b70f965b041758fb320ce04dc00283fb0c0a42bca96957287f71c7c38b8be70fea1e744b6957311220b341ab43778f7e2fa2174c78100023e4417490bb0f0a42bc1a2c46d2d850ba63c086110c260ba4857878920ce11bcb8a42e980023e4423896c285531fbc46c8bbe839f03bca2f4177839e05dc2c881d52ec50a76c1480a885030a742d5828102050a760bb86950e2e42cc3e497628503136c2f641cf8b5a42ca0bbc177216616b434a87170f9654fc1d981ce83d312b4bd6417782ee5e3a0eac6952cd9073e594861117b2185c5ae81e9039a40420bbc6950b2259b2081c6a50e5642dc08190b30b0e05dc7ec856b0bea2f5a0bbc6a50e56040c2c380011f2205dc79681ef2cdd05de0008f9103f23d8c85b817701be073a0bbc0011f2205dc23686a50d2a040c04f84b303f23d8c85b869d09ca1364580819d1f6505de08190b3216e00047c8871f0e5642bc0ea85f32d8215045e54103a16e00047c8810302ee5bbc14041778e5a1c5c38f872b2bee040c85b80011f2205dc2fe8ff6850317e485741f9808e3c220eac5130a2a071c85641cf83163fda0e3c6130c2a60b2081c103216e00047c8871f0e565b047d985411fa22f2a081c0011f221c7c395872d0e2e5bbcafb81031fee05deb5a85ad2bfa16aa081c0011f225bbc7ec817b020504860a88037009203bc53d80d10361040eb608fb281d315549c9855681170ea45504009a8f63d72001c6170c2a00d4709400180023f64073800920ce04fc00182cd020e209c44a81030e5a1c5c17d82f9000a184caed830127d240c4b5e909701160f747fb408b80023f64073800920ce000c16680052bb6040c396871705f6184c18093e920620c2c7d98043027e041c413889506ae1e04410883d1c764134412802f019a06bc4088181089e154c85b90af029e14b42b2400380023f640018ff7030205f485b97971ec5000e0008fd901ce0024833813f0006041c4138895000a022c63b90311f3e0c041a8408b81d240440008fd901ce0024833813f0006041c412881b209a048479682590115048682680e92022037c0008fd901ce0024833813f0006041c4138895104a207c002802f0d3a18443098177163a26145b18b612f5a5c0c0548121038e12b47b18081095e1fe485980c716ba11f45ac88110ada141c21483fb08b905de074901100023f64073800920ce04fc0018107104e2254412884d000a184c12981d52af240c45b1812121762c641408c7c82430024833813f2b8503a60008fd901ce0024833813f0006041c4138895000a5a4c85d878706ad022e04280cb0141000e0008fd90012419c002813f020600bc38f872b0e5a1c9430886130c2e185438b82d905ae404483e80391c76079cb49886b03d20bfc13a904d00fa42ec12990311e5a032c02196c51032203cae68f51215a5a8c54f40018012419c0818001059a0b648088e3b2d262c52000c00902061cb438b80031e5a022c80882fb000241f4b6b825d1639000600481030e5a1c5c04582fb000600047fb83e920223cb43538695209a09ec059c2591639022e0008ff700063cb4045800920ce001409f802f0c22184c30b80b32d2607a417f90bb04a640c4adb804310162d8c32d8b60816702cc7b180090e5a040c38b82f900023fdc08680e91f65043606f80eb829606c2074c19b07ba425a059c0090e5a040c38b82f90072419c09f80472612024cb6e945f216e3ecc0718fd1020e207c34f80eb0241000e0008ff701be0024081872d0e2e000c17d8fff05f1022e06196531ec5000e0008ff701be5e7c859977116b254fc5b385a116bd000600080c9018a3cb47b18035008e) (q (ReplayFast.packedGroup 6 0x38a4371855d170a61b43578b3b21621b7c11c93c486bb2e1c9c98b8d0c120d945a987330e261eac27587ef172e5dfc49b8b6b07722cec158834d0ebe57eca5997af12862e440f69874838f1fbc5cb41018d6a591a07ac7ef20962e5a003c5b330aa16b2002c1c9000a3e8400380f5095a55aca9f85b281eb00147de81c91f42002634a87170f92068a002c00700125eb42569703000a0ba406080a90d3a12bc029c6950e2e1f24bc74005800e0024bd684ad09260304054801d2ee20d7400280530002184430b95770df2649c7cf979d086657640e3863b15fe28ac834906f2dfe3e1a004c00501825e741af953f06ba0014003871f0e5a184430b87170866071c00481a3219242fc23e80f52aee1be417b879f21b25ad453d8e8681eb0014004835d01821a5435382790e5a1c5cc7782f90ad5002621981c706be0004a9f835d000a001c138827500125e3c82b90c9217e031c23e8f71019e124c07a85091f3205441d8811881eb0004bac9168801310cc0e387170e3e1a9439680f5001251f4a3d8341105a0f743ce810086bf54fc140800686bb0014060865085d3415c0638f70820318ec3eb8aa106b900160e4800702020ba400280c1003a1edc1af8fe7018e02dc7a3435f8e561a9400e96bf0b1a3ff4000840b0c22185cabb86f91de6206a002c1c91f8e001c002828e85d3001c0e4800108161844309861705d2000c002804b009a3d1c0638fe72aee1be4779966315e90ba60e480070c22185c078835f1e8e031c7f3957705d10d7e00081c9000e5e7c7fe80f11efe142c07180c12b4a124c02989d72b9e3fe2174c0012f3e3ff47bf850b0816184437c8ef31781040600380c102025dc4a9f81c900025e7c7fe82e901e23dfc2858bc685d307243098003000a012c0268b091e8e598c06386f91fcd040600381c9020200141478fc683b7131c48541018392001c060800108161cac353872d0d2a007408080a92d7e54fc7fe81db06be55cc1748ef30df23a621afc0011ff610cc28281c71d1a14647fc41db83920074b5f8ffd018202a4a9f800103b65d747fd8505178d0ba63088bf0800b00d430b86150009001e17480cb0aa610cc0e3800720a23e9c06590550a3207247f380c131de032c000840b19da2eea003c5530866071c0e486130df20d7c00383011f3e0fac7d08ffb2cc63fe428c8bce800f64ac1af86f90aa610cc0e381c900a6015c02a800108620fac7fd8fe32cc63fe41fc8519086a20bc45d80072de910c61af81c907d63e821afc6f90aa610cc0e381c90182649c7cf835f08621c7c38b879f0bae3faa218d9271f3e1c7c37c87170f3e10cc0e3843120ea18443098dc31b9236ac488856c8baf184c7fd90032cc61e2c6e44431b1de38ea1afd9271f3e1be421981c706be2b4c7d8871f0e2e1e7c308861315fe3ee47e28a530bae10c257fc71f0e2e1e7c55087d695a7649c7cf83e306b92a86000840b0c220c2c819903f15fe14643c58ec488671c7c39584330a8529ee00086111f0214249c98f9d1f2a187476247d7a0da0c2c81a463b80021c5c38f879f0c22184c53d8f810fae560c31d90d294f71cb438b82fb0c22184c6cd8d9d19fe2444b3f47d7800214249c98f951b5518ee30e8dc08aa70304bce85528baf0004205861d15fe59e41858fa28aa711b417480cb018607240608001081618443098f471fce011c4eb86f932563f8cb318553299600e47798af28aa7400c7d0871f0c261c5c7f599270f360c2c3c38dc888671184b4b42e985d23cc40e382e91e6210cc79b968503923c74a3e969688670ba479881c91e3a030438f872b0b6a10ccbce854088671c7c39687250c261c5ca3e840485d33c6417484330aa6067478945538392594c78e443383263c6a174cf3703923c742198f1305d2014c060855309265e7478c8f1701ca00042058f852b9d154ea3e976e88670ba478c81c91e3a031c79184330aa61be479d8f170e3e1cb438b807b02ae0564b4b8e3b1e4e0bec3cf8f331a9a3c7a2a9c1c91e3a03040d8443383923c7428985192ae23cca174c1c92f9a3c720e4c0c9018a072478982e91e3210cc0bd8f1a88674c240c38f3685d303240e487d70df23cec0628f1332563c844eb8f310c7610cc02396dd05d110ce00086110c2600e4579861d1e3d0ba606481c9018a3c4c78d979703023cda0e4c6170fae184c0e480c51f060ba47b68a7b1ece00043eb86f91ef2185c30895771e96187438f86130e2e3d3431d84330f323bea219c6f90f0a3de2218c78b1df50ba60628f8314f63d9c00087d70df23de430b86112aee3d2c30e80350182184c23682e91e822a847a6863b15ea532cc938f5506163702174c46d05d200040628f8314f63d9c1fc87d70df23de430b86112aee3d2c30e803500ae030438f86130092053ca65807f1eaa089c7a6863b1cea06ccb87904b11763dd400d85d7086906ce0d9805700aa216442788bf03f65bb41a6866285d303147c18a7b0fae185c30895771e9600d434e86a509b210c4b8780351f06185c3eb86112aee03147a58a7b08620ba425a8f6700021be47bc861d0d4e1cb43098ad30aa60f947a68f5b072a10cc31d88b91722212cb76839b2f552b4e0628f831eda00043eb86f91ef2185c30895771e96187438f87170f3e3d543c58bee886312d40628f6700021f5c37c8f790c3a) (ReplayFast.packedGroup 6 0x4b3c30e9312801b01bc008942705960184349803b093e11cc036806b006a00e4038800d29a62bcc50c963303ea2a2c88292cf04b226a2006c06f0022509c7bb847300720734967800d145207d4585400d807201bc0089427039a4b3c021803521fe00ec9758037238e1d04158806d00d600ac007800d1fd202dc09491651f5e48b4061834707c204d41bd83ad253e116410b860315c10b4e01a8039127e0b2c239806d001e004403782d31626292c4fa8b0f2efe0e846e1942706e629bc158850315ee07340948fae8a070b2c58787a7144200dc01c803b0d7e36743198ac91606195c3b481f521424c4c28191d085a70b4c4c1435f87420b760e68fae85a7265cbbf8abf05a61fc403680710ace01bc1b982cb006e20bc5658c0d27260b6c8ef42d380de01b41b982cb00e22afc2b382d30fe220ba169c2cb006e00ec99891d926661fc42848aca8597265c4bc82cb05ba51cc51896392efe0b4c52542dd92f25302169ca2d054628ea165c2cd12f2265c3d7800f0022004c16987490eda1f2c3e686930d2a1f8c3f0947307a60b74165879d0e6214ac2bc84fc85bb0b3416989790e921f2c36689970eda1a4c3f086950f9a1ebc007801128e60d8416587310af216aa169c75105a601b401c803b00e2159c1af82dd05b64b8c970850913390d7e166899700da01bc1af42dd80da01c42b3875105a600dc01a803923be4714873825d05ba4e4c4e289e48ea30b4c036806b006e00e403882d505ae22142b38aeb239618140d891b885a70b343a882d318360b644bc806d007201c42b389bd0f124bb260dc2d312f201b401b803900e2471c2b391eb0f120b72169c2cd12f2265c036803700de0b4c8ec835f110b25e4b1c42d3859a0b4c3a8c9790e921f2c367888485a70b344cb806d00de0b4c1afd77f06e50b4e4bc803925ba0b4c16ec75115ee07344e289f485a700e44bc92dd05ba0b4c01d93310ea201b401b80710ace4ccc284878506be2b0c1bd8e1113c90d7e3c286f906bd2bae55f8aea92f30ecc4bc49a98482623a4bcc399076a26a4442c9970eda1d24a3987511362260c4c7897905661adc0e68885278257fc1dc8fe89353265ca3989bd133a263c151977f1311268e5618ac9292627921afc35f26720b6c8f2499788e6272a4cad477286a61824afc6c10dc61bea239c95f08e627144bc44739c2611cc11d87510f5226c44ca899d0c121adc60d84db1346265cc2188fb30c226a2239ce130476094c36e87510f5e1ea4036806b001a004403780710d7a26c44ce86c131e61824208898700024e6c4828809319e11cc4cb86e50d5e634c128963b1379384e036806b00de01c4b4149c5854e38424afc95f138938461da98188d230d949da449b894a3a2a1afc2d506bd12663a49540892b0e8435c8609039a12649cd849529c225644308e111249125624a849b32221a4224cc3a10d72241448788b51012218c4ab826109325382708c49704c1373637098ba9b871cd43a08a4a9b3b1afc6ce4c75878654ca05dc03700720e6405d8c749b8300e401d86bf0c66367432b8803160536ae037806d00d601c44c34da3806e00e41b283a52769367601c803b2c512bce01d849f1eee2bca6cbc2b115b935362cd873f0d724e1c493489b8822169444d4d4786ca33b61b5879a8d9313ac8754637807200ec364863699570efc1cf8e2a9137538444d939a994307b47bb45578082155a63bc76f0cd61e624f8cf7713e1306e3668035007612142d384b2981b01b401b803900e2159c9c991cb25da0b5c9714bd98f121e1c9be4b0180824de257fd0c327352b76304907895a71ae49ce4aa1832e063c9144a9ba2be064c8924a7ba53a0b6c9554a77a4ee556c9104a5382c628aeb35857093df303408f86fc93af050c8ef4943885e50e2488ca7305462a5a473ca670ea229ca417ca73149a0d34587482d94ee2b4458982a31535206e35d8e108faf1d0c97f47c38efe0d9415c8cc08f3f10449cd47518e9e57d238ac2b906b21d4231dd7a90c92009c1034095812a1b0c021923b0e2a025435f9013246618ec878926708c21bdc3799547248249bc93182590c3a27ba38ac6c5012918ee04a86c5007e5c0c89c445f88be551a04ac03f2272035404a44d5812e02fa04ac03f2272010c91d92671f863f0404a84d51561025605c8021003e025404b864b3076111a2ebc02d007e5ac22b5d59b2df50a6e142829a81e755cc1b280f28ac301e403e811902260d94baf455388fa53243f68bfa88fb63745df41c78fda2e5a07acb8d01ea2e5c0e38b930e9210ce3f68b94838f2e3407a81c686bf0b648f840f5971a0d945a987330e265dfc49b86e320962dac1dc85b516760ac407a8b8b0bc22e243b5811f06be2e4c3a4874b172a2e1c5c787a709d22b742b0435f823e1dac158834d063222244739349170d03d63d5836516a60ac45c68733170e13ac07a8b950fe22e4c3a58b8f0d660d7c59081cd0742583cc3e8b830863136c5c2435f8d8a0a9c7b286fb1722195c1aec769214103d63a48b93170e236407a86c10f9e0e643a48b9306ca2d4c3a78b8f0e661c4c3f78b972efe24dc37183db11ca2dac37d8b2105620d3432b837a81eb1d245c98713171a03d45c3874f171e1d245c9835d1716169c5c184110d6a15f42bd9393171a1f0c2c886090e2e1c543f78b97313e))) (q (ReplayFast.packedGroup 6 0x5fea317c00d0c5d2bb600697d495d70034bde4adf801a543a56bc00d28cd2b46006982a959b0034bbc4a85801a2a12565c00d28d12b2600697ec958b0034a6b4ac3801a5d9255fc00d29952aee0069482956b0034b274aab801a4f4a54fc00d2c912a5e0069504952b0034a2d4a91801a2a424f3c00d13cd2a4e0068a9e854300341504363801a0d8a545c00d18892a0e006908895030034a634a7f801a4e22244c00d0911121e006848694b7003452d4a73801a5002014c00d005101fe006807e92771b7449d4a6f8e461e72528c1f514a129ae109821f22d9299e62f83c9078635f2531c73d218929663d898a894a338d4a3090ca949b18243a282b109fd1c9e39587210e4e1c647034a4badc61f2a2b0c00d08da52da0efc07d09565c240ee8424804b158403c807d0226046401281df0841290e1de9070947f034c9e446538dc2194a51dc5c330d528d63b8954c932f0d944cb498f9cf2263a519c7ab271d28c61e395108537031c14d4a2d8d7632aa24ac7a70929003e159800e9453144cc854a25873a5f6a47fc7a711fd28861e08aec9433050c0d74a0d8b26362249dc76312750eb63a083ac940f164cbe84a018e7e61f24fdc73f2e4d1fd635b87f489af026426b49f78e82645a4fac3e53239117635d845c88071a8420142c38c2e0b0a3a9c6db0ea527c62d0939493db173ca4749e5877650424a9c39b12a5041e09a810689eb039cb69401388c6004a21ec6e1087910fe27a843e93bf178cc2c49db86ca51524eac365286d0bde1b282f685fb0d9417e42f986ca0be23aac3650ea90256020809493a31784c5a49cb86ca56ea0a9c15302aa1e824e2c2a7074e5f924dec7752b250a460bf8290936f1eb4bf849b18f5654224d1c743189926761e09824932f0ae4a0c498f876655624c4d78727f9260e3d594ee92fb0d94bf9497989d253c21bdc74506f5254e3a2951892571a64b6549118f56610a473c6bf2f85221639d953690df1ecc9a2482f80664f7a416c00d08e208d4622410781ca041a202c649080920ae1b296f88f9b17245c647a587422da23a8c00d30fe3f8238ac17d226d18de31b85970b262b3231bcabb0b422b7a319c50b01ca04d4ae746298e261c642a145798fde26b229cc3c5314514ae026804909e65e3226bc00d049a536a268c4d709a21aba17dc36505f5140e2969490896f0534b7995b1025204bc29c95e288e71b0c6e68f770c2610b47b284e1287a5034b2843518cde3d8219fc00d27ad0c46006971685c704fc16c835085a71cc417195bb0c525c54370951485975eb40558273011d03ce2179586817700343908799232208dca114071867654ac19f406f8e6a1d044a9406d82aa03ca035c00d30fe3302030cbff0b462faa01dc6cf04ee09f40dd81e68073003407093d329961e6a01bc6bf0ce2568201ac00d009220aa009c52f2cce009422440118e7e166c9c39804801b004c00687151312267400882a3137900464be806f00220034519942706ca0dac54987230f363ddc01c800d006e0dac17a8399002628cc32b89b7131200ae4018ec91e5d004e4c78da30019003e3a0839d231d0036165847300da01ac01d806f00e236ac009849f00c21b0c362800d2efe2c5c4fd94d31556226c568400d80260b2c03086c50d861a4c01d849f1b560034239806d00d600440378071284e3ddc1db963314522c5c4fd94d31556003c585401388e6272c00683991b56004c1d384b700de01b41b98011284e0b2c03886e307a25904b1194bd0e261c7c575802b017600d42c885b30b5a1b0c9e68637047219ec37d829705a62894539882f15f62c1c0fa87a485a753844ac8861143a26c205dc2cb15921fc4565403580e201b42b1806f06e60b2c01b803b0e8e477441787a70d7616843e089570fe229bc56b94df160500ae16589f70fe227d2009c4730056004c6d5800d073200d44738a6f0fe2298a01ac2b101760d343af82cb006a24443f88abe8177288454a8af71e5e3b246e04035807200ec5618a81141a1afc6ce863307762b1432b94e2802736ac0068399059600d405d89972efe004c53940bb88e628a4bbf8a00806b00d45038a210546283201ac3011b5600341cc82cb08e600d45898b0f0027004c1db4035860211cc416875f069a0c0416580110dc600d454b8f2f0776318c44f8b07119e1dd4b2d9413084e16d42638ab50dbe0c4201ac34d00de0044180942705621d143598013006a07341bd86570cb25f4cc0f8f2f172100d6158861913be3cbc15189a280271acc37187450c3201ac01a8011002600e401d806f00e21b14153892b04f619ec11c86ad0eea52f4b2d94130772131c22290472dd216443e097db12b229fcc6b8a82801b0b2c2398035007200ec49f82d3093e018434986c3001a294452689d5148628d4bbf96330e7a28b45188d4b0b4628fa006c2cb00c21a4c01a8039127e11cc25b800d01762c5c4fb963307362a5a05dc47301760e844ef963313f512de239802baefe272a006c2cb00c21b0c01d849f006a00e449f801100de509c7bb800d14e628044ed8a6714b229ac007c7a704761b6424a400d80de0044a138f770076127c01a8039127e0b2c0068a2513ee2bec58381f510dd0036158806f0022509c7bb82cb00c21a4c01d849f006a00e449f84730f4e00344fd89d113e227b4b1981f5096e) (q (ReplayFast.packedGroup 6 0x4dca20fcf770cd637342dd85690fa60f3c81e8c9f29ea00dc6618ceb13fe110421d84db0bd6107c3818cb888bf10f410083b3070216ec4b484890ad21b743ed87650ec6117c6e58b912f7624f492783cf1dfa040c63d901325ea3af40e68d6888bf16ec3e98dcd0cd63ddc261864f1bf639746d68e8d249e0f3c26d97bb0b26404c9ba92f508be3b1c30e93628c9f15a44ff8d951bd6394c1e785931ca1130e7bb87a9098637342138361122a193c2c9909e8c9f3a346f9852f079e597a261c4791afe40f46d08037138a61846e298d1186910f610083b30b7625a4244886d0f5210f426186dd04821f6c38287650ec6372c6d68f7313fe1ac43278d94898710f41d989690b76130c3ed8765193d130e36d868304021a247bb81ed0cd61dbc21e83b311121ea43ea84c3193e13c415b831711560d1c399879a8e0716544f14689876616ec4b4848917ed10f610083b3070216ec4b48489087a432c3448cf10dd337343358f7719ae3334b1297bb06c2164c1b28f5719d6245417f852913c510f621e8201076616ec4b4848910da39f4370866b1eee07b4661934d289e0a5cb96830d1cee38845038e52887b25a445085bb087a08041d985bb09b632e4bdd8ceb140e3332344c5bb12d2228421ec6dd0fb61c24a9342018b7625a43f783b30fda080470a86890fb61c24450952919e508061d987d30b7625a43f787ed09123c1c38186e91b9e0804767877b087a2c441c08569079e1c1c25a85ed26e616542ff86031c924dbc961815909c601fa383c3b30b7625a43f787ed0e063b3c3748dcf05821ed42448f070ef6184c5888e7f312a3aa43aa8f01141a1cc4548985b1c911ba62dd89690fde0ecc3f687650dd11c0e2dd89690fde0ecc3f687630dd31f6c344c6dd19e50ece36083810f920d943e796110fde228447283a90c950e061d983810b76129e24c896909122284b1c98f30752129c337d6390d821ba21c0c38108871fbc5e243b38fde0ecc1c087ed1d510ece1c08569088619bc1d9876f0fda1b84335983d0b523a346d084e1061a0d84540855b12290ece2dd89690ad21d8c86583b30fb519be2dd89690ad21d943ed946f07671b743f683b28987330c4ff8cd688871fb41c085bb12d2122475243b39e2a16a21c0c5690b5a0ecc36087cb06ca1cccb1c83810fde110c33784c302be5554381466f89d616ec3f7866e89870eccb1c87ef0d1235f2221c3b30d821f2c1b2871327b258e427585bb12d21fbc24488a106ea130c3b2864b16fa2fd422182a704960804b5f803a89871b043e5873312d21ea43ed86830dba22ac15984c2876716ec4b487ef09121c1c2b485ab0b5a1b0c45083b3076a129c374864b96622d94aff8b92894f2e445b195ff165d0e062b485ad094e15a42dd83810752192a383c569285d192e32587c712d21fbc5c9848917221ba63b7866b1eca0f9487e464b8b5225a42448b910fde21b43f68e150fda192a253c3810fde21b42b484a70fda1ba43838e150b52192e654842d09c21b843618dcd0cd63ddc36e8f7309b6126c11c864a8e0f1ba41c087ef0e0758e45c946e98fde0e04a8e96390b221a2492793d90ad216ac5f785bb0fde589c11c951b11f62cecb1c8b310c121adc48884db17691a262dd87ef09d658e4b1f86c10f961ccc5be866f92d21ea43b287db0d061b7445582b11921129e1c08591094e15a4b1c85ac894f16ec4b484891722546c47d84a70dba1f6c3f687050eca3c1c6e493d9249e589c77d8a0d18f208e435b8e431222136c73d44a78b7633bc244c6d52ad90e062dd85910e0e23542758969114212241cc84a70d121b7436a86db07021c0c15782b30fda1fbc3378cf12c7263cc6b3466f8fde13ac2c885690dd216a4679866f09b634ea374c7ef098519bea7c98352755130e36096390f960d9464844a78b2213ac2dd8969114212241cc85690fb61c243ab87610eb20e0485c8239047a19bc2d69639181e110e36087cb06ca184c22186e127b20a9c25386fb277211bc25282ff2cea130c32a466f8b5a58e4677448994560df4384983885a3182416d82d13002188a211c45f084661a429e44438f5e1b8436086ae840308043379888840754ecbdc822b0406110c3be86e9307a14f4a4e8127029e122458584d88e6f1cdc4a2878c92ef1eaca3249738906102246ec3d11fd121fe43f839911ba0e9c1d289c312ee2604a70874112ae2c4c4cd48dd931a21fc4d083b11386269c4b9898111ba21f45538b0f135e1fb44c949a190fe0e641db89c312ee268435d836b06ca00b4018826110be217443088b52782256458787c1270a1c0c4e48acf0fda2af24e4c76d1fd21e6c1dc867106f22a224d0c23d047628124c9caf3139123763a08c0c90ff0e641d983a910fe266c4c68499005a00c44c087471626217c4c989770d7a08f4130487f8e9249e44c089a71342266c0188033005e13ac3a385111626237447c887f30c20b8415984db14f92c3e01880330d662c3a60dc76d0f392c4e018802f162512362ed811f091a306a528c3c914a1306e2ed93d4981b00c4017839d2d4d231e463939a962f0b847d482609627235c43d96190e1e0b82587c73d0c45041eb6882db109a2094083400d801a36620e7c00d039d2c2e00694cc960f0034c6644f9801a13e2581c00d2e6d2bee006975a95ef0034bfe4af3801a) (ReplayFast.packedGroup 6 0xacca8594b512d62314987841f059e0d2c1f290fd0ee22f3c2e08be48697102c2c8972d09521b945d18bb30d7a4982167c1f513ca26a44018e8f27020d2c14c82ce86932e045fc89cd169e2da43b486d903ea27944d48299100619041a4834b059f1154abe41b7810e253cc79866f09322cb40db8bf317da2d84bbf89af2bfe2de45a38657320506de24c8b2d010e253cc79866f17da2d84aff94b512d612242e48be2810f0e04338963907522e3cb1c83a931e62d4cb1c83a906ba2dacb1c83a9010e5dfc5cb408786ba0e04338849931e658244c09639075219bc5c896110b2221fc1cc87af128a54bc59086d50ec21ea43a186570c161e0448486b7039a2414486890f1206236c4319827129207b4167870f09da13bc1bd87f516764e0409f823b036e0d544048261111a021c3fc42cf8a920d843b988450a1e0abc167833d0682401caf5435dac720ea424c8b212c720ea43378b9106ba1b543b483810cae253c4848905271a1f343ed435d8702195c4c09639075219bc5c8849906ba1b2448489051206200c59d46c9989631043b697c52c6217848558c43187230fc9f98c3a86bb0ac43b487430c161eac275884506ba24144848c04870358e41d489af172e26343a486ab130258e41d4866f1722182c4a7839931e61d8436a894507021b243a18b5305622e2c3d484eb146621144b288790fb60b7c2e6834721fa1dc45c446c98ec258442c886c91a2e13ac87598fb1a211b2636a87610c1658442c8874905622e2c2758a3321d625943ed85cd13862e3a1c0c7490d5626044c689452c720ea44a798f3038a515c3648d1b1bfe0e0470246c98e921aac4c0898d128a58e41d4866f17221d84360860b129e58442c898f309321b2487e8771140a0ac40e68c41187e28cc2e68965091128166438d171a2a29442e696171a22136c68746c987ca1bec3728a051a2e1b246884a05839a2c824c6c6c10e921aac4c09639075219bc5c8894f31e6126493c841d276621ac502898d151a2af41ec8a91039a30ac0fa8c04957b58e41d4866f17221d2435586c1130210749d9886b140a2a34c79898d24f2253c87e87a10ee255cc9e38a0d07b62a24548d2f308222e0a544ca890c3a2b92546cd7b03ea3292544d1fb05b24d0253ec61d08b255f2506c6fb0dca2f6a435c6c10e9210749d998f3093221ac0f5807d00ea01e41b78a9f0abe1dc487e4a058d821d244c0841d276649e4355894f0f0258e433796110b2221fc1d48499139203641f283e907b64f8c98392d1254e4c7c8839317044603240a1861d08b22a34abe49c9883a1d2493c96110d821aac4a787812c7219bc2c8887f31e61bec37289c909ca01d403980c101aa037c105811913c60f6487e97570f41278e96892a7263e4c5c8e99171043a187422c813d007e55f24e4c07b00fa11b408c820b0f420f6498c93170a12474a20ec74924f263cc360963909321074a2b986c883b10741f297b30f42009c9a1441d8df6119c372841d09ca009c03a81e2938726445c28b890dca1dc431749afac72257c1ed8fe8934335cc1588d0e9337345c1588d769327344c1588d74931f36041588d20931b321c0fa8cf8930358e41d48b86929f58e41d483b91fd2253c5cb83cd1675253e1dc8fe9078a0f045a74945ac720ea45b54911877a2e02455c77300e12216b60888491134ba499782d923cd2216ac6901305a1079615e81e4910328cc47c486d911628c23eac1f50db20f1c12082b715c6253a3e3c075284d1cde1b2835b0f3515fe2478b0285a30ae41ad82fa840751cc1688b690406263a21fc3a92f250b461d493d905a1108e8f782d925e108a6114942685a30ea4b1c82d0845308a4115879a85a30b4412483a92c360a9cab7979f27710b46101947317c20b44a398bf285a3182421187ab05a2080ca3987c709d6641c2bf888511f2618421f85aa8cff11dc208960b20d515fea398bfc884751cc21184eb1791108ea398423170115c620892d320d5108e16882030b56108ca3982d12aaa589c0af8bf30d6e1824c8382390b2216f42b888fb2c6e244421fc4db1771108ea398b3485a30ea4b0d42038752586ca398bc9040651cc1d4950c8407169c3ea947307522ea435a841110da1c4c38d874917fa58dc9c982032ade0e54aaa8391166a1a8c5c083b9039a4e6c158834d0ebe3aec482873717f2220433f4203875221b438d963728e61d2438985a71752104435a8beb0c321f54166857d2d660b44211820317724e642e3919885a32ff49c98beb0e8e2f542ae85c309d21d74867935d05a24802101c57f0afa21b4b1b94730e922ff438989cf0b4e2ea430c820308462fe421f8ebb09ae589c5c0486d8752413a3ead8f328e62da23e3d47317911d561d491608e1308c411b82fa8e0f1fc476847038776003a374cc21073e345a365c2b315b91a2e33398c28d1308cc11782768d07110417b82bd284d172e07296d2840713cc2ef82030b95193e343868331c1130e10085bb280d117e36595a088830ae417b443d805e04f406687fe88770554b9a441f878655721d9c3ef045a0bda1c0c765040220142dd87a90b2613ac2b786870d161f6cb09896284031fb410083b3070225a42dd845f0d12107c9a68cc30fb6432c3b286e9193d107e4b483810766080422f86890b7610f4654841f1b9a136c65c8595098e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11641118043019242541859491245d0cbe95692a105b246fa04ac01331e62d5403890fd0ee258e437286c10df60f6c33787490d564f8c00984dd31e606dc4a78b590c321044c34855f26764c5c0a7925706162d42038c549036e021c4a796110b2258e41cc865700e21ad4167832f0e862c9c20887d7120a58343878094865f63cc5ac42cf8cae06dc043894f2c221644b1c8399153a0294122c499164902963a282b30d6a2c9c20889052c1a02569e0868f06f101c600981b7010e253cc79849916aa2a74591401389b6004a01ec021004e0942009c66f31e658e4167801306c21edc3c096110b2221fc4a781b70c321264b04974307ce0f641f280950732021c2d386571fd201c42f6936f25864bdc994931d028a0334302821900861fdc4b6896f101e5b94229936a80271264c79894f010e06dcb0885a7059e195c00985b52f8a00f2038c071014a091463385c518a509162dd85d118a902961a58c5b0b7231ca038c6b7153a01c41a58d610b7234f2038c0710b766202038c23d0f5a322c6aa8d3307023e4c681403db10e17242de835c802706dc30c849931e60b3cb0486770cf258442d396390b2221fc1d486c10e921ebc00980a502320cbc1a4807107b609142f685e90eda1b8c3ce8529094a12b4271807f05de006401e82510d5e00047f58f87208241a40029007235e04f410c837d88a2435a197c3dd069101c600980710e9258442d380a5059e19dc33c98f3065e0b64271898686933fa42f6432f8d8258442d382cf0e920294b1c824531e6046433b8679075212643d781730bda1b8c25284e300fe0bbc00c82510d5e3dec7bf817b1ef90916024817589c62c1a038c1b70c321264c7982cf2c1258442d3963907521b043a487af09c6029433b867900fe006437684a500e102962f685e90eda156c3ce40718cee19e40b980bd0bda17a4bbf876d1fd21e741ee855b0a060bbc12886af051e3f2a009d611095206dc30c849931e60b3cb048493129e58e4b08801325ce4cfc1ed83dd26464ac410c80cd095a442c12c829f2c3a0292009d639129e63cc3a480710ee21e74ab981750ab606dc30c8499059e582433b86790f02004c12283dd07d24bdc994821b05b20d5c4498875065e09648879701002a5ce2122c2cf0e9201c43b8879d2c72253cb0898f32ae605d4009855b036e186424c96090cee19e43c0824511324a94961821b07b60d5c954889310ea0cbc12c84ad21f50cbe4ec829f018201fa122c1b70c321264c7982cf2c12195cb0885a70926021c4a7963907521e0412292f707b64b6c10f80cd065e2a7414f8871102e02942569102865f0d5c447882103ee05cc93f4245810e253c3c096390cde0e64c79821b05b20d5c44788971042212c48096fb048a0df4a5a896b0f6e1fcc2448b6280275844c7996392ae606dc30c84992c12195c043894f0f0219bc2c8887f239a47e48fe821b07b60f748eb91c3019a0cbc1aa835706022a7404a829f23aa21cc021830b101e46cc228801323fd0cbe44988750e3a096425690e882eb05d409f814323f20f748e14175a67e478c1ee813d2561025633c820a80e301c424c866f31e658e44a78087036e58442d397c52a5e0d22038c2cf0cee19bc22581b70c321264c7996090cf2195cb0885a7010e253c3c096390b2221fc3d7878f2ae64f1c2af8133029e056428d967300e202f4197809502ea2d7454e8b2882eb58442d39639075205ccbe2808702ea61442874175810e253cb1c96110b2263cc253880502e90cbe103832f004e008c27e95e68a375844c7996390cde5f140db84990b4e021c4a7834987520d220bac175256249240bd928682eb0e640b191b702ea546c69f450fa4fa13be90b818322950d766358a9d1ab10d261cc835d06920d2a1aec16302e60f5c9494095812a4bdc97392fb254a4bf496a923307b6114410a830b1e7e4b6a167d6110b4e06dc4a79639075263cc24c87490d5626bc167835d0a1e43f43d087710bce3b84bb0861903d60f5c277450f8c320dbc1ec81eb0bda13bc2de988689df4d949bb861d25ed0d764d787490d5658442d381b7010e253cb1c839931e619bc24c834b06921dc487e834706de138c1ae879906e213b6236807e86bb284c53089e515b50d261a484ed09120d7473144ed92c64e7c5948381847a57fca208d0286bb1b6c3ed90cb09121d946d4434b8f5a31ac6708d591dce36dc734823d0d6e3e4caff4349886e1c4476d42cf8952584214cd2c324ba05ec94941b7836e19c44d797bb010e253cb1c83990cde1264afc8299163e2c6c59a8b2f0eca3cbc36e81f513ca26a444f94b511620d1c14b942d296225ac87e972d052a3a3c24487710dca12e428d8c50853312640db9639010e57e4bdd894f073263cc14c83792bfe0adc5a84299836e19c44d797bb010e253c3c096390cde58442c8887f073263cc44f889d296240741a482cf16a22cdc5b18985056e1d940fa89e51352200c747831d27020a6422a81392af90b3e3c0866f31e658e41cc96110b2221fc04381b72f7619c44d7889f29620d24a5a896b113a21ec01b81c5129e0acc1a582cf16f6122433880372f762ddc43585bb16e90d2e3808b4905be2d1424483470b8243f43b88b40859f253c44e901d0f0219bcc799639073258442c8887f010e06dcbdd8671135e227ca5883490eca) (ReplayFast.packedGroup 6 0x18863c7862094c309440bcc02302f1292630a8f42948345140c19210946f062c891462194ee188489d819b240928360bd8185030e4a4a502c6170e61278e12b8b2c93b3212c0e949d78096089c03f49cd94f60b5c16c929e938713c47354985938626124b7c22312dd27263fa89d69387270c0be817b2229270e8d389b7831e44623c7c6210f1e06240c29122935f08b411982f4931b26348a880c321ed1cde3b98736815b119c056498d8192031487149878ed626da056c0db0159261688b91b5030646924c0c4ab2e150bbe06380cb21b902b617780ac92eb03dc096496f88b65b224b6c5370261253e3a593b287670fac17b957704da007cb9c436786ce0eca4a4c7b10f6617aa316c62d0849251610d821f25b1243e16b82db25bd14ce2998726921b086cba649018ec61232261c4eb0985238e3bd8542911b11dc841478fa41e49dc0c191428c4318840ca817f03224492310ca7702fa05ec897450f855e1e3c0bd818122710abe157878f15350abe89d9205033a49f2114cbb310062cf20e3c5930a1d06d6a3d83f6823b0aec08e98f31729047615d8b8d0576071c15d8229170a2e3415c8b6b1322223416682af0e361fc45c988e30cd62bb459d865717222e3c36f80b52aa225d4a73880303ea1acc39e811d043e244c48d8357120e201c4478621052a212c0da422985720aec5b58723173a2e2408f8b8d111a0af4157871b16761fc45c988e304523ddc32b9551172113060fa85d9085e1302471c7230e3633b246dc7f117f9231e5bf87ed1701223615c888d11330f041de8b38911b0ae415d8b6b078e2cea443c991073e271a317c74b0c5d121e243945c90e3055c06f831090d70f341e28b3a90c7004c5f344c1816a1b7ca509357110e1a3c2604817808e2c2a3fbc1bb03c51fd60a08145028e46ea1ffc1b90c8a012c235862b202609bc24383fe8fe7578cb1a47cd82b2157a3c7c17d15411d2689e927103064822388c1cd31e241aa364c60b0ece152c274842f09fe2384a1c4641823608140bd81832291179e15982b71a1917462f585e90dd65f722e6c191245117065c6816317ad0d260db83491d82173c76d451b82c65efa287c5bd02c6238ca9044a7809608ac03f44999e5e302a20ed06b17910efea3b8411118d0e0606983f2869703549d443498baa6242187c5cd0ba22eb204ac39b01290b3e3a18620848b097430e8b2c836f17242e185bd1d6d021e0438e0d061e36fa043cd7907860efc64d40718eca0c5a009c66f048a004c24c96390732253c04381b700e21d24c79952f059e025459142cf86920e6460c8d2b19f634a469797cb27420b3a1a4c76d1fd20f643ce42cf946e12242e285c11a46349c1a593ba848b01c4a9781b7010e253cb1c839931e619bc3a48245059e0d241ec87a10f3a195c3ab876d0ee264fc20e8d051a0e340436a85c107021f6a20ec39931e65f2c44f94b5154e25ac5938b5f083a63cc6a24349810e0b3c12280712a5e06dc4a7963931e619bc3a48fe906921e843ce8771327e2d8c32b839931e60e0424484a71a0a170468044a78cae0e64c7997cb113e2a9c5938d410cae0e641c0841d8b9212221a4cfe9059e09140db86b500e254bc3048087129e58e41cc98f30d8219bc1a383e50692129c20e86fb0dca143c68689e51929143e11e850f19fa1714a9a450f847a1eb44f297cb1912617c44f44a7873234146b08a412f961b541a5889f244a34d21a4c23d0f5a0e645248d071ad60d2cbe58d370692227a20ec6572c720f9c7f482cf048a01c4a9781b7010e253c1cc98f316d20e0424485fd0bf24afa1c0d8f312ce258c553939f164e5f2c67f42cf848a01c4a9780872c720e64c79866f0932309460a82cf068e279460042cf89320914c7980712a5e30543378c250ed2308c0db894f0e921e843ce86570eda1dc46148c1f0daa17043ed8967154e2c9c60e424580e206dc30480870f5a253cb1c839909321d241598745012a091425382cf07b21e843ce86570eae2c9c48293c1108a25042748c08859f06dc12296390732253c04380712c22164416783810f410b3e0db8245082258e41cc894f010e01c404a82cf036e1864c79849906de07acb1c83e507ce584400985ab00e2253c2c8887f139210740219367257a4d8499392f3043a116c0a2969e89fb086486b44a7836e0914b0896390732253c04380710b221d243b887990703195c0524245ac720e644a78087036e01c404a82448697137426f833e812b0acc54e95ff0cae227c44e87a1154e21ec1a38afe80e301c404a43498d6e11d4c188d9f191d0cbe2e385c31cbd02ce2e49670812b004c04a80b3055a2f6a059c4990cde58e436098f32c22253c0db8013016643f43b893c7141902ce30c98692ae61e042c8887f06de0d84ba183e707b20f940f594892f5a283406080d513c60cbc1ae838106960d2430e9327016644321a4d111265609641a44381a58a187495e435da3f618748f9434b839a072c021813d06921874993969f0cb62cba1a4d32b2f02465a197c04325f24a848e492d725e6459c22c8221027a0a149c84095b1e61b04b1c86e5012a0d84ba194d4812b1b04b1c801309321b94bd69611036e1864c3498f32ae6253c3c0866f0b2221fc3a480710d561bec87e93e305560fa41ed877103d602541978a8925f24b4496f92f32202)) (q (ReplayFast.packedGroup 6 0x2941d382e7074a31343f68b9f17c62d7c44d8b2a8ae305d42ac8771014a0e9c17380130b6631343d193cb0b762f1c009857117d116ee279858d0f2a161a2b8c01313e20e9c1d285490b761d1c5d38b3317e22f7c0e684eb0ae11e8e0098bc7014a15643b883a702ea0b9c32b80130b6615243eb8be882eb1b0c0ba8f6509b602941d38c4d0ab657a462f96370fda2cac5f28bb12aea2dda0bac6c31eca136c05283a7189a156c2ac84e30026271c03f801328f6317c5998bf72c6e2edcaba8b7e814b31343d181750ab21dc405283b105ce0d941b5879b0cae31341cc8c8900262fa43b8836506d61e6c32b80130b6615243ebc9f1174e2fc462a87d7274a13ac5ef40a5989a02943d1cbbf0fda31d2052c1750ab21dc45248013076e31341cc80a50f461fb4bb48ba116be2d146298b8c8f471b1437d86e50da64f2c7b285b30f462d3463d8be8949310b43a5849f2f76506c524934298f72e5463d8bb6814b05d462683990cae19c40528c898fda2e7c7538be2814b004c5f48013014931ee12083c30f5231ec2448963273e2504696987b1ac531ee722987b1df91e8e2da90d10f4531565d38bf104aa2eda052c5490b66195c3388c5513e22e9c5b38bf1169a0f0c0524c559bbe315470793a504aa37aa63ac013178d318e3f68bbe883f4e8420f4753903631e463741758ee21d4c1b2836b02ea1e6a3a9cc630d863d9426d8c4d073205d4271855b0ab21d4c1a3836f06c20cfcb41898b132227944dc47538ee21e6c07a87ed16be2f945d88b450ec231d49d0875282eb318c626855b02ea31ae3f689ac98c71b0c7b284db189a1dc4009855b0ab20e6463183b1138e05d4271833f0f362edc07a8be916ce2fdc5a685c505661d841e1841f2742553a631c77100260edc1b2836b0f36156c4e38174989b1dc40098559189a0e941d38bff18c60b9c560cbc9166a2da45d4889b17e50b9e216874b0d7e0b9cb758ac098c72f241cc8013189a0e9c5ff8f030ab615643618f6509b6273c59a8bf917724e1436b8959285a2d3c11d80b509c657a419f83f518be0ee49c58b80989b004c7818771085a01b41cc8c63189a0d941b583b118d61e6a63cc6b3165931ae338866b0cae2f2459a8bf917e64e144ac8aa729622d3cbf58803038a0b445c04c4d98c6004c1cc8c4d076d319e00f98b8989b1b140098f030ab61dc42ac8bc9139e2e5c5b48c671752138caf48b4f067e01fc6268ac1001e1acc5f94c679eca2fe4305873f0f4e1ae43e0895118ce1bec3728b4f31ee2ee2633c6570ce23a9c5f94c6380262ffa62fc361324516ee6968d571ac616ec8704c559c0616ec62a4c5b8db61af411e95ff2a6a52d4382905c98ab603470142e7806e1d2c24f82e7283931361dc8c4d07e9314e1e1800e989b0d8471f833e98971acc0074c4587823aaa5d7d253175e49b40c191a2959b065c8ab4a3787f2114421a449189222b32287c8b7086913be27791470306484a277c17d02f644ca157c50f055e13bc0c38a36931b058c4c64c3ba05616b2604cc0920023f240cc8ff498532ee42e48bb0984b13cc9d64b2396462fac2ea8bd6964716f42e48be09393462c90f498f827a2722261c5930985143e0af850e921b1eac9d8463b827e2432197c5c9065d179e2f3898e85c7086c1714235846a18ea14dc213053519d61089598870b035c59140fd81fa0e120e8c21103a1120e24198be83bb19d40ee49bd8dbe26f2542c023150930862368038981f0f1c9ab4c0d805e51124d8c6df13612bbe92d929103264dca56cc38307e91496102817315de0e0c2928ad8981330240c0818d1fad3026853817f1fb92b6656c9253031a061c92d47958f66600c1c1879516212ebe0c3818b226d2bbe5d7817295b339bc96548338302062c8a4408f811e20ca533ca67199233342cb8cc695831d2c33a879a8c6f18dc5608aef0b362b625d7c7b52a252bfec438aff177216ec5d74aff8b7217145f04a6794ce164c2d08cde94cf33642cd8ce490672bfc054443794ce10dc70b83bb1ba110de5338cf4861f20cc1878436979f5984a02833c96c3050c09b924688bf08b459341dd83ba117a52fc02f14bd2c9e0f281ea93d7007c0df89ea95bb2c9c56e8181030e4852593d27b244e064c9654b23ad4a57623f3c36b07ed1f963f287e70e4655124c6c4eb145508a61148b6e85df0bbc4c64b13a2d60812588d79b07e92c3e2be945289830f1c2604385811a0e140b74b0b9b1e02d464d4b03890a522a57fc6d104d21aba576c4710f352a4e38b872d0e562a4a147c28f1e890bbe06682ee95cb0dac17b4ae3873631ea4cec4f1133929061ed86208a031404520817d02f644c206cc27101b12af600985b28e931d24529ca5302fa05ec8944a53a2a2063c90d4715950e0812320c4f114a5081655e86410e2a081256ed29902f649b2173c2e728092b3e913819b22b925ee34a86a50965079617c81e505e916be2be85ae910f221c4bd493181de24c215ec2bd05f52af6320921492eb053c4ba4aa196be2fa41ce8b8c95372fec5c9839d16c909ce34a86a704fd099613282730d5d1a4e34998c481ff1ec407f98ea9523118c2254a89847a5ada53dd243265e0c4c98249cd939a46e48dd82d5237929de0228043007e45ca0bcc01f02f11b1e3639658940b5cfcade8a048f1f00bc018802d21c9) (q (ReplayFast.packedGroup 6 0xaec9d594c917cd1236bc7892506ee021c644816b090a2aec2c396b30ae23c0c611953d09ce1c9c36894030da62f2c5bb8bbf0ec6047c246850723652496644989c91fb0924a5c4497a32a49740c192c286ef021c644849706ee0d24c2980b286ef125c0438c8906ee4a349af88fd0b810dde6448497010e2fac5508b8d078a0ddc94c8add26e61704b92957f15960be247ed11f0b15141628291ec8a732fac2ed8bca892f322424b8cef06d654947b544979912021c24b851d0a7202cc2b8d35f26ba5accad391ee8a73322404384970a7231d45f3990711b2176c74245398a3a33c49af449799de0a9cbff98c8816702cc76085d91ce502be2b8899a810f586c6448cfb010e02bc24b8cff0bd62e345e58beb17d22e8423e8bbf310634045bb449794fe17aa057c08718f617aa043ccfb1912021c24b8539124a40bc6448087092e33ec2f784d30a72249447e8beb17962ddc1e5811f015e496a492c3cf2f460fca47ecbcb16aa4d6a251cbeb17962f5c5bb893b1689125e0438cfb191214e424b9219205e0f3c1f84497991233ec0438539159e462403580af8bd605ac2f788fd0b6a2fa45f58bcb16ee2cac5a287a70ec6047c35d823b0dba557c3728ac913123eec4b3938d015e2e7c35f892521de2f8c24b873d09452b3e1e7806a8a73057c5f48beb171a2cac29c8bbe810f4c2467d8c891a2240bc043493b879224ea043cc8919f63444638808680d701ac567986e98e331c42f540879912021c1eb986e9a23493c68d85eb01ee34442f74d1ba49e17ac2f78d1b06b22a848c44d1ba3122a8415c82f901e234460b780991481339e67387eb19c9341e3d0879d0e96581263dcc7b0bdd340639087192a3d33ee6448cfa99ff2fa48c08b2a99f717bc678c4db313933bec848be698e3092452085ee98472fa45af83a11655069e3b981a68a3b308c28e83a11e71308e6af8d19073e308a28ecc710736382a282c51d0a0a141c8f44ac1958215442a58bd095832b045e2426581c20992676c5511583153c5dd493f81b624fcbd642cb95822ffa132c2cb04ca24fea1583428b9b173493e46898fda1fbc7674247854e1b1449f827d0d12091c0f34ce1972a2d9c1cd8b32895f12bc0544c4d87960f145b545f38be63132665c89916760f341e38b808f4b2ffc3d28b349993036cad24cc786ca58022fbc5a1001d17ce2fb85fb0be64b022fbd36d0bee4afa662cab72b8a3ab24b7c14712dd32ae65585510a963352655cccb0a9e3312652c73f0e7a1d046a14c9586c21e82647d4eb0e464eaa644c945191217ba645c46708c21022644cc752c3618da63cc6bb18f131ee372848b0d8a2a0a63ac4dd09be0cfc631cf6f0f41317e1cf83a116a530661ce839f1831315630290c898a718243d682b330024e6a4c4c5ef0dca2622365c7ad0d953136961936f0c024dca1adc2b906b6548c3b998e4974316342c4848b0bdd285626385ee928b251450a4b55a6b214649284b13960e1e62588c4e309c201fa53ec07b2b8d285650a85f90bfa4b1a10ec21d14f9293e1238028949327c45e385a3173125162fa894494831ecca434a15a6f6181496549458bfe180c96448df9266201410048178bfe180c95a47d78d8a51d2310c62117f91f5637d84df094d1e565aa859516b900e63f580391df11c0e54e8b928c4318845e446378c6e1fc43f78bfe8c6f2fec3f68bfc8c432e5c1518b808a5749b4c229298833706540cd9214814b482c89f818324e501ae03581850306464a035d25b031244da01cc8df1b790036009806b135a156405286a50e56156c3b8852b001a07bc9d285870ea214b4540869d0d2a00e4745879732320df61eb8b10801b5e3c2958559014a156c3b88039000200cc30986150e2e0e1c5408c370f3641bc006905720723f3431b8077128a0304b3a80431ffa111c80d8f35028642fc12c837c8a5716cc05285590ab61dc401cc71700721a7434a86fb09c657b2035c559014a5a24352872d0e2e156c3b883870f3619e431083a70e0601ac29685df0a561d4403199372dd114ae353872d0afa0e5c1ee8817051d01ae3b8852b00d640aa381c621074a55cc05288dd00361dc438b83870f3601dc2ad85ad2f1e41bc80d8f990fda0b6450a8a4f21aa18dc2f646218ee202941c38c370d4a1cb42ad85590f2a07bc31095e907ea0f5cb6c8341001a14b427187028f2b1dc40528717070e1e6c33c855b0f2a3fa4be283dd0a5a205ca29828e8f2b1dc40528387186e1cb42ad8559003616b4bc787ed0c42285486a95e90a5a3c941fa43878f2e407a0f7c5e12f8902960098795014a156c2ac81ef09e62a04031852b0faa177c27286f1275a0e1c9e647d58ab2156c05281ef1502011c29583e90afa012452041efaf1e16b4052855b0ab21f5429683e91502011c0f782048fab0294bc785ad0ab615641f48a810092011c5d747a3a34605f494c4795814a156c2ac862187d20f6c5408049008e005400b816f0c411c0e27985b30b0d18de26f8b0682eb1acc38140a58ee2004c0528b9d02ea1b8c8258937208e14b41ee94530b522a1c58945bb8d72003a2b8c2b70566340a292cdd7188237fc44d8d1685cf02d43ea4175814a2e74009855b0ee21b8c8258937061a411c29683dd0f22138c8b58b070c6e16b429240a5814a15c46318c4c814b15c40ba85590ee2) (ReplayFast.packedGroup 6 0xeda606c38707ea004c0e5800d161e11b414093c70b66303426d80bc94eb289c58489a914e9303638f87250abe632c0a78a92872f1a9c39683b707b60e5a1c3c3870397072cc7f4aa3b2561a7a522c2150426410251ec7ed16cd242e7fd8f7f1f8e36ac51e8c0c8f331cb417d8dab2cf5180613980010c2236a20e5cda3039512ce86c860121a5072e0e589e70d2a000420586a50f3212cc6cf4799948a036c4d6833e8397004c0e5871f0e2e1e6452282370d3a16ccba284e309b64c0401a890b22f2006c0f98a799796103e3f68bd28397072c20789e793ce3fec2ff8ffc93cf180c62a48a38c0a421a420c1c9000200cc20588411a7e202c55188211f0a3c5cb898f1a910f07247f380cb1e39103e0098da10d4e1cb42d985ad09260dc41b5836f081e0e540f896d7110e29542718310881f1a9c39683d907ca0e5c4f38d6683e300047f790871f163f5479585091145072e6d68001006618443098bbf17c626ac5f28dab081e07241b58a7906c22b84b568b5f16ee07c40e590049b8307545434d9f80021844c538bbe9a7f34fc000461f9b3e187c7fd4dad9f2e5b526d5c00108163d7a6d4cfdf1fde3c7412290029b470dacb3e4da1850254fc0f44d9f828e05147f54d9dad522f9a6ccc0db095a02c22d7c149039e012435282a109c25e5c2d7976c84e309c40f44d958d3a1a549ed86fa9a3701a403394709a235ae4000803320aa3db468d8d109b131a7434a86fb27b60fd2268c6e30d861334a1984d09af31bbcc1f4949929235e267bccf70fda1fbc6e742bdb0ca0af4128420d8d3606fc10644d58fe2385a268c6af09a213526c0c4df016d35f635f96589af317aca4285ee9aef1b9426286ae814b02946bb9153031e48726bbc17d02f644aa6b8c7ed1cfd026e04d858502e10cee19d965f040d35be3c3928e95bf007c00a801d04962b7a6b6c6c50dc6036cc034d6b9caa4aaa6b3c4851acd1f26c2687c89acf0edc2d3984d24f1357e0a5812a9a871e143c493409a8312b4b3a4d3f88a2115c85e4d3dae3a5e7269cd877139534de30987b30916558a699c07500f25a6a697c0dd31dd34ae1eb82070efe0d023fbc0d70ca107ae3fb945903d504ae095812f004603e4b104cf59dea1fac77b4ce799ea339c5f349eb93d6081a53dcd2b14f6492c18593109a5b1dc48c8854299ef374c8148dd0841b0834a134cf599ee33d46794cf78fde1fc467b4cf58fda33d2106c351041934ae53d8307060a48d254bc1bf30b919263249928931f15044c7872f152d0c4e8d591cf0626476a693d311264a0a148c24d238432087c10992cc9a37084c10f930a9a230a1c9c842998d4a0a624c7c7130e3215023fac98f0fea344260ecc17183a309c1518c149a234abc09f81432381253e2ad855900fd243e334894e85ab243c8e482d523b534063ad8880837b06f41ca49eb837227aa67dcccd193e0a8c65446078c0e2f9a678c151272d33be0a894169993073435b826092871d9c4a144fbad66045c27d93ac93071fc469c4881910243d2383c4f10b6e260a344c6890e0e3b4a644cc890fda1fbc6b64c899ae21fc46b74c83874e2714bf081e68ce72a041f7441b8e9619cc20d49778c161b644bb4c818ed6365a63fc6f90f410fb639a8c7e854b0a941f64c7f9ade1d047864c7b9d9e61c47464c718f5a0acc3a39584984709ec1db49979152198a442c3612be6265c4424ba1802611f25aac96512c6622c5194aef8dca5504a9f83b50aa252ac3698a40959f1e143c3933c9597001c2c449978762265a55dc76f0e96581a530c76b056e24e220fc3c3083e2502211c423266d272e24296e693370a1c145930293130d9417c893b8e461e6a492c7190e421e6a437c2a719fd0a663d986990d421214c0341d783ae0a620cfc29124ee067c90247e9a2aa065c93a4177810605da369c1bb139515461538d5a8a9f153c2a898728a9f545c75441e3845e078a04cc09914c1066e6f8854f1bd906460c8919324b6063c9484191833645240c891368b9b087cb0f45718ae2320c3f88c808ae31fbc3f68c7e8adf06ecc89453988ce506a0ebc1d70b99148e94c926d03222bba273c697281a5b9a251c66b3251091e349972d048d12363b9879d0e360d021e4c2b905f10dde8d0817d252d0cc6198817f30f10cc694981892295075e0eb8a0d242e063490742918326066491041d981f20cc409841d782fe05ec92e40a982fa05ec8964087810e1c5c34a87d101525e3c1a485eb21a902a604387170d2a1f4434e86a50d4e3f843a8886f0bde075c26d989d015233fc84641d7810e1a9c35286950d3a21bc7f085ef0002102c0eb81d9268e25ea0ecc7170d2a1f4463a8a49158243220ebc4db1fc202a63538cc92971021eb0d8c890a720ddc0438c89015229fcaa98beb179626ac4d38b7717ae58dc3b184f10dba0f243ed896712ca258ca1694bb28d6075c94c92cb26f615bc0a2868f023e05f41488523052a033410987e883af29fcbc740a986ee021c644815f0152075cb59848d03ae03c40b697e92e4a00a4a0f8fb7302649b40dc934b26420c2c5bb41d7a6be480c0ec8b5f18460b5c927934b03ae2dda246d41f0945076615d93ab19dd075e5e592192c9502a61bb808719122494246978f02da05acbf4848500523c0c7db81d703b2139cad9807b00e6108405496e689cf)))) (q (q (ReplayFast.packedGroup 6 0x7561a2809c8243000c00094ad0ace04840a78f9d1f8a061c31990db2d0a431a0e7c1c9013a006c001855d2e3a2f6c9d28dc08397006c81c804320ae000401990d72722094cc9695610395072600d8ffd03920274001855d2e3a52b428984ed0002006c09090d908b200cc3098617026605540ad814f1f3241bc7de80e504462c04180830b041240e2090c003325d027600d80030c26184404e89e71b39027604e801b0006400c259847c813b006c00180010c26185404e849309c2136c37c93db1632111c4f3861f04f62f9c46c8e971c9e04841fc882f085e07242098ffa824342f43c49068813b006c00193db03aa279c5f3989d003643243c4906e8037006c03280690006159c03b801a811727043f889ac80ef04840018d1b009a01243088613133e27044d989b90cb215b200dc1db013a34bc13581f3043a076c04e808b00061a9c6d0801b20ea2f9c03b81ce80371a5438b87cb01c25aec6ae81cf08c2006a135c26b03b507ce37c81da80371c7c395853d0d3a1f8400d800317ce5c940f987eb1d7d076e58a809d03b60914c7741db83b62c5210ec09d0116000c38f872b0aba5b0c23196c10a8d076e0ed86950e2e1f2c0ed808b0e3e000c825801b0cae54fc34a952d075236241dc821c83b72c542d68003320201e4045809d0d4a1cac3cb409d813a1a5438b87cb04e60fa40ed409d83b609cc04580030e3e1a7439683eb1c760bec3f083e92016322404e4273962a076c138c00328f664020edc6950e2e076c3e5808b0d3a1c7c3f0801b0006154a0edc1db04d7022c37c871f0d3a1f841ed89f50036332c85290a90b92000cb5542458006417a0edc69d0d2a076c37d800327b63dba0edc6950d3a1bec0018d890772022cc80872d0e12195c34e871f0fc2006c0ed953f07520876308821d0fde2f8c5958b5f31c62e3210ec0030c222fbc598870316c9076e0018d890116640411893db0e5636841408383000d073e000861104e61804451860521a63ccc1229016813b000c3968e3b05f2402c303408b8d2a1c5c04587cb013a0874ac881cf07d6022c0ed8d2f2015087604e81cf07d6022c3968fb105ed076e00181f0839f022c34a87170f9602740ed8aa30006073c1a282b5043a09c47828003068a076c55182710c22185cabb80030c2641d45f38bf50b5e64ac5a59927327607d45be421d856a076c04e8003039e0d14045871f0d3a184cb5d82a703d218041ef87e30036532461b8be717ea1814ac141cf81161a5438b87cb013a022c001872d039e0be471d900b03e32d7c5b387f116c9073e04e808b1b42076c15a80030d4e1cb410e8dad051e16ccba2968d09260e54c9581f13276073c782825304d6400c7fd8dab05e71e145e2426b9082085c30290d2839f184c1398601155e073c1cb9582843b03841c3408b813a0fa404e826b00060ad400080330816184404583e5068a076c30f8aa3043909c630f8003000200cc2058611043b41d45f38bef1de6072430290d3043a405a045c2f3011609c21c3c46d157d09c615a81db013a09c438f872507ca0aac61b83870ac2053cbcb8a92870f000c000861320ea11f45fa8bc52d1a1424ac142f3813a0bccba2838685e70a9c04e42b58df20272147c00308f9027615a97cd013909ee5229021043e40920e7cb91165e0e7c5fb409d813a000c6ca83f6813b0ad400186a50d4e2c5417999011b122c3c13d81e9051e073cbcb809c851f000c58a990100ea0a3c26680bc84f71a9c34a83b104f612b469942b5962a000c15a869f88e252b4a3843978002142422b81c90c0a5c3215ac6950d3a1bec1cb86950e2e1f2cba280033202076c6d0947b05690a06353872d0d2a0a021cbc69d0d2a1bec001990100ea01e423e8da10362000c0ed9901046234fc58c8d951b5a1e6444382b50c0a4c245878d1121390ad644380031b5a6404118820f1632365400080331a7e1a7c40582b510420e5cb46994121ae46bcc9886052df6405a3cbd5b30b1d0ad639682fb056a242a1cbc0010066072457042fd8e5a0bf4001992720162d4c5ac8b5105462d921c3c26b0e5a0f9417d839685d70e7c40d400385d6019403181b100050bae001979b31fe000c06f82eb08da0cfa175c00302ae037c1888a548397415c81c82851ee101dea5c8f04800701dc38f87171f4a01dc11981cb02b60d1c14b80030e3e1a9c39686130e2e03842368c2106c20f7c1c7899113165a0c4fe89b884f31a9c34a82790002102c308908d20ae436480d990f13c501de34a869d0df6000cbcc81ca8007000c38f87170df2533a001c1cb08da003438f8717000662dc3cd4003839611b400695f1039601dc34a95d705d611b43098615001a5f04000840b3196157c0998387092625ecbc78fe10f2e000c07186031efe5bf47fc479789b61a9439586131fc2161c9848be517962ec45148b44870f072c006846d00ee157c0a798cb278e1e5c34a95d705d61cacc7e8a8707ea6464bd2875107ad0bae03b9057039600347fe869d0d2a1bec00086130c2a5f0485f8451008a07243c080330f2e41bc0a19127060231f481c949106163ef2140c2fb184501de0e5800d00ee072c17581550e3e1c5c576855e80ef1c7c38b83871f4a1c7c38b83870f3601dc1c381cb001a1cb417d801307ea303434e872b0d4e1a5414098cb0b6616b4003827b1592) (q (ReplayFast.packedGroup 6 0x1bea218c013086211f22dbc2410ece07d4bbe44318c1663ccbbf9473002616dc07a8b9316d62d4c5c398a50eb60ac42dc8b8b0b5628cc47c9861086116e6c7994730b6e2d4cbbf8b6b05622e1c0098b930dc6411c35389790c6a21b447445b78c1663cc371977f28e6004c2db8b7d16ca2f143b487470b722f748238a3b0d4d16e63a397828b6f1eb430598f32efe51cc009875b0b6e2dc45a8873927260acc3c68b750b2616e45198b6f11f22e7435381632d151e36bbf8b710c161b8ca398013208e1a9c27485c309fe23849e18943084e2dbc4ef8e29012636022dbc75b31e61b8cbbf947300260adc1518b590e760d342db8bbd208e33b4353811f077a0c64441888b273e252caff878d164a1c0632b85508b6f63cc1518b590e76182cbbf947300261c045d58b9d19da1a9c27885b729491c0617386348b7316e42c982a316a20acc44046af97ea2dec1518bc2838f0acc1cd81c68c6b09e45a78b450fda1fbc31a8b4c8ce71564006855b0ce509e6bbf82788c6b004c5a54279968a18d45ce8b3d0b8e2cec44c8b39056e25fcc558b430d5e2d2c0098b4d1d56165c1ce8279166e1f4406f86a48c6b1f8c5a08b39168a2cec3808b3f147618243058b470c6a2d223f1c6af16951f8670a87ef1c311f5e64e87f1193d1a0e81e86828d4b0dac35247d186ca1dc41b594eb0f36156c58347cb8496293a3e2c27519c11f0e0c587e88f33043c9f381948f2f21dc42188f68efb5e8c1fb475f8e7a352a3a8c24115e1075e62681da83431c6c19e410f83ae06840874731b10a0d02396d4e92c5e0be21d9c6c507651cae8ac8ad302c637b2392c3a122b11c7e35c86b31c591c5e1cd8c5a8d1f1d7c3e2401182c61cfc159839d0f8200444a8868f3161025e04b83968e131d3c384437b8cae0dea384c77d11cd1c0e2748c808d5f2cfc59d82a316711a9e5e88b7317760a8c5c442e98df20ba2224ce292e462e74a0983d127520a4422489de8523605414846a5854e389a34fc21f15fa0d5234ecab529311a5612287892f8d1a165d68bab16de61045c2467f95b20fda000c00115bd193e0008d988c670004aea461f800235e20f5c00103d5185e0008d6c8c2b00044a444d180021342309c00130c518460008d768c0f00046774601800233c22d7c001127d099600082648adf0004520456d80021f5a2abc001198d023e000808e8aa70004b9545478002601a07fc00101fd121e00084868a7b00043f943ff80020ffa25bc001096d09be000826e85a70004169453b80022962287c0010f8501b6000806c8163000405844fd8002330227cc001146913b60008a8489cf000493544cd80024f32259c00128f112be0008aa489030004240449b8002275218fc001063d0bc600082f089230004b28448f800214ea223c0012bc5104e00095ea87f30004af3434380020d0a1e1c00115610ece0009402872f0004357438780021cc21c2cb3529c22da21acd4e116610d1605a824114850cc61fc843485fb3bfc4018dc685e72d549ea42e987be1e8215ac75918c90a7645488f085230084013848f14b50a3e1588a308503047c0fa923484f70e944ed427996763d3c58d40098e1e0022131c2631dd109d662f8b21073a2c72139cb89073a2d6a138cd43159e4dc20dec9c5054e0e9c12481bd07ed09aec198f0a84c738547678dcf291a33ca122c24522b6062c0c39134848b5124964419f952e081a087c1d7021e067c506920e843b0e943f3420d97260f0c5a541a1831a067a0cac20d032a06640c681a122750656106833124fa06548af420d841a08745669276843b06040c59142841b0cc4961420986b20f220f9c4910b1d076e4888b9683b31c6c53741d589b6139a0e7c74518a5072e2c9867e839307644be4121a87a0832087c181052103662e194a281970e9c47e40bb84c615ba03bc2bb09f1014e34c849a80371a1432740098ece5f5a002c7190175000e1de89868003000c000806900ca159c03b80018036000400480528003001400080530d3a1a5437d846d05562a2a002c1210003006c8648053000200cc205872d0c22032c4bd80df01b243640e495d92d6a043cb60829d059a00147de83b1008225bc1d982792d7641ba0e4c01b219200047cc850921b2102c4bd80030d3a184430b830d2aee1e14c878ea081b309c402940cb803643240298003000200cc06590d901b25ad4b6082cd000a3ef4020896f20de0fac6ca40d9803643240008f990a12436400182f28197006c0298245019663bc7cc40cb8036036479a80030002432422b81410df2640458c9057041e08c406581ca81b3000400d90c900a61a9c39683852e763e647f08fdb0a1203641cc8395177a058c5c340d98036033c7b8803f2192014c1c28f9902820004ab5825308ae00cc84680d904ea415c17484fd2035027628787fe80a7014c03280690006159c03b4053813a11b400196c30002014c0e7900308b2027423681c900063dfc2b3850b02b6053c7f580051f42088c2ab41cf813a0486001869e80a7000c0ea81210cae006c000840b039e25ec06d809d08da0724001871f0e561a9c39687250c221a5438b94ad0ace056c0a780530fa20be4bc78a051fc21d4417e972080a7006c0e781c90242014c00d80010816195c4bd80db0d3a3f8425795391ab504860e7809d0392124c23681210006) (ReplayFast.packedGroup 6 0x24d451094b51b1e257422e859d09b6361a0e4c44720b10266054828100320f6c1e883e303921db482585e90f620a9c3db979718ea1314b8784db092216a454380990409072600c83df07b60f8c15682ab129e318a054c0a92f8a02a400c83df07b60f4c1f181c909a662aca0990a31b76326c5f38da71b1e2c2c2ec91830f12100a0e4c0a900320f7c1ed83e30392134e37584499c52122c3be84d901c2118422441c981520a0403383d32146134c29998ab07c60f7c1ed81c90d2a0a9c619839f1391134e054828100ce0f4c1f183b909a614cec55855c89a725142c882a70fe230cc9c18d090d762892054c5e321460a043db806700320f7c1ed83d307a20f8c14b83b9054e0ab415580a915e6070463c911b09a614cc60a8c030bee30ba299c23d073e14cc31f95ff144a227c2d08861143a366a31fcc85016a33f2299c39f047a45543018a2516a1134e6188b0b1b72341428e956681530a9c2f190a30bc20a0403383df07b60f4c1f182970772134c64d8be71862363c58586df073e55ec8aa917d10ce1e249cf9187126a524405444d387a60a042f184d30fe2364a269c28107a6134c3f88c9c89a70f4c1ed80670502178c85182a707c6178414b83b9048202d4a618867273e54cc3f88c331a120e7c49a81c901524552201c4b5016a10bc85191a115224672140c35107a62dfa033c3d307a2019c5b541c195e61db4140406780ce1db400c83df07b60a9c15682ab15e60704140c36529e607943cd8155160d0706153801900ce2bcc88d83d107c60f4c1ed83df03822e449f182ab055a0a0403383df0eda1e741e880f48503004c4a794910502321c68c8d15182e344c0fa86d904760364a8186fa85030a0420183a11952383c6fd81f5039a047c915440385621da43058c05189230fc61e8a310f4e13a4b09888285033ebc20181cd180a0a0461f4403951a37dc08f923483831db4be282ab055a1b8c009866b256e01346e689152336118c4a79491004e11cc22285e302f201a62d4871480cf0f7c1ed83d307a20f8c1dc806700d22e440e0835f8df2607a0e0c7750dc6504c02682a70f620a5c0f6919b287a070408a8403173a62ac1af84d30a6603d41c3435f994e311c6f4835f1a3a02d41d08f588807008ca0985b50eea1b8c02682a70f6204c420185e30902134c6238df91a3a38046ee87410e49134e3db84d288071edc20184d38fe2346428e834d1ad5100e6538c471bf237a468e823b0dbe02d41588c0e807b1dd437187b1303e1954201866d088a00f430f40698c160a9c03383df07b60f441f18297077201a45ce98ab09a61fc41afcca7188e37a41af8e0089a7328c6218de51bfa0d7e11d86bb136101a63b48b930fe2328c62180691be90b765d787bf13910456113868280d308ec0fa86d9023e1bec434901d28a20c6c3c3863e80cf0d441e88b94809b428c06980b709a6007cb2d401987a226441ef83db07a60f8c1dc801913161b9c14b804d00d2019c51182a3141d01a658282a3158d019e12082b70ed207d436c86fb10d2219c80e939f063a42e4025804700cd013615b86e70096011c009804d1612289c3b481f50db2090437d886910ce40749cf831d2172019eb2b818f229d013613c839d0eda1e0415b8047048201343b489fd03ea1b6437d886910ce4074a28939f063a18fc85c81390cae088c1ab879b111e0d944108115306e05ec4db404d8dce26e200cc6e7008e01241ef83db07a60f8c14b83b900320adc0338a75009a09044d48f2f113e2724a1694c31566178c56d8eab15d1013615b86e7009a011c0248a1f142e3aac50989d113be28449268a0a80cf019c034801327b219ec16e835f0f0e19621afcaf906be2c1232cc047009235aa1afc9a90cb2288a16ec04b00924ce492a830b2629006637380470092019c03483db07a60f8c14b8a6d003229d400993d914e219ec5348659257646340c1925480330f4c14b8a0300920f8c1ed804713921f7437383df07a20ee416e82a70f6e006451783651f490b7616e8a710fe2299216ec6e713522c143f88ae88033006414b82cd2f6600dc16e835f13f22a641cd8a7486bf012c024873913c2295c1af8a8e8e7309041ce9533113e218439c8a1d14d226a457a473993ba26a44f942dd809601244e98a091406286c1cd82dc8aa7245c2a946e98e721ba41d0839d18811ce67018c690736355a396c3a72fc51bee1f883f707723da2357d0fb21e605fc88746538e6e4dfca9286772be10bce3b884fc8037006c17940bf826203e43964097a866025c05f41c7847a071a327c3c1079a2e5a2dccb870b722f0201dc6e1076a4f6401d464bb15a18d2218ccb717ad0dee48d9551100e063c14a4351886263cc36086e32efe51cc00987af06f61abc3ba9413297a0ee431a82410ca61d3c01d83510d4e195c4af97670e520ab41ed846102421f3c4a6839686a3192c5f7403bb1e61b043d783b511ca0a9c1a8864f0075192e5b28b310c960e6c54e86b7039a227c32b8861275e257a329c0132efe10c41bd86af297a0ee43ba98f30d821b8caa0904f0ca60f6c37d86570d4e2d945988a9d17dd1a9e3538b7905462f02353c5b905462d4454e8b1e8b732d6454e8b2486f710c4c7986c10dc65dfca39801301ea2e4c5b58b531722550482782b1069a1dd4a5e8b210732194c1ed8b8f06f6))) (q (ReplayFast.packedGroup 6 0x39c472e94bb01b105e666b8ccd19ca1dac06c84e915e623845268cea82370904c0d892e815301a405441039a76324c1a28d4e81530f7c1f1804d02360294029803d0eda42ac009809900ce1ec414b83b900da26145db8b6704f20b5cb8c4069809a046c01e876d00320f7c1ed83d307c61ec41b294f3039201a432382af0fbe040c2c0857e80d300f4a7983db07be013400c97c50fbe17842c2810280a700f4026805300d215f4be24069807a05e4a79804d00a601a41f183d30032046c1ef83db0c8e02a43ef810282f3014c02683d107a6019c01e81ef0b221db48558099052e0ee40f582792e321a12054c2af0e4e163a034c6a10af64c02029c3e307a6006401e804d0eda42ac08d809900ce0f6c14b83b93136014c0548b030b0a16042bf8179038216842d18d251c3601a465741c1977e16946948e1d00d232ca0bcc3e307a600f408d820504ea0ba2054c3e307a60f6c01e804d0236014c3ef989b07a200641ef80a918fe09d48c481eb02074f1cbb0876d0f620d943cd84710abe055417a826f038102a61f183db007a01341e8876d07be1efc054810329e61e743d088170e962efcbbb96b32e821412081c3e307a20f4c1ed803d009a046c00c876d2156626c02987df278e1ec4bbb8bdb04ca2bcc69c40a98b1a1be44924053b1364c04350858b205e0b72026c03d0026019c04c82b700320f7c1ed83d307a20f8c14b83b9009a014c13c82412a52227c44e88a1285a2014a6180a902c62efc4fd984f0ed216d4a0990b51cd902a63b68bbf1ce22e7485a8ebf0b6a27ba029c3b907c60f441e983db07be00640338099007a013466c806707720f8c1e883d307b60f7c00c8099007a01340098ed907720f8c1e883d307b60f7c00c8067013200f402680530152152408185e92f89040e85a8bbf1d5e16d439f909b294a2bcc3048ed481530ba401e4053852e2e7402994f31cc2354c034c39d2e31014e14b85590ab6398415098b32e31013600982b7052e0a9c15682ab2f8a2bcc0e085b5009a014c1209529113e50b4a6180690b2e2a1c2c984db1ca501a615b95291142201444f942d10c209040b194a72a361a1ca2781ed03ea3ddc6a28e9f1d4a31741ce8a1c80a7058c15b8a6700a63004a838c1080a708f47a78ab909d63332026c2a7055a0aac0e08af30026013466f8a67181632946a5404d80260a9c15682ab03821ba457997c50dc61db43d6829713523cbcb8c889d00a62e7463a850301523ddc026919b02f211cc03440a99aaa3a4475887031db9014e2f48e63129e245201ec351007a0ee41e883d300ce02640548053020633ec6794103852e2e7408182b7048254a444f942d298639fc1518e5282070adc66f8e670482530c433939f302e42e2029c351015200f404c806707a60f4463d876b023e5624029859108fa153c2e1851f04c623841518cfb28d64e7c7c68e9280a70d44054803d07a60f4463d95890132047c3b580530dd6019c15b83e3077211f42ae854f0b86251428f87dd098e23a444594bf063207b432a86f903f2299c518810283f32f64131405387c60f441e980a908fa428c3d885e902e60abc098812f2922008c00e807b128a1be437182a700a6094424840a986a2019c04c803d015217842f1847d07a60f4414b83b918f607e473f8cf31d5202d436f80d92a0655ea054c11b015109d6a4896f10c8d07e61518bc682375e8c71490a281530f6c8258713209e62aca09803d00ce026415b801907be0f8c054835f0236157434a411b99e639fc78384c11d9d02a61ed904b0e26413c1e998ab007a52448178e2917a609e45fd8be92c7a2eda037c6eb1c52160cbd2403d85020f4c01e806f31361c9c097902f00f601cc2c4858d275a2972037c067013202a401e8591023601bc6a5411b87a20f4c0f581f90b22046c0338099056e0ee43a082eb0d02220c34782a7166107e61538c1c83d70a9c13a403d85020264033801907be0f6c1e983d107c60ee40f5941327c6134cc55803c83d702a4140809900ce0f7c1ed83d107c61ec41dc87df0bc2178c85185b5052e0a9c15682ab088e057c2be8585080635ac8c48449069a2f9c301881703f22f6c0f589cc88931124b8c8c910fe23232224c9831a69100e3db839d073e100c2268345183d111e3db80a5088e0e741cf851d0fe2309a223c449023e111cb8c8cd50fe23342224d7892419111e698834d1cb502a637183e307b60f7c00c828106be0f4c08a809900ce0f441dc9047007b0adc13c8241007a531479782a70f6e02a467f403d852e227c44e942d203a530c5d68a31054e00f45d9435f8dd6178c224428180ce0a041af839f054e2ca21afc2810132019c14b83b906be2e7422387f11cc25c6466c444799ba5c64732435f850202640338297054e126444e901d09b226a41af87f107a21704223435f9d663b8ca5f81ed06bd136666e87f119b11266a628498898b1dac4e1428185021edc1e8886f0502019c0b184478dc60f7c1ed83d307c61ec45f3844715ce49d494091410f861e240c1928d2516140c9064447af46139c94086f51add100e1ce839f18010a0603383b90b7a165c7a782a701531fc4598409980ce0f4c1dc82810152026420182a7088e165c2de8f4f0fe230ca223c7f11b65100e04c80a90502019c1e9829707720a9c6d88be7193630c40b18735073e) (q (ReplayFast.packedGroup 6 0x2f2402481670022004c5ff8c130d660592008c16702022e5c5b482b3179201243048bfd036a2cd400888e50b22072a008cb9716d200445ff41cb8076136c5fc8d01177100463598010836b0e6c2b484db177211e4c28857482cf15a4221804882cb136c5008bb8820304042b48bff0d662f2402486191646136c5dc8a0107321e94bf089c5054e079c86681b4820315a415a40118b360042024cbc902022e5c5d48599082211dc275804916d21d14124816511f623e44028aa711ae256c835851105b64fac0b38bfe82cb2ea40b2892682cf0ebc367980a82cb15a4591410197520594460810102ce187430d84771792166424e400b80165b320b3c165120a10745d44165975223d48f08bc8809304045b487450c121eac37d8bc909d601245568aa9189e378435b81cd05660e6c11e847f0612287412f82610442059c0e580a3020a2064170895310ae21f443c8165154e4f0442286232bfe10343fe8813062a0a0c0fe430987360acc0e686b709d6195c3a2885f10c222d443d86cb12b2188c17082df0eae142c1a3878329c2392c87e8e4c82cf08f41cd82b3039a1adc2758745101e20640b3859504c2217c42e887b0d964f0416f95ff0f060c2452f41fd8c7207f22cac1cb0145059e11e839b0566073435b874512a62c5c0b380a288ff13ac32e845b08b2196c72586951c8e166c3378e4c83970e6c042847f0ae901265b48bc90e8a012435a81cd0b2a072c74e88628b2b073435a889b03963be2024c59518c2012463946fb8c3215a415a82ca8aef173c2bb46e984062e5a080cbc902022ea2366d44b29c104065b4874508ee1664080457589d608f4159895306fe227c4508aa7100a4e6c2858574887f004c5e242b5875210fc36687cf0b2210fca3982b50887136c57f42b58406004c23e84430406004c23e82b50fde2f7215ac2030c6a004c23e87ef0dd20ad4aaa815f079a130a374c01331e62d941d493d917de080c31a955f09d6080c3d4801312ca258c6cb8b7d28d63824aaa401b8baa006a343d7c50d0e178c70586fb1c051a1e6f586e30c6a1ba46ef8e0b0df6380c82384cd1bf608e46f986df2f8a16d43b689370772152c27486870cae19acb018b908d0f02d4371830d052e530c4de88690d0e2e42374c7032f8a147c2f086e88e07147c7078dfb1bd6382c9f98df28df71eac28f8e0f2efe35fc37d8deb173a136c6fd8ddf09e224cc47c94bb190227b468f854929e51bee31a988d1be516562ca8599177d1ba66f58e031c16383c4ca8df28cdb195c33586a917211566336800d0ab25954045434396ba2d5cc078b5284d309a41a1407bad8201b408c81170a8601ec9b446e78e26499234ecac108f91a163428b588d2b1d0c94d850c8ae7546c2b984771731012650385f9009109fea05988504fd1a3e3bf85568d0f52ec4a1468592822e1a341cdcd0ede19ac1b28c770f3614a4bb093c706da2bea340cbb909b62ea20d3c351175105e629b8a1480cf069c49e8361079e019c0bc83f5044e19cc63f417981be052c0818c9508da05e2033c93d06c20f3c1f786f9044e019a33dc2ad0a6519ce0a7856080cf32541b0846d06b60fc200ac01500cd077600a81dc8cdb00543394659802a1f42323c0150f950a4600a82908c7f005434e41f3802a07ca317c01510e117de00a894e8b5300544c74593802a35722c2c0151625021e00a80868b0700545884487802a121a2c0c0150c5d15fe00a8822800b005400244d7802a135a2b0c0150ac115ee00a97468af300544164311802a0c422b2c0150ac914ce00a8b0680ef005403b4531802a2bda28fc01515e5136600a8aea89a7005456b4499802a2b42224c0151255111e00a8ac28807005455543d3802a2a7a1b1c01529290d7e00a8a9486b70054545434d802a2a0a19fc01515010b4600a8a7e85270054a0a4029802a00a203fc01500fd022e00a833e80cb0e541f081d880c701b417c404b8fde2e82024c6b505a1011e2d1875e802f08ec4bb4015802a271c1a889cf002615e44e04015802a31ac4e740158dce26e40328063002e005402380492efe262c31a86d903ea022c1e8899102de090415b89ad03620abc025899f13a217944d295a31331012e0258049023e303c149920681173fa404543458cce607a178c5970e0d0bae3a3982285d320ac1c342dd982a0e7c68542d189d611dc9f842a1856e1d94c56428182c613c415b83bd098a1eec515427589de4a8a132c0d131dd063e9419245031e45fa00dc74709d61d94158801a83930724298949084c7154c1ad41dd8ee2077451c855b162109761d282bb15c9094616894eb085a01b20fcc0f7288d07be0a594e902520afc17c412d88de01cc4a68632823703bc09697b10235041e12e810683d71b94b3a41e9ae3a00349e341c185ae5d242e54179801a1f3208dc52705e1040e23784a6815312acb9d4099898e1a5a034d6bf03d23504000c6c50001019e1b181251a59014e65287c0809b1db400c8936807b2dfc5ff8bd3176e29445fb4019807a5f140348053007a1db402690ab0026026403383d10f620a5c1dc85e10032154c399874b01520a9c3e2971904f1006601e83df003231fa054ce531ce2397473b86091475006602685e10b6a01a4029803d0eda42ac009809900ce1eb400c8297077202a40af810302f224bc08d889d1ca6) (ReplayFast.packedGroup 6 0xc04012860d0c16144c2979081008a046c83d8451086a22dc3ff80c12f39046e293814f1e1e11a408d909107f25ed208dc02f029e014408888bb0182225403f82e3044a4022088c52f21020114012805108aa5d4a02dc14f066a41dc02d817f2a923f4a02dc52d031a423a02ccf0f042a088c10d902721224024199833905d10146306860b0a2614bc84084550869013e028804f20c23c3c10a805880a33f941808f0f0c1e182c028885303f60166813833900d9014602782cd20c20c040128dae809f3c3c196806c804b183c3058059004a3fb409e8143026e3e248308fad009e0c041948fe5204e56740a3404f804a3fb409b8fad027a3e240a19061028a42140998f0f02350096088802503f23eb409a96651f110096088802520c204fc09c8f8929d23eb2012cfd300a2013c307860d004a3e240a080e7210a016c121891d019f0a843fc405b826a3eb40a0908502223c3c1b281c8804b044402d8f0f0c1a182c11f88b9004a3eb44988fe50a260d941728435091e4202012c051009e016c02c81330c1e1834304813b01da42141468147109221443fc88a7011202147ac8f2901a2033c249841520f611a4423802500fd0a3611f891f0487044402d80590c161824ba18661212108fe02c884b2cfa051e3078609047d044602c860f0c1618241808111210a050409d81471f123eb48308329204e07ec42a884b1fca08fe16682ed048504461808051009e0164307860d0c1608fc7d6813502723e24830828d204e07ec42a884b02223f4c07682e18ff60a860448085052b3d6413cd5e11e51044630786090222248413c428d847e3eb409c9061026a3e24787832b00d909e6166824383a6402211fc30100a2013c02c860f0c1a182c11f8f590486038c07b80ef1fa63e24044813f0ff6418442a832903f6409a121c30100b601640998f0f0c1e183430596352b6a410c28985272102155c21a88bb10b207ec121423f80b601640998f0f0c1a182c068974b2c6a56d482185130a4e42042ab84351176216411f8243a04e0ca48308fe5027e3e2211fc60f0c1607ec18080b7003a41620f0c5d10b1a1a8424597dd0bdd05a600994ff0b120d245439372812b18d404a8beb2efe2ddc0b48b8d056e0784120823f17ca504c3ba94bd0b6a00646368be30e7a090c5e5876b133a2f5c8558bb10dbe02d4607831508f9090e0f0823f17ca02545f594bd003231b45f186b30c1205a45c686e3173a411c2188bb0847f05a45c6809517d65dfc5bb86e3174208fc5e58b9d208e2ec41738bd6847f0adc1de86e3023e16dcaa8870119fd05a604a8beb11ba11f204ac7d300372e845f594c917ce006c0b48bcb012a2c8c2ee823e812b2fac5c683c517420784121827902be0b848158bb10db602545f2848912ce258ca16939f0c6a0904a9980b516be0a542879676812b1b8433580950aa22caa13ccbbf03c209e4370866b0aa22cac04a98a30b225914bb440958ee21b842c08be31b9a1a0c294809516bd09e60f08be50912258c9cf8635054254cc5bb850f16bd090e5f58b8d078a17040b98bd717d62e840f08bbf2f1e16b4c279299100a17b44b489ff09122f920b4cbeb00361d8c2ed8513171a0f140f08bbf0e7e13a40b48b7706c25eec5f1860904862f9436a84890c7a10bc9e78bb116be136c39b8653173e195c1cc8ea684872e345d0866b0e6e18d45af8aa118e105a65df84e903c21cfc2ed851306020adca7d8be508e61b8433597690aa228b4595401b97d6019c5bb87650796006c5df82430c6a1b7418a955f12ce2594a58901d02d22f2c08f84e912020c6c2a48347122a1e84a808be482d3006c5d0830902d1090e5d085db0bba2f2c11fc3091761006e5f5806716462f5c5bb8ba103c22efcbc785ad0e7e13ac00d8b5f06d609744aa903d2d8218d47bb831517ca4c3491c830329f505a60338b7717d607845d894f50bba258ca35816917ae3e6c5df41698ee213cc24d8bbf00ce2ddc5af82b103c21d042b494f512ca40741e5876506ea1e9c4d389ab0c6a0c5413c89e9063a1a3411f824301da24e4418816884f353d44b4883912ca40744b3942d0bba0f2c3b280b52eea06ac09b831513d20a34038823b04f10c560f681f51eee2f92184d3a509b616ca170c15f2746170213cc7970e390026260811f0bb210bc00442738ee20034b9784f32c5a12dc2a141fd976e54ec5fb41e197422fa20dac5072b7d01be5f9801117c1000e0fe86e3020206d42a8977f16fa1dac0f0827304f21dd4a5e866707722fbc31a860914c6090408f80030b2222c45ee977703da195403797d884f35dfc5be8bf50c6a22642db41e18e821cf45b281e117dd09cebbf8b7d12a24f047978278836b06d40fec7f108f906d6bbf86e316622f9c5be823d0ed606d42e183bd295e047c44e88b1297607b40fe8bf50eea19541a2842717de14842ff8a6283fb5dfc5be81f504f106d64a893c1298904060da8bcb02022f420dac1b517aa07f45e98fe900320b841cc82730fce5e6ca7942e1971206d45ea8635048207f45e9851f179a1acc39e8fe907722f2cbbf8b73056e31bc2d08bba83fb06d41a88bd4836b06d453c41cb848218d20dac01317a21fbc5e54167878a1c5a0b2c3c108f2174c0b18cb70e161bfc382870d301104063f787f117aa0d445e940499d021fc474140118202))))) (q (q (q (ReplayFast.packedGroup 6 0x33a01ac10d1fda013c01a8043210900d601f804f29d23e2401a907b004a115c284805b115e229c47688290aaa5c4c28980d2807f013ca748f89006a41ec305803f210a115c2fd850900b6423c45688a7116e20a4b8997cf1fa6038c817896d0a260cc4840403f809e140c01f4035806a3fb4233947b158900d601a9085009e010eb7885031fa60604847403f8bfa423a01ac035208a119c02b804300a201640a69061043e3fb40668025007e3d640429081008a027428a9797211d021601f8f5900ae3fb41fe95a92b82423c04981811fa500fe01a904508ce015c021805100b20534830821f1fda013c0668025007e02b40988513013a42041fe95a901090276306860b08a6027202ccfed009e01fc86f80d51fa605f47ac4051805e00b47c48f290292036c03f4043841e01e403a80571fda119c01a9045009e183c30690df025204bca748fd3003a038c07c8f8900a200bc830857f14e64244813845b008602dc21e8f5901121fe202bc467006a411402780250c1e18340a58ac503f2037c1078fd32ad2511ca74801d01c603e47c4802f00a241842bf8a732122409c22d8043016e3d640638089125901467c4801d041e182c3048051212208c40819009204e0b649fc828500ab02dc7ac40519f1200742898fd308ce3c3c306860b08b6031448e891f116e208442584352b02039c840908b201213b4254862c806b013c233803520c201547f6814b158a100c107822d212240240289085018a247c42580e729d23e22028c0510f99015601a9061009e01544988f8900ae42143398975041e08b47e980592011034e8178fd280af181404a4055806a41842338051210a181402a405181c2053c339840313ae083c1169091204e01448044035846600d202ac51300aa034c22d90910806048c02b40d3804a03a202bc04f1e1e114c840896d07fa132484786250316139c7ac40558a92119c0778513004a23cc47588ef109e22fc45b883f018a424402a8057035d01567c481ad0c1a182c069843500aa032484080e71e520ff44c0900881df144c07080250292164c201807f13ae4184848820f045a409c8048051210a1e2c22d829d0189034e8428fed004a03a4477883f143102b67f680f702fa3f4a02cc56b01cd0146018860b0c12014408881b31175013e02c9027023605341929077027641ec027820f042e084c848904506c6037406980ad1fd900d623380e10069013e08d804f045e04ec83d832520ee119c56280351fda0354056c1891eb1013e180860f0c16016481381fb10aa212c09d907b0236053402790850c1240240e8825301de116c8488403046e411405682591e5103be180860f0c16016481381fb0c12046c077885b124621647c4802f027641ec0a68043009e4214012880d018215fc84887850cc503be08d8059204e0c04307860b0c1203bc7f295d3059a4024108959e827704ecb608f888277013c842845702360c9483b8059204e0c04012860f0c16142402d88b3114e216441481fb03fe084c14590451eb2034c9d495ab1fa5046e02c9027009e4214180860f0c16418410a81fb10aa22bcb608f89023641ec09bc45700b5046e180906100b2409c10a860f0c1607ec42a804f210a216c49180c521225b047c483c91096039c804846b0c565e9c013842081cf183c30482d903a5031630586090f16088c22d866280b30ca4830804f210a0c04012860b0c120164848878b0446116c3318923112e0d5202dc60d0c12142420b40598652418419c833306023c3c307860900b2046c19c83331e1e1c640738137018a411402c822b06524184027908508a60114012846f158a3fb4066805b20f65e4420095af092612ac80496911e51039e062904500b208ac1949061009e421418080250c1a182c2898535210201142298435117622dc44a93ff059a3f947c4843d1fda11bc56240c581ce0164194906106720ccc1808f0f0c1e1824062811b870e155c4158fe520123e2416c81d31096223c17140c586720ccc787871901f6031408d8137a102119420240c5845611bc5628fed0192031414a411b809e4214229804500b20ca483080251e1e183c304805b20f60ffc22090091fca00c47c4880b05b2276202dc04f210a114c0228301004a1834305860900665b9402f8893117a229c21a84170a9a14241a98f89059a3f9202cc32920c20ccc78780590436087c07d9009208a06e432280e700b6291c0a4840281cf0494201405b84de1124203404f9e1e053c027805b01ce409c194906107920164111821b043e1c6407d852721224024822847105fe06e41ff85630c4e243c81d40e780b63c3c10a8211042e039c830900921221dfc293852f064213e423882d281cf085410b90612e7a424202dc11b1fda016c7ac970f010b062c847405b826e0c04307860b00b6409c0fd88550086013c7c4802f0c1a5c147e980e70ff6021413c41378602183c305805b204e07ec42d88bd0c1a04da08dc3010c1e182c02d902703f6216c45e860d023604de289852d0a5e423c8408439096a12e48b58f5882370c04307860b00b6409c0fd88550086013c7c4802f0c1a10a47e980e705c1016e180832906660ce4830805b1fda046c78781370e3214f209bc0251e1e182c304855d0f9a1e041fc844f06aa42444cb88928237016c7f6832920c20ccc0278f89005e) (q (ReplayFast.packedGroup 6 0x4422044c2d716ca1e1c3c48089061649642bc925e80af0c0401c965d0f6a1a6c3518249071a50f430997b300a2063c02b8b6480b301541f183e90602009401c965d07d609ec040805b07220e3ca1d9773287a5ecc53d805116ca015c884924525be041c983405794f61e1c044830b0132497a02ac0dd07d65e7463f403983f20152016c45f03ca015a012c08106020374012979d00b20d9400983e927b20fac1f182a708be01445b2827127b2195c5b286a716a5009631a808106020fa41f583e3004a4cbc01694bd27c64c1c0fa82a72c463fa449b95690e46491417c811f0a3a3b2c3f88ecc805b02041f583e3004a0fa49978635060200e49f1930703ea0a9c5c8802d010a147458687ed15c635a2016cb91005a15c41cf826b1e0d00e604083eb07c600941f4932f06020374155805d013a55a4049924517ce047c01c8ec0813b0aac15383e907d61dec3e28365022a0bd40f287290c561a2a049c3012ad25344344405d922a37340ac8afa804b18d4040830107d20fac1f18297004a017404982b72a9e227c44e942d203a02b404e81ed207a4f8ca2780510dba3584a508c891aa2156448a409d81ba0272056c30101ba52f49f1809d81d629ea049c301012652f49f1946d1721024e18080dd013a0144116903d0125027668c8d1f0fda3482049c30114f64c440a5956903ea01fc8118b90804b18d4040805b06020fa41f583e3004a027408a81ef05f20bd44d78723012648dc0fa8b91054e1ca43338b26813b0b5c68c8d1f0fe21fb468e8fe91a41009606e80eb0c6a0094120808106020f8c14b809d03da4f8ca5e82a70a3a2c343b285c920e5027631a802500b60b5c09f808107d20fac1f180ad061602245b285cb104e22541ab863b04464b4498f83e907d60a9c04e40ad85ae037491b809924be1e1c5b280a9af3a1e8204cc21505ae04fc2bc92590f122d941ab888f1042212c27a920f2ca644bc04c922f2da23634129977321d9026604c809d8ce2117a04cc25304da43b406195b6804b0adc040805b06020fa41f583e3022a07bc17a8085012648dc10a80250df2497a012c2d7027e06b43c38357111e224c41084f52172483c4509653107244bc04c925902b200941fd844f0bae43b204ccbe70bf20692049c2d7027e039418580890df24c7c1118357111e2084b6940898f0e1e2498f8579263102161f483eb131215e4647405d87d20c041f583e303de017453d405f83b21c6c39185790f35016e02d814b2181016e18083eb07c6016c02f8081878e18d202fd43d044e0fa41f583e323b646b47c7813900ba40f402891c90436017c1ab8b65112622a404091f50f4202542ff85f923ee47e4096840281030d6c2bc8469089e47ec1ae866480bf1e1c3c491fb0af247d202ec3e907d6045202dc31300b6474c18591ac80b70c1c18291a880b30fa4827405780a22d9202ac3910592511a028c2d51111013e38981a0806307940898023322600c2022c76b1161010e094812f09ee03e429d40418ee200343ce403f801a53da01ac4cb22d500ce0df864880630afc17b402f8376099c9aa402d99ea2f9a012c22d06b5002e019907b008a3e2402b9085005e00fc7f680312116141c0058f29015201447e9400b80ae42140228f890062422c283803f1fda037c01780351f5a03940168041004a183c306860b036a002c40f8081010622dc7ac95c1009e02e2018c03320f6119c2549707006641ec233803f1fda12a406f84e5096a015c842802f006a3eb40228f8901ca00b4020860f0c1a182c0189081087222e43fd804300a900c62638031211d015e01f979b1fd900c601a8fad099606747ac402f8a2600cc83d80351f5a145c28c908f01324202016c03320f600bc7c48031201200b47948057210a036c255860b136a119c01a8fad2f16077c29c84252b16420414988e3212214648308abb0f162b5202bc0db08ce05540ef807e80a300d47d68041004a183c076802f0c1a002c0448f590212207c45b80810c16064c84798af2eaa013e25a84392101010e019907b0102020c2588f28806700cc0219085026e3e24022c04f02a20112027d5e9008b00fc7f640438066183430480431f1211b401f8fed02b2011420a84170926142c2b3908b2c7216ca022c46d007e3fb40ac80df00fe083c0218f8908b2114402790912102215431793f710964184073900880870554787806d08da157c3b88566807f00d47d6817b0306061c7e98f592612423a019c033006a3eb445988ad10b200fc7f68045089e017422b845908a24214848908100ae3e2402880d50085015e01a8fad0082183c30680e50ff2060c04095c11eb1014601a8fad0c1e182c0aa8565094e4184c509026808b00fc7f688a7006600d47d68041004a05ec0c181851fa63d6483b97a3208a033402f821f0426088410c9061204e424480481b906464f92021c1831eb100fe0198043008a42142848f8902a256cc01f8fd2808b05644598859009e22b445b88bf006a3eb4305860901be11b403f85670f9a083c3c085130cc628dc84890810c5e129c022404f806a3eb4305845708b2114484290912102056406f81030c5e01169fb902720c219d48044043914e20a401a8fad008656fc7c44043915a00cc01a8fad0082183c30695d901c603c43fc82a11fa500fe45680351f5a0104307860d01da) (ReplayFast.packedGroup 6 0x32e4a468e30806300c464b87511b0900c60188cb519621cf42624031823e09040478af1008a3284717402f9ab6016c06d8310803f10b43b6904b09a2005437186c309c60c3433b808b07ee007c242805505de5dfc7b2978509b62374c5595d114ee147c266802f0cf2160c09986570b6a3fa41dc80130f0200c4bca94910f221e3c07f89850e920294691803304a60edc16682bd06ae00844498d392b5a2044280845104ea13bc12c90f88067121486b829f10e6224431d835704ea0b3422883b70a0212a41a6403187ee0e643b6801329d6306c1db825301ea08e4099802d113e52c4467942d0c6a040411489710dbe02d4a6184bf136a29ac21590d6805b0de4a5782b316a1007e00a86e30d86138c186867701160fdc1cc876d0cf2160c099977f1eca5e1432b842d2096134426d85b51fd20ee446e80130b5a17a4bc7855b0cb2010443f9191076e01ec129826902ba0bbc31a80f50a6e090453b801f113e23ec34289410685007e31a942d119e52c411486df016a530c25f8a6b233e114c86b4015809a0a9c0098015005a016400f83d7076e017200fc42d0066007c00a802d2ef6136c239803100261be425484a509c22494248844b049a093c4b984470b5902b638d893a80b300cc1b28031005a10b436180590de21be425484a50f36127c1cb872301760bea04cc7ad14c1023e1e385b681131ec430b405b86d6016a03bc3ab00ed021e25581ea810b1b8c2a840818eaa0ad202fc72f03e501761f7802507e1016e153824680af1b943ea4055811e151a019cabd006301541558033005a007c153805702aa10ec018957280af007c009809500ae103c5ea405780aa0a9c01682ab00ae007c00a80950c6a00cca48801300a2047c02d87a51e06494202dc0510ed6170caaf8965297601443f680d9178d015e0f286711311015601982ab0ce6016c372802500aa0f6c009805d00aa0f6c1568015005a007c21693a909ce1bd4665805680bb01ac524989c80b701541568bdb006501561ed8033004a0054016801f085a136c02a814f00ba136c0358ccb00b5017636186f1095d0156155805480b75dec24b85f50165016601982ab005a055402a403398fe00b61b883e5003e0aac00980250ac2160c2d98086803f005415582a7055a004c32c87710bee28e400f83e507be022c1b885850e36160c23384610c523f9404a82cb005a1f149d38390805b16cc28287ed178d007e15682ab0bee31fa00ac42d05560ab41b08773003e016c2fb87190e361e842998677002a24a4092823500661504267861e803f0d843b9805f003e0d0438d86f90d55007e3b982ad054e00b402f805d00ce00941558081003e081c370864d00b260540b9900f2e521bdc69b405986c21dcc15682a7005a0f6c02c805f00da0174155802500ce007c10386e101021934231842d0b5e249400987c52f76446c04a81010b8602140038acb15ba108c0ea8794810b004c2f5977b203216cc2c6401f803e06fc63380b7055e1bdc30a4081885a1bbc37a866b32520f0c0df8c670c2a0aba036c773085a046408b806d02a6008c251848c80bf0aac339805d804a0d8401683db18c50166bdd8773085a0d9432c8262805b1dccbdd888506c200941f88067054e004c1db402587c60fac06e82ab005a017c02e80250ee653b40a5867b0f4215646af402587c600b47f48013004a01465c08b770fda2dfa016c025005a0144bbf8b7716fe01263f88b7c805b012415582a700b20fa406e83eb07c64f64827820308fa5ad43f780eb005a1b9cc49405180920aac01283e907d60f8c04e80892aa60b040a5842927c20cf419f9023305d012623e805907d20124b5a82a727b2446c82783e32fbe009406e83eb010a1fbc04c80510102343204cd04f2fbe06c40ed814b0dcd021602c83e900925ad415393d9209e0f8cbef82ab01ba0fac0168437010303ac3734049804a0124673977f0fae326a024c2a700b20fa41f583e3052e021404080c5191215c405682b304760e6c1e0954f265e227ca5a942d12ba530c02480c301321fb41f6845d0b46136c7254099815a0f04644857107360accaa794b512d63c342e486dd017220542ef8ece809301243f78d7081030a9c01283e301010216153802507c60214040d77f2c460202049c093013102161f183e900b20a9c155802501ba0fac04e80c5191215c405683c1019a02142f5877f179e63bc02840cd8b9216f4bfa87f11dd903165f3851d31d20f0499780c38f0e1e249a98579269d02e66448571010a02b63f087ed09a902161e0839b26a101661f480dd07d60164c7783c880b300941f480dd07d60f8cc798059013a24dc39198ef05f102065b5808100062dfa02cc2ab054e0fa41f5808502a2016419f409d99ee36f4bb58dbe81271edc04983a1073a30aa04ccc351afe0e6c685409385ba33e2044d65d067502065b58b7f073e2c7a02dc5f72d9d016633d87a108d200c624f803080af24940f0816880ab100c2b087a0804b34bc01240398fda236a012c3e907c60094b2e8301284200941f483e307d6016c040827b00aa016402b83930072014411682a7280900e61f183e9060200e41f58a7b0112491498380dd16ca024cbce827081272d94072813507d20f8cb2e837507d615e499e939302162094413884d114a024c12983a281275eccbb992df1b1a))) (q (ReplayFast.packedGroup 6 0x19c432b800b1996004c00d88c7003e171c59185c30b9230a41848bd4803f004c007801f17fe251c5fb401f8b46007c3f68bf8803f1b64401891328a2241c400896529c24f545b48bf32fde0972007c433172d002e21680130eda3fa428f88dd20965dfc1dc85b5001e0f841ee802d0cae19ac00f8033001618d45c780f516d62c8460d80af16a60474031400b808e18d463c8055073e002c0268095014a168c03d802f1a961cf45f6407b96de42ac5ba4055963e00bc59740478c6a01165bf802f17ed00ce00f8493001e00b47f483dd07c2005436294ab011209f406f86d32f3a306a016c6e3002a0c340164031816a50fa00fc01f001e3fa41f088dd01ea5e6c60d401f801e3fa43b683b90dc6147c00a80130c6a007c01886c3061a3d9432b80df2f3a53ac0d18033005f0adc120802e80672fb45fb817516c500c600f82b70c6a09047f483b9005a195c3358ba3005f1b640fa880306f6641200fc01f0c6900b60078fe907c21e84236971b173a1f3200fc00f1fd21db41dc977f0a3e004c06f979d29d6068c5bc8b7f18962d42007d77f0a3e004c00f800f315600c40168b9b005e32e464b8cb519661cf43048a3b173100be019801f2efe237400798ab005a2e6c0228031002a004c02383990fce0fdc017809318320adc2608e44808f00cc05a8031003e003cc55802d173601143b6904b0b6a3fa41dc851f0026011cbbf802d003e2db2023cf2f011e047c45094b51c8a38dc71e883912ba298c30181a88067007cbbf800f315600b45cd804500621db482585e3195a360c02a808f1c3d00b602280312efe003cc55876d2096178c0198055005a395c65e8e6d011e363a016c03300aa0114018977f001e62ac3b6904b0bc63fa41dc86e3002a011c03d8d5b0d4a195c31a8241005a227ca588228808f00cc02280310eda412c00785e32efe147c00980b90166330c65f8047193102e673a8d91008e39f2059c0310066015400798ab0eda412c2f1851f002602cc0478e5d008e3962059c0330eda412c00785e32efe2dba03dcc0718a230b40478c5680ab00c43b6904b001e178c46e801500260e643f383f7005e11341ce839b18b100ce0198094808b5dfc00798ab0eda412c2f1801f0dc619acc248f7708c2111427280270f8d00ce01880330d6a18240528634806700c4bbf800f31563fa41dc86e30a3e0054009803300aa011435c8b2d0d8a356c7b2865700f6168c7a980a519a61aa467440a588ea1eb412094a90dbe3d2203dcdb91d72338c0478eee808b00cc01887ad2efe003cc558fe90772147c11e86bd00f636e475c8ce3276e047c0228ca11ddd01ee01880130a3e5dfc01980551fd20ee42d18f530c6a016623a94a90dbe23fc46540559b8a3bc467593fb1e5d00ce018851f002a004c1cc87e707ee00bc596839f0736358a018d77f11ba003cc55876d2096178c00f85b51fd20ee4371851f002a004c31a868700aa00c435c8d7b1c0a37dc6f385a3023e52a405a866d119a232c4698d5b0dfa230c400883b2f2e29f459693bd0f8206ac097825b14a500c602a88dd00260054018803280ab237431a977f001e62ac3b6904b0bc6007c7f483b9002a35cc6ec8dd51736015433580b31722246448d81f5085e234440397b680ab35cc5cd876b023e18d46ea80b50dbe37642da86e31ab630e411d89bd318e20da019c8dd00261a1c00798ab0eda412c2f180330cae19ac7538b91177e378c3548dec8067237400986872efe003cc55876d2096178c00f86e30a3e3fa400a8d5b2f2e61b453e812f2dbe1e84a75834707b200cc5df8993187a015468940338b4a10448c4857d0a01003e00f86e311ba147c3b680150026003c343803300b201ec6eb8dff177a3a9c32b8d5b0f360d94292407b80662374009800f0d0e1db482585b52efe01ec6a68d7500662374009800f0d0e1db482585b500f6353400a805907ee18d4052873d27d62564a5880b30f42003439540b38cae19acb15407b803e003c03d40af8cae19ac4848b91120a240c401407b91ba2e0a02cc03311ba004c0078687003e5dfc28f8fe9068e0dac1ec802f00b201ec68789a11872376c6ec8597075901ee3b6904b0b6a167405293eb00f6254438788f5229902963b6904b0b6a353428f8dee80f71db482585b51a9a167468983ad187901666eb80af1bfe345c6fe8c4100ab168c1d6400f91ba0054009800f00630e643f380308067237400a83990fce004c018c3f70f8a00be1b886e3002a00ba007c00f003e004c543400f803e5dfc3b6904b0a3e004c018800f006638c466f8eb51dbe36d479785e5113e399c76c8bbd118a51da019c00f003e1db482585b502c600ccaa188a1100a15ca019c76d209616d47f483b92efe004c64f82b7131a3332007c01f0eda412c2da8fe907725dfc0078163009a4f743a6949f192d003e5de801f0a3e1c7c018876d20961cfc3e0895912a223149e0800f199e336c2f28cbb309632c2007c01f0a3e1c7c0188fe907725dfc00a800f1e5e340c6d2803f0fcd00c600f876d209616d47f483b92efe147c0098031006601345de984116e9013635c847729c900ce3b6904b0b6a3fa41dc977f002600ccac4888d0c82090415b8c9e80675dfc0098cdf1b6a047c3b6904b0b6a3fa41dc801304823cbc0478045113a07b437e8f77098a3b92018c0311b16) (q (ReplayFast.packedGroup 6 0x1d616897512b4901b6928923f21de09dc0bb903d24710166193924704a60b3402c807680cf0d2c168406385a2009403197a300d5018e01282d102d60e2cbd18baf01363efc248406185a2494412b825b246243bcbb9970300d644dc1c5953d00af18d481e805680bf248433f4055a4a244dc91f837505a205b402f8055068e489c89b806b031606241e783d1163e18d459a828505121d9418d907f27a9017e06396652e7246c4877808302ee028491c881d114a0e8c16682db2cc248c202ac2d124a2491c02f96652362276c02a405f8cfe0b4202cc301066e4ffc91c889310ea0a6a02bc2852471015616b8030809f44dc91f925b050e18d2026c7f100162cc2023c7ed1669011631b8094807f097c0518260807b1fc45ee4031807a007e5b3801f00620aa45b4403d8062009c5b4403186a2002c0f8402b8fe20252013c7ed0129007e0098b6480370d9418f83c8800f019c0098635000e006c00783b68037001c1b080150d8a3d9400f801b07ba22ac0a58773025606c402080d7033e013a00dc00f000e007c00a802706c20fd43628f6500ce5eec009802b2322006c1488acb18ce079c103848d323e03dc32398c080370d840159191001e001c00f8015004e019c00580130062006c3568179007a5dec2d997770b1a03dc323403d8d5a46443b98125024e160c3238d070811006e1b0802b000e003c0058015003e009c0188fe50fea0fd419a87a103b25b3c1dc86c500ce5eec18080130f0215bc30a81250a66006c0f380db3181006e060873304a60e640e181c5003603d401e8a3d16d100f612082b31282227c44e942d10f60b7c34f94c300aa2ee2018c7a10cee1b147b2848d00da0574103940b00ae00f430a402b800e007c00a80270d8a3d9403383610ee6002c009846d001a157c0a780312ef618542d99777005500c6003800d001e007c00a802708da157c0a781e90d8a3d9403383612f761dcc2168291005600c41a08207152e0a642b68361001e001c00f8015004e019c3628f65001a11b42af814f0ee65eec148802b00620d041038c6703d202f41574031ab7a017c07e98c08057502c12584990681009e00a836107ea007c033800b0026009c0b986c51eca10b4bc785ad00560764018803f0bda137c3088533281624a201fc945003500c60b985eb06924a644a285c08057003420985eb15b9009e00a806702e6007c216801331ce32549e5856d08da07a48b5807f2f1e16b40a78204803f01f403a807907a600342af4007802a0d841fb80072f360762003c361002a0fdc02e947b28fa019c0058013003e24548c880270b66136c01580072ef600c42468d2b007b63546964031821a0fda015d47b18ce081c06f80eb0919009e00783610f42195c48a8773002a0fdc216860700ba51eca3e83b900ce5eec00986f301be2b14246820713d609fc01387c52e8214142dc401f86c20054bcd83f6801f10b41b5800f003e1dcc018401f86d6005400783f700ba002c1eb97cd04f5003e1b58365074a003c35587a1002a002c1be400f807e0e941cc86570cd6007c0058013001e193c015801b0fda0112015cb97170200ac5fc401f86d60d9421687730572007c2a9873080674c749948285232900c615c806329d5007e3b98250801f002c009801b003e019c007401f8016006c00f80130066003c01e8031175100f6a3d800b1996006c00a842d09b61b0cab28f65041600f45c08bb917f2171c05a81f522ee45c4bbd85ed07ba0f843b884f322de45b424d86071c462da201ed47b002a1b0c7b2820b09b655940d6800b0036004c02383dd0fda00543618f6509b6002c0098b7f17ee426401e8bb72aea5dd4599815f0e5a0774aee981103cd011e665801b00a21fb45fb98f9176d00ce005801f002a00cc1eb8b8307ea0dbc1b885828067002c6658015005a00cc5c08b6917520ac436180471eca195c3388bf910062fcca738913068e241c33f8909037a2cd2019c00b0036004c01980310016006c2e48ccb0912259ca588013008e195c4018050808f005426d800b09c2138c8b5808b0cfe0fdc3d0800d29225dec1574033808e004c0194047802a004c33586e1061a00c63f68ba6803f002c009801f00ce2e5c5ca87ed0035007e00f800b1996004c00d804700b2172436e87ed16fe2fdc026876f1eee259c4b28d4703da50b4467901d16ce00c415881fd29422f4a02cc0152796124c005801317f22e5c3b78c6d0dc2351c1d982ca808f002c00d80151996004c3058047093e5cb423380870dca01845cb8bff1772032c02c8b3480c31b642e487610fb6259c46794a900a9011e36c800b0036005400f8ccb0026231c0fa80470b9201344b38965285a233c80e803100aa137426f808b0f425e741fa83f707ae0e9400687ed17a60a3c5b340558fda2eda023c6d90c16002c00d8015003e639c0098b9717fe2fcc0308047116a01545dc8475295201644658b351792230c1d386c509410156009800b17fe00549e598e7085a137426f856d01162cd43d0823b2f3a12540168b68808f002c009806117fe006c00a88cd12ae52a45318bb90732137426f808b01520fda00fc00b092610b400986570cd6007c00d88c7001e011c36c88031232514446889652952013459a8bb901961b9426f80b0809b17249ea404797f200ce3f68bf6805b005410e401f8cd6) (ReplayFast.packedGroup 6 0x10600580338fda0dd43db807b182601d41e083750fda01ec2f38033008200541eb82410f6e3aac6db8d590e82014c77386e10cd631b4186855100aa1d4a029c9e5005e023c1a386571d6e15643d040418fe21fb47558eea806701d41e0837507ae014c01c801500660fcc02e94891a4e559406884dd011500ce02987b306ea1fb403a807b0bce0f04aa794b512ba227ca5883d7002a01f436184db00fe5cb4266830d012e048433b808109c6022c02085ef006502063db86570f26013c0d18a6305f901fe37684e309c2022c027979b0f4101f600a80530f6601d41ba83d700fa1afc3a58671006e127cb9698e7207a1b9481b916b04e61854019c32f006501f61ba87ed00ea01ec2f383c12a9e52d44ae807d14c635942dd8e4080fb1fb455b405386ea1fb403a807b0bce0f04aa794b512ba1edc3708039002a19ac7b28c6d061a1ac4662805280f71edc007863680f30f5c02e40778b7e1b2203ac7ed0fe2001cbbf8bfc80db182c9df406b89e21d7430593ed01e500fe01f8bfa802300445ff40638b9e1dac3d382810f720adc1de84f1292e15dc278865e8067018c01940678326065c89b4065a50a54c49a5404bae4a082405f403b8a4e1a3a010c5ad002700fc0258011b1e60d440088493040600fc0098031179200840378bf3012a4e4c0328b3500762bbcc7a8255177101962cf84110d6a2e5c159823d07361e7c0e683bf120a1a545dc93c109d20dfcc4b8100804300fc1a880110926080c00986210e122fe43ad860b27a216443a79541172e63cc01882b30f5a2f243608d490f5e02542d5939300422f5427482eb108a233446a84bb0a1a2ee420586e50916619c36381bb072d00865cb8b35047a1af430587ad092613cc3bf82c309fa35f4bf382c5081600840b793a317721b5c9e2406181be18cc24598fc80230d440d3801117e60044374944d00c2019473c801308fa2f2459a81c700610196009847d00c22cb4afe8ea3038e3592030cbe1308e2fca008c01106a21ba2008c351034e63cc00886c100622f8415991610b4e12141cc83b50f922cd40af823d06fe227c553886127363324205809f139500fe030801317ce136c01f406180c2004c0328569056a2e4a032c06511ca01840338013172601ac2be956e80cb0184033801317ce01945d28bc5172600fc35e859f07524f645f7841100d6177c5e8869d09d21a540e698f3006101ae0098ba5178a01845c983a927b22fbc2088be706a22ff401f85c90752134c9ec848b0d821b9431a835f30da0f349b2406780260ad4700406580262cc2030c06500c2004c5988bdd17ce2bbc01f4065b1e6004c1a88bfd178a01945b280670e222fba033c01316ca0e6c1a88bfd00ca1af411e874f17ce0f142e498ed113e52d4430896b091218c45fa406580262e92030c01300c201945d2823d002639e45b282b327b20e6428d8bc480cb01849ec8013076a2cc2030c0610ad2004c59883b50d9e5852030c43f00260d445d28bef17fa0184304841108ee1ad411e84eb0f5a1e7c0e681cf120a583c3ec880880c363cc5b2403f80262ed45e2803f172602049118ba517de18d4a3b9557295100fe0098061176a0d445fe86db178a26fc4dd98f316ca0acc0328ba522c249e42d38399076a1c643a793ad16622fbc0af823d0c12073435b837f12a62a2444f810508f62a9c430803f059e4e6c50e825f10321164110880e80cb004c5da835117fa1b6c3d48bc500ca2cc41da93d917de072cc3d406580262ed41a88bfd0b8a63cc0b38b6480c3004c15a8bb506a22f745e28bfd30c220141068200805b0d94827802d00c20aec1e8964112c21514a6e805d06ce595439086ad06d201fc26e8c8b09ae17a2030d64300c1018e4cd9177050645ea030d63f005b0114030836d13b60544016406186d6018406f802c80c3018429987a080c30aec03093ab0576018417c815b31bd01860aa98df2f9a00b202fcccb0c6a54f43274059a292067490a4029a5de4b9416d93348047015c124979b004600a406b97212e760164b2e943100ba433420d808a80b3015c124979b004600a406b972107c2464402c82992f3e161a02cc3e10f4208c41c496652756518cbf095af093e079a014c0650725008ebcd924f00ae035c12487b500460e4cc08839509a60f441f0871b0e460b2415a8601288e16a401480ab0122017cbf282310b622a1c2b6830f22c64d7c02c8b6480bf00a41248023072a493c164944709a60ad41c983e107a25774a1385b1150e017c23e4029af36092401183950e46493c16494470b52604438d872f2bba015c36880a7090e1cb4014947b03ce106424196690c86136cae84023a8f6015c06b82492e420184b9d86d1249e01741e8903d00c6008c0b58a4b08fa07e40d185ad00bf0274066805e80c7015c06b82492e420184046973b00ba0f440b8916100890186927815707c208bca18837280bf49b4990830b2695016690182d72695015e12498bc80ab64cc71999251c99013e00a83f48037019c00d804f00360094035401b80c6006c91f806100a9006e1e78059003648fc8d8913724a200c416d80572461016600d82d12cca403433f401ba47e44dc168816d02d601dc00d966500be489c1938b6100b1006e168816d02d601dc390923f226e3efc00d80570d21017e1689665226e01b403a805f27dd)))) (q (q (ReplayFast.packedGroup 6 0x11f400587b12096006439089450b0e1ab4242806127950056c5584bd205d002e371904700161572007c2f900710036006801f005e003a006c00d007200f402d803b0009003e0278094801b0054004801f007a00bc010808b001e025459192cb253205fc9b983cf00a225140068012802b002400f802f003a0054010808b001e025459195e1265a4d7c02b911304b6011c041405b8f621ed401780651fba016c2e040658f6200bc591403d805e007c010808b15b900be032803d003e01b426d802e80db01942c784f30009019600f848b0d421a643d98065012e0aba032c06501f6026a032c06500da00e4287800480db18fc032c089026100be29883d109a618fc31a8065005e02d48b58095055e457c009860506ee0034a4840698012004a033c3b100cd00ee1b2803b0391019e1d38038805b18d41eb83b9005a009c018834701021d94a7a82b112ca407418b81ed03ea01ec7bb801280cb2ee40138074804b0e9c0118024807301dc036806500720252032c06d00c601dc02480310566021c042803f002217543ac864a80c70014c55805d812a016e03b80a280b318442f64051825e04c4039974a809b00647b240358032639a019c385002100ae2cb8094804b017400a83f6803300540288032802b005400c8012803f043400f8021014a016200fc03507c200ac0268025003e0194068826503625e7404a813300b617e494a819324d1016e9af932d24da480c9bd821f0f12070201ac05b005701341ee80df0362052c01580350042016602c8004806b00d43f28004806b001404a8531036e148a015c0df0362052c01583dd009a029429f80350321016e06f865100b9016626983dd0a610146b1180090009013e010894480670054009402baae2003469e401ba05e006a004c0092c8100160028100803f14ac0338058801f003c93d915d032e4b2a007c8330f450016007806d000a2ff40158010800b01b40078011009200145f08063000e0142002c06d001e00140038b80800b01241de811f003e0014180806d009d007e3b58049056e0c04036800f068e0dac18c803111064e7c0534005823e01241de8301001e01b42899569000a0dac1f383e1013a492a002c01f28f651f43d9803301ae0a642bd800500d21632019c513060255a4012811f00920ef404a806d001e004402d825300f20f74922923d241e43b401981610b9901e6180806d00f1007e0d68049077a0c0404a800f00da057c00f80991069003e3b1806d012a003c051405b80da016c04a80070145016e036805b0c42012402d806d17020adc59a823d0142027c1bc80991139027e03681da80b701b404a87ed00b6028a036c04900da01f6005977f007e0204151805280ef01b402dc00b0022001c0408765001f18d40078031000e002c00a809500920f5c2e4841f0732027c1f9805d0fee016a036c09500d701240018634809302540358b930092002c5cb406b8fe201f2024c7ed00f900f6025858a803f047c2e181a480130f44829809501561dd4024801f0bc600f403a800900f500f601680310562178c05587750eda1e9c3f88741176a2fd403b8bc4803f1db404a801f007a021400fc0490eda00b404a80af007e02540168049015e1eac0558775003e01ec39d82b100da01ac02a84db00e902be0558723015e1db43ab87f10b2e2d94158874105e20d62024c76d012a1de40248779010102be1e8943a815702543b680ab0eee1fc45e840ab8eee01fa054c00f2c6d029e31a8011172e075ca99409997020adc5e484e900221cfc43d80a70132615c3048bf917e619a4a04874b038a1e6c1a389f71a8e00c2053c0110ede1dcc5fc8b81056e615a027c3d7009d011600a972c801318d40fa86d9001100be01780948027004c02240a5802630ea051c0130c6d028600997f680a3004c028409f80261f1204ec0131825026e0098aca8127004c2a7409180263c0a047c01313e1023600984d88117004cbc74089802640aa043c013302d02160098bde8107004c599408180262dfa03fc01317a501f60098b9480f7004c5fb407580262eda02ac013174d012e00985b28087004c5f8401d80f60654087801d0096572c1b280bf00865cc403980bc8097004c60481952bc20154357807b003a53741b282cd021e5b0403e92c3252647e406481f7027a208441e80750412012c0d781c9274616b42f9405580f60074087805500ea01fc05f93a3164501fe08796c100f6082400e407d8412075a03dc07b00fa06340cc927480fb4acc0c0928880ab572c0ca9723017a01cc3cc401d80260654af0810f003a53fc03e8a3f29b202f402a87c480fb004c3bc8ff107aa38e485186930f89007600e955300f900760ca8381002606540878ccb016e007482c8131187617cc04a407d9812065403e869b0d46139c1f9407d80261f140ca95e1297101ee9a8928d02fe4ae203ac19521460fca02ac6eb2e623fc40258131054a5d2a029c013178d00b61d2802c809b004c0d140178d7a005a000c0010902137c05540418a96066a017c5c71851000e0178041006601d43f8837516fa000c15b98ab188a2f72017c04100661b8c03a87f106ea1edc1cc87bd073e2a6c5be804d07761b1415380852852195c0178bf500a61dd4be48bdd2156109c8238bb517a21b7c05a876b023e20da029c37500c605940808b9d1769) (q (ReplayFast.packedGroup 4 0x493c02680a900be18d4af09885010201ec01880b529020ac40fa896522de389480e911d05ae01c2000c2490f6a1b14000800900b1000600580692f8a004412487b50032019ca5c924f004a008c1f98001005a01d2005c0270015003e0af800c8017025403580090026002c5f08077015200c4015801517f2003c32b86710cf22fcc3668c8316690056005807701520064636806e801f002c5f0802b0c6a001c5c087690c1600649e5803500ee02a401882b1085a002c5f0800f0ada2bfc5dc88811791003e0058be1166a00cc35d823b12b224344bb86808017002c2c8801300ee001c0548b8100961b0c26d804d177218d46658bf90dae07d405a84ad01962cd4019823b10c9002e009800b01222f249d28bb9012a01dc00380a9170200c40078ba90d863094b2284fb009a4c2431a8ccb17f202d40fa917523264484a449885070600a2007c6b9001e498446088c9295218d2007c40b0822127c5f9400b802602445ea80071702001408f800f0732002c04a400f80360b42005c005015200c43a0800717020ac45ea8bc90ed61e9c27480d911c2200433e84fe8007000c00485e10009000e371834f0136414cc5597c508fa002c3718015003a0234be2904b0e46003c1a58245012632ac3f8800300822f42007c3dd07c25994007401daf8a) (ReplayFast.packedGroup 3 0x1b94022400d8016000c008807f0ec602542e4849f00ea1a5c8658dcd12ca01eca5d842f2786014a002c00b000a00fc0018011010a175400080830c6a0f34007800d0bda27fc03d848912ce005c00a400d8016000c0088635079a0254042800d02be130c029400f8016021404a8003002218d41e68201100a01fc00788df0029003e005808500ea11e400180110baa01fc2f8800f2c99005626d80548013000c02e40058016000c15480108007000c00480488007002c03e400180160004024800500c602140018b9d012a01d4ad1863480070174000c6c5001601a41248001000612cc0088075012a171403394b9138a))) (q (ReplayFast.packedGroup 2 0x10c000807f0ec600240548031000e020415884db012a0154029854b09d2023c4d14001800a002c0008075274a136c025400180160014279877100a6001c0408009093600c404a80030022000404183bf00aa1b0c026807b2aea18d2006c0050012000401b86710e96003417982bb058e078c056400d801a) (q (ReplayFast.packedGroup 1 0x4443580010006004a000c00b000600440068043000201fc00487a90152001c0188081000a01d48658965190213a402940058016000c00887a9001a) (ReplayFast.packedGroup 0 0xb0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37733 : (runProg 6 (evenMask 217) (s37733,get4 s37733 0) p37733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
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
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h96 h104 h106 h112 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37733 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3331,Z6340,(R u1 Z9 1)⟩,⟨Z952,(R Z4194 u87 87),Z7164,Z952⟩,⟨(R u65 Z1694 65),(R Z5057 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2467,Z5563,Z2467,Z2467⟩⟩,⟨⟨Z175,Z3572,Z6541,Z175⟩,⟨Z1128,(R Z4382 u106 106),Z7343,Z1128⟩,⟨(R u117 Z1900 117),Z5191,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),Z5751,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z436,Z3756,Z6797,Z436⟩,⟨Z1341,Z4692,Z7569,Z1341⟩,⟨Z2141,Z5318,Z2141,Z2141⟩,⟨(R u57 Z2917 57),Z5860,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z3985 u14 14) u78 78),Z6987,(R u15 Z709 15)⟩,⟨Z1473,(R (R Z4812 u14 14) u78 78),Z7849,Z1473⟩,⟨Z2332,Z5430,Z2332,Z2332⟩,⟨Z3052,Z6114,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3413,Z6402,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z4242 u87 87),Z7193,(R u4 Z989 4)⟩,⟨(R Z1762 u106 106),Z5080,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2582,Z5661,Z2582,Z2582⟩⟩,⟨⟨(R Z249 u14 14),Z3595,Z6585,(R Z249 u14 14)⟩,⟨(R u96 Z1219 96),(R Z4474 u106 106),Z7402,(R u96 Z1219 96)⟩,⟨Z1949,(R Z5221 u87 87),Z1949,Z1949⟩,⟨(R u117 Z2744 117),(R Z5776 u106 106),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z517,Z3797,Z6897,Z517⟩,⟨Z1370,(R (R Z4754 u14 14) u78 78),Z7627,Z1370⟩,⟨Z2214,Z5339,Z2214,Z2214⟩,⟨(R u121 Z2937 121),Z5978,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4017 u14 14) u78 78),Z7028,(R u15 Z725 15)⟩,⟨Z1518,(R (R Z4843 u14 14) u78 78),Z1518,Z1518⟩,⟨Z2360,(R Z5471 u106 106),Z2360,Z2360⟩,⟨(R Z3103 u128 128),Z6174,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3472,Z6450,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4288 u112 112),Z7235,(R u53 Z1038 53)⟩,⟨Z1803,Z5107,Z1803,Z1803⟩,⟨Z2639,Z5697,Z2639,Z2639⟩⟩,⟨⟨Z334,Z3671,Z6640,Z334⟩,⟨(R u121 Z1274 121),(R (R Z4564 u106 106) u112 112),Z7457,(R u121 Z1274 121)⟩,⟨Z2003,(R Z5265 u87 87),Z2003,Z2003⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z5801 u112 112),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z561 4),Z3854,Z6922,(R u4 Z561 4)⟩,⟨Z1391,(R (R (R Z4775 u14 14) u78 78) u87 87),Z7703,Z1391⟩,⟨Z2238,(R (R Z5375 u106 106) u112 112),Z2238,Z2238⟩,⟨(R u57 Z2953 57),Z6034,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4040 u14 14) u78 78),Z7077,(R u65 Z851 65)⟩,⟨(R u15 Z1567 15),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2407,Z5494,Z2407,Z2407⟩,⟨Z3183,Z6222,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3531,Z6493,(R u68 Z159 68)⟩,⟨Z1101,Z4340,Z7267,Z1101⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5156 u106 106),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R Z2689 u56 56),(R Z5725 u112 112),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3718,Z6718,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1313,Z4648,Z7514,Z1313⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5291 u87 87),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z5827,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u15 Z613 15),Z3881,Z6946,(R u15 Z613 15)⟩,⟨(R u96 Z1427 96),(R (R Z4793 u14 14) u78 78),Z7771,(R u96 Z1427 96)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z5402 u112 112),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u57 Z3010 57),Z6068,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z908,Z4136,Z7124,Z908⟩,⟨(R u96 Z1638 96),(R (R Z4882 u14 14) u78 78),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2439,Z5531,Z2439,Z2439⟩,⟨(R Z3258 u128 128),Z6296,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,Z6361,(R u1 Z17 1)⟩,⟨Z967,(R Z4200 u87 87),Z7176,Z967⟩,⟨Z1706,(R Z5064 u87 87),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5569 u112 112),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3578,Z6552,(R u1 Z186 1)⟩,⟨Z1139,Z4397,Z7353,Z1139⟩,⟨(R u117 Z1909 117),(R Z5197 u87 87),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2729 53),(R Z5756 u106 106),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3778,Z6830,(R Z462 u14 14)⟩,⟨Z1348,Z4704,Z7580,Z1348⟩,⟨Z2151,Z5324,Z2151,Z2151⟩,⟨(R u57 Z2922 57),Z5867,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z3990 u14 14) u78 78),Z6997,(R u15 Z713 15)⟩,⟨Z1485,(R (R Z4817 u14 14) u78 78),Z1485,Z1485⟩,⟨Z2344,Z5451,Z2344,Z2344⟩,⟨(R u64 Z3071 64),Z6129,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,Z6410,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z4250 u87 87),Z7199,(R u68 Z1004 68)⟩,⟨Z1768,Z5087,Z1768,Z1768⟩,⟨Z2601,(R Z5673 u112 112),Z2601,Z2601⟩⟩,⟨⟨(R Z275 u78 78),Z3620,Z6594,(R Z275 u78 78)⟩,⟨(R u120 Z1224 120),Z4509,Z7431,(R u120 Z1224 120)⟩,⟨(R u104 Z1961 104),(R Z5233 u87 87),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2749 117),(R Z5786 u106 106),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3803,Z6905,(R Z540 u79 79)⟩,⟨Z1375,(R (R Z4760 u14 14) u78 78),Z7657,Z1375⟩,⟨Z2220,(R Z5356 u112 112),Z2220,Z2220⟩,⟨(R u121 Z2941 121),Z5989,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4022 u14 14) u78 78) u112 112),Z7040,(R u15 Z730 15)⟩,⟨(R u96 Z1530 96),(R (R Z4848 u14 14) u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2395 u106 106) u112 112),Z5476,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6188,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3488,Z6458,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z4296,Z7245,(R u117 Z1058 117)⟩,⟨Z1815,Z5113,Z1815,Z1815⟩,⟨Z2649,Z5705,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z345 4),Z3680,Z6674,(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z4578 u106 106),Z7480,(R u121 Z1280 121)⟩,⟨(R u104 Z2009 104),(R (R (R Z5270 u87 87) u106 106) u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2785 117),Z5806,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3861,Z6928,(R u68 Z574 68)⟩,⟨Z1396,(R (R (R Z4779 u14 14) u78 78) u87 87),Z7724,Z1396⟩,⟨Z2242,(R Z5381 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2973 121),Z6044,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z873,(R (R Z4045 u14 14) u78 78),Z7086,Z873⟩,⟨Z1571,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1571,Z1571⟩,⟨(R u15 Z2411 15),Z5500,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3205 u128 128),Z6236,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3539,Z6506,(R u68 Z163 68)⟩,⟨Z1110,Z4348,Z7283,Z1110⟩,⟨(R u68 Z1859 68),Z5170,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2694,Z5731,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z395 1),Z3724,Z6745,(R u1 Z395 1)⟩,⟨Z1325,(R Z4656 u112 112),Z7522,Z1325⟩,⟨(R u57 Z2086 57),(R Z5298 u87 87),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2844 117),Z5835,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z624 u14 14),Z3885,Z6951,(R Z624 u14 14)⟩,⟨(R u96 Z1432 96),(R (R Z4798 u14 14) u78 78),Z7777,(R u96 Z1432 96)⟩,⟨Z2295,Z5410,Z2295,Z2295⟩,⟨(R u57 Z3014 57),Z6076,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z915,(R Z4162 u112 112),Z7129,Z915⟩,⟨(R u96 Z1646 96),(R (R (R Z4887 u14 14) u78 78) u112 112),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2449 u79 79) u112 112),Z5539,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3263,Z6304,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,Z6370,(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z4220 u87 87),Z7180,(R u4 Z973 4)⟩,⟨Z1729,(R Z5071 u87 87),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5576,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3583,Z6561,(R u65 Z208 65)⟩,⟨Z1153,Z4402,Z7366,Z1153⟩,⟨(R u117 Z1917 117),(R Z5205 u87 87),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2736 53),(R Z5763 u106 106),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3784,Z6854,(R Z487 u78 78)⟩,⟨Z1355,Z4724,Z7588,Z1355⟩,⟨Z2161,Z5329,Z2161,Z2161⟩,⟨(R u57 Z2929 57),Z5923,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z3996 u14 14) u78 78),Z7004,(R u15 Z717 15)⟩,⟨Z1496,(R (R Z4821 u14 14) u78 78),Z1496,Z1496⟩,⟨Z2348,Z5459,Z2348,Z2348⟩,⟨Z3092,Z6138,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3446,Z6418,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z4258,Z7211,(R u68 Z1012 68)⟩,⟨Z1787,(R Z5095 u112 112),Z1787,Z1787⟩,⟨Z2608,Z5685,Z2608,Z2608⟩⟩,⟨⟨(R Z280 u78 78),Z3637,Z6611,(R Z280 u78 78)⟩,⟨(R u57 Z1239 57),Z4530,Z7441,(R u57 Z1239 57)⟩,⟨Z1968,(R Z5250 u87 87),Z1968,Z1968⟩,⟨Z2753,Z5791,Z2753,Z2753⟩⟩,⟨⟨(R Z545 u79 79),Z3823,Z6909,(R Z545 u79 79)⟩,⟨Z1379,(R (R Z4765 u14 14) u78 78),Z7689,Z1379⟩,⟨Z2225,Z5364,Z2225,Z2225⟩,⟨(R u121 Z2945 121),Z6002,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z4026 u14 14) u78 78),Z7049,(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u96 Z1537 96),(R (R (R Z4852 u14 14) u78 78) u112 112),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5481 u112 112),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6198,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3496,Z6466,(R u4 Z149 4)⟩,⟨(R Z1070 u87 87),Z4310,Z7253,(R Z1070 u87 87)⟩,⟨(R u4 Z1822 4),Z5139,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2662,(R Z5714 u106 106),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z365 68),Z3686,Z6680,(R u68 Z365 68)⟩,⟨Z1294,(R Z4586 u106 106),Z7492,Z1294⟩,⟨Z2018,(R (R Z5278 u87 87) u112 112),Z2018,Z2018⟩,⟨(R u117 Z2789 117),Z5815,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3873,Z6934,(R u68 Z583 68)⟩,⟨(R Z1415 u32 32),(R (R Z4784 u14 14) u78 78),Z7738,(R Z1415 u32 32)⟩,⟨Z2254,Z5389,Z2254,Z2254⟩,⟨(R u121 Z2979 121),Z6054,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z887,(R Z4122 u87 87),Z7097,Z887⟩,⟨(R u96 Z1583 96),(R (R Z4873 u14 14) u78 78),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2415,Z5507,Z2415,Z2415⟩,⟨Z3209,Z6250,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3546,Z6520,(R u68 Z167 68)⟩,⟨Z1116,Z4360,Z7295,Z1116⟩,⟨(R u68 Z1864 68),(R Z5176 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2703 120),(R Z5736 u112 112),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z418 65),Z3729,Z6761,(R u65 Z418 65)⟩,⟨Z1330,(R Z4672 u112 112),Z7528,Z1330⟩,⟨(R u57 Z2095 57),(R Z5305 u87 87),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u104 Z2895 104) 120),(R Z5841 u112 112),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3892,Z6962,(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1439 96),(R (R (R Z4803 u14 14) u78 78) u106 106),Z7789,(R u96 Z1439 96)⟩,⟨Z2318,Z5417,Z2318,Z2318⟩,⟨(R u121 Z3028 121),Z6086,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z926,Z4170,Z7135,Z926⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z4892 u14 14) u78 78),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2453 u79 79),(R Z5548 u106 106),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨(R u64 Z3276 64),Z6312,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,Z6384,(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R Z4230 u87 87),Z7189,(R u4 Z982 4)⟩,⟨Z1744,Z5076,Z1744,Z1744⟩,⟨Z2560,Z5586,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z218 65),Z3589,Z6576,(R u65 Z218 65)⟩,⟨Z1185,Z4416,Z7392,Z1185⟩,⟨Z1933,(R Z5211 u87 87),Z1933,Z1933⟩,⟨(R u117 Z2740 117),(R (R Z5771 u106 106) u112 112),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3791,Z6886,(R (R Z492 u78 78) u106 106)⟩,⟨Z1364,Z4732,Z7600,Z1364⟩,⟨Z2198,(R Z5333 u112 112),Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z5962,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4008 u14 14) u78 78),Z7013,(R u15 Z721 15)⟩,⟨Z1500,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1500,Z1500⟩,⟨Z2353,(R (R Z5466 u106 106) u112 112),Z2353,Z2353⟩,⟨(R Z3099 u128 128),Z6154,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3465,Z6434,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z4270,Z7223,Z1023⟩,⟨Z1791,Z5103,Z1791,Z1791⟩,⟨Z2622,(R Z5691 u112 112),Z2622,Z2622⟩⟩,⟨⟨(R Z329 u79 79),Z3644,Z6620,(R Z329 u79 79)⟩,⟨(R u121 Z1265 121),(R Z4558 u106 106),Z7450,(R u121 Z1265 121)⟩,⟨Z1995,(R Z5256 u87 87),Z1995,Z1995⟩,⟨(R u53 Z2761 53),(R Z5796 u112 112),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3837,Z6914,(R u4 Z554 4)⟩,⟨Z1387,(R (R (R Z4769 u14 14) u78 78) u87 87),Z7695,Z1387⟩,⟨Z2234,Z5370,Z2234,Z2234⟩,⟨(R u57 Z2949 57),Z6020,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4032 u14 14) u78 78),Z7068,(R u65 Z840 65)⟩,⟨Z1553,(R (R Z4858 u14 14) u78 78),Z1553,Z1553⟩,⟨Z2403,(R Z5488 u112 112),Z2403,Z2403⟩,⟨(R u64 Z3170 64),Z6214,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3505,Z6480,(R u4 Z155 4)⟩,⟨Z1088,Z4322,Z7260,Z1088⟩,⟨(R u4 Z1834 4),Z5146,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,Z5719,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z372 68),Z3712,Z6694,(R u68 Z372 68)⟩,⟨Z1302,(R Z4624 u112 112),Z7508,Z1302⟩,⟨Z2029,(R (R Z5285 u87 87) u112 112),Z2029,Z2029⟩,⟨(R u53 Z2819 53),(R Z5821 u112 112),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3877,Z6938,(R u68 Z590 68)⟩,⟨(R u96 Z1421 96),(R (R (R Z4789 u14 14) u78 78) u106 106),Z7750,(R u96 Z1421 96)⟩,⟨Z2276,Z5396,Z2276,Z2276⟩,⟨(R u57 Z3000 57),Z6061,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z899,Z4128,Z7118,Z899⟩,⟨(R u96 Z1633 96),(R (R Z4877 u14 14) u78 78),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u15 Z2419 15),(R Z5525 u112 112),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3228,Z6262,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3563,Z6536,(R u68 Z171 68)⟩,⟨Z1124,Z4368,Z7299,Z1124⟩,⟨(R u53 Z1885 53),Z5184,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2710 120),Z5742,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3737,Z6786,(R u65 Z427 65)⟩,⟨Z1337,Z4684,Z7537,Z1337⟩,⟨(R u121 Z2126 121),Z5313,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u120 (R u104 Z2904 104) 120),(R Z5852 u112 112),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z3978 u14 14) u78 78),Z6977,(R Z651 u79 79)⟩,⟨Z1469,(R (R Z4807 u14 14) u78 78),Z7812,Z1469⟩,⟨Z2322,(R Z5424 u112 112),Z2322,Z2322⟩,⟨(R u121 Z3038 121),Z6094,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z940,Z4184,Z7142,Z940⟩,⟨(R u1 Z1663 1),(R (R Z4897 u14 14) u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2460 64),Z5556,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3317,Z6322,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3335,Z6342,(R u1 Z12 1)⟩,⟨Z958,(R Z4196 u87 87),Z7167,Z958⟩,⟨(R u65 Z1698 65),(R Z5058 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2470 64),Z5564,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3574,Z6544,(R u1 Z176 1)⟩,⟨Z1134,Z4390,Z7344,Z1134⟩,⟨(R u117 Z1903 117),Z5192,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),Z5752,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z440,Z3763,Z6803,Z440⟩,⟨Z1344,Z4698,Z7575,Z1344⟩,⟨Z2145,Z5319,Z2145,Z2145⟩,⟨(R u57 Z2918 57),Z5861,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z3986 u14 14) u78 78),Z6989,(R u15 Z710 15)⟩,⟨Z1476,(R (R Z4814 u14 14) u78 78),Z1476,Z1476⟩,⟨Z2334,Z5443,Z2334,Z2334⟩,⟨Z3061,Z6118,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,Z6404,(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z4244 u87 87),Z7194,(R u4 Z990 4)⟩,⟨(R Z1763 u106 106),(R Z5081 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2585,(R (R Z5665 u106 106) u112 112),Z2585,Z2585⟩⟩,⟨⟨(R Z250 u14 14),Z3596,Z6588,(R Z250 u14 14)⟩,⟨(R u120 Z1221 120),(R Z4486 u112 112),Z7404,(R u120 Z1221 120)⟩,⟨(R Z1950 u40 40),(R (R Z5228 u87 87) u112 112),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u117 Z2745 117),(R Z5778 u106 106),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z523,Z3799,Z6901,Z523⟩,⟨Z1372,(R (R Z4756 u14 14) u78 78),Z7640,Z1372⟩,⟨Z2215,Z5352,Z2215,Z2215⟩,⟨(R u121 Z2938 121),Z5982,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4018 u14 14) u78 78),Z7031,(R u15 Z727 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z4844 u14 14) u78 78),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2362,(R Z5472 u106 106),Z2362,Z2362⟩,⟨(R Z3104 u128 128),Z6178,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3473,Z6452,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1039 53),Z4290,Z7238,(R u53 Z1039 53)⟩,⟨Z1808,(R Z5108 u112 112),Z1808,Z1808⟩,⟨Z2645,Z5699,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z335 4),Z3672,Z6642,(R u4 Z335 4)⟩,⟨(R u121 Z1276 121),(R Z4566 u106 106),Z7458,(R u121 Z1276 121)⟩,⟨(R u104 Z2004 104),(R Z5266 u87 87),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z5802,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z563 4),Z3858,Z6923,(R u4 Z563 4)⟩,⟨Z1392,(R (R (R Z4776 u14 14) u78 78) u87 87),Z7707,Z1392⟩,⟨Z2239,(R Z5376 u106 106),Z2239,Z2239⟩,⟨(R u57 Z2954 57),Z6036,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z859,(R (R Z4041 u14 14) u78 78),Z7079,Z859⟩,⟨Z1568,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1568,Z1568⟩,⟨(R u15 Z2408 15),Z5496,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3201,Z6224,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3534,Z6494,(R u68 Z160 68)⟩,⟨Z1103,(R Z4342 u112 112),Z7269,Z1103⟩,⟨(R u68 Z1853 68),(R Z5158 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2690,Z5727,Z2690,Z2690⟩⟩,⟨⟨Z387,Z3719,Z6719,Z387⟩,⟨Z1316,(R Z4650 u112 112),Z7517,Z1316⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z5292 u87 87) u112 112),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z5829,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u15 Z615 15),Z3882,Z6948,(R u15 Z615 15)⟩,⟨Z1429,(R (R Z4794 u14 14) u78 78),Z7772,Z1429⟩,⟨(R Z2292 u106 106),Z5406,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3011 57),Z6070,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z911,Z4146,Z7125,Z911⟩,⟨(R u96 Z1640 96),(R (R (R Z4883 u14 14) u78 78) u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2441,(R Z5532 u106 106),Z2441,Z2441⟩,⟨(R Z3259 u128 128),Z6298,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,Z6362,(R u1 Z18 1)⟩,⟨(R Z968 u87 87),(R Z4212 u87 87),Z7177,(R Z968 u87 87)⟩,⟨Z1712,(R Z5065 u87 87),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5570 u112 112),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3579,Z6553,(R u65 Z202 65)⟩,⟨Z1146,Z4398,Z7357,Z1146⟩,⟨(R u117 Z1911 117),(R Z5200 u87 87),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2731 53),(R Z5758 u106 106),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z464,Z3780,Z6836,Z464⟩,⟨Z1349,Z4706,Z7583,Z1349⟩,⟨Z2154,Z5325,Z2154,Z2154⟩,⟨(R u57 Z2926 57),Z5868,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z3992 u14 14) u78 78),Z6998,(R u15 Z714 15)⟩,⟨Z1487,(R (R Z4818 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2345,Z5452,Z2345,Z2345⟩,⟨Z3072,Z6130,Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z35,Z3422,Z6412,Z35⟩,⟨(R u68 Z1006 68),(R Z4252 u87 87),Z7202,(R u68 Z1006 68)⟩,⟨Z1770,Z5088,Z1770,Z1770⟩,⟨Z2602,(R Z5680 u112 112),Z2602,Z2602⟩⟩,⟨⟨(R Z276 u78 78),Z3621,Z6596,(R Z276 u78 78)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z4510,Z7434,(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u104 Z1963 104),(R Z5234 u87 87),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2750 117),(R Z5787 u106 106),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3806,Z6906,(R Z541 u79 79)⟩,⟨Z1376,(R (R (R Z4761 u14 14) u78 78) u112 112),Z7658,Z1376⟩,⟨Z2221,Z5358,Z2221,Z2221⟩,⟨(R u121 Z2942 121),Z5990,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4023 u14 14) u78 78) u112 112),Z7042,(R u15 Z731 15)⟩,⟨Z1531,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1531,Z1531⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z5478,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6190,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3489,Z6460,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),Z4302,Z7248,(R u117 Z1059 117)⟩,⟨Z1816,Z5114,Z1816,Z1816⟩,⟨Z2658,Z5706,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z346 4),Z3682,Z6676,(R u4 Z346 4)⟩,⟨Z1282,(R Z4582 u106 106),Z7483,Z1282⟩,⟨(R u104 Z2010 104),(R (R Z5274 u87 87) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2786 117),Z5808,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3864,Z6929,(R u68 Z577 68)⟩,⟨Z1397,(R (R (R Z4781 u14 14) u78 78) u87 87),Z7727,Z1397⟩,⟨Z2243,(R Z5383 u112 112),Z2243,Z2243⟩,⟨(R u121 Z2974 121),Z6046,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z879,(R (R Z4046 u14 14) u78 78),Z7090,Z879⟩,⟨(R u15 Z1572 15),(R (R (R Z4869 u14 14) u78 78) u112 112),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2412,Z5501,Z2412,Z2412⟩,⟨(R Z3206 u128 128),Z6238,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3540,Z6513,(R u68 Z164 68)⟩,⟨Z1113,Z4350,Z7284,Z1113⟩,⟨(R u68 Z1860 68),Z5171,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2697 120),(R Z5732 u112 112),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u1 Z396 1),Z3725,Z6751,(R u1 Z396 1)⟩,⟨Z1326,(R Z4662 u112 112),Z7523,Z1326⟩,⟨(R u57 Z2089 57),(R Z5301 u87 87),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2846 117),Z5836,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z644,Z3886,Z6952,Z644⟩,⟨(R u96 Z1433 96),(R (R Z4799 u14 14) u78 78),Z7779,(R u96 Z1433 96)⟩,⟨Z2299,Z5411,Z2299,Z2299⟩,⟨(R u57 Z3015 57),Z6081,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z916,(R Z4164 u112 112),Z7132,Z916⟩,⟨(R u96 Z1649 96),(R (R (R Z4888 u14 14) u78 78) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2450 u79 79) u112 112),Z5540,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨(R u64 Z3265 64),Z6306,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,Z6372,(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z4224 u87 87),Z7181,(R u4 Z976 4)⟩,⟨Z1734,(R Z5072 u87 87),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5579,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3585,Z6562,(R u65 Z212 65)⟩,⟨Z1154,Z4404,Z7367,Z1154⟩,⟨Z1924,(R Z5206 u87 87),Z1924,Z1924⟩,⟨(R u117 Z2737 117),(R Z5766 u106 106),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3786,Z6878,(R (R Z488 u78 78) u106 106)⟩,⟨Z1358,Z4726,Z7589,Z1358⟩,⟨Z2189,(R Z5330 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2930 121),Z5954,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4001 u14 14) u78 78),Z7005,(R u15 Z718 15)⟩,⟨Z1497,(R (R Z4823 u14 14) u78 78),Z1497,Z1497⟩,⟨Z2349,Z5461,Z2349,Z2349⟩,⟨Z3093,Z6140,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3462,Z6422,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z4260,Z7212,(R u68 Z1013 68)⟩,⟨Z1788,Z5099,Z1788,Z1788⟩,⟨Z2609,Z5686,Z2609,Z2609⟩⟩,⟨⟨(R u15 Z289 15),Z3639,Z6614,(R u15 Z289 15)⟩,⟨(R u57 Z1242 57),Z4536,Z7444,(R u57 Z1242 57)⟩,⟨Z1975,(R (R Z5251 u87 87) u112 112),Z1975,Z1975⟩,⟨(R u53 Z2758 53),Z5793,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z546,Z3830,Z6910,Z546⟩,⟨Z1381,(R (R Z4766 u14 14) u78 78),Z7692,Z1381⟩,⟨Z2228,Z5365,Z2228,Z2228⟩,⟨Z2946,Z6010,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4028 u14 14) u78 78),Z7050,(R u1 Z814 1)⟩,⟨(R u96 Z1539 96),(R (R Z4854 u14 14) u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z5485,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6202,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3498,Z6468,(R u4 Z152 4)⟩,⟨Z1076,Z4312,Z7254,Z1076⟩,⟨(R u4 Z1827 4),Z5140,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2663,(R Z5715 u106 106),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z366 68),Z3688,Z6682,(R u68 Z366 68)⟩,⟨Z1296,Z4600,Z7494,Z1296⟩,⟨Z2021,(R Z5279 u87 87),Z2021,Z2021⟩,⟨Z2806,Z5816,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z586 68),Z3874,Z6935,(R u68 Z586 68)⟩,⟨Z1418,(R (R Z4785 u14 14) u78 78),Z7739,Z1418⟩,⟨Z2259,(R Z5390 u112 112),Z2259,Z2259⟩,⟨(R u121 Z2981 121),Z6056,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z888,(R Z4124 u87 87),Z7098,Z888⟩,⟨(R u96 Z1586 96),(R (R Z4874 u14 14) u78 78),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u15 Z2416 15),Z5508,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3211,Z6253,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3547,Z6524,(R u68 Z168 68)⟩,⟨Z1118,Z4362,Z7296,Z1118⟩,⟨Z1871,(R Z5177 u112 112),Z1871,Z1871⟩,⟨Z2706,(R Z5737 u112 112),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z421 65),Z3730,Z6776,(R u65 Z421 65)⟩,⟨Z1331,Z4674,Z7531,Z1331⟩,⟨(R u121 Z2121 121),(R Z5310 u87 87),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z5842 u112 112),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z3894 u14 14) u78 78),Z6964,(R (R Z648 u78 78) u79 79)⟩,⟨Z1444,(R (R Z4804 u14 14) u78 78),Z7791,Z1444⟩,⟨Z2319,Z5419,Z2319,Z2319⟩,⟨(R u121 Z3029 121),Z6088,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z930,Z4172,Z7137,Z930⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z4893 u14 14) u78 78),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2455,(R Z5549 u106 106),Z2455,Z2455⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z6314,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,Z6386,(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R Z4232 u87 87),Z7190,(R u4 Z984 4)⟩,⟨Z1750,Z5077,Z1750,Z1750⟩,⟨Z2573,(R Z5653 u106 106),Z2573,Z2573⟩⟩,⟨⟨(R u65 Z219 65),Z3591,Z6581,(R u65 Z219 65)⟩,⟨(R Z1203 u32 32),Z4418,Z7398,(R Z1203 u32 32)⟩,⟨Z1942,(R (R Z5215 u87 87) u112 112),Z1942,Z1942⟩,⟨(R u117 Z2741 117),(R (R Z5772 u106 106) u112 112),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z493,Z3792,Z6887,Z493⟩,⟨Z1366,(R (R (R Z4751 u14 14) u78 78) u87 87),Z7601,Z1366⟩,⟨Z2207,Z5334,Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z5966,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4009 u14 14) u78 78) u106 106),Z7017,(R u15 Z722 15)⟩,⟨Z1505,(R (R Z4840 u14 14) u78 78),Z1505,Z1505⟩,⟨Z2354,(R Z5467 u106 106),Z2354,Z2354⟩,⟨(R Z3100 u128 128),Z6160,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3467,Z6436,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4274 u106 106),Z7224,(R u53 Z1027 53)⟩,⟨Z1797,Z5104,Z1797,Z1797⟩,⟨Z2623,(R Z5692 u112 112),Z2623,Z2623⟩⟩,⟨⟨(R Z330 u87 87),Z3649,Z6622,(R Z330 u87 87)⟩,⟨(R u121 Z1268 121),(R Z4560 u106 106),Z7451,(R u121 Z1268 121)⟩,⟨(R Z1998 u40 40),(R Z5260 u87 87),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2762 53),(R Z5797 u112 112),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3839,Z6917,(R u4 Z555 4)⟩,⟨Z1388,(R (R (R Z4770 u14 14) u78 78) u87 87),Z7697,Z1388⟩,⟨Z2235,Z5371,Z2235,Z2235⟩,⟨(R u57 Z2950 57),Z6022,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4037 u14 14) u78 78),Z7071,(R u65 Z843 65)⟩,⟨Z1564,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1564,Z1564⟩,⟨Z2404,(R Z5489 u112 112),Z2404,Z2404⟩,⟨(R u64 Z3171 64),Z6217,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3506,Z6482,(R u4 Z156 4)⟩,⟨Z1090,Z4326,Z7261,Z1090⟩,⟨(R u4 Z1838 4),Z5147,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2669,Z5722,Z2669,Z2669⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3713,Z6702,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1305,Z4632,Z7509,Z1305⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5286 u87 87),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u53 Z2820 53),(R Z5822 u112 112),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3878,Z6941,(R u68 Z592 68)⟩,⟨Z1424,(R (R Z4790 u14 14) u78 78),Z7759,Z1424⟩,⟨Z2278,(R Z5397 u112 112),Z2278,Z2278⟩,⟨(R u57 Z3001 57),Z6062,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z901,Z4130,Z7119,Z901⟩,⟨(R u96 Z1634 96),(R (R Z4878 u14 14) u78 78),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u15 Z2420 15),Z5526,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3237,Z6278,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3566,Z6537,(R u68 Z172 68)⟩,⟨Z1125,Z4374,Z7303,Z1125⟩,⟨(R u53 Z1887 53),Z5185,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2716,Z5744,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z428 65),Z3738,Z6790,(R u65 Z428 65)⟩,⟨Z1338,Z4686,Z7543,Z1338⟩,⟨(R u121 Z2128 121),Z5315,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u120 Z2907 120) u128 128),Z5854,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z3980 u14 14) u78 78),Z6979,(R u15 Z706 15)⟩,⟨Z1470,(R (R Z4808 u14 14) u78 78),Z7843,Z1470⟩,⟨Z2323,Z5425,Z2323,Z2323⟩,⟨(R u121 Z3039 121),Z6102,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z941,Z4186,Z7143,Z941⟩,⟨Z1680,(R (R Z4901 u14 14) u78 78),Z1680,Z1680⟩,⟨Z2461,Z5557,Z2461,Z2461⟩,⟨Z3319,Z6330,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3337,Z6350,(R u1 Z13 1)⟩,⟨(R Z964 u87 87),(R Z4197 u87 87),Z7173,(R Z964 u87 87)⟩,⟨(R u65 Z1700 65),(R Z5059 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2473 64),(R Z5566 u112 112),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3575,Z6549,(R u1 Z180 1)⟩,⟨Z1135,(R Z4394 u112 112),Z7349,Z1135⟩,⟨(R u117 Z1905 117),(R Z5193 u87 87),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2727 53),(R (R Z5754 u106 106) u112 112),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z456,Z3775,Z6808,Z456⟩,⟨Z1346,Z4700,Z7578,Z1346⟩,⟨Z2147,(R Z5320 u112 112),Z2147,Z2147⟩,⟨(R u57 Z2920 57),Z5862,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z3987 u14 14) u78 78),Z6992,(R u15 Z711 15)⟩,⟨Z1479,(R (R Z4815 u14 14) u78 78),Z1479,Z1479⟩,⟨Z2336,Z5446,Z2336,Z2336⟩,⟨(R u64 Z3069 64),Z6122,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,Z6406,(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R Z4246 u87 87),Z7197,(R u68 Z999 68)⟩,⟨(R Z1764 u106 106),Z5083,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2598,(R Z5670 u106 106),Z2598,Z2598⟩⟩,⟨⟨(R Z254 u14 14),Z3603,Z6590,(R Z254 u14 14)⟩,⟨(R u96 Z1222 96),Z4494,Z7408,(R u96 Z1222 96)⟩,⟨(R u104 Z1952 104),(R Z5229 u87 87),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2747 117),(R Z5781 u106 106),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z529,Z3800,Z6902,Z529⟩,⟨Z1373,(R (R (R Z4758 u14 14) u78 78) u106 106),Z7643,Z1373⟩,⟨Z2216,(R Z5353 u106 106),Z2216,Z2216⟩,⟨(R u121 Z2939 121),Z5984,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4020 u14 14) u78 78),Z7037,(R u15 Z728 15)⟩,⟨(R u96 Z1527 96),(R (R Z4846 u14 14) u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2365,Z5473,Z2365,Z2365⟩,⟨Z3105,Z6182,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3477,Z6453,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),Z4292,Z7239,(R u53 Z1041 53)⟩,⟨Z1813,Z5109,Z1813,Z1813⟩,⟨Z2646,Z5700,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z339 4),Z3675,Z6644,(R u4 Z339 4)⟩,⟨(R u121 Z1277 121),(R Z4570 u106 106),Z7459,(R u121 Z1277 121)⟩,⟨(R u104 Z2005 104),(R (R Z5268 u87 87) u106 106),(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z5804,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z564 4),Z3859,Z6924,(R u4 Z564 4)⟩,⟨Z1393,(R (R (R (R Z4777 u14 14) u78 78) u87 87) u112 112),Z7708,Z1393⟩,⟨Z2240,(R Z5377 u106 106),Z2240,Z2240⟩,⟨(R u57 Z2955 57),Z6038,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z864,(R (R Z4042 u14 14) u78 78),Z7084,Z864⟩,⟨(R u15 Z1569 15),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2409,Z5497,Z2409,Z2409⟩,⟨Z3203,Z6226,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3536,Z6498,(R u68 Z161 68)⟩,⟨Z1105,(R Z4344 u112 112),Z7273,Z1105⟩,⟨(R u68 Z1854 68),Z5162,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2692 u56 56),Z5729,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u1 Z389 1),Z3721,Z6734,(R u1 Z389 1)⟩,⟨Z1317,(R Z4652 u112 112),Z7518,Z1317⟩,⟨(R (R u104 Z2078 104) u112 112),(R (R Z5296 u87 87) u112 112),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z5830,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z618,Z3883,Z6949,Z618⟩,⟨Z1430,(R (R Z4796 u14 14) u78 78),Z7773,Z1430⟩,⟨(R Z2293 u112 112),Z5407,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u57 Z3012 57),Z6072,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z913,(R Z4150 u106 106),Z7126,Z913⟩,⟨(R u96 Z1643 96),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2444,(R Z5535 u112 112),Z2444,Z2444⟩,⟨(R Z3260 u128 128),Z6300,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,Z6364,(R u65 Z20 65)⟩,⟨(R Z969 u87 87),(R (R Z4214 u87 87) u106 106),Z7178,(R Z969 u87 87)⟩,⟨Z1720,(R (R Z5066 u87 87) u112 112),Z1720,Z1720⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5571 u112 112),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3581,Z6554,(R u65 Z206 65)⟩,⟨Z1150,Z4399,Z7359,Z1150⟩,⟨(R u117 Z1913 117),(R (R Z5201 u87 87) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),(R Z5759 u106 106),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3782,Z6848,(R Z466 u14 14)⟩,⟨Z1352,Z4708,Z7584,Z1352⟩,⟨Z2157,Z5326,Z2157,Z2157⟩,⟨(R u57 Z2927 57),Z5872,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z3993 u14 14) u78 78),Z6999,(R u15 Z715 15)⟩,⟨Z1490,(R (R (R Z4819 u14 14) u78 78) u112 112),Z1490,Z1490⟩,⟨Z2346,Z5453,Z2346,Z2346⟩,⟨Z3076,Z6132,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3424,Z6414,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z4254,Z7205,(R u68 Z1008 68)⟩,⟨Z1773,Z5091,Z1773,Z1773⟩,⟨Z2606,Z5681,Z2606,Z2606⟩⟩,⟨⟨Z277,Z3632,Z6602,Z277⟩,⟨(R u120 (R u96 Z1228 96) 120),Z4511,Z7435,(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u104 Z1965 104),(R Z5247 u87 87),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2751 117),(R Z5788 u106 106),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z543,Z3808,Z6907,Z543⟩,⟨Z1377,(R (R Z4762 u14 14) u78 78),Z7682,Z1377⟩,⟨Z2222,Z5361,Z2222,Z2222⟩,⟨(R u121 Z2943 121),Z5998,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z758,(R (R (R Z4024 u14 14) u78 78) u112 112),Z7044,Z758⟩,⟨Z1533,(R (R Z4850 u14 14) u78 78),Z1533,Z1533⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z5479,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6193,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3493,Z6462,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z4306,Z7250,(R u117 Z1067 117)⟩,⟨Z1817,(R Z5131 u112 112),Z1817,Z1817⟩,⟨Z2660,Z5707,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z351 4),Z3683,Z6678,(R u4 Z351 4)⟩,⟨Z1288,(R Z4584 u106 106),Z7490,Z1288⟩,⟨(R u104 Z2012 104),(R (R Z5275 u87 87) u106 106),(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u117 Z2787 117),Z5809,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3866,Z6932,(R u68 Z580 68)⟩,⟨Z1398,(R (R (R Z4782 u14 14) u78 78) u87 87),Z7730,Z1398⟩,⟨Z2245,Z5387,Z2245,Z2245⟩,⟨(R u121 Z2976 121),Z6050,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z882,(R (R Z4047 u14 14) u78 78),Z7092,Z882⟩,⟨(R u15 Z1573 15),(R (R Z4870 u14 14) u78 78),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2413,Z5502,Z2413,Z2413⟩,⟨(R Z3207 u128 128),Z6242,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3542,Z6514,(R u68 Z165 68)⟩,⟨Z1114,Z4352,Z7287,Z1114⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5172 u112 112),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u120 Z2698 120),(R Z5733 u112 112),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u1 Z398 1),Z3726,Z6755,(R u1 Z398 1)⟩,⟨Z1328,(R Z4666 u112 112),Z7526,Z1328⟩,⟨(R u57 Z2091 57),(R Z5302 u87 87),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z5837,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z645,Z3889,Z6960,Z645⟩,⟨Z1436,(R (R Z4801 u14 14) u78 78),Z7787,Z1436⟩,⟨Z2302,Z5415,Z2302,Z2302⟩,⟨(R u121 Z3026 121),Z6082,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z917,Z4166,Z7133,Z917⟩,⟨(R u96 Z1653 96),(R (R Z4889 u14 14) u78 78),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z5542 u106 106),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨(R u64 Z3267 64),Z6309,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z6374,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R (R Z4226 u87 87) u112 112),Z7184,(R u4 Z978 4)⟩,⟨Z1735,Z5073,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5584,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3586,Z6564,(R u65 Z213 65)⟩,⟨Z1155,Z4410,Z7388,Z1155⟩,⟨Z1929,(R Z5207 u87 87),Z1929,Z1929⟩,⟨(R u117 Z2738 117),(R (R Z5768 u106 106) u112 112),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3787,Z6884,(R Z490 u106 106)⟩,⟨Z1359,Z4728,Z7595,Z1359⟩,⟨Z2194,Z5331,Z2194,Z2194⟩,⟨(R u121 Z2931 121),Z5956,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4002 u14 14) u78 78),Z7006,(R u15 Z719 15)⟩,⟨Z1498,(R (R Z4824 u14 14) u78 78),Z1498,Z1498⟩,⟨Z2350,Z5462,Z2350,Z2350⟩,⟨Z3094,Z6142,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3463,Z6430,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z4266,Z7217,(R u68 Z1015 68)⟩,⟨Z1789,Z5100,Z1789,Z1789⟩,⟨Z2610,(R Z5687 u112 112),Z2610,Z2610⟩⟩,⟨⟨(R u15 Z301 15),Z3641,Z6616,(R u15 Z301 15)⟩,⟨(R u57 Z1244 57),Z4546,Z7448,(R u57 Z1244 57)⟩,⟨Z1977,(R Z5252 u87 87),Z1977,Z1977⟩,⟨(R u53 Z2759 53),Z5794,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3833,Z6912,(R u4 Z548 4)⟩,⟨Z1384,(R (R Z4767 u14 14) u78 78),Z7693,Z1384⟩,⟨Z2230,(R Z5366 u112 112),Z2230,Z2230⟩,⟨(R u57 Z2947 57),Z6014,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4029 u14 14) u78 78),Z7053,(R u1 Z817 1)⟩,⟨(R u96 Z1541 96),(R (R Z4856 u14 14) u78 78),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2401,Z5486,Z2401,Z2401⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6206,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3500,Z6474,(R u4 Z153 4)⟩,⟨Z1077,Z4314,Z7255,Z1077⟩,⟨(R u4 Z1828 4),(R Z5141 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,Z5717,Z2665,Z2665⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3707,Z6690,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1299,Z4609,Z7498,Z1299⟩,⟨Z2022,(R Z5282 u87 87),Z2022,Z2022⟩,⟨(R u53 Z2817 53),(R Z5817 u112 112),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3875,Z6936,(R u68 Z587 68)⟩,⟨(R Z1419 u32 32),(R (R Z4787 u14 14) u78 78),Z7743,(R Z1419 u32 32)⟩,⟨Z2264,Z5392,Z2264,Z2264⟩,⟨(R Z2998 u106 106),Z6058,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z890,Z4126,Z7104,Z890⟩,⟨Z1592,(R (R Z4875 u14 14) u78 78),Z1592,Z1592⟩,⟨(R u15 Z2417 15),Z5521,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u64 Z3216 64),Z6254,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3548,Z6526,(R u68 Z169 68)⟩,⟨Z1119,Z4364,Z7297,Z1119⟩,⟨(R u53 Z1874 53),Z5181,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2707,Z5738,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z422 65),Z3733,Z6779,(R u65 Z422 65)⟩,⟨Z1335,Z4676,Z7535,Z1335⟩,⟨(R u121 Z2123 121),(R Z5311 u87 87),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 Z2898 120),(R Z5845 u112 112),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3915,Z6967,(R (R Z649 u78 78) u79 79)⟩,⟨Z1447,(R (R Z4805 u14 14) u78 78),Z7792,Z1447⟩,⟨Z2320,(R Z5421 u106 106),Z2320,Z2320⟩,⟨(R u121 Z3036 121),Z6090,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z935,Z4178,Z7140,Z935⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z4895 u14 14) u78 78),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u64 Z2457 64),(R Z5552 u112 112),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨(R u64 (R Z3287 u32 32) 64),Z6316,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3378,Z6392,(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z4234 u87 87),Z7191,(R u4 Z986 4)⟩,⟨(R Z1760 u106 106),(R Z5078 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2576,(R Z5656 u112 112),Z2576,Z2576⟩⟩,⟨⟨Z225,Z3593,Z6582,Z225⟩,⟨(R (R Z1207 u32 32) u56 56),Z4420,Z7400,(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z1945 u40 40),(R Z5219 u87 87),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2742 117),(R (R Z5773 u106 106) u112 112),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z499 15),Z3793,Z6888,(R u15 Z499 15)⟩,⟨Z1367,(R (R Z4752 u14 14) u78 78),Z7602,Z1367⟩,⟨Z2210,Z5337,Z2210,Z2210⟩,⟨(R u121 Z2935 121),Z5970,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z723 15),(R (R (R Z4010 u14 14) u78 78) u106 106),Z7019,(R u15 Z723 15)⟩,⟨Z1507,(R (R Z4841 u14 14) u78 78),Z1507,Z1507⟩,⟨Z2356,(R Z5468 u106 106),Z2356,Z2356⟩,⟨(R Z3101 u128 128),Z6162,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3470,Z6440,Z88⟩,⟨(R u53 Z1032 53),(R Z4275 u106 106),Z7229,(R u53 Z1032 53)⟩,⟨Z1799,(R Z5105 u106 106),Z1799,Z1799⟩,⟨Z2634,Z5693,Z2634,Z2634⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3651,Z6634,(R (R Z332 u79 79) u87 87)⟩,⟨(R u121 Z1270 121),(R (R Z4561 u106 106) u112 112),Z7453,(R u121 Z1270 121)⟩,⟨(R Z2001 u40 40),(R (R Z5261 u87 87) u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2763 53),(R Z5799 u112 112),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3840,Z6920,(R u4 Z557 4)⟩,⟨Z1389,(R (R (R Z4773 u14 14) u78 78) u87 87),Z7700,Z1389⟩,⟨Z2236,Z5372,Z2236,Z2236⟩,⟨(R u57 Z2951 57),Z6030,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4038 u14 14) u78 78),Z7072,(R u65 Z845 65)⟩,⟨(R u15 Z1565 15),(R (R (R Z4860 u14 14) u78 78) u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2405 15),(R Z5492 u112 112),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u64 Z3173 64),Z6218,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3527,Z6484,(R u4 Z157 4)⟩,⟨Z1093,Z4334,Z7262,Z1093⟩,⟨(R Z1839 u40 40),(R Z5152 u106 106),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2680,Z5723,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z377 68),Z3715,Z6716,(R u68 Z377 68)⟩,⟨Z1308,Z4642,Z7512,Z1308⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5289 u87 87),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u53 Z2821 53),Z5823,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z595,Z3879,Z6942,Z595⟩,⟨(R u96 Z1425 96),(R (R Z4791 u14 14) u78 78),Z7760,(R u96 Z1425 96)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5398 u112 112),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u57 Z3002 57),Z6064,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z903,Z4132,Z7120,Z903⟩,⟨(R u96 Z1635 96),(R (R Z4880 u14 14) u78 78),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u15 Z2421 15),Z5529,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3256,Z6284,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3568,Z6538,(R u68 Z173 68)⟩,⟨Z1126,Z4377,Z7304,Z1126⟩,⟨(R u53 Z1888 53),Z5186,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2722 53),Z5745,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3739,Z6793,(R u65 Z430 65)⟩,⟨Z1339,Z4688,Z7549,Z1339⟩,⟨(R Z2131 u106 106),Z5316,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2914 57),Z5855,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R (R Z3982 u14 14) u78 78) u87 87),Z6982,(R u15 Z707 15)⟩,⟨Z1471,(R (R Z4810 u14 14) u78 78),Z7844,Z1471⟩,⟨Z2325,Z5428,Z2325,Z2325⟩,⟨(R u121 Z3040 121),Z6106,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z942,Z4188,Z7149,Z942⟩,⟨(R u65 Z1689 65),(R (R Z4902 u14 14) u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2464 64),(R Z5559 u112 112),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3321,Z6334,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3339,Z6358,(R u1 Z15 1)⟩,⟨(R Z966 u87 87),(R Z4198 u87 87),Z7175,(R Z966 u87 87)⟩,⟨(R u65 Z1703 65),(R Z5062 u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R Z5567 u112 112),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z182 1),Z3577,Z6550,(R u1 Z182 1)⟩,⟨Z1137,(R Z4396 u112 112),Z7350,Z1137⟩,⟨(R u117 Z1907 117),(R Z5194 u87 87),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2728 53),(R Z5755 u106 106),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3776,Z6809,(R Z461 u14 14)⟩,⟨Z1347,Z4702,Z7579,Z1347⟩,⟨Z2149,Z5322,Z2149,Z2149⟩,⟨(R u57 Z2921 57),Z5866,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z3988 u14 14) u78 78),Z6996,(R u15 Z712 15)⟩,⟨Z1481,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1481,Z1481⟩,⟨Z2342,(R Z5447 u112 112),Z2342,Z2342⟩,⟨(R u64 Z3070 64),Z6126,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3418,Z6409,(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z4248 u87 87),Z7198,(R u68 Z1002 68)⟩,⟨Z1765,Z5085,Z1765,Z1765⟩,⟨Z2599,(R Z5671 u106 106),Z2599,Z2599⟩⟩,⟨⟨Z264,Z3613,Z6592,Z264⟩,⟨(R u120 (R u96 Z1223 96) 120),Z4506,Z7414,(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u104 Z1954 104),(R Z5232 u87 87),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2748 117),(R Z5782 u106 106),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z535,Z3801,Z6903,Z535⟩,⟨Z1374,(R (R Z4759 u14 14) u78 78),Z7652,Z1374⟩,⟨Z2219,Z5354,Z2219,Z2219⟩,⟨(R u121 Z2940 121),Z5986,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z729 15),(R (R (R Z4021 u14 14) u78 78) u112 112),Z7038,(R u15 Z729 15)⟩,⟨(R u96 Z1528 96),(R (R Z4847 u14 14) u78 78),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2382,(R Z5474 u112 112),Z2382,Z2382⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6186,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3486,Z6456,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),Z4294,Z7244,(R u117 Z1056 117)⟩,⟨Z1814,Z5112,Z1814,Z1814⟩,⟨Z2648,Z5701,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z340 4),Z3677,Z6646,(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R Z4572 u106 106),Z7479,(R u121 Z1279 121)⟩,⟨(R u104 Z2008 104),(R (R Z5269 u87 87) u106 106),(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u117 Z2784 117),Z5805,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3860,Z6925,(R u4 Z566 4)⟩,⟨Z1394,(R (R (R Z4778 u14 14) u78 78) u87 87),Z7723,Z1394⟩,⟨Z2241,(R Z5379 u106 106),Z2241,Z2241⟩,⟨(R u57 Z2956 57),Z6042,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z871,(R (R Z4044 u14 14) u78 78),Z7085,Z871⟩,⟨(R u15 Z1570 15),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u15 Z2410 15),Z5498,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3204,Z6234,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3538,Z6502,(R u68 Z162 68)⟩,⟨Z1107,Z4346,Z7275,Z1107⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5165 u112 112),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u120 Z2693 120),Z5730,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u1 Z392 1),Z3722,Z6737,(R u1 Z392 1)⟩,⟨Z1319,(R Z4654 u112 112),Z7519,Z1319⟩,⟨Z2083,(R (R Z5297 u87 87) u112 112),Z2083,Z2083⟩,⟨(R u117 Z2843 117),Z5831,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z619,Z3884,Z6950,Z619⟩,⟨(R u96 Z1431 96),(R (R Z4797 u14 14) u78 78),Z7774,(R u96 Z1431 96)⟩,⟨(R (R Z2294 u106 106) u112 112),Z5409,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u57 Z3013 57),Z6074,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z914,Z4154,Z7128,Z914⟩,⟨(R u96 Z1644 96),(R (R (R Z4886 u14 14) u78 78) u112 112),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2448 u112 112),Z5536,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨(R Z3261 u128 128),Z6302,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,Z6368,(R u65 Z21 65)⟩,⟨Z970,(R (R Z4216 u87 87) u106 106),Z7179,Z970⟩,⟨Z1726,(R Z5070 u87 87),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5575,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3582,Z6557,(R u65 Z207 65)⟩,⟨Z1151,Z4400,Z7360,Z1151⟩,⟨(R u117 Z1914 117),(R Z5203 u87 87),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2735 53),(R (R Z5761 u106 106) u112 112),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z469,Z3783,Z6853,Z469⟩,⟨Z1353,Z4722,Z7586,Z1353⟩,⟨Z2159,Z5328,Z2159,Z2159⟩,⟨(R u57 Z2928 57),Z5914,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z3994 u14 14) u78 78),Z7001,(R u15 Z716 15)⟩,⟨Z1495,(R (R Z4820 u14 14) u78 78),Z1495,Z1495⟩,⟨Z2347,(R Z5457 u112 112),Z2347,Z2347⟩,⟨Z3086,Z6136,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3430,Z6416,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z4256,Z7206,(R u68 Z1010 68)⟩,⟨Z1782,(R Z5092 u106 106),Z1782,Z1782⟩,⟨Z2607,Z5682,Z2607,Z2607⟩⟩,⟨⟨(R Z279 u78 78),Z3633,Z6610,(R Z279 u78 78)⟩,⟨Z1235,(R Z4528 u112 112),Z7439,Z1235⟩,⟨(R u104 Z1966 104),(R (R Z5248 u87 87) u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2752 117),(R Z5789 u112 112),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3809,Z6908,(R Z544 u79 79)⟩,⟨Z1378,(R (R Z4763 u14 14) u78 78),Z7688,Z1378⟩,⟨Z2224,Z5362,Z2224,Z2224⟩,⟨(R u121 Z2944 121),Z6000,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4025 u14 14) u78 78),Z7048,(R (R Z784 u14 14) u32 32)⟩,⟨Z1535,(R (R Z4851 u14 14) u78 78),Z1535,Z1535⟩,⟨(R (R Z2398 u78 78) u112 112),Z5480,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6196,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3495,Z6464,(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),Z4308,Z7252,(R u117 Z1069 117)⟩,⟨Z1818,Z5137,Z1818,Z1818⟩,⟨Z2661,(R (R Z5710 u106 106) u112 112),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z361 68),Z3684,Z6679,(R u68 Z361 68)⟩,⟨Z1291,(R Z4585 u106 106),Z7491,Z1291⟩,⟨Z2014,(R Z5277 u87 87),Z2014,Z2014⟩,⟨(R u117 Z2788 117),Z5814,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3868,Z6933,(R u68 Z581 68)⟩,⟨Z1410,(R (R (R Z4783 u14 14) u78 78) u87 87),Z7736,Z1410⟩,⟨Z2248,Z5388,Z2248,Z2248⟩,⟨(R u121 Z2977 121),Z6052,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z885,(R (R Z4048 u14 14) u78 78),Z7096,Z885⟩,⟨(R u96 Z1580 96),(R (R Z4871 u14 14) u78 78),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u15 Z2414 15),Z5506,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3208 u128 128),Z6246,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3543,Z6518,(R u68 Z166 68)⟩,⟨Z1115,Z4358,Z7290,Z1115⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z5173 u112 112),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u120 Z2699 120),(R Z5735 u112 112),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z415 65),Z3727,Z6760,(R u65 Z415 65)⟩,⟨Z1329,(R Z4668 u112 112),Z7527,Z1329⟩,⟨(R u57 Z2093 57),(R Z5304 u87 87),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 Z2892 120),(R Z5838 u112 112),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3890,Z6961,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1438 96),(R (R Z4802 u14 14) u78 78),Z7788,(R u96 Z1438 96)⟩,⟨Z2316,Z5416,Z2316,Z2316⟩,⟨(R u121 Z3027 121),Z6084,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z924,Z4167,Z7134,Z924⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z4891 u14 14) u78 78),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z5545 u106 106),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨(R u64 Z3270 64),Z6310,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,Z6382,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R (R Z4228 u87 87) u112 112),Z7185,(R u4 Z980 4)⟩,⟨Z1736,Z5074,Z1736,Z1736⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5585,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3587,Z6570,(R u65 Z214 65)⟩,⟨Z1182,Z4414,Z7389,Z1182⟩,⟨Z1931,(R Z5210 u87 87),Z1931,Z1931⟩,⟨(R u117 Z2739 117),(R (R Z5769 u106 106) u112 112),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3789,Z6885,(R (R Z491 u78 78) u106 106)⟩,⟨Z1363,Z4730,Z7597,Z1363⟩,⟨Z2196,Z5332,Z2196,Z2196⟩,⟨(R u121 Z2932 121),Z5958,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4006 u14 14) u78 78),Z7007,(R u15 Z720 15)⟩,⟨Z1499,(R (R Z4825 u14 14) u78 78),Z1499,Z1499⟩,⟨Z2351,Z5463,Z2351,Z2351⟩,⟨Z3098,Z6150,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3464,Z6432,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z4268,Z7218,(R u68 Z1016 68)⟩,⟨Z1790,Z5101,Z1790,Z1790⟩,⟨Z2611,(R Z5688 u112 112),Z2611,Z2611⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3642,Z6618,(R (R Z328 u79 79) u87 87)⟩,⟨(R u57 Z1248 57),Z4552,Z7449,(R u57 Z1248 57)⟩,⟨Z1990,(R Z5255 u87 87),Z1990,Z1990⟩,⟨(R u53 Z2760 53),Z5795,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3835,Z6913,(R u4 Z551 4)⟩,⟨Z1385,(R (R (R Z4768 u14 14) u78 78) u87 87),Z7694,Z1385⟩,⟨Z2233,Z5368,Z2233,Z2233⟩,⟨(R u57 Z2948 57),Z6018,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z833,(R (R Z4030 u14 14) u78 78),Z7065,Z833⟩,⟨(R Z1551 u78 78),(R (R Z4857 u14 14) u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2402,Z5487,Z2402,Z2402⟩,⟨Z3158,Z6213,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3501,Z6478,(R u4 Z154 4)⟩,⟨Z1087,Z4316,Z7257,Z1087⟩,⟨(R u4 Z1833 4),Z5143,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2666,(R Z5718 u112 112),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z371 68),Z3710,Z6692,(R u68 Z371 68)⟩,⟨Z1300,Z4610,Z7503,Z1300⟩,⟨Z2023,(R Z5283 u87 87),Z2023,Z2023⟩,⟨(R u53 Z2818 53),(R Z5818 u112 112),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3876,Z6937,(R u68 Z589 68)⟩,⟨(R Z1420 u32 32),(R (R Z4788 u14 14) u78 78),Z7744,(R Z1420 u32 32)⟩,⟨Z2267,Z5395,Z2267,Z2267⟩,⟨Z2999,Z6060,Z2999,Z2999⟩⟩,⟨⟨Z895,Z4127,Z7115,Z895⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R (R Z4876 u14 14) u78 78) u112 112),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2418,Z5524,Z2418,Z2418⟩,⟨(R u64 Z3221 64),Z6260,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3550,Z6533,(R u68 Z170 68)⟩,⟨Z1123,Z4366,Z7298,Z1123⟩,⟨(R u53 Z1879 53),Z5182,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2709 120),Z5741,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3735,Z6781,(R u65 Z424 65)⟩,⟨Z1336,Z4682,Z7536,Z1336⟩,⟨(R u121 Z2125 121),(R Z5312 u87 87),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 (R u104 Z2901 104) 120),(R Z5846 u112 112),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z3977 u14 14) u78 78),Z6968,(R Z650 u78 78)⟩,⟨Z1450,(R (R (R Z4806 u14 14) u78 78) u112 112),Z7794,Z1450⟩,⟨Z2321,Z5423,Z2321,Z2321⟩,⟨(R u121 Z3037 121),Z6092,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z938,Z4182,Z7141,Z938⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z4896 u14 14) u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2458,Z5553,Z2458,Z2458⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z6318,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3412,Z6394,(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R Z4236 u87 87),Z7192,(R u4 Z987 4)⟩,⟨Z1761,Z5079,Z1761,Z1761⟩,⟨Z2581,Z5658,Z2581,Z2581⟩⟩,⟨⟨Z228,Z3594,Z6584,Z228⟩,⟨(R (R Z1208 u32 32) u56 56),Z4470,Z7401,(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z1948 u40 40),(R Z5220 u87 87),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2743 117),(R Z5774 u106 106),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3794,Z6896,(R u15 Z512 15)⟩,⟨Z1368,(R (R Z4753 u14 14) u78 78),Z7603,Z1368⟩,⟨Z2212,Z5338,Z2212,Z2212⟩,⟨(R u121 Z2936 121),Z5974,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4016 u14 14) u78 78),Z7027,(R u15 Z724 15)⟩,⟨Z1509,(R (R (R Z4842 u14 14) u78 78) u112 112),Z1509,Z1509⟩,⟨Z2359,(R Z5470 u106 106),Z2359,Z2359⟩,⟨Z3102,Z6170,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3471,Z6442,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4286 u112 112),Z7234,(R u53 Z1036 53)⟩,⟨Z1802,Z5106,Z1802,Z1802⟩,⟨Z2635,Z5696,Z2635,Z2635⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3652,Z6638,(R (R Z333 u79 79) u87 87)⟩,⟨(R u121 Z1271 121),(R (R Z4562 u106 106) u112 112),Z7456,(R u121 Z1271 121)⟩,⟨(R Z2002 u40 40),(R Z5262 u87 87),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z5800 u112 112),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z560 4),Z3841,Z6921,(R u4 Z560 4)⟩,⟨Z1390,(R (R (R (R Z4774 u14 14) u78 78) u87 87) u106 106),Z7702,Z1390⟩,⟨Z2237,(R Z5373 u106 106),Z2237,Z2237⟩,⟨(R u57 Z2952 57),Z6032,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4039 u14 14) u78 78),Z7073,(R u65 Z849 65)⟩,⟨Z1566,(R (R (R (R Z4861 u14 14) u78 78) u106 106) u112 112),Z1566,Z1566⟩,⟨Z2406,(R Z5493 u112 112),Z2406,Z2406⟩,⟨(R u64 Z3174 64),Z6220,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3530,Z6486,(R u4 Z158 4)⟩,⟨Z1098,Z4338,Z7263,Z1098⟩,⟨(R u68 Z1848 68),(R Z5154 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2681,Z5724,Z2681,Z2681⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3716,Z6717,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1310,Z4644,Z7513,Z1310⟩,⟨(R u120 (R u104 Z2066 104) 120),(R Z5290 u87 87),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u53 Z2822 53),Z5826,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z599,Z3880,Z6943,Z599⟩,⟨(R u96 Z1426 96),(R (R (R Z4792 u14 14) u78 78) u112 112),Z7763,(R u96 Z1426 96)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5401 u112 112),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 Z3003 57),Z6066,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z905,Z4134,Z7123,Z905⟩,⟨(R u96 Z1637 96),(R (R Z4881 u14 14) u78 78),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2438,Z5530,Z2438,Z2438⟩,⟨Z3257,Z6294,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3570,Z6540,(R u68 Z174 68)⟩,⟨Z1127,Z4378,Z7317,Z1127⟩,⟨(R u53 Z1891 53),Z5190,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2724 53),Z5750,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3741,Z6796,(R u65 Z431 65)⟩,⟨Z1340,Z4690,Z7561,Z1340⟩,⟨Z2138,(R Z5317 u106 106),Z2138,Z2138⟩,⟨(R u57 Z2916 57),Z5856,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R (R Z3984 u14 14) u78 78) u87 87),Z6983,(R u15 Z708 15)⟩,⟨Z1472,(R (R Z4811 u14 14) u78 78),Z7846,Z1472⟩,⟨Z2330,Z5429,Z2330,Z2330⟩,⟨(R u121 Z3041 121),Z6110,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z943,(R Z4190 u87 87),Z7155,Z943⟩,⟨(R u65 Z1692 65),(R (R Z4903 u14 14) u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2466 64),Z5560,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3323,Z6336,Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37733 ok37733)
