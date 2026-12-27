import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s31261 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293473) (lf 8191147086930162090010) (lf 90117)) (node (lf 88255274414891845003001860) (lf 1135026961925505114) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 125356405981236) (lf 1597507) (lf 1597507)) (node (lf 140202699579599) (lf 1022425978875985968) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1138699) (lf 3539277) (lf 8191201135623248773156) (lf 1138699)) (node (lf 11745452171) (lf 12482723868) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 8043744288718243676218) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394278) (lf 8117234002149041668108) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10134659219) (lf 3391869) (lf 8191291226307494019142) (lf 10134659219)) (node (lf 11879686289) (lf 9371765739143089799212) (lf 11879686289) (lf 11879686289)) (node (lf 114912858317001) (lf 9372081009808703979598) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040714415) (lf 8191020979543525720078) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143888236557) (lf 12080021509) (lf 18143888236557) (lf 18143888236557)) (node (lf 11511025036863824265240) (lf 9298086850338686091310) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357961242) (lf 1022431474018287628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105000063196) (lf 828743701202665492) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1597579) (lf 3506477) (lf 999883785980543002) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 15436128358) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369576645) (lf 7896125297933001785398) (lf 15369576645) (lf 15369576645)) (node (lf 53332555800609) (lf 103360737509436) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 81000833945388945089052676) (lf 3277145) (lf 8191201136722760400934) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 14362001436) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 9371972912422530613306) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909411) (lf 6493974566855176880140) (lf 909411) (lf 909411))) (node (node (lf 12147925139) (lf 100064618266629) (lf 12147925139) (lf 12147925139)) (node (lf 12550824099) (lf 8043744281021662281772) (lf 12550824099) (lf 12550824099)) (node (lf 5839151123) (lf 138552827412566) (lf 5839151123) (lf 5839151123)) (node (lf 2023603) (lf 6936723447322287325198) (lf 2023603) (lf 2023603))) (node (node (lf 51129237020685) (lf 918836583665713157) (lf 51129237020685) (lf 51129237020685)) (node (lf 1531963) (lf 126455514972206) (lf 1531963) (lf 1531963)) (node (lf 53332555817037) (lf 1022424877485293588) (lf 53332555817037) (lf 53332555817037)) (node (lf 25770836064) (lf 999880487445659668) (lf 25770836064) (lf 25770836064)))) (node (node (node (lf 319495) (lf 3408183) (lf 7674674284960909033504) (lf 319495)) (node (lf 3825541159) (lf 981879282806915100) (lf 3825541159) (lf 3825541159)) (node (lf 127007486173379) (lf 9371909859828724056118) (lf 127007486173379) (lf 127007486173379)) (node (lf 123709957996704) (lf 1022438074846249028) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 13892722831) (lf 3457381) (lf 8191291214212866113584) (lf 13892722831)) (node (lf 6936768500368374268044) (lf 1144040757645852700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784583) (lf 9371927886321861476428) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859787) (lf 7674638245168773726220) (lf 1859787) (lf 1859787))) (node (node (lf 1253401) (lf 139646432673799) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 9371981911925203976236) (lf 99517816152213) (lf 99517816152213)) (node (lf 14094467220) (lf 8486529217773582450784) (lf 14094467220) (lf 14094467220)) (node (lf 7986798647) (lf 675621313871790100) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966513807) (lf 981896877879017548) (lf 14966513807) (lf 14966513807)) (node (lf 68723570860085) (lf 7527109350565335220276) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101305037) (lf 1022420479841370138) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 828744800714293270) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869320014184452) (lf 3350935) (lf 891800693055733792) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 927840484519739420) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 138550679928886) (lf 5973352521) (lf 5973352521)) (node (lf 130307766132933) (lf 6051171644292049518604) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9731956877) (lf 3391851) (lf 8191246184813662093372) (lf 9731956877)) (node (lf 131403519221927) (lf 6862999537914772619308) (lf 131403519221927) (lf 131403519221927)) (node (lf 113813078204559) (lf 8265123242996786741326) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484301) (lf 8117450174931155845132) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416458905) (lf 11543814188) (lf 12416458905) (lf 12416458905)) (node (lf 34638307581975) (lf 100067235512366) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 139654889193596) (lf 122609976533143) (lf 122609976533143)) (node (lf 16510681272) (lf 7305631310497920057364) (lf 16510681272) (lf 16510681272))) (node (node (lf 1319057) (lf 1135020364855738446) (lf 1319057) (lf 1319057)) (node (lf 1135011022429913260) (lf 8265069185507607035956) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12913153249393756520526) (lf 1044959918857977888) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3227927) (lf 7231844337501482516506) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3260709) (lf 8191183115727181119514) (lf 286731)) (node (lf 125905692598437) (lf 15033475168) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624729795) (lf 138550545711156) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161194702) (lf 1022439173015715888) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 9597722763) (lf 3457359) (lf 936838888352776228) (lf 9597722763)) (node (lf 1417261) (lf 1008918473160097820) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 9298122885732774887482) (lf 14698537163) (lf 14698537163)) (node (lf 13282128667113555558440) (lf 675616915825278988) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403111059) (lf 3506557) (lf 999920069864292440) (lf 10403111059)) (node (lf 3959857203) (lf 8043618180232095678508) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573265) (lf 9298140915524447191126) (lf 123709085573265) (lf 123709085573265)) (node (lf 958547) (lf 693632412101591054) (lf 958547) (lf 958547))) (node (node (lf 33537051025429) (lf 837769595174993974) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416639157) (lf 9298122879135705120814) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350219) (lf 1022399588314824718) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089087) (lf 8117414150532183326740) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3522863) (lf 6936714450018637217824) (lf 7158066364012550996100)) (node (lf 100617059360931) (lf 16912523388) (lf 100617059360931) (lf 100617059360931)) (node (lf 56630687948871) (lf 9371864823832450269238) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510288977) (lf 999902478013808700) (lf 6510288977) (lf 6510288977))) (node (node (lf 774698310208405636) (lf 3391835) (lf 999890383050096678) (lf 774698310208405636)) (node (lf 95119232770189) (lf 14630469660) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 9372080998813587701818) (lf 130306155323589) (lf 130306155323589)) (node (lf 811051) (lf 7674566187574735667212) (lf 811051) (lf 811051))) (node (node (lf 47832447000599) (lf 102263507337244) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538661834773) (lf 9371909854331165917228) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728659) (lf 8486511200076538052698) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 7674638246268285353998) (lf 1859795) (lf 1859795))) (node (node (lf 85837127663781805736280076) (lf 981886979388424197) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550600218) (lf 139649654702126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398229021) (lf 1130494776001740822) (lf 51133398229021) (lf 51133398229021)) (node (lf 3227907) (lf 693636811892932630) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1368199) (lf 3522871) (lf 7305757417884556427296) (lf 1368199)) (node (lf 7046766629) (lf 1135001672419213340) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 9371927874227233570870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811075) (lf 124807858028614) (lf 811075) (lf 811075))) (node (node (lf 7600842263877932630150) (lf 3408231) (lf 8560136028093227171896) (lf 7600842263877932630150)) (node (lf 8707709974640019669132) (lf 6641611587432091074604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232104501263) (lf 9371954907919625748556) (lf 52232104501263) (lf 52232104501263)) (node (lf 1663147) (lf 8191183108030599725068) (lf 1663147) (lf 1663147))) (node (node (lf 5972893719) (lf 819749699107340332) (lf 5972893719) (lf 5972893719)) (node (lf 103915996881045) (lf 6715425586424339398702) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587207) (lf 9298194964217533874272) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023639) (lf 6789095454835348815892) (lf 2023639) (lf 2023639))) (node (node (lf 122056529363086) (lf 13691314252) (lf 122056529363086) (lf 122056529363086)) (node (lf 33538661785629) (lf 102266661453876) (lf 33538661785629) (lf 33538661785629)) (node (lf 1135030266232520908) (lf 1022407286104293408) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3162383) (lf 936831191234363414) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646727) (lf 3293509) (lf 990879885126467616) (lf 1646727)) (node (lf 3020251171) (lf 1135006070465789980) (lf 3020251171) (lf 3020251171)) (node (lf 14027399367) (lf 7896125300132025040954) (lf 14027399367) (lf 14027399367)) (node (lf 1062975421309026468) (lf 639588117061419020) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10805715085) (lf 3285391) (lf 990895278289256508) (lf 10805715085)) (node (lf 1071953480082866318) (lf 8264952087519248678956) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781650092566125297862) (lf 8412724217184495861838) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 8117504218126684389388) (lf 1957999) (lf 1957999))) (node (node (lf 50029725442059) (lf 918829986595848197) (lf 50029725442059) (lf 50029725442059)) (node (lf 101717107859607) (lf 7896044228741662457902) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 1022399588180606988) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007707) (lf 8191075026037589147668) (lf 1007707) (lf 1007707))) (node (node (lf 2617548835) (lf 14362001413) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672815) (lf 8043744285419708792884) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321435) (lf 1022424878559035428) (lf 15101321435) (lf 15101321435)) (node (lf 3162395) (lf 8117288053041151606810) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 891797393312825370) (lf 1204357)) (node (lf 8412526037914533249156) (lf 1035953267547095140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953832472922519257092) (lf 7600896327959819272246) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690018385) (lf 103360737296444) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10403045515) (lf 3293521) (lf 6936768496512700645414) (lf 10403045515)) (node (lf 33538393350157) (lf 963883575726948380) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043708269824413548682) (lf 9298140900131284402234) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638257833) (lf 6789095450437302304780) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 3691405347) (lf 9371783753541599313964) (lf 3691405347) (lf 3691405347)) (node (lf 8265082710607389065360) (lf 123159664394326) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974899) (lf 7674566188674247294990) (lf 974899) (lf 974899))) (node (node (lf 51131384569883) (lf 981884783251111990) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416639129) (lf 9298140893534214635566) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 1022424877082640398) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523604031) (lf 81369766543380) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 565253) (lf 3260721) (lf 6494001599448057430048) (lf 565253)) (node (lf 6715398561535624495238) (lf 17046683655) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821735768226848774) (lf 9298086854736732602422) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025212113) (lf 114355853721662) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 918828891648401540) (lf 3539291) (lf 7674674293757002055728) (lf 918828891648401540)) (node (lf 130304007577765) (lf 1035951066443415580) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 9371873843126332932172) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941731) (lf 6936714439023520940044) (lf 1941731) (lf 1941731))) (node (node (lf 10256777044238889312262) (lf 119852807454725) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 33538661720085) (lf 9298140892434703007788) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569923) (lf 125358956118106) (lf 14698569923) (lf 14698569923)) (node (lf 8389566565) (lf 828740402667782158) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805797007) (lf 1008908580172857402) (lf 10805797007) (lf 10805797007)) (node (lf 1126003273486450858) (lf 7600878312461798129716) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725987057693) (lf 1022424877619511318) (lf 68725987057693) (lf 68725987057693)) (node (lf 3416479) (lf 7674584207470803320854) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335877) (lf 3309881) (lf 8191201133424225517600) (lf 335877)) (node (lf 11342766245) (lf 927837185984806940) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 9298167919530025418806) (lf 1646665) (lf 1646665)) (node (lf 1859779) (lf 999913473130086480) (lf 1859779) (lf 1859779))) (node (node (lf 3288473615) (lf 3539303) (lf 936849883469054008) (lf 3288473615)) (node (lf 26941189316623) (lf 7600842279266732589100) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 138552156323916) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693645) (lf 846753701665669132) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825475609) (lf 918828890909671468) (lf 3825475609) (lf 3825475609)) (node (lf 846776247694688404) (lf 8043591159733843034158) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106488855) (lf 9372081019704308629600) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 693635712381304852) (lf 17114783927) (lf 17114783927))) (node (node (lf 53328528777241) (lf 981897977390645326) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685107381) (lf 7896125296833490157620) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701915) (lf 846764697520144416) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 936831191771381782) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1646725) (lf 3227975) (lf 8191102056431446442020) (lf 1646725)) (node (lf 3959775267) (lf 963870381587218460) (lf 3959775267) (lf 3959775267)) (node (lf 15638077641) (lf 112162668904506) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563847118798886) (lf 5903624713299868942348) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027071633) (lf 3424627) (lf 990900775847247934) (lf 14027071633)) (node (lf 26941189365777) (lf 9371756731943835041836) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781650092566125265038) (lf 125358150811726) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735119) (lf 8191345237617185357836) (lf 8523735119) (lf 8523735119))) (node (node (lf 14698111123) (lf 1135002772669693998) (lf 14698111123) (lf 14698111123)) (node (lf 828762948696850582) (lf 9371783754641110941742) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1549291054346977352) (lf 1022408384273760268) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2056411) (lf 8191093040436098662420) (lf 2056411) (lf 2056411))) (node (node (lf 11476983971) (lf 1144031962022789206) (lf 11476983971) (lf 11476983971)) (node (lf 12685025441) (lf 9371909858729212428340) (lf 12685025441) (lf 12685025441)) (node (lf 140202833862863) (lf 1022420480646676518) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440925) (lf 7674584209669826576410) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 999883785980330010) (lf 1335431)) (node (lf 56628540153895) (lf 15301640199) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758931139) (lf 102266795671606) (lf 13758931139) (lf 13758931139)) (node (lf 53332689952801) (lf 891816086956720188) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 7674674288259443916838) (lf 7453250302387237781643)) (node (lf 90673421184014633310388236) (lf 13825064988) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51132458639373) (lf 9298167921729048674362) (lf 51132458639373) (lf 51132458639373)) (node (lf 893027) (lf 693631314334793740) (lf 893027) (lf 893027))) (node (node (lf 10182728842672787832836) (lf 3539327) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12148170899) (lf 8265069181109560524844) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229187940496) (lf 9371972927815693402198) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 111830139851395718072385586) (lf 738668408375377934) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537319477261) (lf 12214902838) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416622761) (lf 9298167915131978907694) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029609626) (lf 1022405086275698708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204511772894) (lf 8191237155624174780436) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 1613957) (lf 3424565) (lf 7674638256163890004000) (lf 1613957)) (node (lf 8486322024707295297670) (lf 810742494416699420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211393167559) (lf 8412679167994082541622) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709958095056) (lf 122052435230782) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9961593105863934074886) (lf 3514795) (lf 8117414165925346115632) (lf 9961593105863934074886)) (node (lf 103915460010125) (lf 1035953265466703900) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 9371909871923351961676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958115) (lf 6936723446222775697420) (lf 1958115) (lf 1958115))) (node (node (lf 12282159251) (lf 229383) (lf 12282159251) (lf 12282159251)) (node (lf 93091568025196665124454420) (lf 9298167914032467279916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14161584277) (lf 9298194960918998990938) (lf 14161584277) (lf 14161584277)) (node (lf 8523800679) (lf 936826793187852302) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966595727) (lf 1135009369000722437) (lf 14966595727) (lf 14966595727)) (node (lf 1126002723126591642) (lf 8486322028001467220020) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103322218715) (lf 1022439171270885398) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178761) (lf 7674593214670058078230) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598033) (lf 3473723) (lf 999887084515213344) (lf 598033)) (node (lf 11879653541) (lf 1144009971319816220) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 9298185933928534933558) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076773038304280644) (lf 127558583386200) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5435957261) (lf 3260777) (lf 8191345261806441168952) (lf 5435957261)) (node (lf 91277957880799342247591950) (lf 8486285994806401679404) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912858267791) (lf 8265105228598277226574) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315497005) (lf 936825693676224524) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805780631) (lf 1008900883457245228) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930775) (lf 7600878309163263246382) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038389123694614) (lf 139653278580836) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577798329) (lf 6493974571253223391252) (lf 16577798329) (lf 16577798329))) (node (node (lf 1297089471455658000) (lf 13825515598) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 139100906021037) (lf 112162266251316) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232909938767) (lf 1022424878290599968) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293461) (lf 6493974574551758274586) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384601) (lf 3375437) (lf 6936804524210208047140) (lf 1384601)) (node (lf 12550774955) (lf 1144014369366392860) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 8265069188806141919290) (lf 6107537483) (lf 6107537483)) (node (lf 135805324288167) (lf 6936642381429482881036) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1543675923) (lf 3449251) (lf 999913472794427454) (lf 1543675923)) (node (lf 11879702701) (lf 8043600165833586163756) (lf 11879702701) (lf 11879702701)) (node (lf 44535523155985) (lf 9298194954321929224270) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 666610814337318926) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073868947) (lf 981883680853491717) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107986675685179542) (lf 9298077843139431333934) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12691792317210438467608) (lf 1130506869958737932) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389566525) (lf 7674638249566820237332) (lf 8389566525) (lf 8389566525))) (node (node (lf 29140078370853) (lf 14630821978) (lf 29140078370853) (lf 29140078370853)) (node (lf 12617973920) (lf 9371927873127721943092) (lf 12617973920) (lf 12617973920)) (node (lf 140202699612375) (lf 1022431475763118118) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178785) (lf 747682204699901978) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 828746997992718362) (lf 155653)) (node (lf 99517413499043) (lf 1144034161180262490) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 9371972909123995729972) (lf 4765294659) (lf 4765294659)) (node (lf 14967038159) (lf 1022431476434206768) (lf 14967038159) (lf 14967038159))) (node (node (lf 1006739467) (lf 3359055) (lf 936838887815757860) (lf 1006739467)) (node (lf 12550758563) (lf 1135009369000722460) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 8265105217603160948794) (lf 14698520779) (lf 14698520779)) (node (lf 9076843046387410583718) (lf 8191020978444014092300) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403094675) (lf 3416479) (lf 990906273405534288) (lf 10403094675)) (node (lf 797232803100295312) (lf 7527109346167288709164) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085573325) (lf 8265123247394833252438) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144045712428351662) (lf 6051225688587089690638) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 33537319477275) (lf 12080685108) (lf 33537319477275) (lf 33537319477275)) (node (lf 1405154423445192728) (lf 8043744282121173909550) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 104576584825608357357895706) (lf 124803965714444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105000063164) (lf 8191183112428646236180) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1335443) (lf 3522861) (lf 8191345245313766752282) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 1135033558995271782) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15369609413) (lf 8265060179407863906358) (lf 15369609413) (lf 15369609413)) (node (lf 6510321745) (lf 124807186939964) (lf 6510321745) (lf 6510321745))) (node (node (lf 112709673787531) (lf 3293529) (lf 936839987327385638) (lf 112709673787531)) (node (lf 103915728511147) (lf 1144031961552699420) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114897932) (lf 126456320278586) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909387) (lf 6789122472035066576908) (lf 909387) (lf 909387))) (node (node (lf 12147957909) (lf 1105925) (lf 12147957909) (lf 12147957909)) (node (lf 12550824083) (lf 8265105209906579554348) (lf 12550824083) (lf 12550824083)) (node (lf 1761491) (lf 139652339056726) (lf 1761491) (lf 1761491)) (node (lf 2056419) (lf 8117315068041846112270) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569877) (lf 918836587491065914) (lf 51131384569877) (lf 51131384569877)) (node (lf 34638710399003) (lf 9298194936729743179822) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725987057755) (lf 1022431474555158548) (lf 68725987057755) (lf 68725987057755)) (node (lf 25770819680) (lf 8191345242015231868948) (lf 25770819680) (lf 25770819680)))) (node (node (node (lf 581639) (lf 3424567) (lf 828750298272432160) (lf 581639)) (node (lf 7046766631) (lf 1008900880973791260) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044291) (lf 8265123229802647207990) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709823778976) (lf 1022439174357893188) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 11745222795) (lf 3506533) (lf 846777889176649784) (lf 11745222795)) (node (lf 8707709976289488486564) (lf 16912449564) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 8412724216084984234060) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859755) (lf 8191147079233580695564) (lf 1859755) (lf 1859755))) (node (node (lf 1677910037) (lf 139647037456412) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447589) (lf 138550008840236) (lf 103916265447589) (lf 103916265447589)) (node (lf 120960373522580) (lf 125359358771296) (lf 120960373522580) (lf 120960373522580)) (node (lf 7986667575) (lf 5903651739295679725588) (lf 7986667575) (lf 7986667575))) (node (node (lf 87971266216078) (lf 1008918475777507404) (lf 87971266216078) (lf 87971266216078)) (node (lf 33539064438813) (lf 7896044232040197341236) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980386013) (lf 1130506870898262042) (lf 16980386013) (lf 16980386013)) (node (lf 3326217) (lf 8117396137233185439766) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187975) (lf 3547567) (lf 936836689329520672) (lf 1187975)) (node (lf 15637881001) (lf 981883680853491740) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 139650191573046) (lf 7047094345) (lf 7047094345)) (node (lf 128108474179749) (lf 6124958620587021942796) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10805715087) (lf 3457387) (lf 936852082492309564) (lf 10805715087)) (node (lf 131403384938639) (lf 7527082324569524437036) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 119860592590926) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980484269) (lf 8191237151226128269324) (lf 16980484269) (lf 16980484269))) (node (node (lf 828750302635278484) (lf 1135001673023848492) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93696104730989123407855654) (lf 9297978763947629002798) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 138001326563388) (lf 135804116066455) (lf 135804116066455)) (node (lf 1900728) (lf 7674566191972782178324) (lf 1900728) (lf 1900728))) (node (node (lf 15100813457) (lf 1144027563976278094) (lf 15100813457) (lf 15100813457)) (node (lf 34638576148527) (lf 113261777895476) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195735) (lf 1022408385884373028) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277079) (lf 7305631313796454940698) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 846761396502233114) (lf 286739)) (node (lf 125906229502117) (lf 15033171975) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 139650057355316) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 846777891659677752) (lf 1843297) (lf 1843297))) (node (node (lf 10403029131) (lf 3490127) (lf 8191291207615796346916) (lf 10403029131)) (node (lf 26941055131685) (lf 13690830876) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 9371909862027747311674) (lf 13893197963) (lf 13893197963)) (node (lf 1621353596925313064) (lf 5903651734897633214476) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 8264979109117012951084) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556937) (lf 9371927891819419615318) (lf 123709085556937) (lf 123709085556937)) (node (lf 958515) (lf 8191048001141289992206) (lf 958515) (lf 958515))) (node (node (lf 51129237069845) (lf 918834384642424837) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416639129) (lf 9371909855430677545006) (lf 12416639129) (lf 12416639129)) (node (lf 122610379350171) (lf 1022405085873045518) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800687) (lf 8191201126827155750932) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 106501) (lf 3178801) (lf 7674584212968361459744) (lf 106501)) (node (lf 127005338427555) (lf 16912539772) (lf 127005338427555) (lf 127005338427555)) (node (lf 98530627489893313900199942) (lf 7896134305132256542774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332287299617) (lf 1130525564877914172) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918813498284261508) (lf 3440987) (lf 936839987864404006) (lf 918813498284261508)) (node (lf 103915460059277) (lf 1135026961187029020) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724033677) (lf 8043708269816829296716) (lf 114912724033677) (lf 114912724033677)) (node (lf 614443) (lf 720652912099065868) (lf 614443) (lf 614443))) (node (node (lf 10256632912558071889926) (lf 112155286536197) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 33538930286629) (lf 8265123224305089069100) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698602707) (lf 123159932829786) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 8117360104038119899150) (lf 1859763) (lf 1859763))) (node (node (lf 85837127663780156267462668) (lf 981886982274367546) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178115550791936065562) (lf 9372080992216517935150) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718605853) (lf 1022413882503069718) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260675) (lf 7674566193072293806102) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1630343) (lf 3178809) (lf 7674692299359418548256) (lf 1630343)) (node (lf 3825606697) (lf 1144008871808172060) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 8412724203990356328502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811043) (lf 1022439174492110918) (lf 811043) (lf 811043))) (node (node (lf 1187857) (lf 3424615) (lf 936849882932035640) (lf 1187857)) (node (lf 8707709976289488437388) (lf 6715398563727063498796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465414) (lf 125358016593996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023323630321834) (lf 846753699920838668) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214797333) (lf 837764092583575557) (lf 2214797333) (lf 2214797333)) (node (lf 846777897163571364) (lf 6862999539014284247086) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48934106587159) (lf 9371981940512506298464) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023607) (lf 6936669407425293664276) (lf 2023607) (lf 2023607))) (node (node (lf 122056529330318) (lf 1144026463994478597) (lf 122056529330318) (lf 122056529330318)) (node (lf 68723570810925) (lf 9297996781644673400884) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 1022408385615937568) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 990874387568115734) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187973) (lf 3342661) (lf 999887084515426336) (lf 1187973)) (node (lf 3959791659) (lf 1144013269854748700) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 8043699252721969889338) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 7674485122781442850828) (lf 1892455) (lf 1892455))) (node (node (lf 11879456909) (lf 3482023) (lf 999902477678215228) (lf 11879456909)) (node (lf 1071953480082833550) (lf 8486313016404165951532) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8191291231262545068174) (lf 123159127523406) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735143) (lf 8191291194421656813580) (lf 8523735143) (lf 8523735143))) (node (node (lf 50031738724379) (lf 11677319173) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802102669463) (lf 8264979110216524578862) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108003719927611542) (lf 1022401787203895308) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007675) (lf 6936714443421567451156) (lf 1007675) (lf 1007675))) (node (node (lf 11208532131) (lf 14362386518) (lf 11208532131) (lf 11208532131)) (node (lf 1432179320012849198) (lf 8265105214304626065460) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 123710025162959) (lf 1022431475628900388) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244315) (lf 8191075029336124031002) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 936833390257618970) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1035953267681312868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 7896044233139708969014) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6510338137) (lf 882808887701962812) (lf 6510338137) (lf 6510338137))) (node (node (lf 11476787339) (lf 3342673) (lf 8117360117232259432486) (lf 11476787339)) (node (lf 33538124849165) (lf 981897974504865820) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 9371927876426256826426) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 6936669403027247153164) (lf 15638241481) (lf 15638241481))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 7600977387255553949740) (lf 12282405043) (lf 12282405043)) (node (lf 941365585509941392) (lf 9298167937122211463254) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 811091) (lf 8117288046444081840142) (lf 811091) (lf 811091))) (node (node (lf 18143888187405) (lf 1008906381015384118) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622761) (lf 9371927869829187059758) (lf 12416622761) (lf 12416622761)) (node (lf 122610245001371) (lf 1022431474152505358) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457101795695841518534718) (lf 990873288056487956) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1155205) (lf 3309873) (lf 7674593220167616217120) (lf 1155205)) (node (lf 8486285992611741450374) (lf 17046757502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113812943986883) (lf 9371873831031705026614) (lf 113812943986883) (lf 113812943986883)) (node (lf 123710025212065) (lf 124808529051710) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1171471) (lf 3277151) (lf 828759094365454384) (lf 1171471)) (node (lf 103915728511117) (lf 15033171996) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 8265105227498765598796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056429) (lf 738667308863750156) (lf 2056429) (lf 2056429))) (node (node (lf 12282175639) (lf 123154362794012) (lf 12282175639) (lf 12282175639)) (node (lf 93089501971846011145191444) (lf 9371927868729675431980) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14698569875) (lf 9298185953719744233562) (lf 14698569875) (lf 14698569875)) (node (lf 8389566517) (lf 8191183109130111352846) (lf 8389566517) (lf 8389566517))) (node (node (lf 14966595739) (lf 12482723845) (lf 14966595739) (lf 14966595739)) (node (lf 1126003273486450842) (lf 7896026217641687826484) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718491165) (lf 1022425977131155478) (lf 68725718491165) (lf 68725718491165)) (node (lf 3514795) (lf 738672808166719510) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598021) (lf 3359035) (lf 936836688792502304) (lf 598021)) (node (lf 11879653543) (lf 1008901980485435420) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 9371954895824997842998) (lf 4899528773) (lf 4899528773)) (node (lf 1859747) (lf 1022439175163199568) (lf 1859747) (lf 1859747))) (node (node (lf 5435957263) (lf 3178857) (lf 8191291218610912624696) (lf 5435957263)) (node (lf 34637904994319) (lf 7895990184446622285868) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300615) (lf 139651667968076) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315693613) (lf 8117414146134136815628) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972959257) (lf 963864887183458348) (lf 5972959257) (lf 5972959257)) (node (lf 846777897163456660) (lf 8264952088618760306734) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 47834326425623) (lf 126459138850916) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 8117261028144852451348) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297054836503805968) (lf 1008919572671741957) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12685107373) (lf 8265060178308352278580) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001999) (lf 1022420480244023328) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178773) (lf 8191291199919214952470) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253521) (lf 3260743) (lf 7305703376888051138596) (lf 1253521)) (node (lf 3959775243) (lf 1008906378532012060) (lf 3959775243) (lf 3959775243)) (node (lf 1044949476249747652) (lf 9298077849736501100602) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108203214782563297027211302) (lf 6051198665889813790732) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14027202705) (lf 3473779) (lf 999907975236206654) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 6863008545114027376684) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092016033906830) (lf 9298185947122674466894) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735087) (lf 6051198666989325418510) (lf 8523735087) (lf 8523735087))) (node (node (lf 12550627467) (lf 1144009971924451374) (lf 12550627467) (lf 12550627467)) (node (lf 1107986675685277862) (lf 8265060175009817395246) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12691792317210438467608) (lf 1022413881831981068) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056379) (lf 747678906165018644) (lf 2056379) (lf 2056379))) (node (node (lf 12013854883) (lf 1008926169741606917) (lf 12013854883) (lf 12013854883)) (node (lf 12416589985) (lf 8265123228703135580212) (lf 12416589985) (lf 12416589985)) (node (lf 15101321423) (lf 1130506871703568422) (lf 15101321423) (lf 15101321423)) (node (lf 3473693) (lf 738675007189975066) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3375405) (lf 8191246166121964421146) (lf 1597575)) (node (lf 56628540203047) (lf 1135032458745249797) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369543875) (lf 9297996782744185028662) (lf 15369543875) (lf 15369543875)) (node (lf 6510338081) (lf 1022425979681292348) (lf 6510338081) (lf 6510338081))) (node (node (lf 1155085) (lf 3178841) (lf 828753596807315494) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 1144027563506122780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947140) (lf 9371954898024021098554) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007725) (lf 8117261023746805940236) (lf 1007725) (lf 1007725))) (node (node (lf 10182836929063844724740) (lf 3178881) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550856883) (lf 8486430109994477797420) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 126458199326806) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 7674584203072756809742) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521677) (lf 1135007169977434117) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622745) (lf 9371954891426951331886) (lf 12416622745) (lf 12416622745)) (node (lf 9224362949183415074970) (lf 846758100450377748) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204511707358) (lf 8191246162823429537812) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1105927) (lf 3473717) (lf 792721501253402656) (lf 1105927)) (node (lf 1384489) (lf 819749693805658140) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 8486466144289054965814) (lf 127007486189767) (lf 127007486189767)) (node (lf 1013431976714698912) (lf 1022425980218163268) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9731956875) (lf 3375461) (lf 8191201142220318539824) (lf 9731956875)) (node (lf 130304812884133) (lf 15301640220) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 8265123241897275113548) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056431) (lf 747674508118507532) (lf 2056431) (lf 2056431))) (node (node (lf 14429642899) (lf 1105948) (lf 14429642899) (lf 14429642899)) (node (lf 101716973740197) (lf 9371954890327439704108) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832672917) (lf 138553095848026) (lf 14832672917) (lf 14832672917)) (node (lf 8523800663) (lf 990869989521604622) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111055) (lf 1135009369739460666) (lf 10403111055) (lf 10403111055)) (node (lf 1548349) (lf 100067638165556) (lf 1548349) (lf 1548349)) (node (lf 14832853197) (lf 1022405086678351898) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 6936768487716607623190) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335897) (lf 3506491) (lf 7305793446681575456800) (lf 335897)) (node (lf 12416524453) (lf 819754091852234780) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 9371972910223507357750) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076773038304280612) (lf 999920070199853148) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288604689) (lf 3309929) (lf 990895278289043516) (lf 3288604689)) (node (lf 91277957943849737030778894) (lf 95669054717996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131406606508239) (lf 117661569302606) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980484325) (lf 76971720032268) (lf 16980484325) (lf 16980484325))) (node (node (lf 12416393367) (lf 1026915279751708677) (lf 12416393367) (lf 12416393367)) (node (lf 31339772698647) (lf 7896026214343152943150) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631495) (lf 9372081021903331885156) (lf 122609976631495) (lf 122609976631495)) (node (lf 2015464) (lf 6789122476433113088020) (lf 2015464) (lf 2015464))) (node (node (lf 1297089471455625232) (lf 13825064967) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685058221) (lf 9371864822732938641460) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 1022425977802244128) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326229) (lf 6789122479731647971354) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646745) (lf 3440973) (lf 828752497295687716) (lf 1646745)) (node (lf 11611234443) (lf 927843783054671900) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 113262180548666) (lf 6107553867) (lf 6107553867)) (node (lf 128108608413863) (lf 666609714825691148) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812111379) (lf 3187075) (lf 120952453791806) (lf 1812111379)) (node (lf 11879702697) (lf 8264961094718503436332) (lf 11879702697) (lf 11879702697)) (node (lf 101553310987325458780586000) (lf 9371981930616901648462) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 7305577264003856629774) (lf 16040911023) (lf 16040911023))) (node (node (lf 120409073868939) (lf 1008905279020367877) (lf 120409073868939) (lf 120409073868939)) (node (lf 1107986125593821334) (lf 9371864819434403758126) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1549291054346862616) (lf 124803965501452) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 8389369917) (lf 8191147083631627206676) (lf 8389369917) (lf 8389369917))) (node (node (lf 55528894341157) (lf 14630469639) (lf 55528894341157) (lf 55528894341157)) (node (lf 12617908384) (lf 123157382692916) (lf 12617908384) (lf 12617908384)) (node (lf 14967070935) (lf 124805710544934) (lf 14967070935) (lf 14967070935)) (node (lf 3211553) (lf 8191102050933888303130) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 548871) (lf 3178789) (lf 7674674281662374150170) (lf 548871)) (node (lf 125905692565667) (lf 1026943867054456837) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 126455917625396) (lf 13356277955) (lf 13356277955)) (node (lf 17114587351) (lf 124806381633584) (lf 17114587351) (lf 17114587351))) (node (node (lf 1812045835) (lf 3408207) (lf 90165859565604) (lf 1812045835)) (node (lf 12550758539) (lf 1144016568389681180) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 8412679170193105797178) (lf 13758980235) (lf 13758980235)) (node (lf 9076870067985174806694) (lf 6936651388628737638412) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013707411) (lf 3441021) (lf 999913472794493008) (lf 12013707411)) (node (lf 1466419) (lf 7600896322462261133356) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 8412697199984778100822) (lf 114912858316945) (lf 114912858316945)) (node (lf 974965) (lf 6125012664882062114830) (lf 974965) (lf 974965))) (node (node (lf 51129505521691) (lf 1135006070465789957) (lf 51129505521691) (lf 51129505521691)) (node (lf 1405154423310975000) (lf 8265105211006091182126) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 104576584816600607743361050) (lf 1022439170599796748) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 139104999932092) (lf 846758097967349780) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1597587) (lf 3440943) (lf 6125057710773940551712) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1144040758250029158) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 8412634131997808754742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332555735073) (lf 138001326473276) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 112711552835723) (lf 3342681) (lf 91265371193382) (lf 112711552835723)) (node (lf 97318390292621) (lf 1008926169741606940) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 138550948364346) (lf 114912724082885) (lf 114912724082885)) (node (lf 909355) (lf 6936696424625011425292) (lf 909355) (lf 909355))) (node (node (lf 810731505810817156) (lf 94560953008133) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6863008549520194945170) (lf 8486466138791496826924) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794259) (lf 9372081014206750490710) (lf 1794259) (lf 1794259)) (node (lf 2056403) (lf 8191102044336818536462) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569869) (lf 963872580610506757) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665770) (lf 9371981913024715604014) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555816989) (lf 1022405086409916438) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162371) (lf 5903651740395191353366) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171591) (lf 3473719) (lf 8191183119025716002848) (lf 1171591)) (node (lf 3288670245) (lf 1035922479140667420) (lf 3288670245) (lf 3288670245)) (node (lf 127008023109831) (lf 119858981978166) (lf 127008023109831) (lf 127008023109831)) (node (lf 827491) (lf 1044959921273897028) (lf 827491) (lf 827491))) (node (node (lf 13892706443) (lf 3539301) (lf 8117414170323392626744) (lf 13892706443)) (node (lf 8707655931444491223180) (lf 17046683676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 61029271347279) (lf 123158993305676) (lf 61029271347279) (lf 61029271347279)) (node (lf 2056395) (lf 7674674273965792755724) (lf 2056395) (lf 2056395))) (node (node (lf 2214797335) (lf 810742494416699397) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447573) (lf 139649520484396) (lf 103916265447573) (lf 103916265447573)) (node (lf 14765555860) (lf 9371972933313251541088) (lf 14765555860) (lf 14765555860)) (node (lf 2089207) (lf 6051225691885624573972) (lf 2089207) (lf 2089207))) (node (node (lf 999887088542466190) (lf 13690830853) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 68723570860077) (lf 8043618184630142189620) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218701) (lf 1022424877887946778) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195149) (lf 846759197478977558) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253511) (lf 3178821) (lf 8117504229121800667168) (lf 1253511)) (node (lf 1400875) (lf 1008905279020367900) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 9372080996614564446262) (lf 7047159881) (lf 7047159881)) (node (lf 1062977070778040516) (lf 6493893502061884063756) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 11879456911) (lf 3506539) (lf 8117504244514963456060) (lf 11879456911)) (node (lf 792729753094504590) (lf 7896017206044386557996) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 122609439662223) (lf 9298140911126400680014) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906480301) (lf 7674737324360576057356) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269787) (lf 1144008872412823596) (lf 1269787) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 7527109347266800336942) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553951430) (lf 1022395190134030348) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1024123) (lf 720657310145576980) (lf 1024123) (lf 1024123))) (node (node (lf 1843361) (lf 981902375437156438) (lf 1843361) (lf 1843361)) (node (lf 69823216705591) (lf 9298086853637220974644) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195727) (lf 846766896543399972) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 7674566195271317061658) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 8117414153830718210074) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 15033491552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 9372080995515052818484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051161) (lf 1130506872911527992) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 11476770955) (lf 3244369) (lf 999889283538681892) (lf 11476770955)) (node (lf 33538393350181) (lf 1135019264605519900) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504387) (lf 8265123232001670463546) (lf 14698504387) (lf 14698504387)) (node (lf 15638257893) (lf 6051225687487578062860) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 102266124582956) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556881) (lf 8412724221582542372950) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 6125039686479826386958) (lf 974947) (lf 974947))) (node (node (lf 33537051025421) (lf 918834388467810358) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515703) (lf 8265123225404600696878) (lf 1515703) (lf 1515703)) (node (lf 121510733439131) (lf 1022413881966198798) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800639) (lf 891794094777942036) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 172037) (lf 3211569) (lf 738678305724858400) (lf 172037)) (node (lf 127005875298467) (lf 17046683653) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 8265069186607118663734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510288929) (lf 1044938474623098940) (lf 6510288929) (lf 6510288929))) (node (node (lf 7527046280383705464964) (lf 3473755) (lf 8191291208715307974694) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 1144034160575987740) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 113263388508236) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133264657432618) (lf 8117288045344570212364) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10256777027746147745798) (lf 113254932381701) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538930286613) (lf 8486484153190006341676) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 9298167939321234718810) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 8191147080333092323342) (lf 1728691) (lf 1728691))) (node (node (lf 85837127663781805736230924) (lf 1008908577555300357) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124557991190806554) (lf 6863008549512073887796) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057741) (lf 846759199962005526) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293443) (lf 8117288050842128351254) (lf 3293443) (lf 3293443)))) (node (node (node (lf 139271) (lf 3211577) (lf 846764696781946912) (lf 139271)) (node (lf 7046832169) (lf 810743593928343580) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 8486511180285328752694) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1876195) (lf 124808529117264) (lf 1876195) (lf 1876195))) (node (node (lf 1140973581) (lf 3457383) (lf 999900278654746680) (lf 1140973581)) (node (lf 1433647) (lf 6862972516317008347180) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 9371972922318135263308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 7305757406889440149516) (lf 1941613) (lf 1941613))) (node (node (lf 3825410069) (lf 837764097616855084) (lf 3825410069) (lf 3825410069)) (node (lf 846777897163571348) (lf 7527082325669036064814) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 52232775721031) (lf 138553498501216) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 693635710636474388) (lf 17114783975) (lf 17114783975))) (node (node (lf 122056126677134) (lf 963883578881130574) (lf 122056126677134) (lf 122056126677134)) (node (lf 68723570810909) (lf 9371783757939645825076) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690034775) (lf 1022413883174158368) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 999881586957074454) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253509) (lf 3162439) (lf 8191345248612301635616) (lf 1253509)) (node (lf 3020251147) (lf 837769590141796380) (lf 3020251147) (lf 3020251147)) (node (lf 14027399365) (lf 8265060181606887161914) (lf 14027399365) (lf 14027399365)) (node (lf 57731273252903) (lf 8190993956846249820172) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940557) (lf 3359091) (lf 8191345264005464424508) (lf 14026940557)) (node (lf 1071952929991475342) (lf 98967589650476) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781587041621250719886) (lf 9298167932724164952142) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927759) (lf 990868890010189836) (lf 7449927759) (lf 7449927759))) (node (node (lf 10404368996933625331722) (lf 11678031918) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 100617327796375) (lf 102266258800686) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553853078) (lf 1022405085738827788) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072827) (lf 738671706910261268) (lf 2072827) (lf 2072827))) (node (node (lf 11476967587) (lf 14362402902) (lf 11476967587) (lf 11476967587)) (node (lf 12685090993) (lf 117659824472116) (lf 12685090993) (lf 12685090993)) (node (lf 140202833862871) (lf 124805576327204) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277083) (lf 6936714446720102334490) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 84668301426714) (lf 1138823)) (node (lf 8412526040113757855876) (lf 15301640197) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940561512800755716) (lf 8043618185729653817398) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 53332690018337) (lf 1022424880169648188) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 11476885643) (lf 3424599) (lf 8191147093527231856678) (lf 11476885643)) (node (lf 90671650296583557193433100) (lf 1008919572671741980) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 8412724206189379584058) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 693631312589963276) (lf 15638241449) (lf 15638241449))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 112161729380396) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322190992) (lf 9371954913417183887446) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811059) (lf 8191075022739054264334) (lf 811059) (lf 811059))) (node (node (lf 33537319477269) (lf 1008906381149601846) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622745) (lf 8412724199592309817390) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 124804099932174) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1148555360443678942) (lf 999880487445446676) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1220741) (lf 3326257) (lf 747685504979615776) (lf 1220741)) (node (lf 8486322021408760414342) (lf 1144052852273938437) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118210990497987) (lf 8043744286519220420662) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025113761) (lf 114357464334398) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9961448974183116652550) (lf 3318163) (lf 7305757426680649449520) (lf 9961448974183116652550)) (node (lf 130304812916909) (lf 1135030259721961500) (lf 130304812916909) (lf 130304812916909)) (node (lf 8117504253868195217548) (lf 8486466156383682871372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941707) (lf 7674584201973245181964) (lf 1941707) (lf 1941707))) (node (node (lf 14429659287) (lf 229381) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337380) (lf 8486511174787770613804) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832787653) (lf 9371972930014716657754) (lf 14832787653) (lf 14832787653)) (node (lf 7852564533) (lf 8117414147233648443406) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805764239) (lf 12483338298) (lf 10805764239) (lf 10805764239)) (node (lf 1126003273486385306) (lf 8043600170231632674868) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101305051) (lf 1022431474689376278) (lf 15101305051) (lf 15101305051)) (node (lf 3547567) (lf 8191093041535610290198) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204817) (lf 3391803) (lf 87966836310048) (lf 204817)) (node (lf 12416524455) (lf 1035923578652311580) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 8486529194683838267446) (lf 5436416071) (lf 5436416071)) (node (lf 1876069) (lf 124809334456408) (lf 1876069) (lf 1876069))) (node (node (lf 2214731789) (lf 3211625) (lf 990893079266000952) (lf 2214731789)) (node (lf 34637770711055) (lf 8043564137036567134252) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945543) (lf 9372081008709192351820) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389501005) (lf 8191201122429109239820) (lf 8389501005) (lf 8389501005))) (node (node (lf 5973155865) (lf 981879282806915077) (lf 5973155865) (lf 5973155865)) (node (lf 1499191) (lf 98967723868206) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 9371981942711529554020) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 8191048004439824875540) (lf 16577781943) (lf 16577781943))) (node (node (lf 10625756950164750401552) (lf 1026933971449659397) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 16980091067) (lf 8412634130898297126964) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701911) (lf 1130506871300915232) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 999881586957287446) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384593) (lf 3293511) (lf 7674638258362913259556) (lf 1384593)) (node (lf 11745468587) (lf 1035927976698888220) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 9371864826031473524794) (lf 1663051) (lf 1663051)) (node (lf 131407277777095) (lf 6493920523659648335884) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7674638256168252850316) (lf 3506547) (lf 114355115524158) (lf 7674638256168252850316)) (node (lf 1369121227842846736) (lf 7527091331768779194412) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1712209) (lf 9371972923417646891086) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 6124985643284297842702) (lf 7449731119) (lf 7449731119))) (node (node (lf 14698111115) (lf 837768490630152197) (lf 14698111115) (lf 14698111115)) (node (lf 1107986675685277846) (lf 8412634127599762243630) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1549291054346977304) (lf 846753702403866636) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2072701) (lf 7674593213570546450452) (lf 2072701) (lf 2072701))) (node (node (lf 8338730055520019054755) (lf 1008926172358901850) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103366442483872) (lf 119858847760436) (lf 103366442483872) (lf 103366442483872)) (node (lf 17114603743) (lf 124805710331942) (lf 17114603743) (lf 17114603743)) (node (lf 3490077) (lf 8191093043734633545754) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3440941) (lf 936833390794637338) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1135032459483644004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758963909) (lf 9371783759039157452854) (lf 13758963909) (lf 13758963909)) (node (lf 53332555800657) (lf 936852083230507068) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 42334217805837) (lf 3211609) (lf 846767993571999782) (lf 42334217805837)) (node (lf 90673421238057828838834188) (lf 981902372551442460) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344237589254090412032012) (lf 125356808634426) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893003) (lf 8191048000041778364428) (lf 893003) (lf 893003))) (node (node (lf 10182836931263069331460) (lf 3244417) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12282388643) (lf 113261241024556) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 9298194958719975735382) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 738668410120208398) (lf 2023651) (lf 2023651))) (node (node (lf 51131384602653) (lf 1135007170716205110) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515689) (lf 8486529190285791756334) (lf 1515689) (lf 1515689)) (node (lf 9224371956382669815962) (lf 1022420479438716948) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1148555360443678942) (lf 936830092259754004) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 122887) (lf 3506485) (lf 8191147090228696973344) (lf 122887)) (node (lf 2751782949) (lf 837764092583575580) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 117659958689846) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709958095008) (lf 1022431477776384068) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 96216999387275) (lf 3391845) (lf 990888681219276848) (lf 96216999387275)) (node (lf 130303739076749) (lf 1144039658134208540) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 119860458373196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958091) (lf 747674509863337996) (lf 1958091) (lf 1958091))) (node (node (lf 14429905047) (lf 138546786828293) (lf 14429905047) (lf 14429905047)) (node (lf 101716973740181) (lf 125355869110316) (lf 101716973740181) (lf 101716973740181)) (node (lf 14765670596) (lf 139652607492186) (lf 14765670596) (lf 14765670596)) (node (lf 8523800631) (lf 990869989521817614) (lf 8523800631) (lf 8523800631))) (node (node (lf 14966546583) (lf 1144016568389681157) (lf 14966546583) (lf 14966546583)) (node (lf 33539064504365) (lf 9297978767246163886132) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353243) (lf 1022413882771505178) (lf 16980353243) (lf 16980353243)) (node (lf 3227913) (lf 6936804516513626652694) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598041) (lf 3522875) (lf 8191237162221244547104) (lf 598041)) (node (lf 15637749925) (lf 837768490630152220) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 126456051843126) (lf 5973286981) (lf 5973286981)) (node (lf 107598382910851810972958756) (lf 999920071810465884) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 5436088337) (lf 3342697) (lf 999902477678002236) (lf 5436088337)) (node (lf 97318524510351) (lf 9371729710346070769708) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609573945487) (lf 9298122896727891165262) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906676941) (lf 990868890009976844) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805780629) (lf 1026915281966759980) (lf 10805780629) (lf 10805780629)) (node (lf 34638307680295) (lf 8264961095818015064110) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631447) (lf 138553901154406) (lf 122609976631447) (lf 122609976631447)) (node (lf 16510681272) (lf 6936696429023057936404) (lf 16510681272) (lf 16510681272))) (node (node (lf 10625756950164750401552) (lf 13825531982) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 16980091061) (lf 7896134304032744914996) (lf 16980091061) (lf 16980091061)) (node (lf 69825364451407) (lf 1022431475360464928) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 6936696432321592819738) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646761) (lf 3457357) (lf 846766894060372004) (lf 1646761)) (node (lf 11745452195) (lf 963872580610506780) (lf 11745452195) (lf 11745452195)) (node (lf 6107521091) (lf 9298086856935755857978) (lf 6107521091) (lf 6107521091)) (node (lf 135805189808295) (lf 7674512144379207122956) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812127763) (lf 3219847) (lf 122052099637310) (lf 1812127763)) (node (lf 11879702673) (lf 8486322023603420708908) (lf 11879702673) (lf 11879702673)) (node (lf 12396644407632502259728) (lf 138552290541646) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114718415) (lf 7674512145478718750734) (lf 17114718415) (lf 17114718415))) (node (node (lf 981886983751221386) (lf 1008905281637974068) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1515577) (lf 8265069182209072152622) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1022424876948422668) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 828743699457835028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88253503491431971867082756) (lf 14630838362) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12349472928) (lf 9298167918430513791028) (lf 12349472928) (lf 12349472928)) (node (lf 14967070927) (lf 846773493613166640) (lf 14967070927) (lf 14967070927)) (node (lf 3244321) (lf 792718200973688858) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155659) (lf 3195173) (lf 828746999737548826) (lf 155659)) (node (lf 125906229436579) (lf 15033171973) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624713411) (lf 9298194940028278063156) (lf 13624713411) (lf 13624713411)) (node (lf 17114587343) (lf 1022438073504071728) (lf 17114587343) (lf 17114587343))) (node (node (lf 1812062219) (lf 3440975) (lf 999889283538468900) (lf 1812062219)) (node (lf 6862972516324592599178) (lf 981896874993221660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 117660227125306) (lf 13893198019) (lf 13893198019)) (node (lf 1908841) (lf 7674521151578461880332) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 3473789) (lf 8191345275000580702288) (lf 14161191059)) (node (lf 3691421747) (lf 7896044227642150830124) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573321) (lf 119861129461846) (lf 123709085573321) (lf 123709085573321)) (node (lf 958563) (lf 6493947546356924235790) (lf 958563) (lf 958563))) (node (node (lf 15944730714125) (lf 1135006071204577332) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639157) (lf 117659421818926) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825607806998102042) (lf 1044959917515800588) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1139548160517701820) (lf 846758099712180244) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597603) (lf 3457327) (lf 6493992592248802672672) (lf 1597603)) (node (lf 127004935774371) (lf 16912449541) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630279) (lf 112162400469046) (lf 1630279) (lf 1630279)) (node (lf 6510321697) (lf 990895278759051324) (lf 6510321697) (lf 6510321697))) (node (node (lf 112711552868493) (lf 3359067) (lf 990883183661137958) (lf 112711552868493)) (node (lf 103915460059301) (lf 1026940568519524380) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301381) (lf 139650460008506) (lf 121510062301381) (lf 121510062301381)) (node (lf 811083) (lf 720652910354235404) (lf 811083) (lf 811083))) (node (node (lf 1237015) (lf 102258473926661) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 117659287601196) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 8412724223781565628506) (lf 1728707) (lf 1728707)) (node (lf 2056371) (lf 6936768483318561112078) (lf 2056371) (lf 2056371))) (node (node (lf 85837127537679366701088780) (lf 963872583764852794) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 94905178124558541550665754) (lf 138550143057966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605901) (lf 1022408384944848918) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195139) (lf 693636810148102166) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1237127) (lf 3506487) (lf 846764695037116448) (lf 1237127)) (node (lf 3825541157) (lf 11543085084) (lf 3825541157) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 9298140897932261146678) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 843875) (lf 1022431477910601798) (lf 843875) (lf 843875))) (node (node (lf 13892968591) (lf 3359079) (lf 8191201146618365050936) (lf 13892968591)) (node (lf 8707709976289488486540) (lf 1144052852273938460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784527) (lf 9298167931624653324364) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056363) (lf 828739303156154380) (lf 2056363) (lf 2056363))) (node (node (lf 3825410071) (lf 810742499852582956) (lf 3825410071) (lf 3825410071)) (node (lf 101716973625493) (lf 9372080991117006307372) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 126458870415456) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 6493947549655459119124) (lf 2023655) (lf 2023655))) (node (node (lf 122056529363094) (lf 13691297868) (lf 122056529363094) (lf 122056529363094)) (node (lf 68723570860061) (lf 8264979113515059462196) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980353229) (lf 1022431474957811738) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 8117414151631694954518) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384583) (lf 3195205) (lf 8191291205416773091360) (lf 1384583)) (node (lf 3154485291) (lf 12080021532) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 7600977394952135344186) (lf 13490512069) (lf 13490512069)) (node (lf 1062977070778040484) (lf 6936615359831718608908) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 14026940559) (lf 3539307) (lf 8191291220809935880252) (lf 14026940559)) (node (lf 1071953480082866342) (lf 8043591158634331406380) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 131405532684431) (lf 9371927887421373104206) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135037413527748780) (lf 936825694213242892) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 50029725442067) (lf 837765192095219717) (lf 50029725442067) (lf 50029725442067)) (node (lf 101717107957911) (lf 7600896323561772761134) (lf 101717107957911) (lf 101717107957911)) (node (lf 999917328870719638) (lf 1022398488668962828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1040507) (lf 8117288049742616723476) (lf 1040507) (lf 1040507))) (node (node (lf 15100813457) (lf 1008923973335646294) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705583) (lf 9371873829932193398836) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862875) (lf 1022420480512458788) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326231) (lf 720660608680460314) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 8191201130125690634266) (lf 1138821)) (node (lf 8412490009117514285188) (lf 1144037459715145824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 7527109351664846848054) (lf 1613893) (lf 1613893)) (node (lf 6510338141) (lf 1022424879901212728) (lf 6510338141) (lf 6510338141))) (node (node (lf 13624254603) (lf 3260753) (lf 8191345250811324891172) (lf 13624254603)) (node (lf 26941055082509) (lf 1144026463994478620) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 119859250413626) (lf 14698504331) (lf 14698504331)) (node (lf 15638257865) (lf 6493947545257412608012) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 9297996777246626889772) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322191048) (lf 8486511197877514797142) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974931) (lf 6493974567954688507918) (lf 974931) (lf 974931))) (node (node (lf 51129237069837) (lf 963870384741597238) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416639145) (lf 119858445107246) (lf 12416639145) (lf 12416639145)) (node (lf 121510733373595) (lf 846754801915494414) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523735103) (lf 936830091722735636) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 303109) (lf 3244337) (lf 8191093047033168429088) (lf 303109)) (node (lf 127005875364007) (lf 17046741118) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 113261912113206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510223393) (lf 124807723647038) (lf 6510223393) (lf 6510223393))) (node (node (lf 918828891447050372) (lf 3490139) (lf 999890383050309670) (lf 918828891447050372)) (node (lf 97318390243469) (lf 1026943867054456860) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 9298086866831360507980) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958125) (lf 8191075021639542636556) (lf 1958125) (lf 1958125))) (node (node (lf 84023517546404981246148614) (lf 117656804573212) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 119858310889516) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 9371954915616207143002) (lf 14430134419) (lf 14430134419)) (node (lf 1126035161941164210) (lf 7674674275065304383502) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10805797015) (lf 1008908580038639674) (lf 10805797015) (lf 10805797015)) (node (lf 103916399648939) (lf 7527091336166825705524) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555702301) (lf 124804636590102) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326211) (lf 6936714444521079078934) (lf 3326211) (lf 3326211)))) (node (node (node (lf 139269) (lf 3277113) (lf 8117414157129253093408) (lf 139269)) (node (lf 7046897705) (lf 819750793317302300) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 123157516910646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892579) (lf 990906273875329104) (lf 1892579) (lf 1892579))) (node (node (lf 2214731791) (lf 3506535) (lf 891813887195267128) (lf 2214731791)) (node (lf 34637904994343) (lf 7527055302971760164908) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929432590) (lf 126457528238156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501029) (lf 7674692288364302270476) (lf 8389501029) (lf 8389501029))) (node (node (lf 5972893717) (lf 918828887084204037) (lf 5972893717) (lf 5972893717)) (node (lf 828761849185206420) (lf 7896017207143898185774) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232775720983) (lf 139653010145376) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783959) (lf 7674539170375017906196) (lf 17114783959) (lf 17114783959))) (node (node (lf 1318945) (lf 981897974504865797) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 7600977391653600460852) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690034767) (lf 1022418281220735008) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 8117459187627968741398) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384581) (lf 3211591) (lf 6936723459416915230756) (lf 1384581)) (node (lf 3959808043) (lf 927841584031383580) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 8412634134196832010298) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798918) (lf 5682263784414951669772) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879587985) (lf 3391859) (lf 936857579513495614) (lf 11879587985)) (node (lf 1450033) (lf 9297969755648862617644) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 9371954909019137376334) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927727) (lf 999876089399148556) (lf 7449927727) (lf 7449927727))) (node (node (lf 12550627475) (lf 1135002771930857477) (lf 12550627475) (lf 12550627475)) (node (lf 135801968320663) (lf 9297996778346138517550) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1022407284762116108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 7231862348601457147924) (lf 2089211) (lf 2089211))) (node (node (lf 12013838499) (lf 1135024762163740677) (lf 12013838499) (lf 12013838499)) (node (lf 12685090977) (lf 9298122882434240004148) (lf 12685090977) (lf 12685090977)) (node (lf 15101321431) (lf 846767996055027750) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 738675005445144602) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 990876586591371290) (lf 1204359)) (node (lf 1368103) (lf 15301910628) (lf 1368103) (lf 1368103)) (node (lf 13490495683) (lf 8264979114614571089974) (lf 13490495683) (lf 13490495683)) (node (lf 6510338129) (lf 1130511271226540092) (lf 6510338129) (lf 6510338129))) (node (node (lf 13624369291) (lf 3473751) (lf 6936804525309719674918) (lf 13624369291)) (node (lf 90673421238059478307651620) (lf 1035941170838618140) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140365) (lf 123157785346106) (lf 51132727140365) (lf 51132727140365)) (node (lf 1049465172316979368) (lf 7674539165976971395084) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 9371864818334892130348) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229322158224) (lf 125358687682646) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 679987) (lf 6936714440123032567822) (lf 679987) (lf 679987))) (node (node (lf 51129505521685) (lf 12214255621) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515701) (lf 123156980039726) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029675162) (lf 1022401787740766228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204511772910) (lf 8117450179329202356244) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1351813) (lf 3375413) (lf 8191102054232423186464) (lf 1351813)) (node (lf 8486322024707362447494) (lf 783720896249823260) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 127007083520195) (lf 8265105215404137693238) (lf 127007083520195) (lf 127007083520195)) (node (lf 123709890896033) (lf 138003473989694) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9961593089371192508422) (lf 3342687) (lf 846773492874969136) (lf 9961593089371192508422)) (node (lf 130304007577741) (lf 1144037459110920220) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 117661435084876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941675) (lf 8191093036038052151308) (lf 1941675) (lf 1941675))) (node (node (lf 118209782161559) (lf 1089564) (lf 118209782161559) (lf 118209782161559)) (node (lf 93091568007182266614972436) (lf 123156845821996) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832787605) (lf 126458467762266) (lf 14832787605) (lf 14832787605)) (node (lf 2023543) (lf 8191201123528620867598) (lf 2023543) (lf 2023543))) (node (node (lf 14966595735) (lf 12483354682) (lf 14966595735) (lf 14966595735)) (node (lf 9224218816401005428890) (lf 8264961099116549947444) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709890977997) (lf 124804636803094) (lf 123709890977997) (lf 123709890977997)) (node (lf 3383707) (lf 6936723451720333836310) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335889) (lf 3440955) (lf 990879885126254624) (lf 335889)) (node (lf 15637749927) (lf 11677319196) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 125356540198966) (lf 5973286983) (lf 5973286983)) (node (lf 57731139018789) (lf 124809468690520) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473613) (lf 3228009) (lf 999900278654959672) (lf 3288473613)) (node (lf 91277957943850287122169894) (lf 8264925065921484406828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 8043744299713359953998) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389500973) (lf 891789696731430924) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268893333) (lf 981879285692973100) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930791) (lf 9371756733043346669614) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151174) (lf 138553766936676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 6051252713483388846100) (lf 16577650871) (lf 16577650871))) (node (node (lf 1297089471455658008) (lf 13825064965) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 139100906021045) (lf 8486421107193269551156) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701903) (lf 124805307678752) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277077) (lf 6051252716781923729434) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646737) (lf 3342663) (lf 8191147092427720228900) (lf 1646737)) (node (lf 11611234467) (lf 12214255644) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 8043708259921224646714) (lf 5302231115) (lf 5302231115)) (node (lf 131407277777063) (lf 6789068428839538032652) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1204243) (lf 3252619) (lf 990906273405468734) (lf 1204243)) (node (lf 1369121227708629008) (lf 7896026213243641315372) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 53331750412365) (lf 126457662455886) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 6789068429939049660430) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698373275) (lf 918833285130780677) (lf 14698373275) (lf 14698373275)) (node (lf 9076626847213796245654) (lf 112161863598126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549287205854838808) (lf 1022420478901846028) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8389566557) (lf 792714902438805524) (lf 8389566557) (lf 8389566557))) (node (node (lf 1351717) (lf 14630469637) (lf 1351717) (lf 1351717)) (node (lf 12617973936) (lf 9298140896832749518900) (lf 12617973936) (lf 12617973936)) (node (lf 122610245099727) (lf 1022424878693253158) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522845) (lf 6494001596149522546714) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335435) (lf 3457325) (lf 8191291202118238208026) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 15435874309) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 7600977392753112088630) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321753) (lf 1022431477239513148) (lf 6510321753) (lf 6510321753))) (node (node (lf 80999653353768227677749252) (lf 3227993) (lf 8117414160427787976742) (lf 80999653353768227677749252)) (node (lf 90673421238059478307602444) (lf 1008923970718318620) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 9298185936127558189114) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 892971) (lf 6051252709085342334988) (lf 892971) (lf 892971))) (node (node (lf 10268876947) (lf 98965106622469) (lf 10268876947) (lf 10268876947)) (node (lf 12282388627) (lf 9371873825534146887724) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 9371981935014948159574) (lf 5839151171) (lf 5839151171)) (node (lf 2023635) (lf 8191093037137563779086) (lf 2023635) (lf 2023635))) (node (node (lf 33537050976269) (lf 1144014369970962486) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515673) (lf 125356003328046) (lf 1515673) (lf 1515673)) (node (lf 1810525) (lf 1130506870495608852) (lf 1810525) (lf 1810525)) (node (lf 8523849825) (lf 8191291198819703324692) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 188423) (lf 3522869) (lf 828750296527601696) (lf 188423)) (node (lf 3288670247) (lf 963864884028997660) (lf 3288670247) (lf 3288670247)) (node (lf 118211393151171) (lf 9298122883533751631926) (lf 118211393151171) (lf 118211393151171)) (node (lf 1013431976714698912) (lf 124807723810884) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11745239183) (lf 3424613) (lf 936845485422542896) (lf 11745239183)) (node (lf 130304812884109) (lf 15435874332) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 9298140910026889052236) (lf 1695823) (lf 1695823)) (node (lf 1958059) (lf 792710504392294412) (lf 1958059) (lf 1958059))) (node (node (lf 7896026202252887867526) (lf 138547525812252) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996995749) (lf 126455380754476) (lf 103915996995749) (lf 103915996995749)) (node (lf 14765670548) (lf 9372081016405773746266) (lf 14765670548) (lf 14765670548)) (node (lf 7986798679) (lf 7674521155976508391444) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966546575) (lf 981896874993221637) (lf 14966546575) (lf 14966546575)) (node (lf 33539064504349) (lf 9371765743541136310324) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766861) (lf 846761398985261082) (lf 139103053766861) (lf 139103053766861)) (node (lf 3260681) (lf 7674674279463350894614) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598057) (lf 3309887) (lf 7674737335355692335136) (lf 598057)) (node (lf 12416589993) (lf 918833285130780700) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 9371981917422762115126) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076771388835266596) (lf 5903597691702104670220) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5436219409) (lf 3359083) (lf 8117459208518689669180) (lf 5436219409)) (node (lf 97318524477583) (lf 6715425585324827770924) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439695047) (lf 9371909873022863589454) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906676909) (lf 999876089398935564) (lf 15906676909) (lf 15906676909))) (node (node (lf 12416393365) (lf 11543085061) (lf 12416393365) (lf 12416393365)) (node (lf 30239992635415) (lf 8486322024702932336686) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 139653412798566) (lf 118211661586583) (lf 118211661586583)) (node (lf 2015416) (lf 720657308400746516) (lf 2015416) (lf 2015416))) (node (node (lf 1319065) (lf 1135020364117164037) (lf 1319065) (lf 1319065)) (node (lf 16980091053) (lf 8043708256622689763380) (lf 16980091053) (lf 16980091053)) (node (lf 69825364418639) (lf 124805307891744) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211543) (lf 720660606935629850) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7379454317793767374980) (lf 3490125) (lf 846766895805202468) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 1008908577555300380) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 9371873833230728282170) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266394310) (lf 666609716570521612) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5570224147) (lf 3375485) (lf 999920069864292414) (lf 5570224147)) (node (lf 11879686313) (lf 100067101294636) (lf 11879686313) (lf 11879686313)) (node (lf 12396644407632368042000) (lf 139651802185806) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718383) (lf 666610816082149390) (lf 17114718383) (lf 17114718383))) (node (node (lf 18143888236565) (lf 1026919677798285317) (lf 18143888236565) (lf 18143888236565)) (node (lf 31339772813337) (lf 113261375242286) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357961290) (lf 1022425976460066828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104127525053) (lf 7674674278363839266836) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88255274378863047984037892) (lf 1135026961187028997) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103366442483872) (lf 9371954894725486215220) (lf 103366442483872) (lf 103366442483872)) (node (lf 17114587355) (lf 1022424879364341808) (lf 17114587355) (lf 17114587355)) (node (lf 3277089) (lf 7674638252865355120666) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p31261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45c63b79170a45b217443188b0a4571dbc3a686f70f2d470e3b891c2a3831db48e0520da41a1e5a44ac8f911294436292910ca45322e4445516f8ed605ac2d4916ea44f218c42e4845908a233647588cca38f1dac1f291c6a44b454c47f52238e3e1e72910c51d0b9a15fa441c90f1105473632391cca43f10a4337521d864214f420c8028a43716bc36c809d2291486621184baa3bb1dcc8ee46bb86361aea90bc47f09654856237807ea233120c29285bb0b35445e3b99117076e4464190832323c51fa647d87e8a4271ffc908c7bf00c1445e3b986c905060a1488b48e191c2240c442520f9146214645a88508f6f1edc40d520d8e420ec28f0c5c307aa4782471c8e30d5947863b9878492031dcc3968321064647842ce43b98ee6165c39683b88f631ec4480520b863620a21dac77304fe0ed2904c0c709dd481e21184b2a40b148c2b452038e5a14fa453c90f114d48062229112a3ff086c85451fd8ee60c6c1d851fb8ee60c6c1d951f98a4e14a401451f78ee61e728fac773077147ce3b9817723b115b63ab813d06f5159e2b6871f0acd47c610d90a6a35b05fc8d644878916121c01446738c8e19ca8f7c47f232d1e563a78794a3db095c12886668467193c329823291bf1edc46f86aca3d717bc32051e98efa1ab447f890f11bd479e43f88b9104147963b983b48f671ecc45748a9920622a28f1c48f23c312340144485890a120401445938b2622a28efd1cf1225477618d83b8a3b719443298028a3b314ac2fd859c90fb23ac43e51978dca465a8ebc64d0db6199a8eac0c704fe0ba28e9c64d0dbe465a414c757027a0dd23dac7b51051474641291cf91f2232a890d1210d5947362148672912f23344758896a3971ab445688eb11c51aee35f86bb076147263b4826f07ce05ac894d1290f25471e18783a4a38b09bc18783aca38716f43c051c18b861e028dfc57f093e46f6453890f10f146ee453890f11fd209e4758826a37308c437d8234a36f012411886fb22f546d63a5838d0ec146ce1c18061109e1efe47487bea3630c7c397810d06e919de202844885c3012433b82e1046546be01b825103d60842054c033056602a28d6c14b01f6045c0eb91ab8faa46a647e87fa820f14ac2cb4105820e041439751a7862a0ec28d2c31306e9444e3aa9112a34711a426b8512a0c31c843968564a0bf417c830845520c5417e22b846120bd468601a815f00fd462e33d846b2315467e0f5820ea33b012c204847f088d46668cc919b089a112c26a84050965466e23384690965466626f9110a32f1dcc13c86caa32b1be423f86caa04b08fc1229024a31701248c551938092095403f5191820604928c7c10302be04928c6c2750dca120c365518b846a009c225518988d2135428b5187809611ac03f5185806646028c1c2b922f946060818347024945fe8be80ab0dca0b0a8bec0330151201e47e8806a2f301248bc517b84a201240f58234a2f308d4009807e90db23ec43651778ede1d148b851758a1601fa8b9c76510a6216c3db87b311fe22bc2c085830e121a743be51718dfe1e5a89ec76b08f205ac89e87b710a6229c8b7c3ab0e2e161289ec7ef10f244f40d4516d8eda1b6c3c1516b873a0e7c03f5169871a0fe28b3c47100fd45968b1877d11fe1edc42988ed074a1aa438c51638d321a7c38c83a522c323c447c8856a2bf05dc89851518b6a18f289dc5250b6a1dc42f2913a8a2b207443d912d0d5612820d3cd5f034e34dc3cf8d5d0a2a2cfe2de8b3ea26721fc35687b311c92cfe3b887810d6a44ca28acabf0f3e35743b8860b144205d428a85bd22a21e0467b86e30dc22cfc0578ccf0a1e02742d784f71dd1457604e8eeaa2b716f48a851598e0213ca8abc7490ac945560b881750051454e4878852a2a317f48a5c7710a4a16522c9c7b11221145630584830912163c2c98ccf19ee16bc2eb84f7220e143e28780770a29452627b8477093d445688a859c834f069c6af51318ee609e41e983b4a25b1b648965129a25e0ea2893c6450e6a1b4c89451258ee60f543c186b70761069e55f91250f6e21e43f785a50ba21e7c6ae876d224e328c898914b0d6e1b3437086e3076a333c59f816508f202740d3913d8c5e127a893cabf0ece05ac89388af0f66216c89e9151229144f61dd913ca2a30c241878c0518ba453e1c3914d8e961d7a8a4c767074e0eac1f383e504d62e8462e8b3f05f20e341ef83f6a24f1db42c18479224e333a892c5a50ba21d9c42988a722922cfc8928ca3078605ac13583ab0e2e1602892c79f1aba1db42e887672262452c35b86e1076a333c0b29124a2971dcc3cf91310f0635728a4c79f1aba451e3b686e307be1e0a8a2c31506a119963268664a2871f8447b87cc834f06a40d3913d079204546518c0522830c5489fc397069944f63b683c3167e1b8c3c1513b8912165289cc7710a5617dc244859ca26f082c89ac64d084619a2899c5250b3544c63cf83d51ab944be488885592062152896c09d053944ae18483a4a25307ec32f51278dc2171c3c0512588f2160a891c6ad1222448648188e08f371dbc3cd511f861e0eaa88ec31b064208d2486c90f1219446e3d98916a233166c39683b6a22f166c88ac5310a6600a2889c64f0df608bc34251118812113a887c7510f3944362de8594a217174c23b84290995) (ReplayFast.packedGroup 6 0xf8c8e248d982be46021d4c76b075119663228658822f00b408b466f8c8e19ba0ffc02f03fd0806017820083fb00bc0fe441180621042209c0310825027e015809e814300ac050412f807e04ba096c03f025904c601f8130825700fc095411b805a046a05ac03d016902de01e80b6817300f405c421f8082087a110c04104410876020821c844b0104112411d805a047220ac0310829088e0208222823300b408c48d78ed6447a216c043085910be021842e8857010c2154431808610c2338c6470ce122f648188bc8f87243c3e148c7921e231a3d5c8e90f5520564748814901323a440448b991d22362418c8e910611f3e47487ce911f23a4447487391d221ca3d4c8f70f5121c647b88d6902723dc40947e191ee1f82431c8f710e121264318848907f218c41f482390c6208a3fbc8630fed226645c889890ff22e443f47f591721fd245fc8eb11c520e647c8838916f23e445f486190c222da435c86110d5236e43088dc914b2184452489390c2224a43bc86110ed22d645a88da90bf22d442f4833916a20ca40bc8b5102d202e45a880a8f4f23f43d3486791fa219a3d2c8fb0f49203e47d880e8e3323d438c48e591e61c623e1c8ed0e311ab647386ac8f83239435640618f8601823ddc7c100c11ee63dd80608f5f1ee4030400d8f5e00323d5c7ab00191eb63d6800c8f531ea400647a78f4e0032894c3e70de61d9c0b5826f2251217642e886312321e4a1d2c76b07490eb63b583ac874f1dac1d343ab8ed60eaa3bec7650ef91e4e3b387928b071da42c145878ed2161a2bfc7690afd16063b485808b0b1da42c2465b8c8a196a32ec6450cb9197e322865e8813012c2045231809648c23cac76f0f290b8612982e0a36f09448db51b9809246e2054c0eb015147b632691ec8cef012c33b51d58e0247528ecc77123b1041e3b88106a34f1dcc8d3519f84a2467a8c7c035231d462e12b918aa32300d48c8518582be4612118c049046108d602482348473012411c444b8096112a227c04b089d11260258448888f012c223444d80961132888c04b22211e663b787988f2f1dbc3cb479d8ede1e72887c76f221d08de0248236841f00dc107511d809244722ccc7710b31165e3b885968b3b1dc42ce45958ee216522cdc7710b3544363b8910c8f0b1db43c240af806602ba055c033015507d632981f4881b19442064125806a0492064c04501911a163278684827f011c09f40ad806602b2058c0330161199e32686668d07193c34146818c9e1a0233fc64f0cfd083601b820c842b00dc10a4211806e0842109c0370425109601c842487631dcc1d843b38ee60eca1dbc773076d19a632686688f0f1db43c347838eda1e0a3c0c76d0f014ace3b292b2a2331dc488c4233809208ca470c8e10d594b0e3b787450f2d1e963d2800ca5831a1c3b1440b88961944205872ea57f1b0c14282830e5e14b6296852f00514af695d904b0c52413295dc62f0c5a438a95cc6c30d8202648ed511b8dd619c2445c7670de213343c9911b11151026269840908914ade38e875aa56b1b4c0fd8296a5671da43b38d3ea5631bbc39c8792a55f194c361821105890e4623b84f709990dde1c8813706ed4ab63a4875ea5571bcc3758ba2a4af00842459256a553148c2a052a782fe064c74d45358a6a1cba952c5250e5d4a8e951819703363a0a951cfa303263bc2950d02f1ed20cbc822529f808e01241bd4e6d9e163c040c38e6ca53b1d2c099c39102660dd294dc39706a54a5e32386ef0e824a5a93ec74b24f94a660f283fca52f086c33851b3829a46ca429c035007215123dbc7b710a54a5632288bb106e196c19a868706fa1d72949d28d1e9541e683c8faf06b641ba948c83b103f23ac40f4fd9830e36ea7accfd91eb2061c750512b84de44aa151c2a30d954a3e28e85db0b0122264758888a51b4a2c75281871fb94a2e0bf81931d254a2610b82e6a4f300d401b9278a50f0c9439752858ed609bc1f183a4a5070cd4460c8c111d620ea940c82710b145868b08718a4ff09fc176527d871a0dca93dc38d07f9232e3a4875a910f232c47c8886a4f30e5c1a7527791d6230293ac6eb0cdd1ef647b87bd00c148e627e923900c149ce45f88f9120949c60ad807ea4df076c927d24f0af149b6922875ea4d7226c3eec8fb0fb949a646688aca48b058492248ef920623bc38c524d83aa49343f05267913a1f5647e87d4a4cb0f04585526395e20f04588526188ba15ea92fc7fd03b9497607c812ca4b7496c2e685cf0ba2337a92dd25b19de176468a525b8bb6177466c4d0399c2177c68152599a16174c6734cd78baa175c66b51a99aa234b42ed8d128f8b46a43e25257889613ca92ac3e916dd210e47c8842a4a71cd4478c8f911e21c6244fc8f7113d49463fc87c991f61f22927c89f249b23dc3fe5235a49a48d4684524d8bb6177c672524b919a2162924c3e318c9225e39f8557112e19ba923c8fd0f894916077807ea4870f141e08946a48303c403f4d058ba23412420c855108148fe2bd87bf80c21efc4505239a4721ef291ec46102a618ac2bd84ff2477227c91cc8f7111948de02282ec915f1cec2ed851d0b0222bc45c885b122e0ea43528792a3931bcc39d91c8a46b177466e5233875248b42c352318a56102c22352238ee216642cb86bd244548be20584050a79)) (q (ReplayFast.packedGroup 6 0x4aa254c66109521092273c67509ce1122a1ec0d5005600fc07c87b90faa50daa1dc16101c64852a1cc4710a3150de0c98118a86b03ec0bf811889e321dc3f344eb89d613c2a19c0f30a3150c60768516a85f04ac005821ca85b11ac22652d389064b4aa15c71f0a7d50a635786bd09714e8e37293a2a84f21ac3ed542580fa01d428b542386264ff2a10c7510f310de63aa86fb045e1a021b8c3790e420dc2a0fc14f01f21544097541d89b20322a0dc8cd11c9043e087872ea83303e408c541786920fd2a0ac117000e027aa09c0750d2d504607d8187023122ce3e788b2a81f13542b084468fb30cbc3ec540d811602aa3ecc05d00be080408e880b0fb1502e1ad81e90441502604180b70142491c3e55407812a05f2a02c0fd02da04b43f087eaa80712242fe859ca803096410853ff84b6083a9fec74b06e54fee2d385ab1511485601c92149b53010401f8da8970717445c153f9a3f215029fbc0d1019e40e29fac087016d3c3e06e80d31e1d3dbe0168031005e3dba72cce491bf619b472c53f38f7622d434553f18a5a15a290fc467243d07f60f481fca7df0abc1074d059a32341468653ed84f247929f5c09d03594fa63a588f8a7cf09fc8ee53e58f3e2b0a9f1c3ef0ebd4f8607480b0a7bf1d1c3af53dd8df21b2a9edc0e101614f663798792a7af0f5c18a87830d6e0eda487c4f72436243c9eac88310f14f1e37e93c6a78b0c6c9e293c6a7a709fc8fa53d188f212829e5d21127954f3e3798b96a79b2fec6a181fb166d4f2e450857687b31b8c1ec8782a79331ec27b8c70a78f1d443cb53c58d7e47d29e1c31b0e5d4f0637c8753088a19fa9dfc3d506360ec435b87828cb707ec39a865aa77b1aac1d653bb8e221e4a9dcc79f192d4ede1e088f2a76b0c4c1a653b3948e4dac53353b18e964e7a9d7c38707f14eb61e99342a2370f5488d8782a7571d449cf53a9878e0f0453353a7871a4ab29d2c27505d14e8e13a86caa74307ec19a536d8daa4db29cfc38d0ebd4e76291872ea7370c5495f91a6a73311ec37a84d0a6b70f1c0b5935a91fb0fa447e53978ea61cba9cac6a70afd4dae39986d726d54e4e3439296a7230224014538f87a21e6c35f91a6a71b1d1c342538b8de62e82457c16b115d4e263a39372a70f4b64174538587a20fe29c1c3d127030e5c1fc537f85f20fea9bec74926e54c563999314a6f70fe41fd839f264249d29bcc5230ad54dde9158d5ca6eb1d149b9535f861e4d7a8ddc6d523754dce1cb875ea6e31afc99a536f8416199a9b6c6d7162921163a0821b252e21141b1536b87961df29b4c6470e8223c2910c6f524414d9e14291e4a6cb11ec23c8caca6c709fc99a53618f8623fa909d21303a54d7e1838bc8a6bb0c3c1d3535ba2e60e9a9acd35918120efc6525359879a0f1c5e4535784aa08da88dc6af0d6e446a9aad355079a0f245a1535598120f3c57653538a4614fa9a8c4190a794d3e0398518a69b0c541a642bb85761b2a9a5c6df0cd14d2618483aaa68f09ac1d453458e021b2a9a1c27907614d0618a872ea67f1934397533d84f24cd299dc28326730a148fc52a589064a92341c7470d054cde3fa81a8a66b0f448d353338d1a4b42886d10d0d6a470a998c74d265f1bdc3ce488d90c62232996c01f06491a0e3468682a6471ecc2c046838cfe1a0c35786fb23db47b49918230a657149429e53298e8e1a3436d916d0eba199c1ef83dd073a07bc10646e78dce1b2a993c747264b1a343ad532383d6199a96ec405088d17162e292dca6431a3c3ad40bd850202f4174531f8b861e1298ec25704614c6e95884250a82057c98cc105067a049298bc7450f314c561e6877ca6271a1c988c7450eb54c3e36d8780a61b11ac3ad530b8d261d6a20fc6dd083e1992984c8a9255d4c1e2de8784a60b1ecc38c53038db619928f4c47723d14c0697f875a8a13142432041e783ce45aa97fc2630d2d4bf617482eb04fa08d297dc557112a22aa97cc8330f754bde0af8124a5eb09fc1d852f3a376160a978c6fd25854bbe0fd920ca5db1a1c3ad52eb820a04928ddd1bb0ef94ba629285bb25cf108c29e52e58f4e1f2a971c7dd0f5d4b862e084230a4614f2903c50308fe1b742e09206a5bf1b7490352dd8dc21e0296dc6b50f014b5e39f92d712294b6617e82fb00fd4b5e46692c111d54b562d0847911c54b4e2dd914aa54f168495352d18dba108c33252cfa52a0fda966c4f7121d4b2e36d91c0a593222445652c78dc21e0a3cac6fd0f294b1628c80f101e60ff2958c6e10b8e1e02957c51d0b4e4a9e23c857ea54b16dc2ca51e98eca09bc1e391e8a52b098434b528f8d5e1e5a945c47b0afd49d618082ff00fd49762f192578a561652922c6cf0ef948f613783aca4671d1437e879ca443099c45f44eb8d7a13aa90fc405089548763a2875ea41b1cd494a51c58646487289ec5a9227946fe3b59232a3331da48df51658eca45928c0c64d255d45fe00a9256912f191c44b516f88f245ba457c76b115d44563b89114a2c700cc8bf469b8d36458a895c0dd2479447e39f921ea2371dbc906510b80964662487c6ed2215240e323911a91fb1d9c95843778e920dda47dc71f0ebd23e63b892a491ef065c95348f5832a4a2a479c76b225523b601f925c91d7191c93a48e984be4912473c767251d238e3b4922091bb) (ReplayFast.packedGroup 6 0x4d063b99340ab9311dc24d5361a62a0c1c9b055c78ca2193c394871d0aca57162348448ab87033ca605143a7ea03f48a142eb8f921f7405b800702550b9617586bf05c957063468378ab7f0c541e8913eab5756ac25955bd86364eb2addc20503e956e61e28a7eab6f476c202872f064200a21bac31b06e956d618d92f4ab670efc1d355b181d256be045917c86eb0e341ba55ad84f60262ad5c6e522fa12d2ad4c71f0eb5569e2cd81b30b29495e2fd9256ab4b17fc3cc5419828650622bcc8a10af102b625580acab47020cad151358dba44d2ad1c0cd01410aa615486caab4307a410e559f810e5562acec60b0af5111e23484d9088d15de2098867113a15daa95c54f0aed0b2e076952a85830b0435b82ca821f044408753f9803a005c008802327f1566e3ac872e825f04bcaccc4f1085d450e8a1812aab2f1d1c3ad55958cf208d23cac42f0f2a104aac9c67b04695646235844aab1f03a425780aaaa27544c0e9558d81d202aaac5c1172356074aac4c0e922f9561e2558510ab0b0214050524d828a4934096558384c601faac0c5250b35214642887e4aaff020cabec0cd016d55ee04480e1015555e625580aaaaef09748c355758a4a165aab9c011002e01faab8c1ef06490056007801500fd50569239414aadf101c212556d91de2324339433b86760842ab5c6f90d0155a61a292f6a86b052ca1a5567822214940be5565868a463aab1c08d011e1b2a907c57b241e0e12ab0c6630849557e26380b6aabb0b5405a54bb84a252eaaadc7fd03a5556626180b6aa7300b4a9c5557880619b4216555581c245f2aa9c03301d201fa3cac86710dd18063008794aaa317f42ca429f8aa204b214ac2950d3e0a7a927d24f03a953ae40b822085bb036ca75409381260b74064554f832e04660ea91ab0231553623384e525b9459e0799166aa97021c05a48f591ea39bc0c18e78aa930b0c16480eb0155551e04891daa9b7549ca6d554587125382aa1c0cf1b255506394840f0a8154fe0a180f9025554f638e872b036a0deaa9dc33103f954e690887d7023154de01b8033059154d606a9533810a027aa98c0df01a2364aa97c5c7084954b60dc82ecaa5712b40554dc1806200bc6f44d9d9b3a06540c18d969b3b36740bf8dc0aa53035406e8d80a82b1f54a0a5527802a018c0555525868e5382a91c0890191395e72b8e4d0c2a394a72bc62b0c32395aa90cdd902fe3712a8fc8bf10b20eaaa8ec7f510b5546e096926b0ae554660669210aa2f464403294dc8f8b06043e2551182ae5442a8ac7c901691f1606a8085013e1f140ea5513a87e1fe2a88c10102495386326865329c1543e8a98836aa1b0074055550b8cae3762a84c145025953e638e87290c9e19442b5856909aa1122a7bd4f729f1541e1d586ab0b095416326865304ba0842a81d4fb1bb154060b594ff8b9a53f628e8580a9f718bc71e54f99bba18a46ef54f78c5a18bc72654f588da1092a79c35b1b49537601a94dca9e31c743958374a9df03b42558518a9db244442a83a680cf1934327806900ce1a5aa75c7bd298153a638e84710eb5539e38e930ca9cb203c3d754e382ea05c48ed54e184b60842a6fc7350cae0cd2681c78924b6340a725ce4b1cae15446dc54dd8206536e04591daa9b3193432794d780f601e434b54d59162489c1d354d388f6160aa68c47101e6145aa67c5db0ba2320aa66cc810baa32323dfc7bf0ae5532e35786b705d1532643988a0a98f07cc19254c58dbe1992a61c55f0ac61cbaa60c7fd03b552fe12a8234a97b19ec33e875aa97707ac10654b981d645f275cc2d521213a1675c83611d0952de10891af04ba1a02a5ac32129670a0c1d854b182ba0492a57c685263a19faa56c66904ba1992a55cfed1d62061c7b5506f8dca0b227d7d07d20de0d847d754a981e203cc1fd50819daa420414790baa94f011c02281cca94b05dca50c9012941528e24185b70b3152860bb949f23e924063968900a93f1b241418285222952762418594a937193c3a9939ca9331504257853ea92f0f5c3c154958e960dd28ddd2af0b4e46ea88fc647223d524e2fa9316a3ef1bf430391f6a9230c1c3a187c2920316742478900a91f14ac2b2525f8f7a497aa46c74b2785522e23b84caa3e747cc0bb86c923e9522604591e4a90f05dc1d9548587aa47f28cac64f23294f0e3b993c28bc7120c8ec41078bc6041aa41c5e3254948ce3a9867e91cb22fc47245f18be248caa40c1e30a1151fe2f3879ca8fb097410a547b8a7a151438f852928f34bdc3af54778b8651d61ee8784a8e71c7c293875b28e311bc212546f8d1a1d82a36c88909951d463b7875128d70c4c397546984d60e92a33c26b146d51960f58230a6731cb4a239339076d44de3729136a8c7120c2468424a8c31064206545f8e420d2aa2ec71f26e5516e36e84b30976199407686950d2601faa2cc2cb058e080c13d8028a34b0e248d254578846150a9b7c6df26dd4e6e3b9939aa8ab069c6a34849a52e086c468884906c9514e287851901ce13ca9eec2d5043946762258447233a4f72a28c13f289f0434085872ea74711fc38093a2a89b21dc3e8544b8456512637d82e6a71b1abc35e84b6897b4e3434b44b5897a1ad425a544786420a0c1db5445901621a2171c2e32745510e336821ea8831b7c333543f8fba))) (q (q (ReplayFast.packedGroup 6 0x1adca4b56c38da61f02aebd5d702f95636045958cad830c2419c56bf88d21462b5ec1fb0cb623064608338aa1f0c2413581fb0756543c19c56bba2a659427b5c1fb07923daaa8ed51d03555ae6063870122de1b2417456b7a2a622eab5ac313070e0dcab59c6f508ee237ab58d3a507c15abe8b083aaad5b031c0e556ab8e5a0c7c246859cad5309bc1d5544984ea0be4a245617ac2e5a3403f56018c8e5802b53c25306055a963ab852b027a17ec2b4431f863a0c7a047c0af2c1e023c2cd56a38e9e1cba2ccc4890bfa166219fc33f0e5d5a8629585f90b395a7e01b803506a15a7622287530df252bab4dc17727a519ce10d8672ad3313d48b756978b264a2ab4acbf317fe17745f056538c8e11ecb2956938c0a1e62b1cc5ff02ee58e2b48c47f096d4b8e971812cac8f575cb23562b833e3a2a79ed62b295d3bb677694091e791bfe3a786ff2d21181e3039330ad2318143ce568f888a1a12b46c039006e19a2b45c48309715a2632386ed08f622fab43c75506e55a1638e831b23ba05cc94f816f23b55a0e8f196818d821cbab3fc4650f7d478e18b91e2ac6717ccb19567dab9e1cbab3dc5590ce6049c10b837aacf31b7425b5677830e3ab2b3ac17723c959ce38084eeac67140cb19467f8e8e19fab38c7210ec159be23b88bea3d31b5437a91e8902b20543ff566d8092012c342480190020802b35c479093d59a605b8861a4a20752401c8611005599e0d5833910721fc2b22c6472c89599624485e50b314a1e0128027250d598e244916eacc3473c94b565f891e1234ae7802904060d2ab24c4832c915976466911eacb702fc07a5659813a3b4ab2bc6470dda22fab2ac52b0e5d594e37688de863f0c7c014565182ca0eaab27c70109121b2ab26c18111e9592e045817caa0f229c8a99506ac93140c2f2870109d1591e087817c90bf42e4b188ed28fcb217c3f25621914e1612b0fc2752c42587c8db82c2ac8b1cfc47851d185ae474433847ad90161eb2b02c31704ee5812b21c03700660b02b20c47f09710a6e04e86d905353ff623b84a09eef3ddc7fe81871d7d58fe7c48ed30326413ab1ec6d9117d12460cf81a1209d101e2038490ac7711ec2c3549fa93e24041db45978b2e166439686c9076d58e68fa86bf0d921e7438f859cac6f11e42c25563aac602aab1ac7c3117558ce23f916eac6303ac058562f8d5e1af4259562d8d1a1d1c340562b8096110c01456298d7a1672b13c0ed2b5d51261179448ac4b1bec11581f528fa1a02b11c097011612e2b10c2c72af60b92b0fc2c72af64e92b0ec047008a072a1dcc3b90d921662b0dccff1a7a58662ec8d22ac2f482403e846f041a199aa50c1770bd25282b0ac7430c8e10a4ab6871906c222642ac56138be6031c0e452098cd252b4106516f8e024822356c4790d5a22fc91388ad22dd58463d98582ac1f022c057560d84fe469ab05c0c109d5478e396831923c61672299c5970b3214cc2478028ac1314c42468594ac0f1b9425d5605840607d28bac50d22e9580613786ef2a3f1daca8f55df8da219140fd82670792237c40d912ca90714aca4154018dca41bca0082c6a5e711e42d392f2a913007c13b95489d6302741e48eb0811b02bc0469488a8d30c241de9468aadb191cab6520f82aa483a8e2c72d238904660a58118aa9f052caa752bf8ee64afa205c04b0815466623c91988aeb115c2ba54cf88ca577a926c0fd24995336a6794cca87b0514a1e48498e8221229adc5ab26b546063589180a35b00b48d655f3861e5802af6c15b2be5578e22b95ec882311942085241808e4902acfc0d32b3d55660699558aabf034caaf555788be555a14fc149053d54ee11e953a8f8b05143e254db8066536aa1bc14b286d50260669408a877098ca1d54438486510aa40c5f329014fee2d193faa6431d1c990532f87a64dfa3a6c74d265d578623595e2aba70974af044a988e212a2ac9c46b2ba54fe609093f88677096c19d556188de5582aa8c2572b2554d6244955083fb08f40fe5515830254d2273c46b09cd508e1c49422a23f1bb488f540f88d2503a9f7c25927dd4fde06993f69e1f037c78749038e72240a476c14311d923ae39c88ea91bb1dac46e48d9806a2362415c0d105ea5454415555581125552a32c25128c9024e0728092aa470384a9152dd88ce4b72204c469081146de0f591b68cef119c33b519f806e467ab01c701018e0bb2b00c26b07ca0e92ae7c3192b9d57fe0b58582abfb17742c151bf8a3a46faafdd22d075557e62c98792a65f181499755f798c232941f18ba68aef096410645758292100c2a885768ae315c402e8574abcf118406f87aea88b03b4058441588be195c055917d09260a2420a94452bcd57d645c88a0abe70dac3a4813eabe314e439755ef8a9a1844af694c9a99215caaf6c54d098210aaaf5c07d00f608c4011813eabd300fc0a487bcabcf090c32b95e583d207faaf1c67b089157863318210abbf093c0aa87bc882305542bd4005800a1042aeec0eb2b5d576e07684ad2819576635786bf0585200640588008037006c212483190621ffa056c0ed0159459e1309166abaf025c04a86caabab03cc1308302aba719d426b8448aba303c428c557981da55e2ae7c317005157363fd81d4ab971374288c0e70a2149060ac924090830c3c1b288410749) (ReplayFast.packedGroup 6 0x16fe2da95748773041c0bb85cb0f3e529c1dc94a50b6a2822269d2e5016d041eb1c8ca70b7e32949dc85b5136e26d4b1c8ca70b9644ec63d85df190e582408392570d821b2435a852b0a7e134c3a4967c89a7520c3b8951123225cac2b3807309a516feb1c8ca70b7e321c2ef915b18f516fe2df85b925b649722dfd639194e172c64b85d50bae321c63d91390b7e2a046388791228e2c34b07809d2f0147b6b1686df0d1a47b2b1cc5cb262d58a60bb96390e421cb4b14578f994e59a65198a2f2949468e0c980832cd1134e23491a30a26134c3655745862a5d1299bc3c3013a4cdc9a355b3861256ca9a3c3c3268d49a623d88e324d25a82bc6c51d2c890b5e37782d68c7f140c2e0863eaf1709ac1e187692c6e1b6438986acaf13097c18157878dae0f3c3be45ed8bda1e62b78c47b2e424b242684ecb83263b2a9dec5db0a3a5bc49de83ad12225e163528792ac771474b1d578388fe59cabc0cedb0c263b7aa8ed51d07555dfe234844aaefb14942ce56a18e7e4732b3ec7710d82123cb3e56818ee25a042ce56838ee214ac2fc874f2d065a82bbdc7390f2551fe3a0947eaef351a49a4d12f2dc1122e24580c509e545960b5934889471c4c383870d0e2a459224ec4a30d3a1272b35c6d50b4e59aabbbd2770cb55dd61e295f2ad870f1436b826b10b624242d5816b0efa1c2c1d552818c8a1dac13596c285af0f8c942821b25020b5abb9c25d041d5dc6190828323e95dbe453890d0b061604351976d8e1e1e4abb5c22f2c05473637691ccaed3123420655fd88f657f2bb3c69d26295d962d986d526295956045802887171dc4b2a413785ce4b6409b838b06e15d8e1ef8784ae87071c04881caa4b3496c92c510f86265d0a3a8d10f0d721d42b14d6290f395d861e385b124495d7e38b858091c3191436888e107215d762358448aea71914ba956c58ed65b12badc6c909655d662e98a9aaeaf0a7406b8296aeab17bc2b257538da64882ba8c6fb174d5d3e2ce86330b35138636484e105d959ee37684290e7e59eaba6c73d0f254eee3b386f108ee22fc42c891527760e92ba5c87d0fe545863b3830f22c2471aa43c3d1290d47a62d991e8acbb5974456558b81f6052cac5574986060ff2ba3c4890b395d161e883b2ae870e1c41455f98bb657e44735741921a5b82b9fc40f0a79560e2389582a33316a48cc573d89125c1a8ccc6d9013a46628adc48922b55cee2d59720ae73170431e564f84fa593ab9bc47125fd5cd600f802302f9456606386030912455421f9158ae67031c276542f8fc2204ca175731810602d2b97c72f021e16340be42b385665772b96c4790db2027424f845b27a15bae0bb96eaae5716d4aba863b2e5305748c84515813a1b6428a572780e60492b92c76925aa1474982572387924a0aaf7c4572bdd5b569b583cb03f65b54482534584fe4d12b90c51d0bb24a2ab89c5b52dd5220623c816b0b5e5c4c43c8881114e1fdc2c1861b03515c4e23c816b0b5e5c842c188b10fee489c0d488d70c5e1a7cb89572182d616bc30d861703525c4c3f7869f22a6235ab8fc85910b621f43d987f50c3154d629295348c3316bc0b584792e26160c30c81a8ae3b05aca69c5a50b9e534a9e8c5a927a15c6ea8d80030f7d5c6623c88beae2f475ca5d8680aca71da4b29449183261242b27c7712c9d5b8639d96e0a72f1dc49cb56858d865a12b31c5fd2cc5196e369865aa8770114a1d433b83de0ceab8ad18700fe0114275531b8e424c6a9bdc3d326f54d863999360ab6f012cadb571388f2168424f52838da6196c0fd9282ae232e245d1842917015b261df83c315e14a8e951906d1ed20684757547f861e5b2494245e78b721e042f386af0d6a51fc38f8594ae1f1e6c3578782a8cf09bca33570d915622c447892270d520eaab85c6db2d195c263db912cae0f031c8ac55c989ee57225abc3e316ad238623b88e0ad271d3cb495285861e4a12b82c26f07495c0e2028424a77b215445493bcae03030407a56ff8a4a500a8c6c7710c9e1bec8c6548b89ee522ab7ec2f907e9546e0a4951a86cb010401f8364adef14f429f841d2ded56ce0b595b2a77b4ef42c356fb83d6574ab37c6d52cdd1eb632286d10f595be610b82e48f5b1dac379826f117d07fe3d681fead2f5b8c2ee9696adef048c03f56f5adea2bb41df8a46adeb0ef41e18a66ade7031c17c8701274919de33b856aac270794b0956f1a44e246442d87b30a3a176c3c986a30b0d5bbe6788ce30b7a4c3ab76c5bd2ae95bae2f49574add32cbc0b58a46ac6f05ac2d49636adcf176c3c956e58de22f8ab71c6f10bba1e4ab70c6f10bbe1e4a99bd33710b50ac63db829a85430a8415886caa837191ca0d92968623192c18887c2adbf055c09f56d7860e5b5ab6ec26f24494e5e3279396a4671bec91956db861e0eb2b6cc34707fd48961d292250ef95b5e10b8362adab20e419a54298d5e50a425d846d0a2d5b4e12f91a0ada301cc18156cf8de233aab66c047008a070a9cbc52b272d5b2e1e195f2ac3f0be4b0f56c98436215c4218362a72b01d405f92fc83b3241447f88f1114e4e520ebc1d700aa0762b0ac6ed2c295b1e46e924b252d5b1613796b2ac7b591448254978ed609aca4b45bf890616fc92b549788ee58f28f9c257046d24060bb85fb120247ca1ebc3d7234e)) (q (ReplayFast.packedGroup 6 0x37fc16f8d908f9f1f3c51283691b62050c12a8233059a5f0401687bd242220bc3f197c5288637fa3e7c25504660b343268653283e1f8c3e795451bfe0b7c6c89731017235f425f84c327de38ec6f4975d04923912aa2ca25048a55146f442238fbe088ca0fd7c31449088e0168df70082088c6d881432f7e5cdc3dc941f2f2a38f2a0fc2231b6203e4a0f87df08d238fc14f8e3aaf2b037c06e97bd1bfd507e6fb82231b621f7c38e872b0e46193c71f94f9081638eca0f83611c5d5cde9ee950388a21c7439587230c9e38fc22b94f92f5d4f769ee8e3c8447088c71753dd88c238fa111d3dd04465e546c8882d04321e440e08e42905b1c743e5c6b90f2d088e6fb882d044637fc11f87cb1c7a510e06f82f48f9737dc1118dff0d724f7438e864d0c9e1e5c10c87911c861f2cb9b8e448f9720443e58651281e070471d8d912886034400497a084471c7435c82230f2e0862111cdf710221fec361872b0c9e19443c88e4307e60fb46ec8e150762052c0ca97bf2a06388ca0782231c89540e71e80dd2a05088e71d866d04460f9465153dd9bee1c7435c97c91c5e4f74bd557cd9c8638bc38e86b92f514f769ee97cb829e38fa9eed7bf1c5e0d5440895451bd207a49ee81c11b215efe326865300ae08f411f82431bd237fc72282ad27de388cbdf8d7caf931c74395837aaf8f153c71f57c584be193c32982352f870da41aa953f1b615f06020803f1bee0da46d857bf9c2a067c3fd95032f7b0fcc6ec5503839e540c0ee57bb836a38bcbca8d90af730df4bc857b7901e212c1c157b5811252e2bd9c08901515ec615697971c2a0a240cc809eaafb020c32786512abe55f471e84bf0992571471d57af881638eabd6c24106b6087246cc6b90d8623641768e1b05d123666c88e2f2f2a020c06697a10f9a204c005864f0ca608e46fb97ad1b6203f407c83611b8a368410e8241047a383c46c8de8af5b03dc04d80472f5a371495c80fb006a3682bd6ce2f0e3a1ae40de97ab9c865ea63ce879104315e563278653059a0b54bca57a18c9e194c05a955d059a5e5611c8df6af27033c06d8d8caacb011402482eca46f04040ab92ad027d386e327865304a608d24cfc99f009248da6e7ce1b1b9d48de35c86c3246e267e395899eaa1b00d432986510122040c014550b8d9e3562a82c26b244953ce8a9920ca9cf095c11a54d98ff2074a931d263079a0efc6545263958e0f045424e1ba9e6372a031d4dd00c656ba10cc71d04321d7a6fac64f0c9a4a5210cc219256d37c63168e3e9bcf376c6e5866d1bc1378e22f84651c7d28963278653297d17de3278651089617dc224499f96ae4f4a4b9c99f144a086c4b94dc1aa1637825abc16f02e6476a10cc2190c9e098c5ab864d25fe11c46f183ef0c860e5c03880672826536490a87291b8246042a092f70b8254326e0cb5700ce504c13194d9242a0e5c39486c30e5637041f091f52aca15026e0cde30d6247025abc219072e541432680672826098ca6c92150d861ac43c182c316ae37046f38d592f2a302a6e0d2631ac12d5e1cb87290d861cac1db91910a810866033941304c6536490a83972a0a3704326864f25fe539c23884511bc65e4c32982350d861cac1f983ed076208622a4cb571799086635887832f2619343278d5f146235646318c0b26be3584653873507821b3c6f88e1b043215226f1c6b91bc61b0c32797930ca6098c11a82e71bea314c3268d450d0e0df439586b1072e0fb417c8bff0f060ec459d83070e6a354493192829c47193432797369beb193c3268df49bc7193cbc9865304c608d432683972a0a378c6fad7371c45378ebc9872b0c9a193c6a58d451736314c5ff821b1bea378c1f181fb19364eb459d4e23872e5414361872b0c9a1ac4a7b83ef07e61e0c1d882c31c465e846f586291bd9388e71186291c3d5ade32d96b728d15e9e00a917c9fb33f646cbc1930302365abcbc64d0ca65e5abd0d2632f423032931d26307960f145e657a59aee385424a8e1e865737246e7832b1ba53f667ec8d98aa17542c6e457a38e7e5c92bd0cd5b03f62d1abcfc73f0ce15e7606284eeaf37167cb9f45499c3e388c3b2860b0c86374c2cf80dd02a61df43df89050a925912bccc30907820cd2a09c64d0c9e01dca09575d8c9e1944bae42ad8c9a194c156979784b2083abcac1fb16894a46184873504d607ec95a92910669001e0039436aa8f0424aa35793871a5e4638e875eaf1f1c743ae569f8c9a193ca095103ad3e18bc3169102ad3f41a43149064a7375a7c9cd578181aa052c0c981d2ae5711e4aef51dd850a05cc8ee520b871a482a333c6df0d1a199ab76c8cd120559a606481c2acb74b34443911eac730784b2d549d8a565272abbc74f0a56495aa4fd16f2efe5c1a299d60922aa14caa44d2d5191d521e28e88c9119e22a444c97210c3e155a9dcc0372aed4b6e0a68385109a1f5440385bf8236002c1004597862a521a1dcc3b90baa176c69543b99a2217446834107ac72041c1dc85bf25b6165c6908a2914561754a508d4c8b2f0f540bb85cb0b2e16e49dc85d513d627b4a4f53b994122834a4f52db8b9659a22dfc5bf146628bc48045bf8a5616fc2e5817728065bb46a685d719f916fe2e581770b7d497636f82052911495e023804b0add26de04e8cd2877358e42e583b92f1d) (ReplayFast.packedGroup 6 0x60c70a95690ebd2a1e38e937329610d163e780670b1637141a2871d0c9a193c00e82cb1afa06040c68dd91c2a0fbca74875d0bfa509434b434580ce1f3c32786511c7a0d146ec882f0b1637140db85fd037217ec6d8844f1b2203f471d959f0f9a1f863f0829f1c7d0d16033809f1b421b0439486b1068a39042cd84b30336040ca6d8d7c868b38f403387cf0b1637140c18e1529f638fc04f8da10e3a11843af92b7068a20b4a888db0905b054c07e882d0ae649aca84482d8c9e19442a385512b2238ea415c2d31055019e416806694c704048ed49e7a7f6298c4f346258c4a066c5444a638b4a16a466349e7a7f62ad42d08a8c80cf019c95b809f1b421c74394864d0c9e38fc9b9875f2a224bfc6d8847108d638f471d856b0c52154454f40678e3a1d6c0338e3e9167051c1ad97b72f59019e03388b30f9e027c6d0871d0c9a193c3af92ff08e211ac71e862913ce3644a868dc502d6298c9b9951094c738ec38e87290d861cac6d8856b0aa247d464149e78e3a1ae43608729016613b430493732a2215aa459c8b31a561c7435c879704321e7c69d48b38d62279c3c1914707ba22ca4f3c9e71c8234ac6f88dd9228e298c6be87cf0e3a06cc6e2818d27c63852531c5c727c116b655585ad150d29062d785b1197d279e2cf882e916729043268aa70ca6298c10981fb1bd11f3e3e7882f8e5214f23e7c7cf1c86184c71f47cf9c861f3c71f89e7013e368438e87290e5620bc2be96812bb635f468688b31b213436022950c93cf151c2a688d91c7522ce721864f0ca222ccae38cd9089e132471d48b39c8612fcabe88b30bc120be71f87cf1c86027c6d080350e3a1ca43268653105e151c2b492572b8e15940ab810109b210e48ed8d91007a279c8a385c7288a35f401580cd1a1a490410780151bb237a4079969f02a637fc72282451bc61efa686c0750a31279e394871d1c861f3c41785652b8e13646c89257013e368401a85690202476c04084bf0a8e38fc2e484ad1afa03342b887cd016d15c644f8570905f38fc2cf809f1b421c7446c8e3b0a9a2a7c4178d130b9212b44f38b231a1a54943af4d0d8c9a343436787310d861ac416483bb0efa241c93b86590d0e4ada4f3c64d1a1a1b3c398809f1b421c741e797871c2a241c93b865f0cb207ec3438beb068a1d82417ca9f228e171ca22882f1af9236632786512efd20be591809d19651f3e3e78e3d1c86184471f47cf813e36846fb8dd902ba38f438e8729105e371408191911c7e11843e781af1b6215a4a8d89e7046654348d288d91af920be04f8da11c7a390c01a81651c7e383c417889b0f921f7495c8db1008e040471791db01120204aaf8d90a57303f4be3812c9c5f00d40238101036a4ae2707c09f1b421b0c358814902aa36c470795112a4a0d146f48e151c5e35f4164818d0526290a717c09f1b42040401a804723b6544471e8e430d721b0432780891b2213bc1f983870726131c97e97bb16f937de6fb8e2382a638fa6fbce3d01ba076c3fe889f1c7e20be71e8e43013e368423085732f8e1f3c0808db08f9f390c04f8da1006a1ae4360864f0ca2151cbe3854d1b6238ec023844f2f3a476a119c6530ca200ccb2a422384a60b7c119409f813e5ee4707409f8446491c3e78df71bfe20bc6ec8e2301b6027c49d893729d245aa04fc0ed01ce35f46c893ff0106027a417c82f0e3a1ae471781b32f5537de6fb97bd1c4720bc3e78193032e35f4aed8e409bef20bc11187d50c9a194c6fb8d7d0066022c9f782b31bd2385419883f31bb2052c08b80f701f2476c0238db09bef088c9238e231bee3644041809f05125e5c9ee8de89bef388c6fb82232e6e37a41f98dd9029650549eec2932f29388e06a97bc9bef0c9ca708de906625e52417cdf71bb2088c9238dc5105e35f40c38e2307e637fa711c0d727fe54ca6fbcdc5105e35f4111924702965454a0f93ff27ba3852417cdc501f637dc3e782230faa510c6ec95210296045c19394e11bd252e441782491c463912a5cc7cf01da00cc71f8de32a06115c722815b1c76098c8c34df780825f045128df6a8875f2cad1941f81f6088c3ea8189022e0c9c19894e11bd120be6e280fb04461f546ec95210296045c19394e11bd20cc470a882f27bb0fb46ff482f805a37640a580db2a42484a3e7c223100e00b471e93dd0f9e37dca0f94b91bfe5e846ec814b1c5e08fc02087bd105e0b3ca2157a1a97237fc3e78df71c5e0b3c35c86c305ce1cac35883ef1c2a0ec43c18ba716da0f1c52b55a387de38529ffc64d0ca60a2414793ff1bd152e6a5c97bcaa8b18ccbe654b9aa8a3644a5c8d7d0106088c40387cf1bee507c02093dd1c7a491c016814b2f62064c6f495a3047a1ef43fe87cd016e13dc0ea54b987da194c32693ef1bd21f3c6fb8223100e1f5470a83312a760a24a5c808b1b8a03ec0c4811702965ef2aa2c223100e1f3c6fb941f0faa0114b9b8de907e637640a59545006602248ed80f72f6638541988195022d55163e78df70446201ca0f97371bd235f4aa2979587da3852b9bc04504be088c923864d0ca600dca70820f27de0d0c19382891afa38540cf94152a66050c6e295471b615516149953aa83f38f4326865301be034c06c8dff1b2235f4bd993ef2f6a38546f482892a751f3e9ee8e3d04aa08cc3e780df01a6)))) (q (q (q (ReplayFast.packedGroup 6 0x6e421580c51c11002e006834500160d5470d83f31b4a372c1b08dd680170d1402680cd001a002c11183f31b15002e1a285551bb20ab446c800d00aa016402b80630bee0fcc6ef8dcb1bce376c2018551085e04bc43a800b29d517de1a2800d07e636921a2c3450aa90ab638e8729055a15aa2aac04d01ae03640068ddd0bee380a24cc3f30eb90d166ec978e822f013406c800d00c6103c38e8729068a15ac2b485eb1bc6045c6ee4345809a035c066800d00c6103c39483450aaa1f8c24c87d70cda369224cc0630c9e377c6ca8e050c6a18dc6ec82230fc2395472c849919691f8e031840f0d821ac425d86371bfe37323ebc60b01ae0334006805500b2018c3d58d8b1b9a376c6ec8223080615446f394c9085d1eae031840f0e5219b631b853c8aab0d1402680d7019a03640068ddd1b6a391c6c98e031c9a088c2a88df90d821ca4361872b036254f471991f51b8e5d3c1b08c1314e205ac61a43458c16013406680d900b2018c20787290c9e194446c844f1b6a364c72684e51ca60d146e38d0d0a810d162a78cec822f18cc29e404d809a35fc0068d6d022e06e46b280d31b022364156c46929f1045e6c2871d0d725ea46bd40c58f3a5a046558218809b0134061d54100c501366b480c300c6100c6b4804d1b02034c6b28d0d1ad603f40628d85098210aa062c0d31aca00340dc8d6c809b00346b68063080635a402a8059009a35940688d731bb2361c0628d85036635ac07e812d0fc621cc217866d1ae2386c1f994f0818b3594213871d0d721b0439485cb099215bc2798cda809b00346b680630806109c6b4871d0d721ca43958d0d1ad603f421581b91b0a15bcb40882f0c6e32ac1a2400d80b2018c06a80cf1b32045ca948d651bb2088c6c38d711bee35fc201866d001a35a40268d6b01fa031421784f12a1103166fb8d7f018715446c1404d80c637dc6bf84031a1a06fc6b38d850aaa5664476400d81aa045c6cc95291bb2361c0678d65044635c46fb8d7f0cda0134022954700190136031864d0c9e00dc0268a10801b045c06a8d99019e35941118d712a5237646c38df71afe19b4361872b0c9e35ac0068d77076e328c1d18d7a809b195c6b7400d801a00d4531811701aa36640678d65044635c4a948dd91b0e37dc6bf866d00c60ab46b786570e3a1ae4361872b0c9a193c6bd91f519460704061879d150e2e72006c0d5022e35ac6cc80cf1aca088c6b895291bb2361c6fb8d7f0cda0114031871d0d721b0c395864d0c9e03141568d6f0cae003450891db1af647d465181c102721e7465f8c54801b045c06a8d99019e35941118d711ade07a403195291bb2361c6b380fb02fe37dc6bf866d0806013402c8031010200343d588770fda0704aab842f02da17646c240c59ad6359c0bf82231ae237646c386c30e5635dc1db87d71af6193c1d18ca30cda03146f18d7e8faf088c6b88dd91b0e01143278d7b074624a465191db0cda04ec46c8d7e822f366406e864d0ca600cc9f78e071a065ecc6f580450112088c70f8df9022e20246e387d714c6368c19891ad0382395a404c6530c9a4fbc6f594dd1b4654ec14495dc8faf03747038db51b32340c1118df92f66387c38e86c30e56371c1db81831c660dec1b083a314d9045e06e8e070ca6366432693ef1bd6340c1118df9008a00cc04491db01ee5ecc02a880510121f5c08b8db51c1e38ca08bce1f00661f3c5318d9d1b460cc408b4e0f80aa0d84a1f4e079b3237fe6ec92b68857015402c842a9bef13646f14df18e52150a6f4c73d061e4ef26f1c64f0ca257126ecc4711be910ae09687e310e610aa6ccc0db01ba5e4c6cc8e03011237641658e069bb3167c417c063081e20ba003d2470faa001c0504dc581f604626dbc45524211ee63dc92470302561210ec0fb2a710026004821c9b67098c90a4db18aa215ca531c04714c5368639a96bc89f7118427d923b0ae520c641882f29b33036c06a8d729b23054c0a28db69afb2184aa54d0381ba550a676c0fd2a35335e6eb8dc90446372c07b8d990e3a1ca4361872b1b4a044c1bd8361056650fc6e9835107621f4c40283312a76045c1e18bac998f098c8d04cbf87ca0862655c4bf0bae340a555c369144911ce1e2877c80c711cc0314aa7954e33842d58cec954f16c42d28ce488e74adc38e864d0c9e11bc2394a8d951a32bc2d58caa951b16a42d98ce4950f0f9c10c482d99ae340a3f0ce4b0fc215342a78db28fc339242aa8db68f9f011c08482328bef1c741f9875e8b3703c428b43458f3a0862031c82f00c60d14aa28dd88b1709049074473a5fe1d7a1a2ce2300c65f343188e3d1c7e118406e83452b3a018a1a2c0630c16227ca60409f8e3a1ca4023804b0ad5019e022939080c71f3c327865100ce15f4031882f0b16371404f8dd9068a17f40dc81b7089e36446d88e3b010e03f40b687e10fd50d163e785fb00cd027e3e780670bf6027c6d083451b6254440808157229e04fa1a2ce3f02a61f3c033882f0b163714031857d0bf60d142fb8e3b0aa22a7ca02862b0102021471e82cb1af90d16a7484511c7e1f3c033882f0b16371432786511c7a18ac41685fd089e11ca031c0670d821ca41a28e410b36018cad38dd880c7027c6d0819d033638546be806307b6545a1a2c0670f9e027c6d0871d0b1637141a28a871bb2) (ReplayFast.packedGroup 6 0xce2ec935a80270f04b6e400f801e48ac037800f0066004c01c8745251e4822037c00f00de01c434b9310801f003c51745ed8e8a17b22c2c51d0b091ab6a3481fb29e5163e3a2858e8c6b18d4314862d1ec518d67ce862f1ec9163e94787828a87064c0bf8e8e85af09bc16b42f38e6a4e82035c21b2d4100d63b486ac801f003c01a8a28801f003c8a38960806f0f0c0fd970928d1003eb858037001e285a01bd2b1138d003e49b86d30c8a150c00782670de61d9c03589f908f222fc456978b130600dc4da406ba562150c13386f30ece07ecaef83c9225a11e440d806b22a60f9c479400f801e25b2119c58f02f900d63ba803500721e7440489830e66282431a854110a60c1c11989370a36167c4fc82f32ec9202601a803928ba15023cec775138e28242e088528c6b4ec44cc4037806a00dc1e8914485e70d5439e8767120a07649b485dd0bb6003c00989d913d65a7451042ad860e1fb2111c13f039501b61cb875c806700dc01c934a80234dac9399126801f20c400789e5002200cc40489828067003c50488308023003c41880110a862822008c223001e20c45048831007200d4954800f126e4ec4019803725622534322873503f600444c7898d1326264439d8eb12e4a0f541848988802300e401a92a9002227ac28e89f880d700cc01b89c113560f547584011860e20c439e800f007200d4954894d0da607ec39a8645256224dc1e4806d00224ec409f876700d600dc03780710fda1f0c42b88ab106e4834b6583350e8e0df48bc907907aa26bc4d19489134d088e0078223007200d495493b11062258c4ac894912a65c2c958854310121cf44ae895112ae251c3228735060e5c92111c83104462822007c9e3145200e401a85410e5a49e447d851b10a6167c1198937255220c400783a104fe4bd48fa83ed23aa059417982ad139a1b5c98a88ff114e16044fc42ad8f3a20c49d88767129227444a3873d0c8a1b3c9b0400f926e214c2cf8039006a150428d872d24f21e7411989e30022003c0be82ad07c218d23cec83127621d9c14489d11332260c3ce86450e7a4d8231ac93703ca00d40198635251a3d7401a80332c990ab61e782ac9413279451449f18e6a5c92404c035006e20224f2c79f14112536b858a16855b0eec15692431299278e2e1885293a300dc01c8a170cd21b7c4b049cd936a4d8c4c1492989ea466246cc73d22c1165629285b50bd21652195c5db23750bce3c482f3065521de13f976a90eb537c8934873813a09ac89e45438a4a00d401c8542906345dc517480987ba4a6a3f6c64524a51f8e0fd8eb08faf1c7c2a047ab852241da2a1c5bd0a851e7636686cf2d1a285a336cf651d56061c7f34635806a00cc94945f78daa4bca2aac72d0a8112cea6a858089333d9cb3b8fe888570f240b5950e882b39e47ae81811e950f7e36b9504868b1d549cf432b93ca177c4e842f385e6176c2ec89e285e727c42ee89cc855b0be4b2142338b6a214a111c3df04ea1b8ca9b41fd8092011436486bd05d904be07296a6818b20c40ed408988ce5c0a034c16f06464f4a033c02b007a546202ac2d105e501360a29512801b1d04a0d400b801a01346d2871d0d72002c0338d8903720152033c04d01a603446da8dd91b55002e006804d1b4a002c6da80df1b561c7424c400b80ce00340268da500161c74394872b00d2576c25693e1228e1724b4085fd0a1d01a638e875d001a01346d2800b01120fccaaa8dab01a23622033c00d009a36940058063081e1c7435c86c10d621eac6da80d31b1255ec259863300ab36e43ce82190f2236ba026c00b009a019c417804d00aa002c0658063081e1ca425680ab003a1504034815d07b60492034c00b009a12b406580ab003a1cac394806900aa018c207864d0ca615040ae812506964fbc1fb406980aa018c20787290d861ac403483ef07e60b0ca9285408113018c20787290d861ac41f783f3058654942a14069809a002c033c063081e1ca4a2284ad0a790136061979100aa002c033804d07e654c46c680d31c05019ea9280550016032c361801d07de0fcc8b140558016003406580630e3a1ca4361872b0c9a194c03480551b7603f40628ddd01a6037c6c58dcd008a0224111804d2aaa4fbcbd98dcb02260a246e48dd3076e019c6ef812f04be468420a8de108d6375c1bd8ddb0ad60e8c1b08551182504be6e994f10656373c5d683c714b5031602a80c500160074165882e818b04bc005405580160034031840f0c9a193c32980551bba0314119804d0092012c6c580d11b9a4fbc6ec8dc11bce284a062c063001a002c02a8ddd2bb6040c2078df080ab002c00680550c9a194c0fe40698016003402a864d0ca603140348ddd03fb034c06f8d8b1b9a013468693ef19ad01a600580cb018a56bc8a38063081e1ca4aed80690206150a034c00d0c9e08cc02680690092012c5118d8b1bce03446fa8dcc818b002c062812f809a070a062c7290016031400e82cb022f5cfc03140c5801a36ec005871d0d861cac6ee80d301be362c6e682232aaa5ecc6e591471ba60edc6eb837b06c20e8c60d4067801a37241118dcb064e07f44028e0f1bad013601986530ca2019a005c04d01ae045c2aa82ad11b2002c7008dab01ae38142a88063080603346c6800d1b9a1c7435c87290e56030c6868dbd01fa)) (q (ReplayFast.packedGroup 6 0x1d8c4f78a350d0e1bac32e88bb118a2434463883f223e5e7c94b89df12de44ec17b96e713fd0d763688031005e197c462883f06ba22ec463890d0ec61a1c94b896f22ee28d495686eb11d6240c4f782f708521e4c4ef85db227627fa1aec02f005a0df41cb850313090a6650f842b0532289a17bc02f005a0d741f2835713724d8c4c28735066d0a6614c82f70062018c36787311bc222ec2e085b7118a20fc46384b512d516de03d841d0a7a1514392871f26e64baa25ad3b1005e00b425a876306fa0e5c267891f1242140e1838336899f0e7c1ce81e71b6a190a25aca1f0d0e4a5c4cb42f785321b3c6f088b7120a22ec4638a1f12d20bdc2cf892b27624c544c58977252e0e5c96042f7853225a43678de11176243450f81e52926272c9d8863d1316172c47e4299938a45dc3678de1116e24144628823117628b414c89f70b8a1dec65f42998532220c4638a1f096a171417b44b5a90616dc3b8803100c6487c26789d70bca140c9d197832aaa12d2267c5b7097e17a44c742f7a90627a42db86eb0e72182c027805300a200ac017964913ae473421485df042e0b9405984d1099e1aac27a84ff053a22444af88330dca0bdcb4590b5057241ca3bdc5ab126917163bd8935262a0f1c2e245e787960f142e24299805600bc17782f912be0a6414a826b079617164d99363130116e6017802d07825b02215c42b0b864c3c50a442ba28e171421586d10da6253a215c5b9228e00ac018842b0bce24944aa93d110f622dca3b89d48bcf10ac2dc931f07760f741ea893513ee00bc01885a90a2a22dc6f8865f0fde25d2215c5b9228e171449589bf129e4c7c01683dd07aa25dc21589a08b73451c2e285b90bce4c3ca3a87810f0a1b341dd83d5118225fc4e248c1805e00b44a2895b12961cd418488c11be125fe49a8a2d0dd61d9c323802f136609ac896881d103622dc8a988df08ee25fc4eacdf1130125fe4bf89d506125944b324df58e8a56926f8c02f00621cd432f4deb8e2e0eaa3f7c70b0e1200ac016816b0356541c3f74de7805600c40168423226a3b847cb82b90692482400f80232e4e460a6f1c02b00623ff26f0c02f00621cc432f4953805e0104a7289529bbb57b40ad939d027d376e16989d8933f279c5048d2c801f003c4cf4b57801e2d5a6ecc00f2d05375e007967c8a67003c2994137801e04da6e9c00f22b1373e00796f69b9b003cb8a4dc7801e3cf26e2c00f29490c7e007831e9b83003c8aa4901801e24026dec00f2d5536ee00796849b73003cb2f4db7801e52826dac00f22e936be00791e29b57003c9204da3801e573a6d0c00f2b6d367600791669b33003ca714d95801e51626c9c00f2675363600793389b17003ca2d4d89801e4fc26c3c00f26f5361600792d883cf003c0f34d83801e4afa6c0c00f230135fe00792749afb003c93648e9801e23a26bdc00f238935de0079116890f003c2434485801e12126b9c00f23f135c600791149adf003c8c94d69801e461a014c00f005101fe007807e9acb1bcc5144d0d8e421d7a681c21b19550a46148828d1cc1335e148828d1d6932fe3989244996b1dbcb514cabad42477cb704c55846e4d5c12b8762986b191439a830711dd14c6298852b089d13ee0a48551098613ea4d3c043134d26261b08988973b05fc6e2400781aa001a026c0fd009910ae39a842a806f09ac01b40138612004a459c24111652aae18a939a8c4b125c3124a878bb25bc2531c73b277929063059258945f05440ee4a298e7657e2511c7332da9288639a9722942f1b4c6d0448b8c06122a509c773268928461de929088e71b5c2394a098b4a29024fcc2fd2c71138638084e093d716a4b9649e587c651fa3cec2570f3904be16f812e93c717f4b9e49d9819e552a4e8c5b52dd5273606697308bf317e4abb49c78eca4d824e0c6bd285107663b481d884fb09f4b1249b58eca59ba4d7c735250526ae33d840a934f03746db49a384b20fda4ccc3cf079629aa4c9c00f084614a48fc8485014a12ea4c8c523132113b635786b509d9015611f92f900a9264602580470e9215aa4c7d2a52946120ca4192dd246211a48cd84b50c761b94ad8498da5aa4b249664989859e08fca17498382a6061431081d4892b018c6bd84951c6525b630481bf22312576189895c92c7003c8b54961801e560a4aec75727391ee601587b892b3033c6be4957801e0da412a815b155601240e48957046208d48dc8747289e04fc2b0855d0e5e48cc192868f04fe4e1a4abcaab06d2056c01181f32bda04fc2ae872e87030534197838092a7091416795a08fcb100c2298412871f0e3c9fe43eb82561f941f549518efe4af24a6c7550eae1c7c90f853c9293148c8ab48518ee60c54a4d456f8cde221c265452d818e1c0493f448b801e1c043a984450d0a5c1c245822b090e14b409d856e87075704341413184820d6c1c188510261251e16982d1214d24de7958f23059e3cea14bc2f9274a0b948db95d8843b0ef4135830903f61cd43698907120a23fc93b881f1072454c89382972eae0a74bcc83390756117c1258187029a0872429c021004a05f2418c0e7283920260a4814721a90246048817d037e4b4a3cec36f2b291afe18c8350859305240964071801e011c938406fa7c258c41fd40398d5e1afc164400f9012003a009c7330025) (ReplayFast.packedGroup 6 0x197c3c494550e8e4dcc40d860b0ba2245c32f878928aa0eec3c186e1228e21ec35b93210e8e1abcb3686cd22da224424588c125ea0ed4190808d118e084c17481bf112d231e17e89630ebd23065e483c9150122de3c186e122da1db4397931b004202bca5489f8912f3b7c14990868917182c2e8865f0f1251545868b3d15da2c54a4292f50c8a1cd457f83050e7a5b8cb928b1d09162c9a448c91711222c3456d94850de65d3457f4891922e1d9c44886f304ce1e4c386873d0f8211e46389485184d224652b83c916a921ee30585d1122e197c3c4881b28aa21ec3a3914726e65bd243dc5d1122e167c40d91470c16197c3c494550e8e216c2be865d02d64dcc419483f90b615f41dd83dd0cba05ac419d6e928d2299a32ec91710b60e9c38b865c903720cc40d88358f3e34849d38c60903720cc40d87470ba2245c461873b0f261bcc3cf9597174e3184343868d289208bc6ab8b432d6a196c604483390361d1c2cf85d1122e211c3b3873d0f265b8c3cf86a30dd220cc28e88e311564c9c6ab9373055a3022419c79f0e7a20763a38cfd1a424f0495684450d1a1a44347937306fa12f4b6b8c089037174448b865f0c161e24a2a47f383c20fea3f8c6f32e991fbe1ea83dd17911dee1ee8a668e171c2c5b64777877605acb828a568e1731ec60c9201190d19c62458c3c8cbf1bacbbd465d89660ea438897848bdb03040f081ca8bd713a423894528bcf19e48bd45e5a5aa05acafd45e383c2077c03f45c5a28e2ca413592b12382470c65c8d151a161b6404e816b2e3e0eaa2dcc7692e31159e07994d1083e145a25ac04501c2331a23ac12500460832199cd7308190bde9b892c283cf52346c991fc835b079c0d683bb05ee0f4c1e88a2706661b5c4af4333926a281c19987f712164c544c04333930200b401581ab02ca00bc3999315120a20e419c83070f3e28b49e2899685ef26cc49a8a1f035a0ccc23a86e507b612d41dd82f702ca05ac88c89f685ef00ac01681ab0fe220e417b44b5877600ac017802d127a26e44c28309096a06ac28487f30fe21a7c93b88391be20ce450d87ef13fe16ec6f344b582ca12d40b589ef0bc627fa25ac3090c8e1cfc25a911913fd1426015802d2a3912d63b5802b005a05ac3f7851d03561fd438c4475835a0eec1f08a2712be11d41358267135a259c8bb879f137911d636b8397005600bc14e881d1036207c8e79153120e1df4382870b13660e9423a91770e8a1e5c3ae86e90d0e19c410b942312d60f8c4cb4475945a1e7c5034333835a0eec19983db138a289c4af89b30daa00ac01785090daa00ac018881b1042207c8a9887f120e12d46f184a10efa1aac3858475135a27cc4e983ab0a2b0594b7f4475806200ac43f849d0fea00b431793eb12690cce0d683bb138a289c36a83330efa1ccc4c04333920a20e44d982f793020a6639985b8835b0eec015802f005a451c1ee83d525620a643c0930f0d6a1b344608935136609ac14e881d104222dc3fa887f035606b40b2816b06660bdcac089be866700c44bd912714090bde018802b08e90a663b683bb0062018c015802f005a16f414c89a91342249c4ba894b135a11e428a86d910724f4443c88a711c626943a48523255a1cbc1be830506650a660158031005a0bdc14c897912ee25140b586d903565d2c9e842f7805600bc01889311256249423c86d904d60a748f384a085330c24015802f005a0a6417b8954853300ac0178031005a0a643f88515035605ac4df429984d60c24017802d10720ce43f789bf225a208443f82988a1309ac14e44758c5e1272215d3d525990d7e10289930a790cde236851285ef05ac3f79666853300ac01889c5126a27dc36c93d083cf287c21581e7144d0a560f285f329020a6432041e783ce0a5217ac5e922a10a56a498a2c83cf079c14a89d7227627da14cc50712c5079e14c8295142a0bd42e589d703ce176c4f441e78e921d6c3af86930d2a0e7c17b804b03ce35a217bc567290201c217ac29513ae0a6450a913b240e0bd417b88cb13d10bde89d920705ea1a4c4f489230bd64ab44b181e783ce142217ac9f7138a1b5495791bd09690a5614c8a151246287c23a82f7097e0a543438693089a0bd49d8899685eb447c8e789132dc2233c91488c91152177c21486eb006217944fb81e50a3a11ec957889709962714895842320b50a5650f84750bbe1d9414c91b5132e0a544af936f13021ccc18382f513ee1474b0a835e85eb0c1c017802d0bca5b844898839066e0df43b142958a0625ac21486eb0e72013c0298051005600bc2f385c513ee1794b708915103e233414a866f05ea1a2c46d88348bcb0f946db89b28b8b140c4b585e706be0f944d992d126c627144c085b78e660caa1afc51d0bbe10a439c87652dc232acb4b89130eee22549b4835f0ab1140e1f48d0288eb27a417bc74926fa1d7c3ad837d071a1a1c37587390eca191c017802d132e26043998307066e20ec41b88cd0f8619bc28d84272ea90a6614c8a1f05ee1b446f088c310fe11d46f185b3126911d63688de1118621fc25a802b0062140c4e7859508ea12842d9892c8a0744ec3688de1118621fc4fb84b5805600c423c85a709410d76989911e85ef10ac17b87390e7e28d42f689ee85ef1b44215802f00624ec44cd835d0e6a26141cb937d26ea))) (q (q (ReplayFast.packedGroup 6 0xef41848789064e451c4dc8cbd0ba2197c0d387470df226b466589bf8da64bba4d6c747135926e6a349153077a0c243c491c3221a1b3436d85cb1996197c9778747034d23064dc88c118e126e64dc873d137b309c9df8c70937326e4638832706f232f45bb85d127b126e64d48327228e31b41ea916d198607ec89283211512084c1e4907c9037206c66249b382d657f240dccad1352206ca34885b0f6626e43c497790de2175c3c9865f136632dc39e81a7197a309c9cb91b526521a1cb5b8cca937351a442d87b319a61d144d995a5197926ceb8e8a8a935b1a34b8b481b995a206c25e8c7522ee1d145b2969318d24eac2e98c0f2b4a48ac635892d1945206eb7086f10bae1e4c4e48c71196e1cdc39e881b184d26a68a38b14934b2c5c8bb8ace9343186c309905490eb0c24b5b94690d0e216442b876324ee20e41be8874933729845f08bdf17ba17340b58479237d18663d987f50c3120b692d882c932f263c316862f21e9263e82a862920a5156e2ad84492eba4a1a4c5c5d10bba2c624c4cb2d15aa279457c49858e7a44a24c0c14d02aa3e824bfc26b28d2471c5da482d905a29046974619813a1b6430c465784d61b6401a445f8cae117c9f9497b88f215fc28e8b07190a2f0c53e95df16d125e66078307178125de5e28307182925d660e8307179922ce84390a9219a3f340f4c1e9116525be1838af292d72c041f18adc92d30f9c1f28aca92cf0c242f2495f8d6e47924adc855115205ac41085810d5637aa4aacecb1f09253ea9181c2929712342478028928b0ecc8f282851af5250e18b820e927b170c31e493183ca0bd2496c743043610a4a4396a0875309bc1f383a8925712346eb4117822e1cba493c5fd1b8924966a28687097a451c64d8b3b04d60c241de86d303f6196c50b88bb118a454c41183ab053a061c55b44bda2360f5c25e8c0a92470c8c0b783b28ce71bbc33944bd87aa45b425e4921a1ce3e7c198908a9207225c6ce943308424c0a47ecf5f033239ea25ec8fd2236451c1ea87830d6e521425e8b0103f64b1c6148327296a084c53c808d1d6112f68a3911b168a0f543c186b7290a52d41d88721064e0de43f983230e5a1e1425e80210ebe2484a97846f0eb51fce4818230897b451c19383d5296a084c47e81fb223612f4023894307923eba25ec3d50f061adc1d883230e5a1c84a5a86af258e00a43af8327073a4bdc3f98921011212f43ad4921864e231e97b854086f30f543c186b707620c8c396872123ca52d4357817306f20b9c176804500521d7c46392f70fe7105c2a0437987aa1e0c35b83b10e4201241bc890322390de61ea87830d6e0ec4390932106f2231c3f98962923f4c8411a490384aa095c3ae48fda2363562475c0890a81230eade961e91830f5498348b79e923d6c0c08e76912f01ec9a7487b88ba104a009c3e3002521de18487ec90c3135430448478dd64e2a41fc2772b7515262a483e507d22d2a026c0d50302013241ec70b06960c5c11848359312556a419c14908ae36c2410c5a52bfd207607e816c90370c6c6c194848fe304dc2e893228f170f44555477782ca239a385c31306951a9607e854f02591a8626380b88ce3033443089cc88870d842ac436387ce4f62140c4790b5215fa117c3f704b20d2a09bc5d10c161e243b3885b108e245c32f879f28aa1d1c09b87932dc61a9435086e90de659b41408ba719fa08bc652827f26c621dc6048c61060e0d8c2458d570e6a1c6428e881c86f31d1c3ae844307f10d8e3a3837d073e0e741b182170d0a1a0417682e701ca35a2117c22f07760de463083ad15850de63a38379071a45a4221c6910d1e35f41fb422f874a471c1828c61045e49f2140c9170ba20bcc3c283bb0f021b84371930f1042230ca3a83d505022f2454087f118e10a0648b85d1026e0bcca3a878507761e0437187930d4a216c2be883f07521694419413785e6216c46187110e7a1cec09b8835261e1e043c286e305021fbc19383d508863062245c74728dd110e8da83d50d0e2242140c3bb0eee0e9a09bc5d1122e1e2c39d873d0f3e182c32f878928aa0bcc410885b1186122c09b8c61185e4c3c3c0847b2ec651d43c28c570dc22bfc53b8bbb07760f5461392810fe104de2e8891705e61e7c305865f0f12515439d87470df659b44618379045e444cae0868f0ce2110c1c6813706e60a0418f467186f21a1c69091471a2e2c9ca3a865b17d9122e3a386fb2cda0b3425f867110ee48043858d212ec62c9c2458aa0875b0c3c0b583ac8cbb05ac32e448b82d64d1a179c81b2562122c43d860b0ba2245c32f8789103651543a3864f228e1db441088c305e61fbc1ea83dd0efe31c454087f10d1a4ca429a86648fe32c3464e889103f61a1c89691b50d4a5d3460c42f38c1621ec2e889170cbe1e2440d94550e8e451c461916d26e60bcc3ad8687224a2242179c8970e5a0c1440d860b0ba2245c32f878928aa193c3a393730f061abcb3686b722da4c842459147108e20f41be838d073e258c46087f105e62eec39e87930de622dc5aa47f198ae1fc439e83631b0a4a22460c60b0ba2245c32f878928aa211c59e8aed162a2bfc32287350e7a0d8cb719725042e2c74b478b26912f182c2e889170cbe1e249ef94548fe32e7c3f88c5691232f24586865b1939122e30585d1122e) (ReplayFast.packedGroup 6 0xc0a148d31f05210a3684087ab051a0a4c76147ab8f563ada43ac5db0bba2a423c7c78f1d4e411c0cf8f5e8f1f25540ca88fc85231e0c357879b22da04c48a38379073a08543c2918f00de4b1c3c78291035e26e2148c50f21f20a4443a478fa58e143c8b68131228e0de41ce8215231e01bc440878f09da21d2440d2c70a1e1e0c357879b22da04c48a38379231e01bc35b882d0e921d6c34388812d2a249452083b10e5a23ac8304a418fc6262c2ee8ce92d6e31e23f1cb2b1a4e1f8c64648818c36263a43acf9521ba421c1988bfa8fc70ef443a478f8a1e3da4817905120ce41ac198862917f513b6317862d22090de68b687630ebe1d1ca6b88fb026246441bc846f0a810de68b687630ebe1d1c9674131a2da1e148a383970b7a4dcc390945f069a04843b19773003e04c4892817c82630e5c3c2878326e61c841a687630e8e45b4a2f825d0d2e11c42289147258e5dcc00f80af255a009cac8874b02425b7c8cf87450b7a51dc193806f0d6a1abc9eb938106f217ac416813086f318240dc84ec826317ac1bc910522023f4c85690d3028e1544098437993460de41488ab28b1713dc54c437986f218a42c583c3166d162e863858b21410de681090eb031a3bba148c62921f907be375865680df07bc037839728be4dca037d3b1052201bc5dd8acf07d20de45aa406f85221e3c3c285bd276245b48a3888100de0f946228aff18ae1f8c53b49c5988629cc6258afb0fc7191432b406f91020a443c285bd276207bc963914700de45b43f1837913891f8e3c787e312a229da3f1ca41173e1f8c56d4a418ece0fa46228aff2e56315a4b2ca7312a30fa452b488185224c7c96389a485231e142de931f05224ec417787830d5e4b0c8b692c7228e12f457a8881118231d46608c29199a2a3c0b58a4104d64ad43dbc7b711ad22068a392c70f061abc961829127624c7c3c285bd097a2bd40f7806f22da220459e8b3316222cec5808a6112ca191439a830916062ca495688cb073e0fcc6ce895096071d0cb924881958a0f24758809d03f635146508d351102316a57acbff17b629ac5e68bf915e22efcb64809d11012b3e5e483e5177527164e28c9c95573b547c5819320a12986b648a4a94830ef41e18a6b07ca296a4e2ca81161a2f243f18c70937b2b7c1f48ac887d701dc03e830285231e0c35792c30d6e4b1c3c283f707f60e3414883eb295218dca1c850f13de1d6c39083b1146a329a4dcc5bd105a24863a4920487d71e0c35783f707f607841ce839f071a29040d894cb1372271496386b503ca06cc50281af23220a440f792c30d6e45b48a3945513be28d43c883b102ee0fac39093cd240a298455583e9177626f427b892095572e3c5bb898d170d29865bf83e9185d0fae78f90771ee241c47da82d306c203e40a183ea94830a440f792c7228e1e0c8b686b723ca01bc35792c3161a29045e68c7519421f8c5424a4187f6079435b91e507ee0e343c88a35299627bc0dc89a32102335c8604a3596da274e1f48c1893474f2464b4291a63e1e142de82908a9352a428c429187ee0e341cf83fb0f061ac4357916d0f0a1db414887491196148c975854108de54bca1d92ff0042009401394cb1b8d0a4696383a107ee0e340f7914700de1e0c35792c30d6a45b44d1829113a6281406389691396152451a861320fe0a3c7684a358c2642da502c4ef09e627fea5496be85230fdc1c6839f073a0fec35792c3036e06e40f094cb12d226e42a482911e4e3eec84882d506c22d82148c29105a62d847d7828f1d0915264b483a10a910a461488f17051e399a4e9c9d313df031ca6549a387420fdc1c6839d07f601bc35792c30d6e20b430481e113464c844e982e7299608d405981b113de009c22789fe93df20b450249d3874225a4840854993a60f0c2a48a5a93470e7c1ce89632ae600540be94a683df45b48a381ef042a0e744d141efa2da451c8cf87830d5e4b0c35b86b50f0a4b1c99a839728460fdc1fc825901de083c181801903de0bb43af834d01661d243a3815d03621d8ca3b85bd00fe1a1c238846b2e6654b441689ef13fe281650288e1143610a4a2a4a1b942a30cc54d8cb1163e339c187826b0786179250ac3e5185d195e1e1865691c3238461583e519bd238647086f10dda347a470c76b142a0f9468c8cb911c22ca250ac76b184230e457b88e184d62382502ca05142a10a461b83e51a29285661683e519dd281662683e51a9527fe87083a3203527be65189ef192d27ce2148a8693df31c4643965b18f527a66098c11182e596c60749df897a329a0f4d0ad21a6422c0f48fd293ab1adc357956493a70ef44b4496b959a0fa4579496992d225aa4e7ce9f0c5e3ad24e5c9cb1936314c1f18b9a9397272c5b583e9182d272e1f383e516b927264e490e70c36412a4e4c6170c5e41424e2c7472cda1a14340846b12c526e611b93211add26964d289ad90360f949d88c26934b206c4d283e9137926965bb832706f231c2460d14711822c0c4d684bd07d20de456748c1a28e23049d88af491830f941f189a49037451c40d891110aa2304a348b149183230418389bc935b451c58193bf15e923068a38b15103631c41ea88c10e424492460d16d199624344df83c91515206e460881b25e2334a4d4c5cd0a3a12ca460c81b13522304662946922a6)) (q (ReplayFast.packedGroup 6 0x48546c280f7019631544d38a5f1396400c7be8b9d207d269e4d389cb139e2b6c0a68b4b1e32468c75949cf9f223db47b98f8d08ae05541238041247d269e31a8adb139e2d74bc091ab286d22de25f807302820c0c16688b7134e2bd44e7863516322d76815862920592c6606a97810ff21fec3e487d5017250447814af596962bd47a28e731de606043384af595ea3ad458c8e8c96973f5c82f8f57205a2d2c74f48b794be22dc8218fdb20be3a8c7ad8b4b8af6499ca0848b7969622dc73b86711ded2d2e57a8ec51d222c6606e8b9c95eb064c5594a5f94be410c314904094bf18bc31690d0934f091c56d8a5f0c6a269a52fca5f1cfa03747384a5f81b203547b149a7934e3d9482f8f61008648fa4d3c1db0ff21ffc3e480b91dfa269c77d493da28e01bc1ee8acf081e018c958855b07aa1db4886893d27621ab458a92cb0ebe1d14416914700de0f74958910d25961d7c3a2850f264e1b6c32a9511081e018c2ad83d50eda2bd4b0781af0376042453092a1027e05f4aeb8a5f09da0504040870301aa0b340ed87f90f9202d47998f1f15b63c0258ad47128e6009443f813f0e8e535a57ac55b25ba4434958806f07aa451c32a930f264e4b2c2cf850f035a2bd458c898121162c5484649819302091c56d8f9b1f3e3e8402184550c5248fc06580d901623a0a58cc50f00de0f5486b90d3162b18a44d18ab302d634aa57acf5520123fd456dc247065e4b6a567c66328f9298628783bb0ef62bd45308bc1134645745704a61adca2eec1d3c30f07ca1cf43c9891110aa5b2c1d3816b15cd297e7418ec9065e3ada520c06f07ba297c4d28a8e943328647788e8303163a7250cca19204606847aa4a19830e063c7d1493da7624ac403783dd07aa1db449e8747264e51cc43f493d8eda156c20780630d5a4ac48a3921f143201e403981df127a225c27580c72e9128662ad806f07ba011c23792b1228e04fc01280230212109436d86952c2e078406081c8931709ac2f2495f948e2cbc439c47902d6298c5728b230ba21972356c39f0eb251422adc06f07ba0f548a3876d0e921ab42498991274e148c46592ad073a0e7c1f683ef10e6470c8e08957255211bc90a887f264e4cfc20d855b02760c9400f80af02fa257c4a481c9018211224afc6030382143c07a455b8a461d24902856b0c06156a4abc5230e92544497592050ad6180cbae487f881e51c4031928690e71db4358877f25d614fa356c6ad256221ccb4989a519a521ce0f285ef12791fd6023804906e10736a5381cd038e038c03f46cd803a0c92356c06f07ba4ac45ec458f8db2182c2878cf10bae13dc90d86f108ee39448994509860e305a262c04904ae01fa1dbc0c725f9084e6c283fc83570b944ab81c282630c1c006412f80de0f74460881a80df1e142de916d035634c4262887303562b3c097813100de1e0c35b916d258e451c2848037191e511c1db82130e420c8ca3c8a408a1306ac55444c5a28e2cbc0d5c12f0f061adc8f281aa888b1bcc56d41f988f21bcc13385b9115a2454bb6857e83571e0c357916d088a1ab40d592c3194106ae35684450b1e2b3c23c8873025e01bc3c186cd0d5e1e142cf916d06120ef4135946910b2216c43e881f0f661fd443f809d02d64cdc89689eb0c320a6c24f8dbf0b061424a8f81ab029607e406f84c5143248e243fd2c315791ab6222858f0ed221cc567806f0f061b3443f830928d200dc35688570e6e1d143a487ed0a3a2a8a43fc4450f061abc96189de888b163c4af8acf00de4c7c23c87830d9a1ad435787850b3e45b49638a81013a325c09b87b310fe4b5424f8c871346232c9568603088a17aa4afc873159e01bc3c186cd22da0c241de826b28d2216442d887d263e257c32280370d5a16e43a386eb157d257e55d86191a85163e3c2859f00de21cc56784790b1e257c4c5865d228e291a32ec16b077e584432e498b8bb617442e5914722da4c7c4c58b2312921114956495fa28e2c322c7d1470f061abc2c792c31621163e8a3812f026201bc2c78a61149605ac80548738262451c576813117ea2b3c09887830d9a451c98f895f1792299c5fd96f510e5257e097895f0f052b3e098806f258e4c7c548c81b17b129061e481fb1ed63fb4a55817f27c240a245dc39d0ec51fc628e91988d5b0ef435644bd821e1cbc1bcd32d02f904be8a38785258e583c0b2813100de1e0c357859f27620de48c7812f0b964c7c52087f1103611e42c188b10f66489c45d82f3097a06cc961878f14f2292c4aa8ca6917701bc98f92c70fe2206c8b68131228e0de41ce82152c1e2cdc55993cd1d611fc6520931f025e172c3c2813106f2463c0b2806f0f061b342cf916d258e2a445fd976f117604dc3f887b30a361c2428e85830a8211e42078bd517a2196434388ca952304bc0988379231e451c963960f00de1e0c35781b325861e3c5354a41825e04c41bc918f228e4b1cb07806f03661e3c5544a05921a1e4a4aac26b2db523f640d8bce91d7451c40d8ae291032ba43f88ae6888b1d2422284392601067e0cf81991ed10a462ed8b22825f1e0c14888810d5e0de496386b5052a04bc50281b107f5220635a86af008a012c27947ab8f5617442ea8be88f572fcc2ed8bea85272ffc5fc85cd17e104be3c186af073a1adc35a92c7228e2814072812f2c06) (q (ReplayFast.packedGroup 6 0x1bc1ea83dd0ab60a1c356837d071a0fb41f785250eda1ca41ce839f0eb24bac29395910d2e114423892b100ee02c41d382dd0e2215143bf83bb039a22dc6518977194e1bac5408a3505e522de38883bb06120c3c3bd8b49177e44a45da42dda8fa3dbc34382dd116e240c04e8ee70c5e3aaa481c3bb12bd22de4e588b7013a3b6a16ed47d0d0e240c4e588b7013a39ec76b8ebf1d4e3acc0a58043048a0b72481c3bb120602744afc77b135e2aea481c6290c5a3aa245bc3bb0ef626bc55746ad8b8651ea143d2b100de0f741ea876d007651c4a3980250d5a0a1c2e1875f0a7e1d1ca6b81248d5b0e343ac887e850f4ac401d846f2ade51cc14385bd2b4e0ff49ef929486f32f6c5e083e716990a1e90e806f228e4ac401d9471004202bc013802508de55bca3980890d5a0f74567840f00c60f543b68379276221fc39b87470d2e4a54a6b807504ae049428c942b0b3e06b41fe8287106a17ac46083a705ca06e40638903116e07ec53043a78bd601bc1ee83a7127a2dec4d28b4c927b0f8c1f38c28874f01bc1ea893d16c90a1e1fe806f0efe451c05786870ab60f741ea83bb0eda0e9c32e81e9050e1b2c37486578cae256c51a8b7092b725a41358b6107ca0c3c52c8b8b0bca2e4a32bd147127a0f8c1f386570c8e317a49ec06f07aa274c4ef48e192d62c4232bc3e307ce25a453c8657189107a616682e5016606e406381e91346238427b8a1a8cbb272c16682e50372031c0f48a61134624941f28c4e874f0ff4037877f0b3e156c1ee83d5228e1db444882870cba1b2c37483a691230b3417281b911651976037877f0b3e156c1ee83d5228e1db414386cb0dd218d432e87e38f262454488927710aa24f4448465d958a34f432e88b1244e56cc653465d88f21da4410897a8c6b17ac2ad806f07ba0f541dd91470ef62fd460582f38ed2167c3c982f312221ecc4ad897a8bd701bc1ee8a9086f3172c98b85cb00de451c958803b08de55bc04483dd0d0e156c1ea882d2e0e17ac35787810b3e4ec40e688351396084c492829284271eaca6687e30612176c4af96b71a0907362ad837880771ab403783dd07aa1db436d930f0d2a470c9d8803b039a084a1bcc3b92386156c03783dd07aa0a4c2e283791589171664585cd19250de68e1855b00de0eec1848d3d0b9a17120e6c5cb081e018c23787590a6a0de40e642138076172c987855b25624c9c90f853b0d2a4b2c356846f0ebe1d144dc865d042617b4a1c4213ac1637320e6c39f039900ee98793b10ab64ac4993921f0a761b6c8e192cb0d5a451c03783dd159e103c03183d507761db401d821306fa0fbc3ac8535060a0de431a917725864d5c37486fd03864f6c4e78adb18da268c53f8b0b19061fc46464adb941e05ac5594a0f988634a44f28b8c93eb061c0c08f5e939f273c4d38fef202a3e9c7ef8f4d1d2a3fe4808823d08ae50f24e7c50f18da268c53f8b0b013a3a5a4d3c9b1134e270e61183e316e526c657d83e315ad269e13583ab10b2216c3d989950c8e1c4c55882811a51265613586d9292e16e467046358eda01bc1ea83dd081e018c36d91c3261e4ec410987590a6a0de41f7839f0076167c34a92cb0d5a11bc958855b0c6a36cc4c7c1cd03860304304421380764c3c9d8853b0b3e1b6c8e1869525964ac499386ad228e01bc1ee855b07aa1d7c39b87450c6a20d44be898108de197490a81e1042526064e58847074d25f69658d4e874f0e9c55b8b3b1a9634bc64d89538c8e195a1d3cc970f26244442a83bb127a1dec1d38bb6927b0c24a34895e906b01bc1ee83d517a633244d68c6c8cbb077c0b1463593ea25f44e18a0f126626544d8847907ca19720a1c4610af500ee98793b100de4ac4993859f035a156c90f853b0db6470c34a92cb0caa1ab48a383dd159e103c031846f07aa1db449e88350ebe1d1430484bf007606cc1fe94330c6900ee01d83f10386058cb66805581ca01fa01dc03b019602c428c80550286037406c80d301be3a840dc8e648287050c83a8adb2161050e06b80db01a23aa40dc8e6a80ab015473e80d71ef1015606c80df1ce900ee1fe93e103be07840dc807f22f2146401d805502863dfc3148f808287254c7c88f411dfe3d440a3814292a705543148f8f1eea3d3c77e8f3f06ae450a02ac05515b605344a986291f623c6c7f881432105254e8428ff31e3a3ecc0a1c359228501564a990d1216641ec7988fc1219e3b1c84d8455028601524a9c14f0c52401479790cb21323efc1b091428c6b297c31a8adb16ba18b4317908880ab0a3c02a4835a43e14ec567840f00c611bc1cf83ed07de1d6429a837903865b349ed95cb1b6627e406593570386572c4a98635130218bc0a58fd1203a43d485590bf02fe20d24c0cfe720762d747558187051e291a4a9c62d0c5218d482f9039131e2d748198fab029e09141b0895286f3043c1bc493d92060e7c1f78759039a043cba1817c9207240ca1c80f1127a2604316908d15b63e824c0cf6915b640ba49ed0d70c5a4112481c8b71302435c31490d2916f422c314908c8d5b4ac42ad806f07ba0f543b686ad27622c52356c93d038206dc0de806f07ba54440239147159e103c031846f2562156c1ea876d0caa1b6c987932725961a548e1859f243e06b49d886ad07fa1d7c48196310e8a182425f88b7027e) (ReplayFast.packedGroup 6 0x1bc1ee82870d5a4ac407183a7228e01bc1ee8287001a02f409786db24121d7c011871f29621502097c0e3228e4ac403780bd27c20fc41ee82870d5a156ca6b8a41025e1e0435786b7299627bc17381b1037220b4a738a1900460492097c287001a09f4a6b92b100de0f7414386ad01c617ac4609147017a4f841f883d50d0e07bc1dd81152a22049401194e705ca06e406389b914c2269450b8ccc81c704bc03780bd07e200341ee82870d5a4ac42ad83d5228e23ec29e827d0efe52c4a88802329ce4824a3e81cd05ca038ca1c81e8839b1a1c8a3806f07aa0f7495882870d5a07bc097800d11f614f43bf827d017a52c4011920905ba156c1dd81cd05e6277c5d4826f2e0a102c913821312320d8a16ec55b00de0eec8a382dd13be25a4135840a83d30b94063882d03d22242205cac51a7a179469142f38b3e156c03783dd07aa451c109884705ba1f8c31a42dd908e156c03783d50776451c32b412f801a0a1c097827d91f61502109c73d0e721cec61d412fa56201bc1ee82870d5a20d405e800d0ab60f548a3951102ba0494011852929ce04bcbc886ad1396049429480230d0e1db497587370a7a167c3bf9209042504be8a392b100de4f841f8800d07ba0a1c35683d5059a14f43bf920928fa0784a1c82e50372031c4dc865d116502f6006806f07ba0a1c356855b07aa451c1fe82610ebe1c7c2a0853d2a221dfc05e8669241211d400f802300e605f401a8302817b5444130869729ae0fac8c880358386071c0638608801b01bc1ee82870d5a4ac41ea91470eda0e7c1c683ed07de1d64006854125ee4bac00b801d0d861ae45129413015e4b0c173896129ee0e9c4e58494801b1d6403783ef071a0e7c1ce83dd050e1ab42ad83d5228e1db439687290a5214946ee92eb0a8a1dfc006930b2412006400f89632ace00d48bb898e806b01bc1ea83dd050e0e7c3ac876d0e524bac2a2877f228e0034904801f2ace4ac4993838d0a521cb46ee85250a360fbc35686870ab600d40f792c30f321ba437e85cb038602cc05e8309061e0bcc4af8bb6817b328c4bc897713d209f41838bc6806b01bc1ea83dd050e0e7c3ac876d0e524bac2a2877f228e0034904801f2ace1cb42ad930b25624c9c20586550b3e0e342948ddd0a4a146c1f7837d0d5a1a1c01a92c30f321ba437e85cb038602cc05e8ca3134627a40978b0b14fe31b48cc8c8c825f04bc13e8c6913e6319a13ed2a7115a22244668391252e2d9a097cc6b1902596c63b40bda56201bc1ee86ad0a1e0eec8a380bd15b604bc6228b8f13ca34da097c16b025e4a2c456888907222a2a097ca9714a2279453740bd817a283c4d384b2817b02f480e862f1fcd02f63168fe11f4a15d47f1403580de0f541ee8287073e1d643b6872925d615143bf9147001a482400f9567261600644b1838d0a520e743968ddd0a4a0fbc356855b131d0036143839f00de0f743ac876d0e524bac2a2859f0a4a146c1f6838d0d5a4ac42ad83d5228e0034990922b006a02f413e8b3d025e1dec5718ae715c22bc44de8872825f19142ad806f07ba0f541dd9147025e1cd416e8b0b1612142457942dd910225a416e488196762ccc5808b0316510b7616e88731476519c46c42dd95aa2be413788d884fb1a1c1c680bd06fa156c03783dd07aa0eec16e40bd8ab601bc1ee83d511021fbc18788b70f562efa01ac72d0df609f4b368d73017a258a006c287073e01bc1ee87590eda1ca497585450b3e149428d838d0d5a4ac41ea9147001a45dc01a81ef83de01dc56f830f15c107be38a88810ef60bcc3f7830f176a2ee40f78bbe91030c241838c18806b0e341be86870ab601bc1ee83d5077600d416ec2dd135e3274698826b0ab601bc1ee83bb1102240c6668abd0bca3462440c26b00de0eec4d68abb0b0305acafd963685bb0eec3bd87ef04d62fd40b583ab10b61eccb1b85810f562f6a01ac06f07ba0f548a38b3d006a1dec5738adf15c22bc40b583e5110100d6322855b00de0f741ea9147025e1cd416e803516162c24284cb03160d0b7657c8afb15fa5e8c57b4035806a2d045968a4507ca21ca01ac76b0e824da44558035165e5c94b1b8a3e806b290cb1b8b2a801b149428d838d06fa01bc1ee82870d5a1a1c958855b07aa0eec8a38035167a191416e812f0e6a01dc368800d0a122bec59a8ad713622112006cca3159a2c245798769001914264c484790a1228ec5658afd02d65802284cb03164a279456942dd95922bac56f89e515c101de184896e806b149428d875900de0e341ee82870d5a1a1c958855b07aa0eec03b92c30f321ba437e85cb05ba00d42848309060e27a4651450985e6257c187896a85e72ebc1878bc0806b0e341be855b00de0f741ea83bb0a120bcc32286d3006a2ebc5e08bd713ca2d3201ac95f12d609ac4928b51006a29324b5c9a314ba46645e2495f97622ee4b2d8bb2924b279460242f385e62f52284c38d06fa156c03783d5077626bc179881b18de30941f18b7485e7354c678965b1a2d0b761c6837d05e62fec16e89ae85e7312c6a08b9513ca325216ec3090a1101de8a392b100de0e7434b8077016211c4228855b0a4e5644143839f07ba1d643b6872925d615142cf838d0a4a0fbc1f6837d0d5a1a1c1ea83a705ba1c4417989cb0427240c1098980920724945ff42f3a28e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d741ce92fc83d3003401b82130b9645dc8ad803b018e1c0403787370e8e02f409782e925fa0994364839d2e66109c95885eb00de0f541dd914703de07a464b83790dd6351a1bcc9c50f2644bcaf941ef8ab601bc1ea945503de329c64392d70cbd07be2f5855b00de0f741dd81ef08160c2460541ef8c8e17ac36c81ef0cbe1bac2dc89148427031c380855b00de13ac8b786c909c20ba48c5812f87da1d8a01bc12f001a45dc16692b10ab601bc1ee83d50776451c28781cd03f2268c30485eb007620b43b5826b1c72266c184946910b2084c2c5840b006e163a109ccef2d9e2652097c00d22ee0b34958855b00de0eec8a384bf0a1e04bc13581cd03f218242f5882d1c7213dc36c93bb03d107e6958806f07ba451c2de910d2386149459f8495261e2754b078171037e1d1c4fc84b32996258c94a8762839b4ac40e685bd221a2cfc87b960f036606f40df8ed920a63f2479c862703360514338412fa56212fc28791770ab601bc1ee83d5228e268c0978ca30e8e12540e6c609105a43e2097c4bf1346143c0978c9b1906111465593db2c625be2097cc870cd612fc21485d321de43e4227844d0c12009429385bd09650036958855b00de0f548a38213001a0de428781cd025e268c6518e311c6a0e9458681f916d2295c4878b6683f307e463d43a580de0f741ea881b178107e613386ef0db211dcb59912110f2221490d92cd14f904be109800d039a4ac41bc806f07ba0eec09781f911fa2f8c54c946910b221f442d80370c325bba0fcc50f0ab601bc1ee81f9074a142440d8b4c8a131bb4323826b0ed61b6423b94970f8221649149469259a2d3a1d2c50f03f22e820e6c747245612540e641f984d61dac03783dd07761bd42f586d908ee13dc71888bf2d8a216443c9469250a486c52d412fa5620de4287800d0426156c03783dd0776451c16e81f915da04bc1d288f310b222249668b26874b13dc51b8ad30b5e263487b85bd15a904be1bc9147025e2b421bcc00d04264bc48ad81cc825f451c57f806f077600348a383dd25620b740fc8aed11e6489c48c8859119a084c4f28741252e0df4343875d0e8a04bc0e6836322b62c7a16ec06f07ba23aa0fcc2dd0ab6451c0fc8b2685bb0034109914705ba073491592f116350b768a3915b092a1d1c58d41f9801a084c958806f07ba0f541dd9147097e174c27b850f21f207e416e85bd167e43dc0d9862720a507e63a295a52456301456c8a45165a01dc0fc400d84264ac42ad806f07ba0f548a3837911820e940068968874b238458387452b4a48ac9788b0919462634582437986f200363a2875f001a1d6a1bcc37900de0f5451a89de8077156c03783dd07aa451c36d9327007602f433284210eb61d8c1ce839f07de083400c801f0046258c0be95ed131d0de610992b10ab601bc1ee83bb228e09ac1d292f122b60de44ad83e707c634f45df8a7912ce31021bcc06f07ba0f541bc43a584264ac41d2910d0bfe14245b083e5175114261f383e318c512ce03d81250a7d12562de932b050e1d6a1d2c3a5092a2e3c1f18c44892b1b64135855b00de0eec24a84b30a120c3c5c384790ed64b542f288ad14aa595c528450996b22d7c4c68b5a89671b6413583e707c612cc96186e90a1230ec4a98a708a134b5445685b90c8e1c542f28a748967317c620898d186512562ad806f07ba0eec8a3922b105a22dc4ad83e707c629e42f28c4086f324f41bc89a516f50e965bb83e3184d084e958855b00de0f541dd91470426272c3a295a525861e6491592f10d5e1ba42e587810b3e0e941d384b30a1212544e14509986e0f8c5c244b3971a0f8c621449584d611e428e857f115a265432387150b022ac21d3ca7f191a320c63689a30fe10e964d88b0a84274ac48a3821303d22cdc97887452b4a01bc1ea83a5192d07a695881e919910e9603783dd0e8a4b0c3cc922b0d5e1ba42e587810b3e2fec40d946910b2216c4ca87b30c8e1c4c353857f1a51084e958855b00de0f741ea83bb228e1e241d283a705ba456c59f96cf2c1e11141098b53170a5de45be44458a1e29fc63689a3013a3b62109c789074e0b7459f8165228e01bc1dd83d50ab60e9495883a9244e24643c987110e7a1cec1098c20874f156c2e5910d07710e9657d8ad716462c2c222873d250a489c48c87930b96176c8868b2a85230a4459542f3953e176c55242e7970a176c5c642dd839a01bc1ea8c97256217ac0e681e900de0f741dd9147116e084c57d8a431656261456b421380de0eec13583a5244e24641098a5314e61cf41b1421380de0eec13583a510b2207c1ee9147225a07dc9e6803b8db619a401d91d683d301bc1ee83d5228e25f46a28bff19362adc01b8b3a839b4ac4097855b00de0f741ea83bb228e17ac0e681e916222b745258b33165222dc0fcc26f0bc907a65978479026e16843d992d50b0628fc0b58b06839b17ac2ad806f07aa07340f48c8f03df17ac03783dd077625fc91389190cbe51545fa8aa9264e00dc69841e98db211e409b85a10f6615fc96a871303f22e1a0e6c5eb0ab601bc1ee8d3d13be0eec45b826b074a216442d887d0f66186496a8aa2825f4ac42ad806f07ba0f541dd91470b9644342f580e307720a4c2e2946910b2216c43e8d3d0b9a186455140e381c617442ea8b2081c72ccc2e68b28817b) (ReplayFast.packedGroup 6 0x5a1a0c4c189156e1954551418985e619542d041838312060c7f5819d2045060e0c1819120d90626828900f030a43b20a8c1510312206c7b381831ea5206e40d81911e8506260a888eb032a06220a8c1511eba206c7c4415191d6413c0bf900c828b05440a28fc2909f033c06a8e6685db0bb42969406834b22cc42781a4842b096410a492592965602470c6092232143a24cc49911c2249474581a11e8524960c7818b1ce11e066d183e12ee21e02104c20928810d4e01691b2842b0d4c10a4919803e07c48b1490f820605f2481c39707fd23f6bbe85c8916f32641df8bfc8f831f047a788b71fc91f063e088b7030239f23e0c7c11ec507b60f686ca91ef05cc190802891eb00342e448eb8346206c0c58fdc8a87150c7ac48e191ee12640c2819b1cdd237e37282c68db709dc16246cd8db61b3246cc397069521ce3f787f1034b3aa40d2904a8fdf1fc43f7904e8b5b21cc2d648c590e612622dcc48b22f512662dc849891031a4403f47c78f8e24dc44090bc91831494ba3481b832e06740c28f4a8fe31fc440d8ed3030240323f8c183033a1fc245dd7710471213e0ce819b1d9d150e4278543030239d2003c0072b9922de0bf81931d2d0d4e1a9834c8b1712142c583328b8b52d449185c486a7250c1a948b3a0ca43940cc8ee88b5b279c2d68aa4912305d418f488185aa424a439ca09133e16cc2d58cba831306247f445bf82025b7a15ad4b500510a8e15a82a28b7323dc7a981811d0110562df84150b7258ac7a1484f8a863d1a41ac3bf079a306a411cfd91ada365c6b3817f1ad5206e0cd81851d25015613080548fe3066474d47ef9d5a06347f447e394ca2ad41e08a7e8f8f251c49b475188fe581a15bc0a5014e56aa152c2a5056e1b2a248d51102021d4409f42bb8f8e0aec2488e71034a3d9a3e3c7c7033206540ce8e808f8f58fc0cb819b1cf112460d184911d590aee75284911eb90a9e15382ba8f83061c75447ab8116559a25cc6e509711e6632d81ca8f1b19143238d548f030c8c01442bd9f7a430c1b0909685530af4154477f8296484a199c33300511dee0f982388dcf103c031956f0dcd1d763ae90cb1f920d6c851475d8eba3efc1ab8fb88ebb0d641b090988e2b1adcbad40ad810e02b2328c651250d1c46a5d94c5235d1b6e06d86da8d9b1b6c06f86cc8e0b0124129807e89db186c2764431886215aa02ac04500a9036606580d9008a01fa06cc7050e2203640698e5e8e233aa40668f108e0b035406e80cf1cd51b6e9fb8f0f1e51005623680ed00290226237840501121a3422446d38df659b2366c0d11e211ab625595608cd3012c233807e8cbb052c0e940ad816e1f24a6c4015802a02b228cc0e70a31196e084813e800b00c41c2884d109e219c00292108caf0b3c1698ef48cab17542e68aac85271eac149422f872608ba2b2c7250e3611ac2b2428d851a01f231ac0d90f5e1ef43e487c72afe13dc050461986821cba2f5c041007a3c32278d045048240da218c1bd0ac90a7e2a8829f09e210c22f2c2df04a608c22e2d367005116fe20a819911e916f662783e9172d16e60c4818d1ce110569468414898315342608cd88b43174454e458f8e424dca2c5c4190051146623685188b0304fc0e1457582fa5da4014455b867a463a284c51d25f65c82275c00f142513860b080f112c107b60f6820c892b118467644458e5a14f2205c14f02a605547ad43d5829a0cbc2df43b7809611ac66343a7895603b4236815d2af25114a93807f00420824a7a43a581da11b4ac3437982a6493a170c66306764e7216ec0f308e2144a14ec1eb05c201242378663233e0a84242956e85231becb16428780f25b42132c7012e6508d60b58a62842709ac18486d303f626fc50b865b22a623141d58823030e0a720fccb272be6348a0f7c701076d07a605f8db2835705ac1d5922d11cd04be7a68fdf03263a5205ec01f0d9901f64b488e080ef07cc11a406f87c629e2006c06f07ba4ac400692cb0b861ab414394730ec614fc1f792f70c860094a7a403ba31e14fa006d3b1001900de3c480e305210036958855b00de0f741ea83bb228e00348bb8037025e00ec03b807d017a182441681ab03d207bc4d183a71ca21e3464e87ef191e30649af89f1190d07be3b386d904d60f9450a84770de2271427b8e5111be1f046228a7710f218620f4c82d03d21c3c382870d0e2207bc13581f91a161d0c62441f98b022adc53c8b03154507be4d18c9323322a120f4c82d0c1207a44d183a719262f346458ca112ea39444f841e984d607342058d4e839b0c241878bbe8357334c03783dd07aa26945e083e5175d01f6097800d22ee4ac4037850f0e02031c0d5874700f904be00692b122b6143c0fc4077806e01bc1ee92b1118200348bb855b07aa451c01d8b3d0c8a01dc59d8af116022ca40978b3280ef073432283e515f62bdc56f8af90e7601dc4f841cd8c8a2c2c5708af3160e2c24097c0770e6a2c0a01bc00d22ee0b34958855b228e00dc16e80bd0a1e073459b84f7163902f6006917700de456c38080c703561d1c05e812f11764bf201bc00d22ee4ac4037803722b61c0406381ab0e8e07a403ec0bd025e4bf49ca807d0a3106ae063870122b601bc1ee83d50eda07bc327875f07da0fbc0d594cb2c8d07be063870122b645dc03780bd025e)) (q (ReplayFast.packedGroup 6 0x55fc05c88331dba43c42718441054a08e43e3450194e60f345db44df9a5a344c6a88c5117320aa61f48d64816f0bcc01a8133052e272c87d90571f963cec86d80cf02a615dc0ed87f90ffa1f2444f883321e202dc30492dd265502de71b84bf0bfa137c271957f016e5cd44298edd010200a443082a90d7d04ce0de93af2b7a0d540b285010c1205c42bb90e9209e3f1c79a8153019e076c3fc87fd0fba227ca9f88331f12437c09292dd129a111409945778fc615dc45b4501ab7a0d5425f85fd2de60bac2bb850117310bae874904f02a60baa2ccc74b28d50bae8278fc71e6a033c17581da8aef1f8c1e383cd178d02b6874904f02a6413c79a80cf01590ef626e84e521ee405c87d8fcb21e204462a88494815b403479a80ad209d00d617981110aee16b443989450ea20ef455981510b7e00d44e58654877b4ebc1de8ab302a254440e195550fe2166243bc3e714a521ce3a8860922625bcc9d889cb1566195632a8d2d1a263264628816b1bd11d464dc8d508cab16ac695457782220bcc2bb8d772232286cb7f8ab311c221cc3f889a30b320f1c1e18b388b333a940c78fdc8aef04442cc8577223227c42df86552b02123c36486b5058e0be418096688cab16fcabd81c28aef04440b1d581091e123418f93e882230444313817302de19542d6411182c60444179875107f64e042bb4751a70229122bbc5ad2e6a15dc89a89bd0576151455a8ab7153e290c53f8a65154a2abc207851d0e761ccc43b4591956a56e452144b987f20e1c8c789f082c7044425c85910c1206f42d68751083a0fec6bf83950246058a2c8c5910972044429f932b024628fc6bf841702ea37046d1820311b128feb6c82c08973044452286090b5a1d4423f84b90846136c8cb97352802025452095670a7d140664c8bfd1aa20c241f385008223022c51f88610b5a1954088853e947f28fc522859101160fec07582ff1b9e02aa528ca650796290a526cb39156a0f245fe43758e960dd2524c3cd17fd29164f889bda31e0fe2280cd2d14c6344a1dec501077a0f2c932450197fa2f1c1e28ae8877b2ce41de8c9885430d6c857421585420852179c785137a0fe4179850102a226024dec39b0a0226f40e1860909ba183a280c501037a0e6a4dfc1030116589c4f7817d1af64eb2280c9bf0a01271609189c48a731d4483782ff0a72108c6e782109483040c32a49bf937e0fe2430c103011605f432a81032c1e503499e97268cab05f4a5a8a3b1af6162c20c83b110c21c52280c39b137a18240df84bf14822914249850105761952280c9bd0c12291430796270a0a14044b18162948b291415d8980948b27bc3074a41937a182430785ad142a0fe251fd5dd07f528eea5a89230051058e1fa81631afd28de0ad838d0cb5195632a862d1dd927166ce807f04b2271251ac71f0a7928961f3923c9437149488c808e94332a0c53483bd1491285e5408ac3078a291a4dec78513792856282850112c526fe1cb918e937b189c1fc83971379068e0d181951f4526f64f989bf1379284e39d873d14e10e3e07995d5060659c4129838e941f120c244850e8acf159c2874a09a4c62f341e38c0c906b20d45d649f3a6b2299c56183c1150127c6292853e93df03b4a0642eb85d61fe24f4cec71d120d6c75e49e7a6e61c8489f49df88da11a420649d5879e2b824e9c3c5079629724e6ced3139a3cd24e7c73b0e7a30da43bc6450ed60c24b1a9126901343a4768904d0c4a438a313c1771aed187e3b588768c1f187c881439b8c1e189a0a2c14510123eb21ccc39b07312716b38834a8c4f273c309861b20d1117e124845e8c4709dc014461f8c46189c30f90628c1f183c4e244258966497421249cfa21218b483649c58c3e189c83549c3a5aa1ecc09b49bf8c3e189c82649bda1d218b482749b99a5e16ac55b49b1a99a326a4d7c6c30e562d5c8fa49ad9756492465449a7a0323e540c38ede934b1b149c69646933f3dec0c98ec2933702942c549958b62169469d46db8db63da475781871fd5263e86090ad059e43e24c6ccd309ee33fa4c4ceeb1f3e061c80f46578cae206e40d82cf05a6398a40dc81b1cd1195e32b8187130b261416782d31e09261678482d11ff1195e32b8f7305a23be249ecb7b127a31d236dc6db1eaa060474146db832605fc74e433f864a0cfc36d4981a7ca2b124bfc37d13c925f66478b8f250a31124bdc0bf27490e661cc807e92f344bc1b1497787be48943678b3c818303044b1421d920e0874bbb4975991e0f94622496f994a0f94630496b994a0f9c5d34969941a28cc3cf8a2a92cf3ffc76081871ef1257e8098ed9030e3e3a362c6b30d8a12da401c40308a610ba19fc33f2ae1178630d81db100617824adc48f1b79254e07e95089297033c0ea49479ba644e247bc16f11ed08ce3b49688839b07344ba4097812e08ca350c0d30d411a960a986a48703091c1c04943847a502a34ac23d2bc917e62fc8dd884131a5410449378bfe58a2475c1492e3522ce3a38d868adf1bb42b747b981aa1ee23a9c7531b8d21d63b98da08033362c00c9208903b021c40e481b85a23aea32acf1328123ab2071cd490b5634a201bc03701c62cea0d1d05120da068c7b445a18b4221d454985df153916865518aad0bb22a6a179d511070e16fa0ceccc91976176c6594191863e) (ReplayFast.packedGroup 6 0x60e183873303b24daa0bdcd4f1a22177c6754179890e0cca0a8c3e5115d051632b8f7682731dc435a86bd0906558a08ed48d0636045e6c991f482231cac3948116816f092c12690c8815b01ec0398516814302842768036814313b4835861720c50256043882a811f11bc262408d81e650e201bc6290c26419a01ac82f0f0a00d4179808f012a02b405b80a1296a20b40b9816f1476121c0468111023a16fcb5681cb027205cc51d816f296a00dc6bd858b08320ec44188714806f16fc0c491a902ca06740a28037097259620a2c40103124cf4149918f23220f340a28897245e43a487295ef21bd04e64df917d281a106415b4111806a023c04a80a1296a20b417980ad02de121c0c491a9016e56f48fe95b5022200dc35b83cf1da602740ce964107f628541c7408d8312023415d411d80e6196c2f64111ab7a1aecaaa962709dd02362a2920308324d0c04640ad9aee47ec0e381890b7e0542050c627011d0256047803505e602546bb818325662adc0c18a9f156a35dc55283b514ae1bcc8fd8a7307d21cec3c9891111524abc544851d1b1a02842df81c6814350aca2b9341155e30d45324095811e00d41798165016e43b4056811101424b4c99e84b923fa02546c993511475028608180a104f24b4ca5a8485023a022c4df899b0052101415b41119cba396c87681651f46068c8a08ab5156e2a7c53280a10e761ccc19482792cea2a9428e930511cd02b68768165015a189c99e81e7097102b683690ed02224644039940d015a3bc2088d0ed014256f47d181a3156a2994196833121b2423c12d94b521fe084428086df118502de04780b7022252d409c810302e6058e6b99351005104e62a2934d228a14fc20e842307260e546c98d73041e35fc04588de822302dc04789bd022104763729219280104462a2841902e628ea05bc08f006a16b40bd81792c120ad2050ca4d05fe2942047c03505e6023c0889575105a26c48d48189078e072406380b7014240340b58d2f07ce436a00cc4230dba0062088c2f3011e00d40c18ab2818b2444b704091a4a2076a047c2f3011e024405cc3b91a9d02de1738b9a81430ee43a84091811e00d417980b9064e031409990ed21d6414405b85ad02a6075c24987fb248e1f5408e8f8b020605f404880810116213c0508ed4818b02e40478035018a43b408885ac818b02e4047803505e60314088c3970dca214cb9a8111020605f4242808b2c4612ec6ca846d01e62712088d203227d03162d68ab320da068c0cc81032c963bc205cc08f2566059401a82f30aee43b47148751017202dc55a8a9f14fe290c5528a650a3a1cec13583090e665aba05bd05121da065c05b8f8b0116243a05cc57721da16b471597350dca03142a2942b0a7e02e421196470f560e741088038818b1b94b9a8103232205f4aeb8073012a022c4e08539058d02e6b9a8545285614fc3b096470f56574c01c40b7a1da41440cd8ed4811f0bcc05b8133006a14948a592d32a6a023c507880901724cac55992dd034a130482490df03363b3205cd0ed20a23b5431290e6816f05d401a853304ee02dc101914b25a61ad4aa440b7806a14cc0b8960925a61494212932a815b066455940358f0a00d2026c61f1156161a01ac2f3006a02dc02680b91aee0ed48fd8609097e5d14056955503820ef43f78965156d02b60e185bf02a22ad452880ac817304cc80690e9209e054c05c95550fde3b4c55b8a7f01aa02140ee87f90fd2031430481c1018e21dc1de40c5a01a15f40e0816d01fa3f1a05cc133209e43a40a9900d1e6a021c06781db0ff21f249fa89d9097e0b3430480b905d6436c4e5955d02720e1c385909f03d6249205cc57d201a413c79a80cf02a6076c3fc87e91f8e207450d87ee809b02dc01a82f32262058c026860903825bcc27284dd077a272c9d78577201a43a47e390df02224392026c0b72262058c0e082f3006a02dc89881630bfa1dc4144804d017215dc80690e9209e3f1c86d81530f8a272c76982cd05f255ec85c848305c6036c062823f213d02e61798035016e44c40b185fd26fe548c3f780b8809b0d549d78577201a413c7e3804d1da64dfca914163816e00d417982e905d60c9c0b186092de64ebc2df89cb02a23cec82b90171f26033cac5416385e600d405b82e905d617f40b142ebaa2215dc0a88f89201a43a48278f3521b62adc53f814f07ce25620b1c2f302c616fc14b815101710ba605b81c281732adc54f8a9514e6294c2819389156102de0df80b702ca00d417981bd05d2189ca5a8609097e0dd425c90e9209e3f1c79a90db05d6054c067836106b2076c84f90c50ff209543e48231059a02e225cc4b905fe4d8c26f83cf16562c8c59d8afb05522b5a25ccab5156e2a7c5528a7314a24d8c1548a5285d306f409990e9209e3f1c79a90db02a6033c0ed87f90ffa1f2444f883321be12e44e582cd0172273425f960f2bba589c96e87152c5e0ba225cc133037a0d5417584bf0972182217fca4d079a0f3c57441338b2204cc1e783c7161504ce59c83c3193102de0df81bd05e600d40998165052e02dc3b98627296a4cf449181730c1200a424384bf09be19541fd82ff0462140484f8fc706c20baa280c5010f8e0fa45248ab68f8f294c1e68b528cab12fc87d90571f963cec067815303b61fe43fe87c9113e))) (q (q (ReplayFast.packedGroup 6 0x31142818b8e82a30f1c6718c2f0b560542107c74b03ca45a493d82f926e60f820bdc44f2222113429889df0c8103163a585e90ee25c4c2da852502ea0444b04820f0a7e166418f806525d50136116804d018a0bd46458d0b1a4a0f1c2d5874702f623fc65f93251a3105ee66f847b02d6229c2c185cb02f60794b9c42f585ea342491a8cdd0de232249d88c3f07ca1cf43c9891110aa56cc9c48bee85eb341c6438cdb0b5605ac2ee83c7136645cc3d983a912125b0c5c38cbf164e345ca24868d05fe1a0a026c04d045908ae37d822b0d0903163a382f50189082e105866685eb165429286bd2cda24aa062d7130b6a16540b889f1018a463c24542e38bb20b8a15dc3bf05750b9e3728992842754444a740c58a4a16d42599463265501363a39373018a01343a183550e8e07943af932105ea1d6c1be839f073a4acc343868d042607346808ca91ab6303469f847b0bb21cd4931851d02d60e4a109c743246a084c4dd8c7d193e2f2c648807f060e14745108c35161e24446bf840124aa5b8a109c743061e0f9411a8bf7077e1d1c6998bf71402084c15d807f16622e446bf8400818b1d1c9b980c5009905ee0f286410e8e4c843af851301ce080a062c74703ca1d7c99082f50eb60e7c343868d018a0b9c38487130a3a0fd45fc8c931a6a280c67386cf0426258c5998d7f08022e4c8f4817b0025100637d897a85cf0d540e6874305ce2f34650842519250b9e3a183c705ce16ac0b584010e660e1c179869d0b0910065f38c030bb21cc420042e797f234d4501861f0c8a1b3c48289c72eca05ee2cf84cf198103161aa89f305ce146c28e8d3119c625d4367817b01890b9e9af874305ce32746478bc9084b191436785ab138d0b9e3b2874307ca0b9c5fa8d3119c630d406242e78bb64d6a026c74705ce4dcc3a381e527620bd460d8c3118ca2ef43ad8c470bbe1cec346851d08f605ac0268c5885cf4e24173851d06f707949d882f518890b9e3a381e527620bd41bd875b0d1a0b9c39d842518310b9e6248c3318b616ac173973a884b31146178bbb18ae16ac2ec8733061210060ec8cbe87eb0f341e38bc486f70f1c41a422d9566003e006800e83631b740d84129a66a364c9a04033a62e0dd40de93c4801f00cc007874523ee24dc5058a071a2235346958ceb0a3a16ac2ec847b2e4222b44558889119a22541168c4f0e8648ac6a386ed08525a8488f8509150e132c2ac824308ca034c094923e845b24dc695874523ee33ac2ec851d141a0c6c6dd91dd023a4f0c6b9822d2cf6351a116d331045a06f41bd43958c92147c4784033872a003c3a292f122e24ec46888c971a9a2e5c6278ceb1a560c3c1f18032877b0c240b591732d510e566fa800e87270bcc2c3400f801e2aca1c7c743138d0e1e39983cd0efa271c47f86a72c41003e0078d4e86c7164c32f42c788f6472cb9042118c8e271a0f4c7330bed06c62119208801f0034007411d863636ec08e874b253d02e618a93ad03d1003e05c81b1001e07a618a83970ec60f449b1834b270a0fdc12e81e10605003e68893b1139e003c0d88d4d077234ac6278bfb166e14742d58182801f02e40bb96ff223214943b982970b964ec4108800f00d25a6c1da87210ebe1d6c1cf92f707de51442a096cd03d2070a14bc177294e37120d8c0b9267a02e4ade80b922620f4c0b793ad0e5a06c429f812525ee077c1fc41b181724eb4396913102ca0f4c1b182790b3e17240d883871a2106c637282f9052e0b0c16381b1293246141fa4387a79e16f45148d2a86c7457c05c4345885215ba198c57f030a161a194d24b2d410bce3b5970c85c705acb1d42b78a3a58da05cc00d0171088e34396ed120d079e3b88525223216ec9a888910e5d075e42c8763119a4e4a088c71d022102e605c8d4e82f71cc445e87b10cb25e6c3be40b98172172c0bd82e3276234446a68c9728aa313c1e386eb07ca0c3c3c9935b122a2444695888910aa17f4af991c719d6079c59b86ab085232ac17c84d1042e067605982e482f702e42e58747271215dc5068d11192e2fec39d82bb172e1bec990875f12c6078417e80bf2d620fea05ccd4f05e64ec40bd8d4d072e1d8c3438d11192e313ca2a83c707ca0c3c375819d01720adc86e891107b62154b658b36833b313c62a8b9704362124854854f214905ee6a68c97189e0674a2a83e5061e02e437582b726b6244469587b125a6075a05cc17b044602e20f7c39d071a031c0f783f30405088e06392d32dfe278cb318171112e11a4ae8822285e71d1c17986d327be0ca4196d32112c50ca60f080bf04050bfe96e94c485e70d143a39373033b15dc6a68c97172e0674627928525a6489c48581d6835709ac18481aa85d71d5437c872f09d2110418f42e98e860c3c47842e78f66242465f42e38e761ce468742bb87ce25e44794211ad9e2e5c17182b705760fa410842e392221ec40eb8d4c85775b3c2de879283af075c66242b78f261cec68842b586c644bc51242938bb233aa097c12f13ea3a9c0bf8e7a833f267c81e41959556067c75781951d05084639d8c36841f452c36088f88407072451b81ca833b2acc6888d4f0172067208bc72d022d079e6888d4f189e2e5c675850328a9075ebb28bfa834b0b4c16a90948347400476181871ef5067664b8d2b23922e5a0ccc3e91451) (ReplayFast.packedGroup 6 0x99c47f965304da346a054c5ab07a644c49d683f902ca0c141be95fd11561ecc41c890917da0f343998335197e07dc89a8d168037177437885ab0afa006c9b68bed170e4ec498a8c3d11fe1cf41f48a048073147439d80ab01525cec45687b3121216acb4b847b0ed209a41548aed00722d52154c9090b561da49b580d9060e4ec457f4269ab7a4eb418280d916aa0fa45dd40d992121ccc98a86990e3102a62ed873b0a3a16ac1348be316fe27744ed89d7163a1ccc379826726d6241c47f81d9104e229c182830d060e0c2c473857f185e05a423e91dd0f521f340f2929d24fa0c7c93d821704a60bbc1f580a91b6a0b6406c93f484d356f4898816516fe0aa461740ab8b561da42be826908f65cec45687b3121202aa01cc6d700725e1a17ac429072502ae00d936d26aa4c543be8aed16aa00e63839220803707941e99131275a52d41fc83fb02e61c84396855b04be0e7c18080ab0a821d6cae9840708de485401c91d30035060e5e78c1f03062c4a134c5db04d22f8c65693550b6d09a6898816517c632b41e681e8818b013411680c504d10b362e0826d0c861434285896307fa1d8c47d82fb25ce1a5a134c9d11a750316062804d045a075e0f29382818b013411680c513a234f2062c04d045a0ca406281e513a2075c3b28d07171e2cbc5fa89fd276201a43998c4504d232f4166936b0b3e09b4321850d0a16258c94c876311f64b9c94a42cd97ea0c1c2ef89fd120e23fc466890d2dc20b3469b9615223e146c34385c10ec612cc26742cd93fa09b63a385c12642133c3af426997ea0c1c3998b2f0dae177c39d89fb13ee1bc43b285b308ee5d9404e8907120a23fc43e8889119a0e54486849f2dc213e41668d3708525854b2b96a109a21484134826d25ca5572166c5b317ea2cbc3a3875f0eb60df43468a231a61075e9978330818b27440628d0713a207941668331066e075c1668c4517ea0bd4597830707d21d1c36b96e1121a4ccc9778d30866f0d541bd40c593a2341c4e893b117ea32f4622976507d20312198d5bd1a0e0bd44fe88b2865308b402689d119c50bfe2e0913508460d7a140cc0d07922d1a0ebc3cf079a2b9a058c0af0162555400e91dd00e616020ced4ed2dc10136006822d009a17c40eb819d009a08b465482812c6631cc64485f303ca5bccb098b0f2d5a042489d89bb19225cd428e85db090e5a648cc428183ae0674116804d19522dbc2f981e5050218fc63942819912063c651913b1922176c28e82810f66245c32f83e92762306a0cec22d033a17c402642ed83ca19020cec22d009a075c0ce42e3835e525215bc3bf07862bba158c6f908761a3c33f42278396196c0e4420f8e8e1a44113956a833b067489d85f303ca083a0cec19d0be6079431f419da27617cc0c793b103ca18f42cf82b1061e067413783e305c60eb442d87b31a4208d415b8cd485c70f8c1378d3f140234e417192ab052a086c059876305b61a1cb308824833b0c3c5d58b89033a2e42171c3e3061e07942f98d3f140234e414a87630d0e4a5c42488c9024e21540e2816514490ac661f8c6516c6311c1f3816b1ac9075e116804d0be2013411693b103ae329c6318d2303ca0f1c2f9913b1a7a05ac28e82b110b61eccb1b863f19a50ac6187928507562ea413596f316890a6e1cc875e842709ac3db829a841f031cb0981cb2c3a0424b9a8853090e063ca4f41f98c821d8c0f1d5d507f9075e9d8804d045a17cc0f281d71832078c5b680c72c26072c32d85f303ca031c0e5815b2c260424380913b2e6a0bb43b1879d0ebd078e643874303ca17cc37983e9190e44ec64785db0f2618fc488930918e1075e0f285f3078e075c61e81e3170e031cb1996f3040632dc1fe8b2703f20bbc13582b083c70f1c9428859119a27b40c782950ec64e4c68d41d7878e07942f9913b031e190428381d7018e1c040f1961283af17cc0f2863d0b3e083c4578c45171e27f469b897d052a075a107c3e705fd078e0e5810922fe05f20c7c7470df21d7cb3682948317086c194417b88f6147439d96e12d2e24444548587066205940c5818f1ebe084c753415185aa4e62062d74111fd01361169493018a348c0628d21018a01341168c8712620f1c6838cdb1a3616ac2ee8739136644a43d98b87122e083c32f83e5187903160628d61018a01341168ca7078e33fc6af84290dda1cfc5168a3102a234f428e85ab0bb211ecb9d8a870a1222b445587b31112233444a89090996447cb508559197e118c069824302924fca0a8c5e90b6a4b4c8a8932b0c72078c19b40c5809a054467e8d5d0852177c3788ca5144e1cec11680c51a76147423d82e3115a22ac44488cd112a1344265911f2d42155c2ac846301a6090caf4891d0f4503162f48cfd1aba10a42ef81e5018a05ec4b790f2863f07948b4419d87ca08d20a8c73b009a0544651819d063e323c63d8c190a3a16ac2ed84292e765a5c45688ab119a22541c9c4432d410c7e6478c7b2e7622b4466838d2582447a0cec93104590546026822d12624ec41e381510de20c7c1c985ab2e7622bc45687b307ca2334b618c5d2d422bfc214821705f2067454343938bbe1bc469b8c4512ea10a465596e1042e2454488888910aa5dd48e38b2f0d560be40ce84d0863f177c1e3873b05ea16ac89488af05ff0f945b042f59a6e)) (q (ReplayFast.packedGroup 6 0x34f428e8d6118162d1436b80390f66238ca7f86a702ca0e3c8fd8c6283af348c69e800d07c2059c10892b30a3a35846058b450dae00e43d988e329fe1a9c0b2838f023a318a024c0490ebe1d8c9d887472316535c6ce8264839b0a044cc83cd15e1030601b80c113c617f40b3860b001a0a5c1f0966308d24b4c2a440c1a76217f496980c0818b1a4c20f40c18bfa0a5c00695350b3e35849b68012806f00346918167006e282406096f3276203120d4c2f329fd03161088a09039a03146538d3d1752318c942816b0b9a45ca062c211195234fc0b580c482f305e40f081df12c635fc1fb417982f20fe41cf8d7e82f30ff44b18a150351031665489ad135234fa060d3b1006e17f496995352de6030451996ff02ea05c42fe87710432059c305859f0b1a0314104817924ba0c946e0841b0aea5314219959b0bc60ffca1980a082f316340ba81710bfa12243b896f3041208dc0bc8721107e370420d8575269610cc15385e309ae02820bcc2090c165cbc98595710bc64d2c3af80a10a32080a060d6ff02ea17f424487710432059c30586f905621d1cb3681790a4a03041c692c505d5030610c87472dfe0ac437c966d02f223e40b885fd02ce182cab8832503e6083c34085e30182272404689ef0581030615887470df259b4b7f8171043223e4192820f0bc61dc424485fd05461d1c37c966d05620ff406082028353029cb8041798dca05d40b885fd09121dc437c919504ee14cc6e0858d088215d425384e8818b3584a858013994e35846058ba90026318a01bc3d902ce457c0d481f90422075c898816529fe22ac44a88ad119a09e41dd91fd2de64eb4a5a81fd018a1c843f9872d060a05cc49185cd0a3a4acc0f78a33261623dc243841b081a474ca62842709c6135c37486870aae05e4314862d006e2e943af88e9131d07be3c688f10ef207bc6064179818a19bcbcf842702f106a68af96f322624eb4ade83d3296a07f439087f302e6059449181670422182c69e8d230b9a06a484f90ed12e606cc01a41a9a75a1c84ade83d3296a1fcc10882790432182c2e491ef0dca1734a7f88b10fee06a4a0084232d22136c26b90a102f325cc0bc41a9813612b495d81a8842316c42d28d3e83fb1c8437c966d295e110447b41f99a4a0f345f841ef879a1cd46ad41d79a7e0f345fc418f831e17742ed8cda831f338c2ef8d0682d3007c0d84167845a059c8f0804c82cf02ac11685f1003102ae116804d03ae08b400c804d02ce35844e881e50be602acb1996f30c8213d469d8d211686334428e85db233102ae05581f882cf4ec4116804d003227440f285f30156059c9aa81691a0e2fb459385ab26d6241c43e97390c8207f465b4169815627442f9816917ea2bb42d585db0a3a063c0f7963305da24a45ec41ef980a1bac2ed8bbb16aa0fa410d8a292152059445d41698e7602ac0f285f30e6605a42d5832b0a3a5ce40c7936d184e08446674169815627442f9818f1a6e07e4296963303de085c65e876304465d920b3c22d009a006405589d10eca1e8469e8d231462302c5168b4518c6246c2d5851d0e661b5c9b58743060e241447f8311070e0e540b481670f4907f627a809d2cd507e62f981e52c3a0a540fc40c58e7e1d0c62f40ab8be60794b0e83d3052a0fe2032c1652261006611694930031006e0358d368033006c6b0804d01564d8c00d8d210036031402680ab045a0194134857d246a079439d81fd08f614743b493b104da0a2c16c8587003222aa16cc1e502ca5b34166428b930e0b3200cc2cd00320ab44ce426d8b5233420fec1e513c20b345464065818a006c02680ab045a09a467e826d03ca28ac1664019859a170403281fd00322872136c73b2e4222ac45688cd10fa14743b493b119a230245a187a318c227ac48e830710e21fb46ab93271aba447cb5082430d1502ae026822d03ae006c6b0801b015634820bdc26708f61da40bd870f0e26448cb71417b88f61da49459697115a1c3491040ab818a006c11680ab19fa15f491a81e502f611ec2d4859f0e760a2c4b88b7904da190c5d1971109ea1434285856f12c64b02055c73b018a147400d80ab2d2e2e9c145c3e927623182055ccfd0037013400d93630155060e11e923e8157013400d80c5045a060c1458d230b561da428e80aa85234dacbb28b16851709a42d5876917ce337c58f87330a3a4dac4828be7276230cc3a1830726d21fb467d8cf5070652f41484183818a006c16c804d045a060c17a828b079a0f3c572428b8b560a2c185cbed26d62c9a145c5dd0de211ec2d58769120e241447f8839114e57f494581650e121c4c38b93d30e420794b6683b500d22fb459386d7059a1d7c45f80b106fa0fb497b83350516150a17ac5dd0b561da428e873b2e765a5c45688ab0f66233444a890926aa32fc9d8890906164dac5dd8c01264e0bd4602430b95fe2bb406cc30701b1060e11680c500360b640268cdb0b56060c58e936b17c5060e2ed873b0a3a079447f88a711ce4abc0b293e72d9a0b340c142d9809a09a411642a9910a1ec4bb2426983ca4cba00dc04d045a075c062804d0036348c2d587690a3a33fc055d73b0f66302c01cc90926d62d14ade93ad18c60c143a180d880370314026822d0072006c66d40a98dae488200dc1e5003602a45f685ab164e2e1c4f686d726d6) (q (ReplayFast.packedGroup 6 0x34dc9cf8b8f12fa062c622401ba45637d42d885d300664b0c374801b0a3a5cec3d9809900d2317204cc7650e86036200dd2c30d7a1d1491583cd0b62006c4fe8d371192059c3d88cbd26d632fc5978d3107a644c49858423296a248c0b9844d0665006e49b917700662e3c622922b003501a639f82028077004c01b803b245633e40348c7d077e45dc9d88b81186225fc90e4069926e339428e87690032182c55389e1135e48ac67c876f0e8a45dc01992c3170230c435786bd243a1d6c1ce839f0d0e514409892970e6a232467988a926164b54a7f85e312c632bc0b281c301c2108c07384b68077004c01b80190e660f34915803b1bea31ec671809919ed00ee49b87330b621d9401d8ce311562414bb388e2807724dc0198ce3185e48ac28e830726d233da009c013181200dc00980190f3e302a01cc12706e1004e0098039006e06aa01cc013007200dc00c860b0f3e00ec3048cfd0baa1cec0fe8209194a0efc9998d3b1aae1cd4034403b806e006401c80130f3e02c401b8ca5077e0c2400c8a2b015e357405e8cd1223205946cc819d007625ba05ec5d5259a596c4448687122a46d44b7865e815f00642ea873b194a0aec5d38a2b0c9e1d1c057918d16865de40f3896e815f00642ea873b194a0aec5d387470c9e28ac305850f11f24c843af838d073e258c05e8d8513f2100405740b1806e0064009879f19f900ee3a581e68027348c6b080370032004c01c803b14121ccc3058ca71a7a515404cc73f00d100ee3058609105a1ccc1088a0900764ccca85877d11fe229c04c973b1a79026663f950119cd00ee305898d0161004e6b080990e6600dc00c85b1007228243058013194e0c2401d9455168a059cbc3826b19a623fcb5d91188077329c18485250e6616c43b287710432182c01b8a3328aa1cfc21486ed02ce334c24192d3223216ec372896d221605c40ba81bd0b163f3c87882770d961c0c17c82e50452085c631956d06b2152c01d90d4802702643998037003216c401c8013194e28c45a29787043a241c6ac887d266606a2009c747006e006404c87330b6200e4504821911f20c14009918d22324ccc0b2950b0efa23fc8a98ca72d522ea2009c747043223e429280190ba61ccc2d887710c16143c6538a33131a334c36a9765120e23fc43e888922a657248a4840f0136004c37d944905f209d4a2593a50ca20c946e08105131206e43e040138daa28cc10c88f9060a16c43b88a091752004c37a91e92d520e348d8831d0722522c7288e4f02ca02cc21385892b5a0cca04cc03719fd00e601b8019007202640fc41ab83f2006204cc019035602640f482090399083e2d2972084131bc42ea873b034e10a469d899502f1080e214817883fb182c05881ef89ee33420f4c099035600648af81cd02ee44646ae81e90856334204cc1ab0132073400c873b0ece34ec4ca851d2e4222ac9d88c61264e07f2058c50f0b9216b488340998032073437881772ee20a5c8af87470c9e06ac2ea87730c164d545158b43223223e4470811d264202c40f48cd10646318443c84f708ee02744928883099613347678ed90b12109c05983af07d21a0c04c97510dce0cca0f4cb43243633420e6ccfd03571e7c00c40399a46358401b80190b6233fc0d587651a7a1474b9d87b3007106ae00c8cff0b62457c0bb91190522241c43e81a9968a486c669417988f65c8428488ad0c5251b20b3c2a9259900de978803680d3169403440c1878e2752034c51d061205ac0d44049aaf6231201bc03702ce07bc0f480c1006e059c0bc800d0f3e2d0c69d8c0926aa2654034804903563292024c00d14560122034c00d1a7614744ca93551812175439d8767174e073437993b118c20fa4514879302ca244cbb88202809311fc27591d50a5a1b7403483ed0091080e0d881fd855a355a0bcc167006e175439d80c1001a5bcc3cf8c0914562e9c15d8ca504f20f4c89894b50762248c0bc81730e424c342c541ef801a07e20f4c5fd25a60302058d60f27c202c20ebc199056e2f2a0ccc3c9077e0f3458740c1801a030401b81670c1606640eb89f31a0e348465b8c8717da0ee40b581e883af06640608167006e07bc4f981d70f3e34ec5a18cd1194a0c244c541ef8c1616b4b7989f30f3e073669d896b115e32920ccc167006e07e40cc80c102ce00dc9aa85d50c1616b42e4879f1a762d0c66892d508f21b6404e88ad0f6621f409b84a1081e073463083e9174e4754177885f0a7a0fb447d41cd863647741ba838d023a0b8c0579511037a4a8a0ccc0c102ce182c2d685c9006e0664b799131275a56f419081fd04721e7c61f8d1d039a2e220ccc0c102ce00dcb799131275a56f40b2832103fa211c0cc41cd87d247c20ccc60b0b5a1e7c69d8ba703323182060c037039a00340b3860b2dfe05940bb83e103de03040fcc79f1a41030606081d683df278c4ff9662839b003401b8167039a075e3cf8c08839b00dc0e68d21006e1e7c0b341cdade6059cb7f817702ca030639d85d50f3e32945d38309056900de01b81670182075c0e68d2280d352d41da806923aa14b497a817305f623dc88e84410b150736006821103de34f40e68bcd181a080c57841cd801a34f40e6821103f2329c5a28203ad8605ac3d994fe83f332a45a3830904d605ac1d5922d29fd07be00682112566) (ReplayFast.packedGroup 6 0x1ff444f92611bda08f46fd41279b22049a0a5c06308b61174726413d872e004a09dc71d26e6004a098d4e925fd04be30580aa824f377c0a48da481eb010401f8da6817f1b0ca099162817b182c2f7804c8177075c3c340b18e420c4ca28409988aa10b444684fc812f35cc14540698dca1414b20853b2d2101263a787cb1969005e00e88c68027004c024826d002e07841ce8068811356a48ab40699242232c4a4846b00e101162e28173005100e60938038802f004c02480170c8209b41cf839d1242011c14a8db5008a463c03288cb0025019695480891291005e02280130092005c0dd8920802f09b4022918f00264d4c1368045231e004c04c826d00ca0fb40098049002e01148c7892102760e740068749027a0f846c080690b921dc429588f911964aa443f8661067d01a6136806507da005c00683e1008a004c024918f124204ec04b8047073e1b9403484a7255101a625b80f51b66232a032c045002609b40248017231e2484023839f027a0594b49837d0f1e0fec0ca809905de1e440068a090162184c6298bff1396326c17c8d85167628441098d45018a3322022c013009209b4032804500d2190407381c7026a25844654069802e019402280132d260124136874904220e7c1c686db0452148c49088cb25522524097813b1b6602ec05f88751395005e02480170c8218f4aed84ad2af6072200bc0172af6004c05e8274802f004c05e801700ca09d4b0740658092072200bc04904da004c3a4839f00d201940e4808b2bb627bca4e817d002e592a034c297226209e41e980692c3a079c1fd8431086a35fa032c013009201940fe81cc80cb0124136839f00261d2409e9693017a167c0e48921008e04ec3e781a9012e1dc4a47816703da0afc15c82b30d9a1d24a47857d01425a4c2a388cb255209d447c8675041e0224a6381ad2c9e12fc4e580650296054c09885e121f1052e87e8f9102961782098c4610261019636685eb1ebe414c82a8203029e01920b3c3fb03f20a9209ed20b027a5a940d540bd809209b4a88918f038d01260098049017a09b48c780988093004c3a480bd036609b48c780490bf60e3400683e101820fecaee81990a46030c25e40bd802609b40b38773030205bc02485ef0bf602f43b98749073e00341f783ed2d9a126441192a90b92232c2538535083236cc07a80bb0f0102f6009826d02ce1dcc0c0874902de10540b081b707660e740f0872d017a1d6a0c0c15f12ae232a0b3c16702de0124009860304da00341f08415036e07840c0416780261d240b7804904da544497b815f0a46005c465856b04c6255c235876d07c203042f1816682df088c074826d002606dc0b786030301088e006801302de0124aaa85ef0bf6070c2ae853f04ea17220b7c0492aaa09b4a8892f7003a56240e1409982de02649544049809206fc0d9826d231e004c2f785fb073a0e7c006899104450126024838d04d90126009860304da01240db81e1052206064c8832d03010a46136801303c206dc291874911960edc2b54049a28e004c02481c12a2204d402385ef0bf609b41ce822391964d4c95485c9083a129c25792151afe03d20c0c7490a4619dc9544049802609b48988223073e0e742fd85ef03860124b6685ef0c0a148c4659353255252642539215030204bc3e080bf0c52272a111c1c32d9a004c301826d25ee057c291802500461d24465856b12ae11ac1db844909ce1acc36384b51afe02fc8f682228093172402441879d9240240c38f82842f085c15e8fc506b642720fcc2f903f235fa145c4230a810a06056812484eb148ca4c426da55a004a0c0c1810cd909961e18212846f064c77742298c36184c3364223a96e0b1210bc2bd06b20d5c7db4211aa222482035c06b1f05049e1678126827b04f40e1420f809610146e042099dc6064c7cc4203a04a40c411e902683fb1d242fd852b0ad254444f841398d8204e20fcc439087a1c0a0f6c2ab057e1b2a0f4c03f11d5079e47b93ac80d31cb4297806883af1b8c370960e8357587409e8757035507360e581c90276592a0c0c1cd1cfe06047a841cd832605fc74c41abae8605f20cccd791baa064c6cf40c183ae066406041a9811605f2058c0b1209905f6b9a8d89027605f20c5c68d0cc905c6347888082cf370c6ea81811af104c60a9926e824f0b4c79040d983d6246205ecd690ad502c67c381931da102be4c68d4e8133148c3a4843102e621d2035d04503263b22034c08b076205f2032c4610f7d00eea5a973480733ae47934037a8fa097436e81ec8067185c31490d6803711a4ae84019a45a5c72009c00d00362fb400d8013006e00640198be52456301c6fa8bf7041e22b4466835c8067006c0098037003216c4019922b00765cec45688ab119a225428e85d322ee2d54602806b0e7e10a49348bbb0ab2085c1c6803880774c5c2ff8bf4806700dc5f1801b803634841e68037003216c4009801b19b64c5c8bb85cb0bfe341c5c38033077a321a019d3170bfe48ac6839177170e346c3a28033187a00ec46492ed252d00ee2d888a90f62534c032830a8037004c01b803b0036006404c85a50ba64b0c374806926ed02663a295a51a75006e0098037003200ec00d922b1bea0f342d885d325861ba404c973b11621ecc9138909262a1a7c8b28069194502668bb87452456))))) (q (q (q (ReplayFast.packedGroup 6 0x151c19e842f0426386202dc05b100e0f24a888dad0293052471043c98c9619141e443d580b6192c323864506aa38840a7814902aa366c6d68e0b06d237bc1108811100e54441e4c327068e0efe1008de4877b0fbc95643b98bf60eaa1dbc5ef07550ece1cf850e876345dc52b41a1834250621d7ca8504d632fc47f9153075e2ab41348a790a2a235a1d7ca85197e1cc43b28645120a1474174914f14f10eae0f282aa8753248c022439f8c6e0192191c5290646079a1cec0131551083e52e820f14f90e6644392cc853b1d5c14e43938c160ee469e85cd1a450e460328642871f004c0c4438b83ca0192176c013130208b205ec0bd05d90a9e05e82a6855702f41554387817a1e2a108c0bd042105ee05e817a80cb02f4032413b817a04ea010c0bd0041011605e8044853702f414d4383817a138204bc0bd012d05c605e8170859b02f4166437b817a178a098c0bd026104a605e8128822f02f408b4375817a5b4a0b1c0bd02c50dc605e899a86c702f41cc4035817a00d21b0c0bd0b890cce05e833286bf02f4493435d817a15d21adc0bd1b650b9e05e82e6869b02f46634345817a24aa1a0c0bd0a650cfe05e8946866f02f46e74335817a3702198c0bd12010cb605e8db8865702f46da4329817a36ba192c0bd1b450c7e05e9552863b02f46ce431b817a4852188c0bd1afd0c3605e8484861702f46b94303817a4682014c0bd005101fe05e807e8307258c05ec00d1276004c05e8991030601349c780aa830702f4305931712d102f605e800d12d224ec9ba8012817b24ec009818307ae02f20c1c5f5030508260b58208846f41ac11b8fa085ff176428e855685eb173c94542f38e8219ca177c61b20850bb66d181e6841f163c10742b78b9a0ada0a8c26f02a10bae187873d05690b8e1e8831511b10b861a0822285b3061492642c5864e004a161c47109890afe26a92dc857b09049e542bb81aa033478a42b987ca1cf409b87b310421aac351885d07590ade0b585a529f90ab63a082ac80131f24407800901690ac607e83610255049e041803d01aa00ac093925e855b1bbc10d91d082e73f4c869835b2159030606081728557019431e41d784a6075a154c10528f10a9e032863a81531d9405442958c0a08b20a8c73f02a108a63a4822884f7443c00942278e924dcc00985ef0c0a2ada108c52b12564762104c3c722e609acb6183ab0f665d7a0ecc749041d054621486470ed6147423d88ef2ada239444281510d35075ea32883c835b181c300844a82f709ec311417382e62862037c17b14b201bc542417b92a229b41f38a4e82df1bc40bd41338b7e0d32032c5c302de18c498b8064825f1cfc1a240658b8204bc0b7863100c904be09781330b6a2aa20c8c20920b904ce0ec8ac30b8205bc318813300cb4df40324133826607642cf8ac52762284c0c8829515022a8453b8a990a3a0f94b4b41918ebe1d1c0c885db154106465458a81154229dc55f92af07ca0d8a099c1d902de18c42cf813303ae019695688cb04220a540324133832215f427a93b1035a0a9c14a839f0b4204cc11380b315324d9455084cd25925c82153c3f907762a2c55085b714cd0646551851d0ed215f40c885a1276206b414a8a7914d61d7c6868733060e1d1c9d68ac12c7a06aa0c8d3b1035a06420ecc60b03b102c69be80aa8017002c0584037801600da094c00b02510a96005959a8547002c30c429f8016269214ec00b28d5085600582148523002ca28427980160a7213ac00b05c109b6005895c84d3002c9f4422980160e2a111c00b2be108660059340821f002c08742138016530a107c00b2739080e005944e83fb002c8ce41f9801623e2082c00b020907b600586ca83cf002c39741d9838e02aa0ebc31507a24d8c99e83fb295207361178302838f4df400941ad872e1d8cadf83d11206048c6ce416f8b8205ba0d5ca4b26d629aa0d4c403085d06660ec877c83234acc5518ac7151e2ab453c8a6b0e8614749578733060e22acb2287ed15824c9c55e41838c1617bc0554181917215e2010c021004e12346b8417dacba5c820b9c9d3147a0f0451c4045a96a01120b7c5b50b3e05bc5548a8b15864ec4a49864123d629dc56285cb0be62a8439e8a990a3a4abcb4b87b307d20f944848a57150209a49b193b282df47ac0b04167a76229da0afc00b02be4c64acd41618c16524c0554153a2e2295a0a5c4892ce504ee4ad859c82671bc454c41318dca0bfa034c0a700d1049e01e86348223174c49640f5805e117a061c46b135502fe06984fa813f1fd40c8406382ae1242025c457053d011e12383d4802f0f141ef400b802e027c0258047001604ec391892f0fc2018c319811080c7005c09d871d0d7224cc006879700c624fa00bd7910016058400b80f112c24ada031c79f0431005e38e875f00160fcc098871d024e1ac43c1813b0d721b0c39583970f2e0ec4a7082c3002e030c07a40178e3a0e5ca70875b00c6103c3948017017d04c60f2800a824f1c743af83ef0015030e9f2821880175e44061800a81eb018c20786c10d6212dc54481332f49002e00594f702762aca005c71d0ebe002c061c71d0c9a193c098875a80171c743af80c30296182c1cb952500c600c432786532a22002c09393b1297e03d40a98ddf1b92060c6e541538276018c01881dd24be) (ReplayFast.packedGroup 6 0x7b203cc64b0c8e039203ac0071bfa01146e880db00b6192c323807500f208ec05a8e2d058637bc00084571c321014a07808c81cb087c1678e10816b08ec06d805b0c96191423280011bde09541288e0b1bca053c46a8871100e1ff410082c503a5000606d805b0c96191c0008d8f038202367148e110c2a0b3c10f8057902a076a000c0410c96191c168821f101e204c3d787cd000202d2023c0870f4901162368dab01e206bc6df823b02b2001c6fe864b0c8e06d47088d8f01a20b4caa587cd102621c410f8def04aa023c705814f1c59001e3258647008a11b407980571c16001c6e881591b560c74382823b1c5a37bc710814f11a6203c11083571c21001e7108045002a011c2df8d9b00e2016c316808d092612ac6ba80d5000d023602280571c16005402385bf1b3601c40e7862d011a2acc02d86490c8e18f415f8e1908ae15ec451889b116a21b40a7842d1c5a12fc16e408d894e01940468762808f011402b8e0b1c4218b4023405784be088a023c04508da030c2a38047013e119402b8e2c813f016c2b9405786fa366c04f80451ac6192c32284571c32015c3ec8de480af1014ac986632ac2129410a4047808a11b4061809f0a8e016c451889b113e202c45a886d0ffa053c716804700b20772023cd9b013e073c02286490c8e011c217805701aa38641978d75080a1ab46f240c38a8e03cc02d815706ea0c747058e2d1c4211940c0814e813f0114079846d00e2366c0ab8375063a382c7168e21029e57d42084071832605fc0cb8d751b7e576c71340459c3a01c46e880dd1c42118431580450a8e026602d926e808f38846e8805b0ae6227c3fe8a2e808b01c46e88e1d1c4218ac06e801500b6192c32485bf1b3600b40228d8f007a011c07b81091b7e05fc0438098808f01146c7803d002a16fc6cd802d00e2374470e8e210c56118406e80471c16016c04f87fd03aa004c9a6804c813f016c6b194cf0f7a38b412382411bca09e46f74045802a16fc6cd80711ba23874710862b08c203740238e0b1c22030c09f807b013e070470c82a7080a4b740d68045018e272a061c02d002a008c08485e51b7e37bc0bf804104821dfa04cc7a50ff20752038ce2101de05640238e0b1c3a016c23080710e0a01fc6f7823b04c209640208e2d1bca053c01788db00c2034c11240718c9211bc2338e2d1c32053c469886d2bc606dc714404782b6097c023835b0cd238b470c807107e63742038ce2104be01c42288e1d002a192c32486470c8a037431580991b3616fc2a38055085e0c9c1a3886f1bca201c12482008133388470e862b01ba097c03884510c92191c04f8d8f0986026204fce211c3a18ac06e81c1037638a46df854d02fe0de2023ce1d00b6032c07780e501d637446c78d7501063884230809f008e366c0c98126808f03bc6e8825f02b6387400a862b008e37bc17e8e1104624d5c9158023296a272c8f5813e813f18ac00a8d630c92191c2df854700aa0cf41098e19085e5134aac405580260de2023c0151ac608f41218de51c5a198c19d80471b3607642df404781d635d40728d8f01de374402d8193024a384200ac05b1c42011c6f7809f02b6384402a8e130186366c00a823b048608fc7168dfd06360c7407780e501d638746e88d8f1aea18ac0c9812585aa19c200ac0c31b3600b402a8e13013e011c6f780411c420d5402d864b0c8e088440b801504b604946fe82231c3a11843dd80dd01a63744112c1b51b1d088e23680f300e1049604f801504b60d543258647008e37bc110880f0ff2030c6cd802d00aa384c0208e2100b6579c70e846d1b5601c46e880ed2f0235d200ac3550c96191c0238def0442204440380551c26027c0ad8e210c8a379434a8289024a11842328e1d1c5a0c741318dfd002a0a3c6ba412586aa192c32380471bde0884322809f0186206446d88171b3600b402a8e1302b6010402d87bb01960d6c3448e2c81870154709809f06d60d9c6b1822280ab027c708815b008e37bc71083550c961924323864508ba093c121823f1c5a37f4209886910ca205c436822505aa363c02a846b1c3210bc2a681c11c51027e0238def1c420d5432586471c160904110881110ce027c0618e12813f0d5470580471bde0904325864704422044710881911b6053c71681251b364ed4403832f1bca198cae98027003e1914009809f15710cbe3258645065e0802092ce0b008e37bc1208d630202055c1278e13024a1c2c3a582e0849f0d543258647008e37bc110881110ce052671080c38c92191443d40479c42358c32486470c8a0da41b6836f1c16011c1118e1308ba104c434886510ce22d443687fb029e38b40f385230a6e030c7138e19085e153471481b7037a07046e88dbf1b1e033c4c1404786d2382c1b78e2106aa366c9da8149109a23540238e13029e38b4b7d83811bc9053e3238645049e1194344404786d20db41b793b5029221bc6cd802d1c1638846b1864b0c92191c322840f08ba104c434886510d6202c3ed80471bca07ac38881e725520c2c06180811c32010c21787a50a9a03ec71481bd1b7d05266cd8e0b1c42192432287d5100e219c0238de5235e052443d8e128293198c3b0405d8c921914209405b80b6382c0aa8e2080b7016c6cd814f1c41016e1ea805d1ac61924323805b10de05246d685bf2a22)) (q (ReplayFast.packedGroup 6 0xe0c0478e0b128637ba016c23b001e00540008dad007e016c12e82591c5a37f406b967e8057003c00a80011b5a00fc325864901fa02143d387df0591009e0038e130a76389c0078015000611b40008dad007e192c3248645095627bc6df80fd004e37440ae83a7063e55e49f08de50476020414481fe801f151c00740278c420b6402c8cec801f000c0038e130002003c6d640158006001c70980011b5a00b4017802b00a2014c0278d9b1bca35d41d38dd11c4214ec713862103d2151c007c54f0aa238a415f8e18800738840078dd11c3a001c70980151b3614ec0078dd11c3a00546cd815d000236b402d8e270c3a00f400180fd1b7e5ca419381430c3a11840038e13000236b444d88a110da223c0138e1908ce011418f86691aea032c24b84fe808b228c40588a5000236b401f805b0c96191411d80610402037c6f282591bf900f670e8e270c3a11840008dad008a363ca8d80011b5a153c01e8e28808b3874713861d001e374400a8d9b08c200046d6804500aa546c0078dd1005635d4074802f1bca05740038e13000236b42a88e190cd24ee412d876280ab034c0038e13000236b401f805b0c9619243d380470fbe12fc261812d1c32151c96e40459c4e187400a8d9b08c2001c70980011b5a358c0408083010e35d46df81032b1a56c40b18493083a1064258951b017e09dc2a381fd1c3100560038e13000236b401f802d01f2005471480450a8e154401e8e191b1e4b7406984bf008e021c0d98dbe808f192c32484d2808b005471480011b5a03e40168461000e384c01f864b0c9223b43ef87e70f4e2294040809f0c3a389cac78d75010602146c781bf1b7d00560008dad01f211842a786112a35003e70e846101ba18ac00a8d9b008a151c0008dad01f2073caa781191c4e01940074045800236b447687e700b622942b9403d800e384c0008dad0a8e1544aa68e18802b38740e78015054e005431580dd08c2001c70980011b5a02642a385511c3217cc96e40278c92191c2a8842e802b18ac00a80071c2614ec7138647156608b40c28013033617ec6df81211aea592c05d885101c5005631580dd08c200046d6805b1c52153c93740078c921914003887b1c41001e00a8e210062219443580071ba2009c6df8867113a1fec207803d1aea022c02382cb008a037470e40478116111429e830b2966559a022c08b1ba2016c16580651c3a18ac022403d800e374443387fb00b600f4713800700ca016c6e880d510ce22743fd862d008b15cc0ea80438a8e003a01ec0d50c42066c0ea40278fba00046d6803f00b6192c324895301fa1a942a3855102561e947148e1906aa020404380851b1e35d427280e1019238441588def05be462c6fe8e2d01b609340304007800e005622e8e20800f38840188865002a001c714401590ce22740008dad00b654aa003c0011b5a00fc3258649036606e46df8d8f01fa011a000c05b1ac6192c3248645002a00047098007004e38a401e8d9b020216fc2a380431c32158c2af8e2108ba104c4348867101622742b986111c3a11a4a588dab064e0a8c11d83be8087005401e8d9b0b7e151c0008e130c8e1914401886f10ce1f9201ec007035e36fc0008e130062192c32480fb036a363c01e80870f4a21940a44027836e001e0008e130062192c3248dd1004e366c0038e29038206f46c78dbf007a033c04380fb02fe1e943fc865c804f000470980150c92191c32285bf0a8e001c71485611c42386422e8794800f001c30d8dd0800f00540218dbf008a366c2df80270a8e001c70c4045808636fc0de81bb1b1e00047098e2108ba374402d805d10ce1fec44e894b0ae601c42a382a70459010e0008e131c4211746e880431b360174a139434808700047098e2108ba005432486470c8a16fc2a380270f2a3862013c0150b7e374401380db01ba37f470e84690185009e00a85bf0abe158c2a380011c26388422e8dd100b6358c325864500aa0c9c15182131bca0cf470582471002076a003c0011c26114c32381a910c6374402d81bb2b86363a000c0071bfa000470e80df00b6009c0d781bb037a37446c78e111c52272416980910d41009e71080071bfa000470e80df00b636fc0138e29036e07046e88d8f1c2218ac0488dda804f000470e8e2108c2001c6fe80df0c22009c0da8e111b1e0b4c26386a10fa2224c27e4027804e38640008e1d1c4218442e58007002a3744153840508ce38742308dfd01be016c708836103b61ff444f85730a8e4b74b5c81ad1395009e0008e1d1c421844230805b0c92578c2a694c8800338842368075000200b40158d9b1aea055c076807e800300047168465000e37f41268075008a374406d846d00b6010c70c8405281e38a430a80270a8e04d403f80ed01ce35d46c780671142027a013c01500b616fc2238d9b1b1e01c401e925e800301146e880071bfa00546b18057000237bc02f8e19004e010c12582451c1637940ad85e704ea0a42013cd630c8e00b40178a1f00f2366c6f28679004e0b84ae940438086036c00a805b0c92191c90887af0ffe21b421785470b7e366c038865c80f300bc0158de50d5a35d202fc4052b2612a40464001847e000202bc0071bfa01146e880db002a016c6b1805f08ae3864202940f2b2612a47148615011a37bc02b8078811b554433d81f10812) (ReplayFast.packedGroup 6 0x2661c785d50ba60262015c02b00a50266a018a9a807f002c099402b827a00aa010c03f00260e5c0108052812f004401392de81231d244a4876104ae35a2025cab303124bc4025408f95421754bac404b8ba61734549403f836e4c5c025402f956600b600689808057079401f4021801a06dc98b81e5005e06bc0db81e507ba00ac046802d0056023c241848903c204e424786c903ca06dc0d783dd011a0ca401083ef0a4a55d4b4083b3012204841a4802903ea0dbc91b4091934e257c30b80b0811f06dc0d7977d005502363cd92230d7a16ec47e402b836e4c5c0f283bd045a0f744c081df077a002c0f2822d07b60fbc0da81af036e00ec8a685bf027e0d3c00e80572b120b940a2802b134d022e0d28f25059e3cb2015c02b0baa2e0a043c6c9050a0a0c19940858026299a021c49500862aca019c62900660a847ea40838496090484a401b803613cc28740819a4634843cf8d1080ab015467185cd19b501562e985cf1a0d00ae5c985cd1715004696884230dba4b7c25d8471286100062dd8aa901062b1402a808114ce1ccc00087690106170455985c70b3e021401588ff114e0044551851d11c653fc35381652922047453c4011810602142cf80010102299c52589990b8e00ac48288390e661dcc0ec8305064206c455e801103f6103c19c8115255102160408a670b3e1d14961815324561bf452386d726d6099c4838a9904662afa040c5c71585015617b80018b8e2b0c00096930101000600080850b822acc2e3859f13022a8428e805511fe229c17a8a9880ab45dc52b9467148e1b5c239870700aa2a62000c0850106171c2cf8a3d150a29ec0008aa12e421ecc484936b26ea299a000c74508f61dbc51e85470a460124107858f07964dac1f08907000202a41d84085948e020c0428087150a4f1c53640878b3e020c00380870e6202141e2847325e2250453c821d14ce0e241898829075e2a8a042c00701060214043d2f1157902162e080070b3e1cc401f8a571502099c1e2830f07c625da041c7890103170455985c71301015637a805480f73a1c77385511dc901e61c6805280ef0c4c13440758ed60ba201ec03d142d01c62d5820880cf174415c40618902518202fc773064501762fa829480b71cb409d400b8e4e002a029c05307ed01662e7817880ab1da4163405387f200ee1f9921d0076013e0f28047801a00ba01dd14f007607941f9800d243a3184627879f18c500ee02c804f03ca011c0ae801307e20fcc1aa82f903ae014c01d8d0d00a20d2c1579237042e1d74956805504590166029804f008e004c1aa83f107e60034686834b00ae00f491b821680af16e48cf40558c5227a40c690071f520d6480a4053809e03bc00983f126c64cf418a81cc8077011c081815d009e07940d7801306aa0fc41f9803b0a4a015c116805305f20c44196805b03ae185cb02875d13be0cd2029c3f1008e013c01d9307020606bc009835507e6014c02e837b00aa085a02bc3f3255900ee1f992ad07e200ec077804702ba0d5402b81e5035e0fc41f98217045a016402d800d00bb00f4027405b808e057402781b3035e004c1aa83f107e60be40eb805102e618a40198fd506b243f202cc1e5008e05741168617035e0fcc02c80510eb90166077804702ba0fc401d835500af094c48f870480ab1dc40ba852500aa1c8403b8325068a105c21b840c80ab0d2c0f3919f03d645ec33e842106b9014e1f883f31a1a08ba028c31d0ec5011e02780470025013e1f9921d009700340f2802c808f0fc44f34045a8ca085a01fcab3001a45dc4c0403d807a0f1c1e18b42807b2c341e78ca4806f170421192df0dba52b4195401f82e21d8a00ac3db0025003e1869678800f001c00f807b00e6108c1b1800f04f9001e00385c7240e4b4489a8015005f004c016c9811565007e00780070b8e108c90392d1226a007c00a92a905d900ae0d58ac6803f108c36e92d1295a007c013c4710a0a01fa00fd2d10d26108c36e9691226a081c00794ad00fe028c04b400f800e171c2dd86dd084652b496891350926003c2388505095a0c0c03f81410246055c0ae81b12976007c3b98da907c25cd40608e251baa38346f98e171b8635e4120845d0f71007e89a92d108e21b7421194ad0a0a01fc091815d060611fc01b870103c5005623f876f0dfa00da007c423226a1b74a569691001e11d4968801501d603a41a39416802b1a4cbd3400f80e6048c0b4917c800f1b7421194ad25a211fc25d921701da45f423897a7003e482409185448007129c0329432800300ac710800f000236b40138d9b01f2005400180071c2600fc325864905921f7c3d3802d010255e46ba402d800236b40138d9b00061f540d0839f1c4d00ae0008dad004e366c07c8e21001e0b243ef80071c26000c2368647005a12fc0258e19005653bc6ba402d8c92192c0008dad004e366c07c8015007e1e9c3ea80071c26000c23683a51aea06840418e271b1e129c288402b800236b40138d9b01f20054001803f097e13646c780cd0106011a013ce21001e001c709805b0a76389c0138d750056374431080d5033607542b887fc8057001c709853b1c4e009c6ba802b1b7e003c001846d000236b402d864b0c8e1914078815d2e5206cc03f83271c5208ec306802d1bca0804402880d101e22942b984651c5a))) (q (q (ReplayFast.packedGroup 6 0x1d8c686875f246e11c41a785e7000603ac316861b046d03ae2f580eb00d6064411b8eaf206e3da4278845d06ae0aec1a940eb8c261e44177903506ae318a072c00102ee015a056c0e3002a03a401d81c900a3014405080e5015900561e9801480a300ec07483ed00a2028200ac01500ad03a6071822c81cb031c14340e387da4ab2070d11903664b4a00cc019075901d630583b90155015e550800b80ae2b1402b802d156603749d8873b15021dac0058a67061202ec9d4873314ee24d449c8a9901be0f94b7086a904e609c40ce891300ea0e54290851d0f521fac0b6400b81c20f6c00540e181c2015c56240e180ae00bc54080dd1532291c01e826b01be059a048c38d00a6453c04840df87ca4d248e340dd8be60eaa02bca8101761d148b88a57262e015c02e40db955202ec2d38a8a81b3027c088808a81af147469540d587325a8202ac0551a560a4c68840d399a633143cf808e81a31e7c02b8ca6819f02743cf8ba8801b026418780b4800300340004081801a0202066c00d02c1032600681ee81570034055403d801a00f2061c00d12dd030600695f6817f00349aa40bd801a353205dc00d158502de0068d20816b003463040b1801a355a04fc00d19f902760068ba6813300346524095801a3572048c00d07c1023e0068cd0811b00345a1408b801a34ea041c00d1ac101f6082957103cd01be66992cd1abd01b64db8b44807f1d2401f405b9342416431690fc80af1e7c03180571a7a020c67f93b100b601f4305839718c60f8c1878a3104de17f403683bb07b65c145a28ac510b2005c43e881f0e62356446092e90916059466994552d8e099499b809d225a0bc431781d101ea1272036c79f00c64ec402d807d0c160e5c1938c6307c60c3c5188a2d04de01b4b828859244e209c466890b197e356424594550dde086c3a0806f05ae2794179884105b61a1c05b8459028e03449f9406d8eea0f1c4c0405780c61e7c9d8805b0eea0e5c63183e3061e09bc0368d5f09163564a85873100ad01b63cf93b100c6318c305877500b6022c193806f0d0e01b43a48081056e2602045c0630f3e1dd49d88c6307c609bc4589227075a2602041d3b100c61dd43cf8c6307c60c3c0418d3d0b9e4d6c4c040838f3e4ec403186f500fa318c1f1830f04de2b141e397050946216491389b51216334c65f92e91ab101f63ba85b11301016e031877500b5018e3a2937300c501be1f1830f04de1bbc42488452d8e0ab410d9297028e092c1c280fd1192234442588550f6a1f243ee87e9250a0b6c09683c701a24fd4088881c80c7018c335806e80c74ec403186ef1bea5a4c978805501061ccc18483c100fa0f8c61e8c4502a230ba041cbbb17da2fd40888be280fb1d94399830907824edc42c8857104e233441c829900fa30f4bc68c4480fb210c18486ef04de086c3a089e505ae4da494b82f310820b6c1b2824b06fe03fc068855308b24b8a037d22b00c74ec462e8c0507c637d4b4992f1276e34dc68d8cf710b6168c3d9972080b7004c4c04057aec22602027c5ef0555012e23880f100fd00fe301948f087e14ac89c8175017900e63a48210800300042e4401b8036072444b879880575a4c0f2801c801307940048021ad2600760e3802e80170e5c0294009836a00ec01582e5004206dc0ef8009003a022c52b8013001600fc0ef81b5007600ac17281b7004200740458a570026002c93e401d807201f400e81b70072018c00481e5036a00ec01582e5004206bc0ef813f0216012c35f8013009d012e00e81b70072018c00481af03ca0fbc1a7879b00261af4550859d009500e600e8009035e07940ef806f0026002c01c803f8b7e0d441f7834e8073077c0f281af003a01bc009800b005649f200ec02b03be1c94396871f24fa0a42004c1e5045a06d401d802b05ca00840d781b7001200fc00e8a5700ae01f40c4806f052e016c38f8aa106e617541f78a85074600e203ec1b7284101be11681892806023a00ec0090056007202bc9851fee0b54783403f801200ac0da803b05ca06dc010808b14ae0076a118012801306d401d802b05ca00840d781b703be07842df813f003a00fc0458a5700265d145b680570012068c8009183074642ea004c32714ae04fc07b801d0b7e00ec068806f07de460c0c38083012a3fec7aa8357029a046c00487d280df04fc08585bf227d015e7858e6d0746460c79b403f83be04fc08681e5004206bc0db803f00261e4498b80911545013e09f8923154201bc025970f011900fe0ef813f021616fc89f81af2e8a077c09f810d003a079411681b5007600ac1728021036e07848c183db262e01f401f9403072500fe0da803b00560b9401081af2e8a06dc98b81df027e079403780230b7e08b4416834122320ecc17287910c2e24f44b38ba9013a206a015c1df00560fbc01f804f07b602642df800b00ae0d3a04cd37d009d024600980991565013e0db9317009d0226009802c807f00ac1f7914c805700ac1b48052805706dc0158089007e00ac01081af036e00ec0f08091046209540294091a8ca0364bb882c1051900fe01581b703be0784044803f263a47cc26281f32bd61594a4d4089a6624d5c029403f805606dc0f281df03c2022401f82390046024409f403f8e8e024409f803f071e042c0fc40899ade4d5caf5843d0111) (ReplayFast.packedGroup 6 0x179c323803700a200343998765060e05cc19c88370f8600cc06b8080806f182402580e7038900d602f80318026015a007d135040a108c1b88281001d00ae96886870032001499992e9026200a400683cd15522a64018802b154100c602c94548057447c4678899119222a4214873f001a11ec0be851d05fe161c09785a300861562014c00d17da2fd46028be317f6168c0be4025800a003401280bf148e0f2c5334025800a4b44974933300321a1c006802517da2fd46028be302fa16ac5334025a26a4b4412e8005041a008c9749333003207dc01292f7001a1ccc08a86870eca4874a2a864701024ec40288307067220ec41b88cd2922447c28e8ce2804b001421185c1146a51e2002c019226a44dc0128029005616ec2e0803d000a14dc1a482a30ede001c05080551c5500160128029005616ec0028031084615040628029226a081c18580a3053500c689a820708461b7414f800f0d8a0c6429482030225001696884710056170401885170196166c2b380190b7601542569137000244d42118493000a01643044005864e06540c8823706861174205806b000a092c0cf4031a26e001a015c4230a8a44d410392d104ba0484091830d006e025a014c423226a00a41a487d68053014c38f87210e360a949684025a26a081c89b801925a2108c36e87732666001ca1680250e8a4fe4186808703da4d8c3814025a26a0864012834311f50096999801925a244dc003942d00be108c04391a6803300643b9852325a2108c3a492a902be4ab200cc02500324b842918423226a1d24954807d0ede011a012c523084644d4012874905464aa2012d1370032108c36e803d031644d48bd8547226a4b4412e8423255203140918347069201fc7068e171c4a37cc065803102aa117402082bc8033453c00c8727226a4b4412e8423004a52ec954837708e9009689a80190e4e1d5c29192d104ba108c2a0951126f211ac0148025023e01fc03495e10ad900a697b92ac80331d5c211826d05524aa2006c0bb006a020c0148601013e1d3c01580bd001a022c13d80130dfe02d41c3809d013203041378018806b02ec01480350132004c3a48386806b00ac05e800d011600a4033827b016900ae1db8028801b02ec01a80290a561dc4009829d016a00ec041859701861cf404c800d007208a40b28317056a027419f809f0de21e4c488885512aa4d7404683bb00560e5cb7e403b8ee200a4295829d006a17ec49b874f0dfe17e4024810f018205d418b803b0dee1d4a01dc09d016a02543bd91fe806b02ec0838029006a1bfc04e826f25e2027c37a874f074214ac3b8801304220a740b280b50182237442c8827119a1d3404a821b05e6132416d403580521dc4041805d017a175c04f80bb007e004a014c029276202d2014c03b010600a43a28129006900ee01480b700b6022c01d80bd00c202741f481370f6602ec00985a50eee5d12030c02926c600d201dc7890c1600ea02ec0750175016e0148597006b004c05d4029816e1d0c1aa809900b2020c1f28035011e016c05e85d51386022c05d8029013e17f4b7f848902ca0bac04e801b818e1c0400d814a8053023c2d780131386022c2ea96e10de2032423b888b122a02cc43e888924364b34265808d012a109c105874701621b443d6849b093e027429281f9081e026c11583450632103401483352b59016e06680ba806b016401a803b815602ea01ac059016e182c041835501320f94006803b006a022a01dc0e1017604f40014035846a02ea017c02f0752016c02e8053007600d4559839101e65e249d693ed0ab6480a01ac5270076182c307839b006a03cc301918900c2143a017c03b005d016e02e8053007600bc01d80650602018c198805a80cb0ea4bc493ad27da457c2ad806511ea10642aa40658076019202ec05300760be401783b500ba05dc031c065000100be017805680bb248c97a960d25ee480a017c04f005d016e491803b22be0d7cb3a8177012609fc8fd81c3050e04fa028c051189d005e00b8ca68007000c0294059ad261d143cb86fd0dd24c5c8b8922b292602b402d805d00c62e1c5d08b7f0e7e10a402c85ff012101662d1805880b702b41d096930e8a1e5c37e91712456524c6fa805b017a02d404e80cf0129016e03c914f00b6004c037927a819f036405b40ada76237d402e96930e8a1e5c37e9171245602b45b68ca3191e31ec6438111183102b6b4987450f2e1bf48b8922b0172004c5548a991542295c55f811114ed017602e931681232e3c04580631a5501be01580568007000c1fe401d819e2e6a00bcc970f3e0262001c01700b603a400e805b008e016c04080890f3e023400183bb07a200b404c826b0122022c2fe8077013e037c02840178006005c113822c802f005c02d9389008d005e02d8083034e000c2e583ed007602245a280ad07a24df4068802d194e348c06780711a7a45342fe805119fe005c3988d590ace4ba452f80d3132e0d5c06a4017861e020c0388d3d05fa0bec2d88765034e5e1c00b89072c2a222428d806f0b760cda056c05b008d024615b816b1162024491388d700a102261ed808881434ba4003860880b70fb490e4003a62e000a028cc630f3e02d2001c03b0006072c071801500a203a2001c0e3002a03a41f6803b015a0acc0dd839b0142016c0728013229e)) (q (ReplayFast.packedGroup 4 0xc00a80e103c200240ef93e100da006c00f87630a1e02bca16807a803712242fe801a800f00640184005801a0014003801d191d001e1ce800d267a001a002c005191e00640078355004a0e741e883972b7e0b8c2df8044804b4d8c1ce400580320e8402c8d3d000a0134554401d878e2aa200cc059003234f4006879f076e34aa00cc3b90041003e007801907725a4c9d38050801f003c00cd3b1188900463cf80d10039003e0078077001e165c02b80110c160132008cc4f001a1e7c02c8c62801f004c53b801300ae05dc08e400795520f3c59740058f3e0032000c6dd226a108c00c8005001e001c00082050022170401285290a4e0c2c186817b014a12dc2b388df07a600c2012c00f0515004689a820505ce515a000c00f084600042e08544800300140088483001e108c00085448023001400380110b7600060098000800f003c89a92d104ba108c36e80c5000e009c01280730305009e03f8027014e5a42012c42304f9003e0078007226a4b4412e8069018a01fc0ae834d240e000a011c18f0049003e0028019226a4b4412e92e9001e063c02a8131041a008c97b921d2c350096b0c8cfe801f00649689333285a4ba40628115000a44d412e868703ee009409880290056003c080811f020601fc01a87370e8a1d2c3ac860928aa) (q (ReplayFast.packedGroup 3 0x3436b93b1000e4e0c0428a7714ae0f2c0f29383000615f400682cd010a036c39983070331001e2a38006801702ac5624001801212fc00280030afa4ec4a4981e5019a0e2c011839109ea2b1453b86f5001a1b5c001847b0eca1cf41f4816f0f26222c2d38915122202ccba980a91152215438985872eea05940008117038616fc29f4009876e00160108004800332740008c70800b0164001822d0afa0e4c016800d0f3e000c00983970172005c0388b450112014a001c003000a00642cb801313a224dc0068ac50f3e08b2003c0cd0015000e003839700b2001400c800f06aa003402b804d019a02043cf801100a6) (ReplayFast.packedGroup 2 0x8059000a182c00480aa8003000454c80dd00090006000800503ca524c305804f0156015c52383d3005e0fea000c0050002524c30583b701562a82000c0050c16151c00094930015000600080050f12151c30580ab03ca1cec00185d90a3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31261 : (runProg 6 (evenMask 217) (s31261,get4 s31261 0) p31261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 46] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h56 h64 h78 h79 h95 h96 h106 h108 h120 h124
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31261 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3473,Z7340,(R u1 Z4 1)⟩,⟨Z888,Z4644,Z888,Z888⟩,⟨Z1659,(R (R Z5404 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2444,Z6466,Z2444,Z2444⟩⟩,⟨⟨Z175,Z3679,Z7528,Z175⟩,⟨(R u117 Z1065 117),(R (R (R Z4822 u56 56) u78 78) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),Z5551,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2661,Z6744,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z415 65),Z3874,Z7820,(R u65 Z415 65)⟩,⟨(R u96 Z1222 96),Z5101,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2057,Z5752,Z2057,Z2057⟩,⟨(R u117 Z2848 117),Z6898,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z654,(R (R Z4297 u56 56) u120 120),Z654,Z654⟩,⟨(R Z1415 u32 32),Z5266,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2318,Z6006,Z2318,Z2318⟩,⟨(R (R Z3205 u122 122) u128 128),(R Z7123 u108 108),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3533,(R Z7389 u108 108),(R u65 Z30 65)⟩,⟨Z941,(R (R Z4694 u56 56) u120 120),Z941,Z941⟩,⟨(R u106 Z1752 106),Z5445,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2467,(R Z6549 u108 108),Z2467,Z2467⟩⟩,⟨⟨Z250,Z3729,Z7594,Z250⟩,⟨Z1103,(R (R (R Z4872 u56 56) u78 78) u120 120),Z1103,Z1103⟩,⟨Z1949,Z5576,Z1949,Z1949⟩,⟨(R u53 Z2726 53),Z6781,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u106 Z476 106),Z3914,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1279 121),Z5157,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2099 57),(R (R Z5812 u56 56) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2938 121),Z6961,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z670,Z4373,Z670,Z670⟩,⟨Z1447,(R (R Z5303 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2350,Z6138,Z2350,Z2350⟩,⟨(R u64 (R (R (R Z3289 u32 32) u56 56) u60 60) 64),(R Z7164 u108 108),(R u64 (R (R (R Z3289 u32 32) u56 56) u60 60) 64),(R u64 (R (R (R Z3289 u32 32) u56 56) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3574,Z7438,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R Z4760 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1803,Z5480,Z1803,Z1803⟩,⟨(R (R Z2505 u108 108) u128 128),Z6614,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z316 79),Z3780,Z7675,(R u79 Z316 79)⟩,⟨Z1123,(R Z4897 u78 78),Z1123,Z1123⟩,⟨Z1982,Z5686,Z1982,Z1982⟩,⟨(R u117 Z2747 117),Z6823,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z546,(R Z4047 u78 78),Z546,Z546⟩,⟨Z1322,Z5186,Z1322,Z1322⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z5838,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u57 Z3014 57),(R Z7048 u108 108),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4482,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1507,Z5328,Z1507,Z1507⟩,⟨(R u106 Z2385 106),Z6254,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3357,(R Z7243 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3613,(R Z7469 u108 108),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),(R Z4788 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),(R (R Z5504 u56 56) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2598,Z6717,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z361 68),Z3803,Z7751,(R u68 Z361 68)⟩,⟨Z1162,Z5074,Z1162,Z1162⟩,⟨Z2016,Z5725,Z2016,Z2016⟩,⟨(R u117 Z2787 117),Z6859,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4174 u56 56) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1358,(R (R Z5218 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2233,(R (R Z5871 u56 56) u120 120),Z2233,Z2233⟩,⟨(R u124 (R (R Z3102 u108 108) u122 122) 124),Z7075,(R u124 (R (R Z3102 u108 108) u122 122) 124),(R u124 (R (R Z3102 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4548,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1551 u78 78),Z5366,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2423 u15 15),Z6342,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3425,Z7299,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3493,Z7350,(R u1 Z13 1)⟩,⟨Z903,(R (R Z4658 u56 56) u120 120),Z903,Z903⟩,⟨(R u65 Z1698 65),(R (R Z5413 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2448,Z6482,Z2448,Z2448⟩⟩,⟨⟨(R u65 Z202 65),Z3684,(R Z7552 u108 108),(R u65 Z202 65)⟩,⟨Z1076,(R Z4842 u78 78),Z1076,Z1076⟩,⟨(R u117 Z1911 117),Z5557,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2690 u60 60),(R Z6759 u108 108),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z424 65),Z3878,(R Z7843 u108 108),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5107,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2065,Z5794,Z2065,Z2065⟩,⟨(R u57 Z2917 57),(R Z6923 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z658,Z4314,Z658,Z658⟩,⟨(R u124 Z1424 124),Z5283,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2323,Z6034,Z2323,Z2323⟩,⟨Z3211,Z7133,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3543,Z7401,(R u65 Z34 65)⟩,⟨Z954,(R (R Z4714 u56 56) u120 120),Z954,Z954⟩,⟨Z1782,Z5453,Z1782,Z1782⟩,⟨(R u64 Z2471 64),Z6557,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R Z275 u78 78),Z3735,(R Z7602 u95 95),(R Z275 u78 78)⟩,⟨Z1108,(R (R (R Z4879 u56 56) u78 78) u120 120),Z1108,Z1108⟩,⟨Z1962,Z5586,Z1962,Z1962⟩,⟨(R u53 Z2732 53),Z6787,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z503,(R Z3994 u78 78),Z503,Z503⟩,⟨Z1294,Z5164,Z1294,Z1294⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5818,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2942 121),Z6976,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z676,Z4389,Z676,Z676⟩,⟨Z1471,(R (R Z5309 u56 56) u120 120),Z1471,Z1471⟩,⟨Z2357,Z6184,Z2357,Z2357⟩,⟨Z3321,(R Z7183 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3579,Z7446,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R Z4766 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1814,Z5487,Z1814,Z1814⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6634 u108 108),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z330,Z3786,Z7695,Z330⟩,⟨Z1127,Z5057,Z1127,Z1127⟩,⟨Z1995,Z5692,Z1995,Z1995⟩,⟨(R u117 Z2751 117),Z6836,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4130,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1331,Z5193,Z1331,Z1331⟩,⟨Z2191,Z5845,Z2191,Z2191⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7057,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R (R Z4500 u56 56) u120 120),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1517,(R (R Z5336 u56 56) u120 120),Z1517,Z1517⟩,⟨(R Z2398 u78 78),Z6294,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3382,(R Z7259 u95 95),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3639,(R Z7479 u108 108),(R u68 Z163 68)⟩,⟨(R u53 Z1030 53),(R Z4797 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1851 68),Z5523,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2611 u122 122),(R Z6722 u95 95),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u68 Z371 68),Z3823,(R Z7759 u108 108),(R u68 Z371 68)⟩,⟨(R Z1179 u95 95),Z5081,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2024,Z5732,Z2024,Z2024⟩,⟨Z2806,Z6870,Z2806,Z2806⟩⟩,⟨⟨Z608,Z4205,Z608,Z608⟩,⟨Z1375,Z5226,Z1375,Z1375⟩,⟨(R Z2238 u108 108),Z5962,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7079,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4605 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1571,Z5382,Z1571,Z1571⟩,⟨(R u79 Z2431 79),Z6370,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3441,Z7303,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7363 u95 95),(R u65 Z21 65)⟩,⟨Z914,Z4674,Z914,Z914⟩,⟨(R Z1734 u42 42),Z5420,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2459,(R Z6533 u95 95),Z2459,Z2459⟩⟩,⟨⟨(R u65 Z212 65),Z3694,Z7568,(R u65 Z212 65)⟩,⟨Z1090,(R Z4850 u78 78),Z1090,Z1090⟩,⟨Z1919,Z5564,Z1919,Z1919⟩,⟨(R u124 Z2701 124),Z6768,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z431 65),Z3882,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1250 57),Z5114,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2078,(R (R Z5798 u56 56) u120 120),Z2078,Z2078⟩,⟨(R u57 Z2922 57),Z6940,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z662,Z4338,Z662,Z662⟩,⟨(R u124 Z1430 124),Z5290,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2334,Z6070,Z2334,Z2334⟩,⟨(R u64 Z3221 64),(R (R Z7140 u95 95) u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3548,Z7411,(R u4 (R u1 Z39 1) 4)⟩,⟨Z964,(R (R Z4719 u56 56) u120 120),Z964,Z964⟩,⟨Z1790,Z5462,Z1790,Z1790⟩,⟨Z2482,(R Z6577 u95 95),Z2482,Z2482⟩⟩,⟨⟨(R Z280 u78 78),Z3741,Z7637,(R Z280 u78 78)⟩,⟨Z1115,(R Z4884 u78 78),Z1115,Z1115⟩,⟨Z1969,Z5662,Z1969,Z1969⟩,⟨(R u117 Z2738 117),Z6796,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4017 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1305,Z5170,Z1305,Z1305⟩,⟨(R u121 Z2126 121),(R (R Z5824 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2951 57),(R Z6987 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4396,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1495 u95 95),Z5316,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2364,Z6202,Z2364,Z2364⟩,⟨Z3331,Z7209,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3586,Z7450,(R u4 Z150 4)⟩,⟨(R u68 Z999 68),(R Z4773 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6661,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3792,(R Z7718 u108 108),(R u4 Z340 4)⟩,⟨Z1135,Z5062,Z1135,Z1135⟩,⟨Z2003,(R (R Z5703 u56 56) u120 120),Z2003,Z2003⟩,⟨(R u53 Z2759 53),(R Z6843 u108 108),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4142,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1339 u122 122),Z5200,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2198,Z5852,Z2198,Z2198⟩,⟨(R u121 Z3038 121),(R Z7063 u108 108),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z771,Z4522,Z771,Z771⟩,⟨(R u96 Z1527 96),Z5354,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2404,Z6309,Z2404,Z2404⟩,⟨Z3390,(R Z7278 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3645,Z7498,(R u68 Z167 68)⟩,⟨(R u53 Z1041 53),(R Z4804 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1863 68),(R (R Z5528 u56 56) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2635,Z6733,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z378 68),Z3837,(R Z7778 u95 95),(R u68 Z378 68)⟩,⟨Z1185,Z5087,Z1185,Z1185⟩,⟨Z2028,(R (R Z5739 u56 56) u120 120),Z2028,Z2028⟩,⟨(R u53 Z2820 53),Z6878,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z638 79),Z4248,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1388 u95 95),Z5234,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2263 u42 42) u60 60),Z5978,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7092,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4618,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1646 96),Z5389,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2435,Z6410,Z2435,Z2435⟩,⟨Z3454,Z7314,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R Z7367 u95 95),(R u65 Z26 65)⟩,⟨Z926,(R (R Z4679 u56 56) u120 120),Z926,Z926⟩,⟨(R u106 Z1743 106),(R (R Z5427 u56 56) u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2463,Z6541,Z2463,Z2463⟩⟩,⟨⟨Z225,Z3722,Z7582,Z225⟩,⟨Z1099,(R (R (R Z4855 u56 56) u78 78) u120 120),Z1099,Z1099⟩,⟨Z1942,Z5570,Z1942,Z1942⟩,⟨(R u53 Z2722 53),(R Z6774 u108 108),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3886,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1271 121),Z5141,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2082 u120 120),Z5806,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2929 57),(R Z6950 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z666,(R (R Z4354 u56 56) u120 120),Z666,Z666⟩,⟨(R u124 Z1435 124),Z5296,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2345,Z6110,Z2345,Z2345⟩,⟨(R (R Z3260 u95 95) u128 128),Z7149,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3566,Z7428,(R u68 (R u65 Z65 65) 68)⟩,⟨Z969,(R Z4752 u78 78),Z969,Z969⟩,⟨Z1796,Z5475,Z1796,Z1796⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6589 u95 95),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R Z306 u15 15),Z3763,Z7648,(R Z306 u15 15)⟩,⟨Z1119,(R Z4889 u78 78),Z1119,Z1119⟩,⟨Z1974,Z5679,Z1974,Z1974⟩,⟨(R u117 Z2742 117),Z6808,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z531 79),(R (R (R Z4035 u56 56) u78 78) u120 120),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1313,Z5176,Z1313,Z1313⟩,⟨(R u106 Z2171 106),Z5830,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3010 57),(R Z7003 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z740 79),Z4413,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R Z1499 u95 95),Z5322,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2377,Z6222,Z2377,Z2377⟩,⟨Z3351,Z7221,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3594,(R Z7458 u95 95),(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),(R Z4783 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),Z5497,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2581,(R Z6682 u108 108),Z2581,Z2581⟩⟩,⟨⟨(R u4 Z347 4),Z3797,Z7727,(R u4 Z347 4)⟩,⟨Z1152,Z5068,Z1152,Z1152⟩,⟨Z2010,Z5718,Z2010,Z2010⟩,⟨(R u53 Z2763 53),(R Z6850 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4162,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1347,Z5211,Z1347,Z1347⟩,⟨Z2215,(R (R Z5859 u56 56) u120 120),Z2215,Z2215⟩,⟨(R u124 Z3087 124),Z7070,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4538 u56 56) u120 120),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1535,(R (R Z5359 u56 56) u120 120),Z1535,Z1535⟩,⟨Z2412,Z6318,Z2412,Z2412⟩,⟨Z3418,Z7295,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3671,Z7512,(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),(R Z4812 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),Z5535,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2648,Z6738,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z389 1),Z3861,(R Z7784 u95 95),(R u1 Z389 1)⟩,⟨(R u96 Z1210 96),Z5094,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2034,Z5745,Z2034,Z2034⟩,⟨(R u117 Z2844 117),(R Z6892 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z644,Z4281,Z644,Z644⟩,⟨(R Z1392 u95 95),Z5256,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2267 u60 60),Z5992,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u64 Z3171 64),Z7112,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z875,(R (R Z4634 u56 56) u120 120),Z875,Z875⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5396,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2439,Z6426,Z2439,Z2439⟩,⟨Z3469,(R Z7323 u95 95),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,(R Z7344 u95 95),(R u1 Z5 1)⟩,⟨Z895,Z4648,Z895,Z895⟩,⟨(R u1 Z1663 1),Z5407,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2445 79),Z6470,(R u79 Z2445 79),(R u79 Z2445 79)⟩⟩,⟨⟨(R u1 Z176 1),Z3680,(R Z7533 u95 95),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R Z4824 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z5552,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2663,Z6745,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z418 65),Z3875,(R Z7833 u108 108),(R u65 Z418 65)⟩,⟨(R Z1231 u120 120),Z5103,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2058,Z5789,Z2058,Z2058⟩,⟨(R Z2857 u120 120),Z6918,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z655,(R (R Z4298 u56 56) u120 120),Z655,Z655⟩,⟨(R (R Z1419 u32 32) u60 60),Z5277,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2319,(R Z6010 u108 108),Z2319,Z2319⟩,⟨(R (R Z3206 u122 122) u128 128),Z7125,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3534,Z7392,(R u65 Z31 65)⟩,⟨Z942,Z4704,Z942,Z942⟩,⟨(R u106 Z1755 106),Z5447,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u64 Z2468 64),(R Z6550 u108 108),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z258,Z3730,(R Z7599 u95 95),Z258⟩,⟨Z1104,(R Z4875 u78 78),Z1104,Z1104⟩,⟨Z1950,(R (R Z5577 u56 56) u120 120),Z1950,Z1950⟩,⟨(R u53 Z2728 53),Z6782,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z3958 u56 56) u120 120),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1280 121),Z5158,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5813 u56 56) u120 120),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2939 121),Z6967,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z671,Z4374,Z671,Z671⟩,⟨Z1450,Z5305,Z1450,Z1450⟩,⟨Z2351,Z6146,Z2351,Z2351⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64),Z7167,(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3575,(R Z7439 u108 108),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),(R Z4761 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1805,Z5481,Z1805,Z1805⟩,⟨(R (R Z2506 u108 108) u128 128),Z6618,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z321 79),Z3782,(R Z7688 u95 95),(R u79 Z321 79)⟩,⟨Z1124,(R (R (R Z4899 u56 56) u78 78) u120 120),Z1124,Z1124⟩,⟨Z1984,Z5687,Z1984,Z1984⟩,⟨(R u117 Z2748 117),Z6826,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4048 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1325,(R (R Z5188 u56 56) u120 120),Z1325,Z1325⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R Z5839 u56 56) u120 120),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z3015 57),Z7053,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4488,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1508,Z5331,Z1508,Z1508⟩,⟨(R u106 Z2386 106),Z6256,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3359,Z7244,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3620,(R Z7474 u108 108),(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),(R Z4791 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),(R (R Z5505 u56 56) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2602,Z6718,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z365 68),Z3806,(R Z7754 u108 108),(R u68 Z365 68)⟩,⟨Z1174,Z5076,Z1174,Z1174⟩,⟨Z2020,(R (R Z5728 u56 56) u120 120),Z2020,Z2020⟩,⟨(R u117 Z2788 117),Z6860,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z595 u108 108),Z4182,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1363,Z5220,Z1363,Z1363⟩,⟨Z2235,Z5914,Z2235,Z2235⟩,⟨(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128),Z7076,(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u79 Z793 79),Z4550,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1564,(R (R Z5369 u56 56) u120 120),Z1564,Z1564⟩,⟨Z2428,Z6350,Z2428,Z2428⟩,⟨Z3427,Z7300,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R Z7353 u95 95),(R u1 Z15 1)⟩,⟨Z908,(R (R Z4659 u56 56) u120 120),Z908,Z908⟩,⟨(R u65 Z1700 65),(R (R Z5414 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6493,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z206 65),Z3686,Z7554,(R u65 Z206 65)⟩,⟨Z1077,(R (R (R Z4845 u56 56) u78 78) u120 120),Z1077,Z1077⟩,⟨(R u117 Z1913 117),Z5558,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R Z2692 u56 56) u60 60),Z6764,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z427 65),Z3879,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),Z5108,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2067,Z5795,Z2067,Z2067⟩,⟨(R u57 Z2918 57),Z6929,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z659,Z4321,Z659,Z659⟩,⟨(R u96 Z1426 96),Z5284,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2325,Z6042,Z2325,Z2325⟩,⟨(R u64 Z3216 64),Z7134,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3545,Z7405,(R u4 (R u1 Z36 1) 4)⟩,⟨Z956,(R (R Z4716 u56 56) u120 120),Z956,Z956⟩,⟨Z1787,Z5455,Z1787,Z1787⟩,⟨Z2472,Z6560,Z2472,Z2472⟩⟩,⟨⟨(R Z276 u78 78),Z3737,(R Z7618 u108 108),(R Z276 u78 78)⟩,⟨Z1110,(R Z4881 u78 78),Z1110,Z1110⟩,⟨Z1963,Z5655,Z1963,Z1963⟩,⟨(R u53 Z2735 53),(R Z6788 u108 108),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4001 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1299,Z5165,Z1299,Z1299⟩,⟨(R u121 Z2121 121),(R (R Z5819 u56 56) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),Z6978,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z677,Z4390,Z677,Z677⟩,⟨Z1472,Z5312,Z1472,Z1472⟩,⟨Z2358,Z6186,Z2358,Z2358⟩,⟨Z3323,Z7196,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3581,Z7447,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),(R Z4767 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,Z5488,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6642,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z334,Z3787,(R Z7699 u95 95),Z334⟩,⟨Z1128,Z5058,Z1128,Z1128⟩,⟨Z1998,(R (R Z5694 u56 56) u120 120),Z1998,Z1998⟩,⟨(R u117 Z2752 117),(R Z6839 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4133,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1336 u122 122),Z5194,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2193,Z5846,Z2193,Z2193⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7058,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4509,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1518,Z5338,Z1518,Z1518⟩,⟨Z2401,Z6298,Z2401,Z2401⟩,⟨Z3384,(R Z7261 u95 95),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3641,(R Z7480 u108 108),(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),(R Z4798 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),Z5524,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2613,Z6725,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z372 68),Z3830,(R Z7760 u108 108),(R u68 Z372 68)⟩,⟨(R Z1180 u95 95),Z5083,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2025,(R (R Z5734 u56 56) u120 120),Z2025,Z2025⟩,⟨(R u53 Z2817 53),Z6871,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z609,(R (R Z4237 u56 56) u120 120),Z609,Z609⟩,⟨Z1377,Z5228,Z1377,Z1377⟩,⟨(R Z2239 u108 108),Z5966,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7085,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4606 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5383,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2432,Z6378,Z2432,Z2432⟩,⟨Z3445,Z7304,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R Z7364 u95 95),(R u65 Z22 65)⟩,⟨Z915,Z4676,Z915,Z915⟩,⟨(R Z1736 u42 42),Z5422,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u64 Z2460 64),Z6537,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3696,Z7574,(R u65 Z213 65)⟩,⟨Z1093,(R Z4851 u78 78),Z1093,Z1093⟩,⟨Z1924,Z5565,Z1924,Z1924⟩,⟨(R u124 Z2706 124),Z6769,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z436,Z3883,Z436,Z436⟩,⟨(R u121 Z1265 121),Z5127,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2079 u120 120),Z5800,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2926 57),Z6942,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z663,Z4342,Z663,Z663⟩,⟨(R u96 Z1431 96),Z5291,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2336,Z6078,Z2336,Z2336⟩,⟨Z3237,(R Z7141 u95 95),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3550,Z7417,(R u68 (R u65 Z62 65) 68)⟩,⟨Z966,(R (R Z4720 u56 56) u120 120),Z966,Z966⟩,⟨Z1792,Z5463,Z1792,Z1792⟩,⟨Z2484,(R Z6578 u95 95),Z2484,Z2484⟩⟩,⟨⟨Z281,Z3754,(R Z7638 u108 108),Z281⟩,⟨Z1116,(R (R (R Z4885 u56 56) u78 78) u120 120),Z1116,Z1116⟩,⟨Z1971,Z5673,Z1971,Z1971⟩,⟨(R u117 Z2739 117),(R Z6797 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4024 u78 78),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1309,Z5171,Z1309,Z1309⟩,⟨(R u121 Z2128 121),Z5826,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2953 57),Z6989,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4405 u56 56) u120 120),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R Z1496 u95 95),Z5318,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2368,Z6206,Z2368,Z2368⟩,⟨Z3337,(R Z7210 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3589,(R Z7455 u95 95),(R u4 Z151 4)⟩,⟨(R u68 Z1002 68),(R Z4777 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),Z5493,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6662,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z3793,Z7720,(R u4 Z341 4)⟩,⟨Z1137,Z5064,Z1137,Z1137⟩,⟨Z2004,(R (R Z5704 u56 56) u120 120),Z2004,Z2004⟩,⟨(R u53 Z2760 53),Z6844,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4154,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1340 u122 122),Z5201,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2204,(R (R Z5853 u56 56) u120 120),Z2204,Z2204⟩,⟨(R u121 Z3039 121),Z7064,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4525,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1528 96),Z5356,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2406,Z6310,Z2406,Z2406⟩,⟨Z3412,Z7280,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3647,Z7505,(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),(R Z4806 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1865 u108 108),Z5530,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2639,Z6734,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z379 68),Z3839,(R Z7779 u95 95),(R u68 Z379 68)⟩,⟨(R Z1203 u32 32),Z5088,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2029,Z5741,Z2029,Z2029⟩,⟨(R u53 Z2821 53),Z6887,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z639 79),Z4252,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1389 u95 95),Z5251,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2264 u42 42),Z5982,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7098 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4621,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1649 96),Z5390,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u79 Z2436 79),Z6412,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3455,(R Z7315 u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3527,Z7380,(R u65 Z27 65)⟩,⟨Z935,Z4685,Z935,Z935⟩,⟨(R u106 Z1746 106),Z5429,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u64 Z2464 64),Z6542,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z228,Z3725,(R Z7583 u108 108),Z228⟩,⟨Z1100,(R Z4858 u78 78),Z1100,Z1100⟩,⟨Z1945,Z5571,Z1945,Z1945⟩,⟨(R u53 Z2723 53),Z6775,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3887,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1274 121),Z5143,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,(R (R Z5807 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2935 121),Z6953,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z667,Z4361,Z667,Z667⟩,⟨(R u124 Z1436 124),Z5297,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2346,Z6129,Z2346,Z2346⟩,⟨(R (R Z3261 u95 95) u128 128),Z7155,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3568,(R Z7429 u108 108),Z88⟩,⟨Z970,(R Z4753 u78 78),Z970,Z970⟩,⟨Z1797,Z5476,Z1797,Z1797⟩,⟨(R Z2502 u108 108),Z6602,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u79 Z309 79),Z3775,Z7649,(R u79 Z309 79)⟩,⟨Z1120,(R (R (R Z4890 u56 56) u78 78) u120 120),Z1120,Z1120⟩,⟨Z1975,Z5680,Z1975,Z1975⟩,⟨(R u117 Z2743 117),(R Z6809 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z4036 u56 56) u78 78) u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1316,Z5177,Z1316,Z1316⟩,⟨(R u106 Z2180 106),(R (R Z5833 u56 56) u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3011 57),(R Z7005 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4416,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1500,(R (R Z5323 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u106 Z2379 106),Z6234,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3352,Z7228,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3595,Z7461,(R u4 Z155 4)⟩,⟨(R u68 Z1010 68),(R Z4784 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z5498,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2582,Z6689,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z351 4),Z3799,(R Z7737 u95 95),(R u4 Z351 4)⟩,⟨Z1155,(R (R Z5069 u56 56) u120 120),Z1155,Z1155⟩,⟨Z2011,(R (R Z5721 u56 56) u120 120),Z2011,Z2011⟩,⟨(R u117 Z2784 117),(R (R Z6851 u95 95) u108 108),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4165,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1349,Z5213,Z1349,Z1349⟩,⟨Z2226,Z5862,Z2226,Z2226⟩,⟨(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128),Z7071,(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4539 u56 56) u120 120),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1537 96),Z5362,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2413,Z6322,Z2413,Z2413⟩,⟨Z3420,Z7296,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3674,(R Z7517 u108 108),(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),(R Z4815 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),(R (R Z5538 u56 56) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2649,(R Z6739 u95 95),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z392 1),Z3866,(R (R Z7787 u95 95) u108 108),(R u1 Z392 1)⟩,⟨(R u96 Z1213 96),Z5095,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2052,Z5746,Z2052,Z2052⟩,⟨(R u117 Z2845 117),Z6894,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z645,Z4285,Z645,Z645⟩,⟨(R Z1393 u95 95),Z5257,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z5994 u95 95),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u64 Z3174 64),Z7115,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z882,(R (R Z4635 u56 56) u120 120),Z882,Z882⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z5399 u56 56) u120 120),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u79 Z2440 79),(R Z6430 u108 108),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3470,Z7329,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3488,Z7347,(R u1 Z11 1)⟩,⟨Z897,Z4649,Z897,Z897⟩,⟨(R u65 Z1689 65),(R (R Z5408 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2446 79),(R Z6474 u108 108),(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u1 Z180 1),Z3682,(R (R Z7534 u95 95) u108 108),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),(R Z4825 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z5553,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2665,Z6754,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z421 65),Z3876,(R Z7834 u108 108),(R u65 Z421 65)⟩,⟨Z1235,Z5104,Z1235,Z1235⟩,⟨Z2060,Z5790,Z2060,Z2060⟩,⟨(R u57 Z2914 57),Z6919,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z656,Z4305,Z656,Z656⟩,⟨(R (R Z1420 u32 32) u60 60),Z5278,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2320,Z6018,Z2320,Z2320⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z7128 u95 95),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3539,Z7398,(R u65 Z32 65)⟩,⟨Z943,Z4708,Z943,Z943⟩,⟨Z1761,Z5448,Z1761,Z1761⟩,⟨Z2469,(R Z6552 u108 108),Z2469,Z2469⟩⟩,⟨⟨Z264,Z3732,(R (R Z7600 u95 95) u108 108),Z264⟩,⟨Z1105,(R Z4876 u78 78),Z1105,Z1105⟩,⟨Z1951,(R (R Z5582 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u53 Z2729 53),Z6783,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3977 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1282,Z5160,Z1282,Z1282⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5816,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2940 121),Z6968,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z672,Z4385,Z672,Z672⟩,⟨Z1469,Z5306,Z1469,Z1469⟩,⟨Z2352,Z6174,Z2352,Z2352⟩,⟨Z3317,Z7173,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3577,Z7441,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R Z4763 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1808,(R (R Z5484 u56 56) u120 120),Z1808,Z1808⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6622,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u79 Z322 79),Z3783,Z7693,(R u79 Z322 79)⟩,⟨Z1125,(R (R (R Z4900 u56 56) u78 78) u120 120),Z1125,Z1125⟩,⟨Z1985,(R (R Z5689 u56 56) u120 120),Z1985,Z1985⟩,⟨(R u117 Z2749 117),Z6833,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4125,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1326,(R (R Z5189 u56 56) u120 120),Z1326,Z1326⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z5842,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7054,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4497 u56 56) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1509,Z5332,Z1509,Z1509⟩,⟨Z2388,Z6262,Z2388,Z2388⟩,⟨Z3373,(R Z7248 u95 95),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3632,Z7475,(R u68 Z161 68)⟩,⟨Z1023,(R Z4792 u78 78),Z1023,Z1023⟩,⟨(R u4 Z1838 4),Z5508,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2607 u122 122),Z6719,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u68 Z366 68),Z3808,Z7755,(R u68 Z366 68)⟩,⟨(R Z1176 u95 95),Z5079,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2021,Z5730,Z2021,Z2021⟩,⟨(R u117 Z2789 117),Z6863,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z599,Z4188,Z599,Z599⟩,⟨Z1367,Z5223,Z1367,Z1367⟩,⟨(R Z2236 u108 108),Z5954,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7077 u108 108),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4590,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1566,Z5371,Z1566,Z1566⟩,⟨Z2429,Z6361,Z2429,Z2429⟩,⟨Z3428,Z7301,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,Z7358,(R u1 Z18 1)⟩,⟨Z911,(R (R Z4660 u56 56) u120 120),Z911,Z911⟩,⟨Z1706,Z5417,Z1706,Z1706⟩,⟨Z2455,Z6496,Z2455,Z2455⟩⟩,⟨⟨(R u65 Z207 65),Z3691,(R Z7558 u108 108),(R u65 Z207 65)⟩,⟨Z1087,(R Z4847 u78 78),Z1087,Z1087⟩,⟨(R u117 Z1914 117),Z5559,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u124 Z2694 124),Z6765,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z428 65),Z3880,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R (R Z5111 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2071,Z5796,Z2071,Z2071⟩,⟨(R u57 Z2920 57),Z6933,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z660,Z4322,Z660,Z660⟩,⟨(R u124 (R u96 Z1427 96) 124),Z5285,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨Z2328,Z6054,Z2328,Z2328⟩,⟨(R u64 Z3218 64),(R Z7138 u95 95),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3546,(R Z7406 u108 108),(R u4 (R u1 Z37 1) 4)⟩,⟨Z958,(R (R Z4717 u56 56) u120 120),Z958,Z958⟩,⟨Z1788,Z5457,Z1788,Z1788⟩,⟨(R u64 Z2473 64),Z6561,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z277,Z3738,Z7620,Z277⟩,⟨Z1113,(R Z4882 u78 78),Z1113,Z1113⟩,⟨Z1965,(R (R Z5659 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u53 Z2736 53),Z6789,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4005 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1300,Z5167,Z1300,Z1300⟩,⟨(R u121 Z2123 121),Z5821,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),Z6979,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z678,Z4393,Z678,Z678⟩,⟨Z1473,Z5313,Z1473,Z1473⟩,⟨Z2362,Z6193,Z2362,Z2362⟩,⟨Z3325,Z7198,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3582,(R Z7448 u108 108),(R u4 Z144 4)⟩,⟨(R u4 Z989 4),(R Z4768 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1816,Z5489,Z1816,Z1816⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6654 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3789,(R Z7702 u95 95),(R u4 Z335 4)⟩,⟨Z1129,Z5059,Z1129,Z1129⟩,⟨Z2001,Z5697,Z2001,Z2001⟩,⟨Z2753,Z6841,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z560 4),Z4134,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1337 u122 122),Z5196,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2194,(R (R Z5848 u56 56) u120 120),Z2194,Z2194⟩,⟨(R u121 Z3036 121),(R Z7059 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4518,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1519,Z5339,Z1519,Z1519⟩,⟨Z2402,Z6302,Z2402,Z2402⟩,⟨Z3385,(R Z7262 u95 95),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3642,Z7483,(R u68 Z165 68)⟩,⟨(R u53 Z1033 53),(R Z4799 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1857 68),Z5525,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2623,Z6728,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z373 68),Z3833,Z7763,(R u68 Z373 68)⟩,⟨(R Z1181 u95 95),(R (R Z5084 u56 56) u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2026,Z5736,Z2026,Z2026⟩,⟨(R u53 Z2818 53),(R Z6874 u108 108),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4238 u56 56) u120 120),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1381,(R (R Z5231 u56 56) u120 120),Z1381,Z1381⟩,⟨(R Z2240 u108 108),Z5970,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7086 u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4608 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1643 96),(R (R Z5386 u56 56) u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2433,(R Z6382 u108 108),Z2433,Z2433⟩,⟨Z3446,Z7310,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,(R (R Z7365 u95 95) u108 108),(R u65 Z24 65)⟩,⟨Z916,(R (R Z4677 u56 56) u120 120),Z916,Z916⟩,⟨(R Z1738 u42 42),Z5423,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2461,Z6538,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z218 65),Z3719,Z7575,(R u65 Z218 65)⟩,⟨Z1097,(R Z4852 u78 78),Z1097,Z1097⟩,⟨Z1937,Z5566,Z1937,Z1937⟩,⟨(R u124 Z2707 124),(R Z6770 u95 95),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z440,Z3884,Z440,Z440⟩,⟨(R u121 Z1268 121),(R (R Z5134 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2080 u120 120),Z5801,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2927 57),Z6943,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z664,Z4344,Z664,Z664⟩,⟨(R u96 Z1432 96),Z5292,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2342,(R Z6082 u108 108),Z2342,Z2342⟩,⟨(R Z3258 u128 128),(R Z7142 u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3551,(R Z7418 u108 108),(R u68 (R u65 Z63 65) 68)⟩,⟨Z967,Z4729,Z967,Z967⟩,⟨Z1793,Z5473,Z1793,Z1793⟩,⟨Z2489,(R Z6579 u95 95),Z2489,Z2489⟩⟩,⟨⟨(R Z302 u15 15),Z3756,Z7645,(R Z302 u15 15)⟩,⟨Z1117,(R Z4887 u78 78),Z1117,Z1117⟩,⟨Z1972,Z5675,Z1972,Z1972⟩,⟨(R u117 Z2740 117),Z6800,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4033 u56 56) u78 78) u120 120),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1310,Z5173,Z1310,Z1310⟩,⟨(R u106 Z2167 106),Z5827,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2955 57),Z6997,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4406 u56 56) u120 120),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1497 u95 95),Z5319,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2375 106),Z6210,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3339,Z7212,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3591,(R (R Z7456 u95 95) u108 108),(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R Z4779 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),Z5494,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2560,(R Z6674 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u4 Z345 4),Z3794,(R Z7723 u108 108),(R u4 Z345 4)⟩,⟨Z1146,Z5065,Z1146,Z1146⟩,⟨Z2008,Z5707,Z2008,Z2008⟩,⟨(R u53 Z2761 53),Z6845,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4157,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1341,(R (R Z5204 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2207,Z5856,Z2207,Z2207⟩,⟨(R u121 Z3040 121),Z7065,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4529,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1530 96),Z5357,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2407,Z6312,Z2407,Z2407⟩,⟨Z3413,(R Z7284 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3649,Z7506,(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),(R Z4808 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨Z2645,Z6736,Z2645,Z2645⟩⟩,⟨⟨Z384,Z3840,(R (R Z7782 u95 95) u108 108),Z384⟩,⟨(R (R Z1207 u32 32) u56 56),Z5090,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2030,Z5742,Z2030,Z2030⟩,⟨(R u53 Z2822 53),Z6888,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z640 79),Z4257,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1390 u95 95),Z5252,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2265 u42 42) u60 60),Z5989,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨Z3158,Z7101,Z3158,Z3158⟩⟩,⟨⟨Z859,Z4624,Z859,Z859⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5393 u56 56) u120 120),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u79 Z2437 79),(R Z6414 u95 95),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3456,Z7317,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3530,(R Z7383 u108 108),(R u65 Z28 65)⟩,⟨Z938,Z4688,Z938,Z938⟩,⟨(R u106 Z1749 106),Z5430,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2465,Z6545,Z2465,Z2465⟩⟩,⟨⟨Z248,Z3726,(R Z7588 u95 95),Z248⟩,⟨Z1101,(R Z4868 u78 78),Z1101,Z1101⟩,⟨Z1946,(R (R Z5573 u56 56) u120 120),Z1946,Z1946⟩,⟨(R u53 Z2724 53),Z6776,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z466 u42 42),Z3889,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u121 Z1276 121),(R (R Z5144 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z5809,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),(R Z6954 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z668,Z4364,Z668,Z668⟩,⟨(R u124 (R u96 Z1438 96) 124),Z5298,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2347,Z6130,Z2347,Z2347⟩,⟨(R Z3263 u95 95),(R Z7158 u108 108),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3569,Z7431,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R Z4754 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,(R (R Z5477 u56 56) u120 120),Z1799,Z1799⟩,⟨(R (R Z2503 u108 108) u128 128),Z6606,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨Z310,Z3776,(R Z7656 u95 95),Z310⟩,⟨Z1121,(R Z4893 u78 78),Z1121,Z1121⟩,⟨Z1976,(R (R Z5683 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u117 Z2744 117),(R Z6813 u108 108),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4041 u78 78),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1317,(R (R Z5179 u56 56) u120 120),Z1317,Z1317⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R Z5834 u56 56) u120 120),(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u57 Z3012 57),(R Z7027 u108 108),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4417,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1505,Z5325,Z1505,Z1505⟩,⟨(R u106 Z2380 106),Z6246,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3353,Z7238,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3596,Z7465,(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),(R Z4785 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),(R (R Z5499 u56 56) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2583,Z6691,Z2583,Z2583⟩⟩,⟨⟨(R u4 Z352 4),Z3800,(R Z7738 u95 95),(R u4 Z352 4)⟩,⟨Z1158,Z5072,Z1158,Z1158⟩,⟨Z2012,Z5723,Z2012,Z2012⟩,⟨(R u117 Z2785 117),(R Z6852 u95 95),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4166,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1352,Z5215,Z1352,Z1352⟩,⟨Z2228,(R (R Z5864 u56 56) u120 120),Z2228,Z2228⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),Z7072,(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4540 u56 56) u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1539 96),Z5364,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2415,Z6326,Z2415,Z2415⟩,⟨Z3422,Z7297,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3675,(R Z7522 u95 95),(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),(R Z4817 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1888 53),Z5540,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2659,Z6742,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z398 1),Z3868,(R (R Z7788 u95 95) u108 108),(R u1 Z398 1)⟩,⟨(R u96 Z1216 96),Z5097,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2055 u56 56),(R (R Z5748 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2846 117),Z6895,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z650 u78 78),Z4288,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1394,Z5261,Z1394,Z1394⟩,⟨Z2295,Z5998,Z2295,Z2295⟩,⟨Z3183,(R Z7119 u95 95),Z3183,Z3183⟩⟩,⟨⟨Z885,(R (R Z4636 u56 56) u120 120),Z885,Z885⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5401,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u79 Z2442 79),Z6453,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3471,(R Z7334 u95 95),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R Z7348 u108 108),(R u1 Z12 1)⟩,⟨Z899,(R (R Z4657 u56 56) u120 120),Z899,Z899⟩,⟨(R u65 Z1692 65),Z5410,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2447 79),Z6478,(R u79 Z2447 79),(R u79 Z2447 79)⟩⟩,⟨⟨(R u1 Z186 1),Z3683,(R Z7536 u95 95),(R u1 Z186 1)⟩,⟨Z1070,(R Z4841 u78 78),Z1070,Z1070⟩,⟨(R u117 Z1909 117),(R (R Z5555 u56 56) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2666,Z6758,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z422 65),Z3877,Z7837,(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5106,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2061,(R (R Z5792 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u57 Z2916 57),Z6920,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z657,Z4308,Z657,Z657⟩,⟨(R u96 Z1421 96),(R (R Z5281 u56 56) u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2321,Z6022,Z2321,Z2321⟩,⟨(R Z3208 u128 128),(R Z7132 u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3540,Z7399,(R u65 Z33 65)⟩,⟨Z947,(R (R Z4713 u56 56) u120 120),Z947,Z947⟩,⟨Z1765,(R (R Z5450 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u64 Z2470 64),Z6553,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z270,Z3733,(R Z7601 u95 95),Z270⟩,⟨Z1107,(R Z4877 u78 78),Z1107,Z1107⟩,⟨Z1961,(R (R Z5583 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u53 Z2731 53),(R Z6784 u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z493,(R Z3993 u78 78),Z493,Z493⟩,⟨Z1288,(R (R Z5161 u56 56) u120 120),Z1288,Z1288⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5817,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2941 121),Z6972,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z674,Z4386,Z674,Z674⟩,⟨Z1470,(R (R Z5308 u56 56) u120 120),Z1470,Z1470⟩,⟨Z2356,Z6182,Z2356,Z2356⟩,⟨Z3319,(R Z7179 u95 95),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3578,(R Z7444 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1813,Z5486,Z1813,Z1813⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6630,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u79 Z327 79),Z3784,Z7694,(R u79 Z327 79)⟩,⟨Z1126,(R Z4903 u78 78),Z1126,Z1126⟩,⟨Z1986,Z5691,Z1986,Z1986⟩,⟨(R u117 Z2750 117),(R Z6834 u108 108),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4126,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1328,Z5192,Z1328,Z1328⟩,⟨Z2189,(R (R Z5843 u56 56) u120 120),Z2189,Z2189⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7056,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R (R Z4498 u56 56) u120 120),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1510,Z5333,Z1510,Z1510⟩,⟨(R u106 Z2391 106),Z6270,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3375,Z7253,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3633,Z7476,(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4795 u56 56) u78 78) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),Z5521,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2608 u122 122),Z6721,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u68 Z367 68),Z3809,Z7756,(R u68 Z367 68)⟩,⟨(R Z1177 u95 95),Z5080,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2022,Z5731,Z2022,Z2022⟩,⟨(R Z2805 u120 120),(R Z6869 u108 108),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z606,Z4197,Z606,Z606⟩,⟨Z1370,Z5224,Z1370,Z1370⟩,⟨(R Z2237 u108 108),Z5958,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7078,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4596,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1568,Z5372,Z1568,Z1568⟩,⟨Z2430,Z6362,Z2430,Z2430⟩,⟨Z3430,(R Z7302 u108 108),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7359,(R u65 Z20 65)⟩,⟨Z913,Z4672,Z913,Z913⟩,⟨Z1712,Z5419,Z1712,Z1712⟩,⟨(R u64 Z2457 64),Z6502,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3692,Z7561,(R u65 Z208 65)⟩,⟨Z1088,(R Z4848 u78 78),Z1088,Z1088⟩,⟨(R u117 Z1917 117),(R (R Z5562 u56 56) u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u124 Z2700 124),Z6767,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z430 65),Z3881,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z5113,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2077 u120 120),Z5797,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2921 57),Z6934,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z661,Z4334,Z661,Z661⟩,⟨(R u124 Z1429 124),(R (R Z5288 u56 56) u120 120),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2330,Z6061,Z2330,Z2330⟩,⟨(R u64 Z3220 64),(R Z7139 u95 95),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3547,Z7408,(R u4 (R u1 Z38 1) 4)⟩,⟨Z961,(R (R Z4718 u56 56) u120 120),Z961,Z961⟩,⟨Z1789,(R (R Z5460 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u64 Z2474 64),(R Z6570 u95 95),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z279 u78 78),Z3739,(R Z7624 u108 108),(R Z279 u78 78)⟩,⟨Z1114,(R Z4883 u78 78),Z1114,Z1114⟩,⟨Z1968,Z5661,Z1968,Z1968⟩,⟨(R u117 Z2737 117),Z6790,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z517,(R Z4016 u78 78),Z517,Z517⟩,⟨Z1302,(R (R Z5168 u56 56) u120 120),Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z5822,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6986,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u79 Z732 79),Z4394,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1478,Z5315,Z1478,Z1478⟩,⟨Z2363,(R Z6198 u95 95),Z2363,Z2363⟩,⟨Z3327,Z7205,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3585,Z7449,(R u4 Z148 4)⟩,⟨(R u4 Z990 4),(R Z4769 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1817,(R (R Z5490 u56 56) u120 120),Z1817,Z1817⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6657,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3791,(R Z7713 u108 108),(R u4 Z339 4)⟩,⟨Z1134,Z5061,Z1134,Z1134⟩,⟨Z2002,(R (R Z5698 u56 56) u120 120),Z2002,Z2002⟩,⟨(R u53 Z2758 53),Z6842,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4141,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1338 u122 122),Z5199,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2196,(R (R Z5849 u56 56) u120 120),Z2196,Z2196⟩,⟨(R u121 Z3037 121),Z7062,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z758,Z4521,Z758,Z758⟩,⟨Z1520,Z5352,Z1520,Z1520⟩,⟨Z2403,Z6306,Z2403,Z2403⟩,⟨Z3386,Z7274,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3644,Z7491,(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R Z4802 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),Z5526,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2634,Z6732,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z377 68),Z3835,(R Z7776 u95 95),(R u68 Z377 68)⟩,⟨Z1182,Z5086,Z1182,Z1182⟩,⟨Z2027,Z5737,Z2027,Z2027⟩,⟨(R u53 Z2819 53),(R Z6875 u108 108),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z637 79),Z4245,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1387,Z5233,Z1387,Z1387⟩,⟨Z2241,Z5974,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7087,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4613,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1644 96),Z5388,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u79 Z2434 79),Z6409,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3451,(R Z7311 u95 95),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R Z7366 u95 95),(R u65 Z25 65)⟩,⟨Z917,(R (R Z4678 u56 56) u120 120),Z917,Z917⟩,⟨(R u106 Z1740 106),Z5424,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u64 Z2462 64),Z6540,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3721,Z7578,(R u65 Z219 65)⟩,⟨Z1098,(R Z4854 u78 78),Z1098,Z1098⟩,⟨Z1939,(R (R Z5568 u56 56) u120 120),Z1939,Z1939⟩,⟨(R Z2715 u120 120),Z6773,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z461,Z3885,Z461,Z461⟩,⟨(R u121 Z1270 121),Z5137,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2081 u120 120),(R (R Z5803 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2928 57),Z6949,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z665,(R (R Z4353 u56 56) u120 120),Z665,Z665⟩,⟨(R u124 (R u96 Z1433 96) 124),(R (R Z5294 u56 56) u120 120),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2344,Z6106,Z2344,Z2344⟩,⟨(R (R Z3259 u95 95) u128 128),Z7148,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3563,Z7420,(R u68 (R u65 Z64 65) 68)⟩,⟨Z968,(R Z4751 u78 78),Z968,Z968⟩,⟨Z1794,Z5474,Z1794,Z1794⟩,⟨Z2495,(R Z6588 u95 95),Z2495,Z2495⟩⟩,⟨⟨(R Z303 u15 15),Z3757,(R Z7647 u108 108),(R Z303 u15 15)⟩,⟨Z1118,(R Z4888 u78 78),Z1118,Z1118⟩,⟨Z1973,(R (R Z5676 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u117 Z2741 117),Z6803,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z529,(R (R (R Z4034 u56 56) u78 78) u120 120),Z529,Z529⟩,⟨Z1312,(R (R Z5174 u56 56) u120 120),Z1312,Z1312⟩,⟨(R u106 Z2169 106),(R (R Z5828 u56 56) u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2999,Z6998,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4408 u56 56) u120 120),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1498,Z5320,Z1498,Z1498⟩,⟨Z2376,(R Z6214 u108 108),Z2376,Z2376⟩,⟨Z3341,Z7217,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3593,(R Z7457 u95 95),(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z4780 u56 56) u78 78) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),(R (R Z5495 u56 56) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2576,(R Z6678 u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u4 Z346 4),Z3795,(R Z7724 u108 108),(R u4 Z346 4)⟩,⟨Z1151,Z5066,Z1151,Z1151⟩,⟨Z2009,Z5717,Z2009,Z2009⟩,⟨(R u53 Z2762 53),(R Z6849 u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4158,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1346,Z5207,Z1346,Z1346⟩,⟨Z2210,(R (R Z5858 u56 56) u120 120),Z2210,Z2210⟩,⟨(R u121 Z3041 121),Z7068,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4537 u56 56) u120 120),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1533,Z5358,Z1533,Z1533⟩,⟨Z2409,(R Z6314 u95 95),Z2409,Z2409⟩,⟨Z3417,Z7293,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3651,Z7509,(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4809 u56 56) u78 78) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),Z5534,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2646,Z6737,Z2646,Z2646⟩⟩,⟨⟨Z387,Z3854,(R Z7783 u95 95),Z387⟩,⟨(R (R Z1208 u32 32) u56 56),Z5093,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2032,(R (R Z5743 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u117 Z2843 117),Z6890,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z641 79),Z4265,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1391,(R (R Z5254 u56 56) u120 120),Z1391,Z1391⟩,⟨(R (R Z2266 u42 42) u60 60),Z5990,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u64 Z3170 64),(R Z7109 u95 95),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z864,(R (R Z4633 u56 56) u120 120),Z864,Z864⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5395,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2438,Z6418,Z2438,Z2438⟩,⟨Z3458,Z7320,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3531,Z7385,(R u65 Z29 65)⟩,⟨Z940,(R (R Z4693 u56 56) u120 120),Z940,Z940⟩,⟨Z1750,Z5443,Z1750,Z1750⟩,⟨(R u64 Z2466 64),Z6546,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z249,Z3727,Z7593,Z249⟩,⟨Z1102,(R Z4869 u78 78),Z1102,Z1102⟩,⟨Z1948,Z5575,Z1948,Z1948⟩,⟨(R u53 Z2725 53),Z6779,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u106 Z470 106),Z3910,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u121 Z1277 121),Z5147,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),Z5810,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2937 121),Z6956,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z669,Z4368,Z669,Z669⟩,⟨(R u124 (R u96 Z1439 96) 124),(R (R Z5299 u56 56) u120 120),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2348,Z6132,Z2348,Z2348⟩,⟨(R u64 Z3267 64),Z7160,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3570,(R Z7435 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R Z4759 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1802,Z5479,Z1802,Z1802⟩,⟨(R Z2504 u128 128),(R Z6610 u108 108),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u79 Z315 79),Z3778,(R Z7673 u108 108),(R u79 Z315 79)⟩,⟨Z1122,(R (R (R Z4894 u56 56) u78 78) u120 120),Z1122,Z1122⟩,⟨Z1977,Z5685,Z1977,Z1977⟩,⟨(R u117 Z2745 117),(R Z6820 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z543,(R Z4044 u78 78),Z543,Z543⟩,⟨Z1319,(R (R Z5183 u56 56) u120 120),Z1319,Z1319⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z5837,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u57 Z3013 57),Z7047,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4481,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1506,Z5326,Z1506,Z1506⟩,⟨Z2382,Z6253,Z2382,Z2382⟩,⟨Z3355,Z7242,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3611,Z7468,(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),(R Z4787 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z5502,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2585,Z6716,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z353 4),Z3801,Z7750,(R u4 Z353 4)⟩,⟨Z1161,Z5073,Z1161,Z1161⟩,⟨Z2014,Z5724,Z2014,Z2014⟩,⟨(R u117 Z2786 117),(R Z6853 u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4173 u56 56) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1355,Z5217,Z1355,Z1355⟩,⟨Z2230,(R (R Z5865 u56 56) u120 120),Z2230,Z2230⟩,⟨(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128),(R Z7073 u95 95),(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4545,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1541 96),Z5365,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2418,(R Z6330 u108 108),Z2418,Z2418⟩,⟨Z3424,(R Z7298 u95 95),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3677,(R Z7526 u108 108),(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),(R Z4819 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),Z5541,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2660,(R Z6743 u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z402 1),Z3873,(R Z7791 u95 95),(R u1 Z402 1)⟩,⟨(R u96 Z1219 96),(R (R Z5098 u56 56) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2056 u56 56),(R (R Z5749 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2847 117),(R Z6896 u108 108),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z653,Z4289,Z653,Z653⟩,⟨Z1397,(R (R Z5264 u56 56) u120 120),Z1397,Z1397⟩,⟨Z2316,Z6002,Z2316,Z2316⟩,⟨Z3204,Z7122,Z3204,Z3204⟩⟩,⟨⟨Z887,Z4641,Z887,Z887⟩,⟨(R (R u96 Z1658 96) u128 128),Z5402,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u79 Z2443 79),Z6462,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3472,Z7337,Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31261 ok31261)
