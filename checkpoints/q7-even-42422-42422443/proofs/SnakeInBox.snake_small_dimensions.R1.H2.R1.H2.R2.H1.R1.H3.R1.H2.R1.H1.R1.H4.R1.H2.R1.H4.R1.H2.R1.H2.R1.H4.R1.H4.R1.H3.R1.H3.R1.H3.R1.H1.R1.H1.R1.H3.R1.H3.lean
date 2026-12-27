import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s30050 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (node (lf 855771350710796430) (lf 6641602572536254922782) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015911243935) (lf 123159664394326) (lf 105015911243935) (lf 105015911243935)) (node (lf 127558718357668) (lf 7231817312605183361044) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1812045835) (lf 3539325) (lf 1812045835) (lf 1812045835)) (node (lf 15637749927) (lf 1134993975838375966) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 1008919573745631310) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 8117288050842128351254) (lf 8523751535) (lf 8523751535))) (node (node (lf 29139004497941) (lf 963869285229969460) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010555477762724118670) (lf 9372062977818008420398) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726248130400632900) (lf 5682263784414951669772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980476092) (lf 7010501426313609642016) (lf 16980476092) (lf 16980476092))) (node (node (lf 981886983952621706) (lf 1026943869269082208) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 94300641405253634983526424) (lf 1144014369366868022) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725987057693) (lf 8560262104693537964044) (lf 68725987057693) (lf 68725987057693)) (node (lf 3359007) (lf 855780692532379696) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 837756397747126302) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 136354475212896) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 8117315071340380995604) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000834017446539126980612) (lf 229381) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452195) (lf 123156845821996) (lf 11745452195) (lf 11745452195)) (node (lf 12249052438445024641036) (lf 1144039658134208596) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13577312605488510992432) (lf 7969849206241004863510) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517546408279848181766) (lf 14362386518) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 797232803100295312) (lf 125356405981236) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384919) (lf 6493947545257412608012) (lf 14564384919) (lf 14564384919)) (node (lf 8523751521) (lf 792721501656055840) (lf 8523751521) (lf 8523751521))) (node (node (lf 51129505521677) (lf 12482723868) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124558541550600218) (lf 9150503897146556252218) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690034719) (lf 7010438366023221690382) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309863) (lf 8117540271112959230008) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 7600977379558972555294) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 47834058006599) (lf 139654620758136) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007727) (lf 8117414150532183326740) (lf 1007727) (lf 1007727))) (node (node (lf 6420178585566483398790) (lf 963857190736281630) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915460059277) (lf 1144008871808729132) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232104501263) (lf 1008926170815397978) (lf 52232104501263) (lf 52232104501263)) (node (lf 7852564533) (lf 7969714100451206758426) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410069) (lf 16912523388) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025198314593337380) (lf 9371909858729212428340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008925627905540248) (lf 6493992581253686394892) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178761) (lf 8117423164328507850784) (lf 3178761) (lf 3178761))) (node (node (lf 34636831121431) (lf 981896874993221660) (lf 34636831121431) (lf 34636831121431)) (node (lf 33539064438813) (lf 9372062984415078187066) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364353055) (lf 6936696425724523053070) (lf 69825364353055) (lf 69825364353055)) (node (lf 3473717) (lf 8560280146579838173246) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253511) (lf 3359091) (lf 1253511) (lf 1253511)) (node (lf 8486322024707362447494) (lf 8265105202209998159902) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5973286981) (lf 9371972922318135263308) (lf 5973286981) (lf 5973286981)) (node (lf 8389533805) (lf 8560280123490093989908) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715085) (lf 1008900883457245228) (lf 10805715085) (lf 10805715085)) (node (lf 26941189316623) (lf 119858445107246) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101173961) (lf 972859989528608790) (lf 15101173961) (lf 15101173961)) (node (lf 66527500640313) (lf 7969840201240773361690) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1269787) (lf 125353251864660) (lf 1269787) (lf 1269787)) (node (lf 31339772698647) (lf 117659958689846) (lf 31339772698647) (lf 31339772698647)) (node (lf 120960977551514) (lf 828739303558807564) (lf 120960977551514) (lf 120960977551514)) (node (lf 3195157) (lf 8560145024297365651492) (lf 3195157) (lf 3195157))) (node (node (lf 86441664369572614550798350) (lf 1144031961552699420) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 138551150149804) (lf 123159127523406) (lf 138551150149804) (lf 138551150149804)) (node (lf 15101272225) (lf 855762000834707470) (lf 15101272225) (lf 15101272225)) (lf 3473723)))) (node (node (node (node (lf 286731) (lf 3457359) (lf 286731) (lf 286731)) (node (lf 53328528793629) (lf 9150359766565317345310) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200551833775) (lf 138552827412566) (lf 140200551833775) (lf 140200551833775)) (node (lf 13208364209916567371846) (lf 8559982885914686996500) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 12416589993) (lf 95669054717996) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 9372081009808703979598) (lf 13758980291) (lf 13758980291)) (node (lf 7449927759) (lf 6936723451720333836310) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980840614172431630340) (lf 98964972896308) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8781505959783715618958) (lf 8264961099116549947444) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400518164) (lf 6936642381429482881036) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089087) (lf 8560027928508030550048) (lf 2089087) (lf 2089087))) (node (node (lf 33537319477275) (lf 10603446300) (lf 33537319477275) (lf 33537319477275)) (node (lf 136901614297269) (lf 113262180548666) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718491165) (lf 5682263785514463297550) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178785) (lf 8117540266714912718896) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 93469629776035) (lf 112160789856286) (lf 93469629776035) (lf 93469629776035)) (node (lf 46734412161093) (lf 15301738596) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835916005) (lf 7231916391796985692180) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918813498284261508) (lf 112159112134684) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550758539) (lf 136350985551916) (lf 12550758539) (lf 12550758539)) (node (lf 13758980293) (lf 8265123247394833252438) (lf 13758980293) (lf 13758980293)) (node (lf 1007667) (lf 8117459187627968741398) (lf 1007667) (lf 1007667))) (node (node (lf 118209782210711) (lf 14630838362) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318457376912) (lf 138550545711156) (lf 97318457376912) (lf 97318457376912)) (node (lf 66526426882133) (lf 7969687071156861091852) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121098337) (lf 7969822190140798730272) (lf 8121098337) (lf 8121098337))) (node (node (lf 51131384569877) (lf 13825064988) (lf 51131384569877) (lf 51131384569877)) (node (lf 105016045559963) (lf 9371873833230728282170) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701903) (lf 8117243010447808053262) (lf 69825498701903) (lf 69825498701903)) (node (lf 3457325) (lf 8117423179721670639676) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 7896134291938117009438) (lf 1368103) (lf 1368103)) (node (lf 113812943986883) (lf 981896874993287244) (lf 113812943986883) (lf 113812943986883)) (node (lf 811051) (lf 8117423157731438084116) (lf 811051) (lf 811051))) (node (node (lf 7600842271574514024582) (lf 86870479208478) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 130304812916909) (lf 100067235512366) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197967) (lf 1144034160576168026) (lf 13893197967) (lf 13893197967)) (node (lf 2040023) (lf 7969732114849716273178) (lf 2040023) (lf 2040023))) (node (node (lf 5973155865) (lf 17046683655) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447589) (lf 9371981916323250487348) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117015867454455960) (lf 6789194529629104635916) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3293449) (lf 882793494203629600) (lf 3293449) (lf 3293449))) (node (node (lf 52231030448159) (lf 963883575726948380) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570810925) (lf 117661435084876) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051161) (lf 8117288046444081840142) (lf 53332690051161) (lf 53332690051161)) (node (lf 3408183) (lf 8560280149878373056580) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253509) (lf 3506547) (lf 1253509) (lf 1253509)) (node (lf 3288670247) (lf 9371909846634584522782) (lf 3288670247) (lf 3288670247)) (node (lf 1646791) (lf 113257214541902) (lf 1646791) (lf 1646791)) (node (lf 7315693645) (lf 7231817313704694988822) (lf 7315693645) (lf 7315693645))) (node (node (lf 1319057) (lf 11678031918) (lf 1319057) (lf 1319057)) (node (lf 91277957943850287122169870) (lf 11677859886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123159128408208) (lf 855785090914435128) (lf 123159128408208) (lf 123159128408208)) (node (lf 16711884985) (lf 8117423161029972967450) (lf 16711884985) (lf 16711884985))) (node (node (lf 50031738724379) (lf 139647037456468) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579116744491030) (lf 12214730806) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332555817045) (lf 8117414146134136815628) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326229) (lf 792724800190939174) (lf 3326229) (lf 3326229))) (node (node (lf 105014166282395) (lf 1035953265466703900) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705591) (lf 138552290541646) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 5682272796012252938260) (lf 1876069) (lf 1876069)) (lf 3309885)))) (node (node (node (node (lf 548899) (lf 3473749) (lf 548899) (lf 548899)) (node (lf 123705863954577) (lf 810734801861902366) (lf 123705863954577) (lf 123705863954577)) (node (lf 1144019321196298398) (lf 126458467762266) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 128108608413863) (lf 7010483405318030360596) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476885643) (lf 3342721) (lf 11476885643) (lf 11476885643)) (node (lf 3154485291) (lf 8486322023603420708908) (lf 3154485291) (lf 3154485291)) (node (lf 14698537163) (lf 119854284357716) (lf 14698537163) (lf 14698537163)) (node (lf 7449731119) (lf 6936768487716607623190) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 12483338298) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62125695672361) (lf 837768494254080052) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 666609716973174796) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544365527102) (lf 8117315077937450762272) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 51129237069845) (lf 1144001175226662940) (lf 51129237069845) (lf 51129237069845)) (node (lf 1116994424628740264) (lf 123157785346106) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 139103322218701) (lf 7010429358823966933006) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195173) (lf 1044931877553291312) (lf 3195173) (lf 3195173)))) (node (node (node (lf 172037) (lf 3490139) (lf 172037) (lf 172037)) (node (lf 88253503491431971867082756) (lf 119857371365406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 15435956326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1049465172316979368) (lf 7010591491709087449108) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171471) (lf 125353251864604) (lf 1171471) (lf 1171471)) (node (lf 33538393350157) (lf 9371864818334892130348) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906480325) (lf 1008923971792142422) (lf 15906480325) (lf 15906480325)) (node (lf 13651140117477859147826) (lf 8560280124589605617686) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 7896026205551489900678) (lf 15301910628) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3557187619) (lf 9150512901047276126260) (lf 3557187619) (lf 3557187619)) (node (lf 103972048137830297584074776) (lf 6493974566855176880140) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227907) (lf 7231970441589584003104) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663780156267462668) (lf 15033171996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 104466222637210) (lf 1144016568389894202) (lf 104466222637210) (lf 104466222637210)) (node (lf 69825364451415) (lf 6936669404126758780942) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457327) (lf 990895278423507004) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598021) (lf 3506535) (lf 598021) (lf 598021)) (node (lf 88859811120682653817520134) (lf 9298086841542593069086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486430125394151096454) (lf 1144026463994544204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 8117450179329202356244) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 810742499852582956) (lf 3288473615) (lf 3288473615)) (node (lf 6936768500368374268044) (lf 102266258800686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 9372063007504822370404) (lf 113813078204559) (lf 113813078204559)) (node (lf 2089143) (lf 7010555466210603302938) (lf 2089143) (lf 2089143))) (node (node (lf 14563877015) (lf 1026932874152804428) (lf 14563877015) (lf 14563877015)) (node (lf 846777897163456660) (lf 837769591886659638) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 104576584825608357357961290) (lf 7969786150348663422988) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 972865486751203360) (lf 3244301) (lf 3244301))) (node (node (lf 34636696870927) (lf 119852807913500) (lf 34636696870927) (lf 34636696870927)) (node (lf 11658900734477227950124) (lf 126457528238156) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 6510338081) (lf 7010555459613533536270) (lf 6510338081) (lf 6510338081)) (node (lf 3211577) (lf 990910671586295896) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1384593) (lf 3187075) (lf 1384593) (lf 1384593)) (node (lf 3825541157) (lf 9298140884738121613342) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 8265105228598277226574) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 8559982887014198624278) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 981880385204600878) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155303) (lf 927837186387722286) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107603027) (lf 1044942873944719428) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 891797394923503642) (lf 1040507) (lf 1040507))) (node (node (lf 102815008776331) (lf 117656670568534) (lf 102815008776331) (lf 102815008776331)) (node (lf 101717107859607) (lf 9371864823832450269238) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 8117423153333391573004) (lf 68725718605909) (lf 68725718605909)) (node (lf 3277079) (lf 855775194974240806) (lf 3277079) (lf 3277079))) (node (node (lf 87421577519247) (lf 1117019159478976540) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638307647519) (lf 15033172052) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076773038304280612) (lf 8117243013746342936596) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 123156108132496) (lf 100066161770526) (lf 123156108132496) (lf 123156108132496)) (node (lf 13356277955) (lf 139652607492186) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 8560009907512451268628) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42333143965709) (lf 98959536390149) (lf 42333143965709) (lf 42333143965709)) (node (lf 3959775243) (lf 113261241024556) (lf 3959775243) (lf 3959775243)) (node (lf 8043708269824413548682) (lf 1026943867054456916) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718383) (lf 8117396137233185439766) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832447049751) (lf 13690830855) (lf 47832447049751) (lf 47832447049751)) (node (lf 11216124826914795094032) (lf 12080283700) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12617996333166656897046) (lf 7010438364923710062604) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 8523849841) (lf 6936768493214165762080) (lf 8523849841) (lf 8523849841))) (node (node (lf 18143888187405) (lf 1144013269854748700) (lf 18143888187405) (lf 18143888187405)) (node (lf 1116994424494424216) (lf 136351925076026) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 138553499295948) (lf 5903633721598635327502) (lf 138553499295948) (lf 138553499295948)) (node (lf 3162407) (lf 8560145035292481929272) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3375457) (lf 1220741) (lf 1220741)) (node (lf 99517413499043) (lf 10604118046) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026930679425286276) (lf 16643981424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893027) (lf 828743701605318676) (lf 893027) (lf 893027))) (node (node (lf 81605370723237347941498886) (lf 783713205641134110) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 90673421238057828838834188) (lf 8265105209906579554348) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906480269) (lf 1035945569556414550) (lf 15906480269) (lf 15906480269)) (node (lf 8389566565) (lf 6789122479731647971354) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797335) (lf 1106032) (lf 2214797335) (lf 2214797335)) (node (lf 33538930286629) (lf 1144013269855010868) (lf 33538930286629) (lf 33538930286629)) (node (lf 136903762043033) (lf 7969714092754625363980) (lf 136903762043033) (lf 136903762043033)) (node (lf 3449251) (lf 8560136014899087638560) (lf 3449251) (lf 3449251))) (node (node (lf 18144022454287) (lf 16643981340) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548349) (lf 9371927876426256826426) (lf 1548349) (lf 1548349)) (node (lf 69825364451359) (lf 693632414249074702) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260721) (lf 891817186132803646) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598041) (lf 3539307) (lf 598041) (lf 598041)) (node (lf 100617059360931) (lf 86868935475230) (lf 100617059360931) (lf 100617059360931)) (node (lf 1646665) (lf 981896876469731404) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 8117540251321749930004) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 918828890909671468) (lf 9731956877) (lf 9731956877)) (node (lf 8707709974640019669132) (lf 112161863598126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101190349) (lf 792710506875322380) (lf 15101190349) (lf 15101190349)) (node (lf 2039929) (lf 7010591495007622332442) (lf 2039929) (lf 2039929))) (node (node (lf 12416458905) (lf 113258623828046) (lf 12416458905) (lf 12416458905)) (node (lf 103366241058964) (lf 9150422830154240180278) (lf 103366241058964) (lf 103366241058964)) (node (lf 104576584825607806998102042) (lf 6936804511016068513804) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211535) (lf 1044923081460269088) (lf 3211535) (lf 3211535))) (node (node (lf 52228882882575) (lf 139646433132572) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100905971885) (lf 139651667968076) (lf 139100905971885) (lf 139100905971885)) (node (lf 12986944728738600517664) (lf 8117414147233648443406) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326265))) (node (node (node (lf 1646761) (lf 3416479) (lf 1646761) (lf 1646761)) (node (lf 7046897705) (lf 8486529181489698734110) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 8265123242996786741326) (lf 15638143177) (lf 15638143177)) (node (lf 16980484301) (lf 7010483406417541988374) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 12080021509) (lf 10403111059) (lf 10403111059)) (node (lf 105015105904807) (lf 1008901981559586862) (lf 105015105904807) (lf 105015105904807)) (node (lf 51133264076821) (lf 6936615359831718608908) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389369917) (lf 8560280126788628873242) (lf 8389369917) (lf 8389369917))) (node (node (lf 120409073868939) (lf 1026940570734198874) (lf 120409073868939) (lf 120409073868939)) (node (lf 66524279136309) (lf 1008906378532257846) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 882782499087351820) (lf 68725718605853) (lf 68725718605853)) (node (lf 3440925) (lf 7231979457584931782704) (lf 3440925) (lf 3440925))) (node (node (lf 720663361889681550) (lf 139646433361948) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11732696719070832541726) (lf 16643981396) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 130307497435301) (lf 6493947549655459119124) (lf 130307497435301) (lf 130307497435301)) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3539277) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 94568603549726) (lf 1318945) (lf 1318945)) (node (lf 140200551866543) (lf 126458199326806) (lf 140200551866543) (lf 140200551866543)) (node (lf 129757741613220) (lf 7969687075554907602964) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 11879653541) (lf 1144001175227334686) (lf 11879653541) (lf 11879653541)) (node (lf 6107521091) (lf 9371954909019137376334) (lf 6107521091) (lf 6107521091)) (node (lf 7584211023) (lf 720658410059857942) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801187861) (lf 981883683739484212) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 9372080992216517935150) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762089264516544363790356) (lf 5903624713299868942348) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980345020) (lf 7969732118148251156512) (lf 16980345020) (lf 16980345020))) (node (node (lf 981886983751221386) (lf 1144037459715145824) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11511308765289750265880) (lf 9372062982216054931510) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718556749) (lf 990868890144440332) (lf 68725718556749) (lf 68725718556749)) (node (lf 3408159) (lf 8117450194722365145136) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 8264979101420431556638) (lf 11208532131) (lf 11208532131)) (node (lf 42336097181763) (lf 138553498501216) (lf 42336097181763) (lf 42336097181763)) (node (lf 62129454227529) (lf 6789194534027151147028) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000834017453136398098436) (lf 1089564) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12550791339) (lf 125355869110316) (lf 12550791339) (lf 12550791339)) (node (lf 12249124504285601153036) (lf 1144040757645852756) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 958563) (lf 8117423158830949711894) (lf 958563) (lf 958563))) (node (node (lf 84023517546408279781031942) (lf 14362402902) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97318457409704) (lf 126455917625396) (lf 97318457409704) (lf 97318457409704)) (node (lf 118761685827734) (lf 6789095450437302304780) (lf 118761685827734) (lf 118761685827734)) (node (lf 8389599345) (lf 8560081971703559094304) (lf 8389599345) (lf 8389599345))) (node (node (lf 51131384602653) (lf 102260219002908) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178115550791936065562) (lf 9371864826031473524794) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690001999) (lf 7231799294908138962958) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375405) (lf 972878680890736696) (lf 3375405) (lf 3375405)))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 918821192918990878) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 139654889193596) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 846758100114833428) (lf 909387) (lf 909387))) (node (node (lf 7600770206283894702214) (lf 981871589245796382) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915728511141) (lf 9372062976718496792620) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920488879339946054) (lf 9371954915616207143002) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852433461) (lf 8117288053041151606810) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972893717) (lf 16912539772) (lf 5972893717) (lf 5972893717)) (node (lf 93091568025198314593337364) (lf 981883682330198068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117015867454570648) (lf 8117306059743079727116) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3211529) (lf 855771896439357472) (lf 3211529) (lf 3211529))) (node (node (lf 52229017165847) (lf 112157702848540) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860077) (lf 9372080998813587701818) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664186910) (lf 7010483402019495477262) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3506485) (lf 891820484667686980) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1384583) (lf 3391859) (lf 1384583) (lf 1384583)) (node (lf 8486322024707295297670) (lf 963857189192777758) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 9371981929517390020684) (lf 7047028805) (lf 7047028805)) (node (lf 7584194637) (lf 5903651740395191353366) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456909) (lf 1026915281966759980) (lf 11879456909) (lf 11879456909)) (node (lf 34637904994319) (lf 123156980039726) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101173905) (lf 972862188551864346) (lf 15101173905) (lf 15101173905)) (node (lf 13872496542763149099064) (lf 8117414153830718210074) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 32437673631771) (lf 136348368306260) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307581975) (lf 119858981978166) (lf 34638307581975) (lf 34638307581975)) (node (lf 120960977551514) (lf 7010609501709550452748) (lf 120960977551514) (lf 120960977551514)) (node (lf 3227925) (lf 8117450188125295378468) (lf 3227925) (lf 3227925))) (node (node (lf 86441664369572614550765582) (lf 119854284357660) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 125358150811726) (lf 1564735) (lf 1564735)) (node (lf 123709823844512) (lf 972855591146553358) (lf 123709823844512) (lf 123709823844512)) (lf 3506491)))) (node (node (node (node (lf 548875) (lf 3375445) (lf 548875) (lf 548875)) (node (lf 10625756950164884619280) (lf 95668115193886) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551768223) (lf 139652339056726) (lf 140200551768223) (lf 140200551768223)) (node (lf 13208364209916567371814) (lf 6493974571253223391252) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 10403045515) (lf 3473791) (lf 10403045515) (lf 10403045515)) (node (lf 15637815465) (lf 98967589650476) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 117655261069396) (lf 14698520779) (lf 14698520779)) (node (lf 7449927727) (lf 8117315072439892623382) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840616371656237060) (lf 1116991672560844852) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8781505959233624260750) (lf 9297978767246163886132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 7010429357724455305228) (lf 1761367) (lf 1761367)) (node (lf 8523735135) (lf 6494001599448057430048) (lf 8523735135) (lf 8523735135))) (node (node (lf 51129505521691) (lf 981871586225405980) (lf 51129505521691) (lf 51129505521691)) (node (lf 136901614280873) (lf 12482936890) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709890977997) (lf 5903624714399380570126) (lf 123709890977997) (lf 123709890977997)) (node (lf 3211553) (lf 972874282844225584) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 113260301500446) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 136354743648356) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835899561) (lf 8117360107336654782484) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7527046280383705464964) (lf 8926167068) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 138550008840236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832738507) (lf 981902374027870294) (lf 14832738507) (lf 14832738507)) (node (lf 811091) (lf 8117540252421261557782) (lf 811091) (lf 811091))) (node (node (lf 6715326495144419672198) (lf 15033475168) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97318323159184) (lf 139650057355316) (lf 97318323159184) (lf 97318323159184)) (node (lf 66526963769431) (lf 8117261023746805940236) (lf 66526963769431) (lf 66526963769431)) (node (lf 1729451534465302640) (lf 8117396142730743578656) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 51131384569869) (lf 688156) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399583387) (lf 963872580610719802) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332689936415) (lf 675618015739559950) (lf 53332689936415) (lf 53332689936415)) (node (lf 3506477) (lf 855787289602146364) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1368199) (lf 3408231) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 8043708244528061857822) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393167559) (lf 112157702914124) (lf 118211393167559) (lf 118211393167559)) (node (lf 614443) (lf 855765299369590804) (lf 614443) (lf 614443))) (node (node (lf 1187857) (lf 1134993976576671774) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 8264961095818015064110) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 9372081016405773746266) (lf 16040714439) (lf 16040714439)) (node (lf 2039991) (lf 8117306067439661121562) (lf 2039991) (lf 2039991))) (node (node (lf 10268893333) (lf 17046757502) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447573) (lf 1144013269855240244) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 6936768482219049484300) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 8117459193125526880288) (lf 3326217) (lf 3326217))) (node (node (lf 17044242358287) (lf 113257214492700) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570810909) (lf 119860458373196) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338141) (lf 720654012013346830) (lf 6510338141) (lf 6510338141)) (node (lf 3424567) (lf 1044942872669569092) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384581) (lf 3252619) (lf 1384581) (lf 1384581)) (node (lf 3825541159) (lf 8265123216608507674654) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 1117005965339295822) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 7305604289999667413014) (lf 7315693613) (lf 7315693613))) (node (node (lf 1450129) (lf 11678048302) (lf 1450129) (lf 1450129)) (node (lf 91277957943849737030778894) (lf 136351119769646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123159128375440) (lf 972878682836893752) (lf 123159128375440) (lf 123159128375440)) (node (lf 136904835801273) (lf 855768597904474138) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738740763) (lf 981902375437156438) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091751) (lf 136351656640566) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332555817037) (lf 846753702068322316) (lf 53332555817037) (lf 53332555817037)) (node (lf 3162391) (lf 8117414160427787976742) (lf 3162391) (lf 3162391))) (node (node (lf 88521357582479) (lf 125351842578460) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576082975) (lf 139651802185806) (lf 34638576082975) (lf 34638576082975)) (node (lf 59930430971941) (lf 5903633724897170210836) (lf 59930430971941) (lf 59930430971941)) (lf 3277119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521290481808) (lf 9150395795362336374814) (lf 88521290481808) (lf 88521290481808)) (node (lf 1144019320927797406) (lf 14630649946) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15503777959) (lf 7969714097152671875092) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624369291) (lf 94566925828124) (lf 13624369291) (lf 13624369291)) (node (lf 3959791659) (lf 102266124582956) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 1117012562409111636) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 7010555464011580047382) (lf 16040911055) (lf 16040911055))) (node (node (lf 98966046916740) (lf 918836583665713157) (lf 98966046916740) (lf 98966046916740)) (node (lf 62125695672337) (lf 9371783757939645825076) (lf 62125695672337) (lf 62125695672337)) (node (lf 47834326425623) (lf 8559955859918876213260) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114718399) (lf 747685505382268960) (lf 17114718399) (lf 17114718399))) (node (node (lf 33537051025421) (lf 11543085084) (lf 33537051025421) (lf 33537051025421)) (node (lf 1116994424628740248) (lf 125356808634426) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123160135155916) (lf 8117234003248553295886) (lf 123160135155916) (lf 123160135155916)) (node (lf 3227941) (lf 7969849224932702535736) (lf 3227941) (lf 3227941)))) (node (node (node (lf 303109) (lf 3539291) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 123155906297886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 136354877866086) (lf 125907840311491) (lf 125907840311491)) (node (lf 1117020816129196200) (lf 7231952420594004721684) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 43433863667727) (lf 8926396444) (lf 43433863667727) (lf 43433863667727)) (node (lf 90671650296583557193433100) (lf 927836088755142700) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758931085) (lf 9298167937122211463254) (lf 13758931085) (lf 13758931085)) (node (lf 8121131109) (lf 1044917583902130198) (lf 8121131109) (lf 8121131109))) (node (node (lf 7896026205551422750854) (lf 15435874309) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 9371873829932193398836) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509769) (lf 6789122472035066576908) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260675) (lf 7969840204539308245024) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736230924) (lf 15301640220) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 855787295844155546) (lf 963872582355566650) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909938719) (lf 7010456380421731205134) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178801) (lf 8560280145480326545468) (lf 3178801) (lf 3178801)))) (node (node (node (lf 204817) (lf 3359083) (lf 204817) (lf 204817)) (node (lf 88859811120685952419553286) (lf 9371873817837565493278) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466154191170060422) (lf 8265105227498765598796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 882786897133862932) (lf 1941675) (lf 1941675))) (node (node (lf 2214731789) (lf 11543085061) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 8264979110216524578862) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 1144040757645934694) (lf 131405532684431) (lf 131405532684431)) (node (lf 1892567) (lf 7969786158045244817434) (lf 1892567) (lf 1892567))) (node (node (lf 10805780629) (lf 112159112429644) (lf 10805780629) (lf 10805780629)) (node (lf 103366442524836) (lf 8043618185729653817398) (lf 103366442524836) (lf 103366442524836)) (node (lf 104576584825608357357961242) (lf 8117360102938608271372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260685) (lf 8560262115688654241824) (lf 3260685) (lf 3260685))) (node (node (lf 52228882915343) (lf 126450682986524) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665325) (lf 13691125836) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510321753) (lf 7969786151448175050766) (lf 6510321753) (lf 6510321753)) (node (lf 3227961) (lf 8560280160873489334360) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1646737) (lf 3219847) (lf 1646737) (lf 1646737)) (node (lf 7046766629) (lf 9371927861033094037534) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 963883577471844430) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 6493974572352735019030) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812127763) (lf 95666438012974) (lf 1812127763) (lf 1812127763)) (node (lf 97318524477583) (lf 8486430111093989425198) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 5903597691702104670220) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 8117540254620284813338) (lf 1007707) (lf 1007707))) (node (node (lf 120407194820747) (lf 117656804786262) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819292327) (lf 927841584434233398) (lf 12819292327) (lf 12819292327)) (node (lf 51133398294557) (lf 855760901323079692) (lf 51133398294557) (lf 51133398294557)) (node (lf 3293463) (lf 972868785286086694) (lf 3293463) (lf 3293463))) (node (node (lf 105014032031895) (lf 1144040757645852700) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216672815) (lf 15301640276) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076771388835266596) (lf 675621314274443284) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 1008894837821472912) (lf 819741999237611550) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13624713411) (lf 125359358771296) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 6493992585651732906004) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 42334217805837) (lf 98964972404764) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745468587) (lf 11543412780) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 123152819290196) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 828744801116946454) (lf 16040714415) (lf 16040714415))) (node (node (lf 84022336846697872777953286) (lf 688133) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11216124826914660876304) (lf 117659824472116) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12617996332616565440534) (lf 8117243009348296425484) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8523849825) (lf 7010555469509138186272) (lf 8523849825) (lf 8523849825))) (node (node (lf 33537319477269) (lf 837769590141796380) (lf 33537319477269) (lf 33537319477269)) (node (lf 1531963) (lf 138550948364346) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 6493929531958414721038) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 7969876246530466807864) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1351813) (lf 3408225) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 136350046027806) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878448541828) (lf 16912449648) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893003) (lf 8560117993903508357140) (lf 893003) (lf 893003))) (node (node (lf 96216999387275) (lf 819742002660163614) (lf 96216999387275) (lf 96216999387275)) (node (lf 90673421238059478307602444) (lf 9150566939844758159404) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854107422429315212) (lf 1135024762163953750) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566549) (lf 6936696432321592819738) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410071) (lf 16643981317) (lf 3825410071) (lf 3825410071)) (node (lf 33538930286613) (lf 8265105214304626065460) (lf 33538930286613) (lf 33538930286613)) (node (lf 136904298930377) (lf 8117288045344570212364) (lf 136904298930377) (lf 136904298930377)) (node (lf 3482023) (lf 7231979448788838760480) (lf 3482023) (lf 3482023))) (node (node (lf 34636831121435) (lf 16912449564) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064504365) (lf 9371954898024021098554) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418639) (lf 6125039686479826386958) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309873) (lf 8117540274411494113342) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598057) (lf 3285391) (lf 598057) (lf 598057)) (node (lf 6715398561535624495238) (lf 1116979577060229150) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 9150566957436944203852) (lf 4899528773) (lf 4899528773)) (node (lf 130857723052202) (lf 972858889681436692) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10805715087) (lf 94566926155820) (lf 10805715087) (lf 10805715087)) (node (lf 8707709976289488437388) (lf 113261375242286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893214353) (lf 76972458491916) (lf 13893214353) (lf 13893214353)) (node (lf 8121032793) (lf 8117396139432208695322) (lf 8121032793) (lf 8121032793))) (node (node (lf 14563942553) (lf 117656804573268) (lf 14563942553) (lf 14563942553)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 7010591487311040937996) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 7231916400593078714404) (lf 3244303) (lf 3244303))) (node (node (lf 52231030431767) (lf 981902372551442460) (lf 52231030431767) (lf 52231030431767)) (node (lf 103916332548268) (lf 13825114190) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101305049) (lf 846754801579950094) (lf 15101305049) (lf 15101305049)) (lf 3359035))) (node (node (node (lf 7379454317793767374980) (lf 3441021) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11342766245) (lf 9150611968144450551838) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 981897975981359182) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 7231844335302459260950) (lf 16980484269) (lf 16980484269))) (node (node (lf 84672462880915) (lf 12080685108) (lf 84672462880915) (lf 84672462880915)) (node (lf 105015105904783) (lf 9371954891426951331886) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972254741) (lf 7010402336126691033100) (lf 48933972254741) (lf 48933972254741)) (node (lf 114852565098911132447113276) (lf 1044919782925385754) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 837756402512576650) (lf 119855693824090) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 66524279136297) (lf 1135007169977679926) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767885) (lf 8117459182130410602508) (lf 53332555767885) (lf 53332555767885)) (node (lf 3473693) (lf 7305766433879904206896) (lf 3473693) (lf 3473693))) (node (node (lf 855771900802187414) (lf 1135043453861691420) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 105015911309487) (lf 16912449620) (lf 105015911309487) (lf 105015911309487)) (node (lf 129757943210180) (lf 6789095454835348815892) (lf 129757943210180) (lf 129757943210180)) (lf 3375437))))) (node (node (node (node (node (lf 548869) (lf 3408207) (lf 548869) (lf 548869)) (node (lf 18144022470681) (lf 774706002963824670) (lf 18144022470681) (lf 18144022470681)) (node (lf 140200551866527) (lf 14362214486) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892455) (lf 8117261028144852451348) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 12416524453) (lf 9298275992726942973982) (lf 12416524453) (lf 12416524453)) (node (lf 6107521035) (lf 9371981930616901648462) (lf 6107521035) (lf 6107521035)) (node (lf 7584210991) (lf 8560009908611962896406) (lf 7584210991) (lf 7584210991))) (node (node (lf 83417800140907063963435012) (lf 1008905281503756340) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781442908838841073806) (lf 100067638165556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726248130400632852) (lf 6493920523659648335884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104060407996) (lf 8117306070738196004896) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 18143888236565) (lf 126452763590758) (lf 18143888236565) (lf 18143888236565)) (node (lf 11511308765289616048152) (lf 9372080996614564446262) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 51132995575837) (lf 8560280119092047478796) (lf 51132995575837) (lf 51132995575837)) (node (lf 3490079) (lf 882802290296651824) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 837756399626174494) (lf 11476967587) (lf 11476967587)) (node (lf 55530236715075) (lf 139653010145376) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129454227497) (lf 6936768486617095995412) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 112711552868493) (lf 229383) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452171) (lf 126455380754476) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 139646433362004) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958547) (lf 855766398881218582) (lf 958547) (lf 958547))) (node (node (lf 118208171548823) (lf 14630469637) (lf 118208171548823) (lf 118208171548823)) (node (lf 797232803100295312) (lf 12080513076) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1777753) (lf 6936669403027247153164) (lf 1777753) (lf 1777753)) (node (lf 8389599329) (lf 6936804522011184791584) (lf 8389599329) (lf 8389599329))) (node (node (lf 33537050976269) (lf 1144016568389681180) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124557991190806554) (lf 927843783457488954) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701911) (lf 7305586271203111387150) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391789) (lf 990893079400251448) (lf 3391789) (lf 3391789)))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 9150503881753393463326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 927853680941187148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 8560136008302017871892) (lf 909355) (lf 909355))) (node (node (lf 7600842263877932630150) (lf 1035914784774340638) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318390243469) (lf 98967723868206) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644899552838074382) (lf 1026940569324912730) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2089209) (lf 720660609083113498) (lf 2089209) (lf 2089209))) (node (node (lf 3825475609) (lf 17046683653) (lf 3825475609) (lf 3825475609)) (node (lf 93091568025196665124454420) (lf 9150566944242804670516) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1117012018962432152) (lf 7010510422517748121612) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3227913) (lf 8560145022098342395936) (lf 3227913) (lf 3227913))) (node (node (lf 34636831121423) (lf 1135019264605519900) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860061) (lf 113263388508236) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424395685918) (lf 7231844330904412749838) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522869) (lf 8560262135479863541828) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646727) (lf 3424627) (lf 1646727) (lf 1646727)) (node (lf 1384489) (lf 9150548917749667250206) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 981897974504915022) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 6936669408524805292054) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187981) (lf 1116987274514333740) (lf 1187981) (lf 1187981)) (node (lf 61027123601455) (lf 125356003328046) (lf 61027123601455) (lf 61027123601455)) (node (lf 123159128408264) (lf 972865487086747680) (lf 123159128408264) (lf 123159128408264)) (node (lf 16712016089) (lf 846761398649716762) (lf 16712016089) (lf 16712016089))) (node (node (lf 50029859676187) (lf 139646903238740) (lf 50029859676187) (lf 50029859676187)) (node (lf 11437260579666835947558) (lf 123157516910646) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14698496154) (lf 7231970430594467725324) (lf 14698496154) (lf 14698496154)) (node (lf 3277077) (lf 8560172045895129923620) (lf 3277077) (lf 3277077))) (node (node (lf 88521357615255) (lf 1135026961187029020) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638576148527) (lf 13825343566) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 990869989656068110) (lf 827491) (lf 827491)) (lf 3522875)))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 10625756950164750401552) (lf 783713204097630238) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 860289795624386718) (lf 123159932829786) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13208364209366475784230) (lf 6789122476433113088020) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 15637881001) (lf 100067101294636) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 1117010363385823316) (lf 13758980235) (lf 13758980235)) (node (lf 8523735119) (lf 747680007824130070) (lf 8523735119) (lf 8523735119))) (node (node (lf 810731505810817156) (lf 12214902838) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1450033) (lf 9371765743541136310324) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 7969660049559096819724) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523735103) (lf 7010510433512864399392) (lf 8523735103) (lf 8523735103))) (node (node (lf 15944730714125) (lf 86868935032860) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614280857) (lf 117660227125306) (lf 136901614280857) (lf 136901614280857)) (node (lf 139103322218715) (lf 6124985643284297842702) (lf 139103322218715) (lf 139103322218715)) (node (lf 3244321) (lf 990888681353740336) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 10603888670) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042054213) (lf 138553766936676) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117020816129425608) (lf 8560081965106489327636) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828891447050372) (lf 117656670355484) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 9298140915524447191126) (lf 13758980237) (lf 13758980237)) (node (lf 811059) (lf 972859989193064470) (lf 811059) (lf 811059))) (node (node (lf 7895918115861830975622) (lf 15033491552) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691421747) (lf 9150503893848021368884) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 693631314737446924) (lf 66526963769429) (lf 66526963769429)) (node (lf 1729451534465302624) (lf 828750298675085344) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 85837127663781805736280084) (lf 14362001436) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015911211163) (lf 1008908577555513402) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701855) (lf 8559964868217642598414) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522861) (lf 8117459208518689669180) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 927828392173748254) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 1117004865827668044) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 8560145015501272629268) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1140973581) (lf 1144001175697211422) (lf 1140973581) (lf 1140973581)) (node (lf 103915460010125) (lf 9150404811357684154414) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893165199) (lf 1144037459111051360) (lf 13893165199) (lf 13893165199)) (node (lf 2089191) (lf 8117315074638915878938) (lf 2089191) (lf 2089191))) (node (node (lf 10805780631) (lf 112159112200268) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 9372062981116543303732) (lf 101716973625493) (lf 101716973625493)) (node (lf 52233044189211) (lf 7010555458514021908492) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178765) (lf 891800693458386976) (lf 3178765) (lf 3178765))) (node (node (lf 34636696870935) (lf 1144027563506122780) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570745373) (lf 123158993305676) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510338137) (lf 8560009904213916385294) (lf 6510338137) (lf 6510338137)) (node (lf 3473719) (lf 8117540278809540624454) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646725) (lf 3449251) (lf 1646725) (lf 1646725)) (node (lf 7046766631) (lf 981871587702292510) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 1144027563506171982) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 8117261029244364079126) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 918829990421299246) (lf 1204243) (lf 1204243)) (node (lf 105015240155307) (lf 138550143057966) (lf 105015240155307) (lf 105015240155307)) (node (lf 123158994157712) (lf 972881979761164350) (lf 123158994157712) (lf 123158994157712)) (node (lf 136904768684216) (lf 8117450182627737239578) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 102815008776339) (lf 981902375571374166) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 138550679928886) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332555816989) (lf 8560136003903971360780) (lf 53332555816989) (lf 53332555816989)) (node (lf 3211543) (lf 7969849215037097885734) (lf 3211543) (lf 3211543))) (node (node (lf 105014166282391) (lf 1117018059967332380) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705583) (lf 14362001492) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 6936651393026784149524) (lf 57731139018789) (lf 57731139018789)) (lf 3309887)))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1138821) (lf 1138821)) (node (lf 1008894837821472912) (lf 9297969747952281223198) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1597507) (lf 136354072559706) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 8117288049742616723476) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 95666437472284) (lf 1155085) (lf 1155085)) (node (lf 3959808043) (lf 9371783753541599313964) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 1135026961187029076) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 8117360108436166410262) (lf 16040911023) (lf 16040911023))) (node (node (lf 98966248267908) (lf 13690830853) (lf 98966248267908) (lf 98966248267908)) (node (lf 11215841098488869093392) (lf 112162266251316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 5903633720499123699724) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114710206) (lf 8560036935707285307424) (lf 17114710206) (lf 17114710206))) (node (node (lf 51129237069837) (lf 11677319196) (lf 51129237069837) (lf 51129237069837)) (node (lf 9150418326558640242840) (lf 126456320278586) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 138553499295962) (lf 666610816484802574) (lf 138553499295962) (lf 138553499295962)) (node (lf 3260709) (lf 8117423177522647384120) (lf 3260709) (lf 3260709)))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 88255274414891845003001860) (lf 125354929586206) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 138553901154406) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1117020815994978472) (lf 7969822183543728963604) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 81604190059559036492267526) (lf 136348368306204) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 90673421238059478307651620) (lf 9371873825534146887724) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906611405) (lf 9371954913417183887446) (lf 15906611405) (lf 15906611405)) (node (lf 8121131093) (lf 6051252716781923729434) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253401) (lf 917509) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 963869282075836468) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 6936696424625011425292) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293443) (lf 8117414157129253093408) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 15435874332) (lf 1302559) (lf 1302559)) (node (lf 103366643761306) (lf 9371909862027747311674) (lf 103366643761306) (lf 103366643761306)) (node (lf 69825364451407) (lf 7231817309306648477710) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211569) (lf 8117450202418946539582) (lf 3211569) (lf 3211569)))) (node (node (node (lf 335889) (lf 3391851) (lf 335889) (lf 335889)) (node (lf 96218610196643) (lf 963857187447930910) (lf 96218610196643) (lf 96218610196643)) (node (lf 8486466157489772093574) (lf 963882477960216652) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958091) (lf 8560172037099036901396) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 11543814188) (lf 3288473613) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 837765195719196718) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071970524325265550) (lf 1144052852273938544) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1892535) (lf 8117360110635189665818) (lf 1892535) (lf 1892535))) (node (node (lf 12416393365) (lf 1117004866700378188) (lf 12416393365) (lf 12416393365)) (node (lf 103366442524820) (lf 8264979114614571089974) (lf 103366442524820) (lf 103366442524820)) (node (lf 104576584825608357357895706) (lf 792710506539778060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 990879885260718112) (lf 3293453) (lf 3293453))) (node (node (lf 52231030431771) (lf 7516880924) (lf 52231030431771) (lf 52231030431771)) (node (lf 139100906021045) (lf 136353133035596) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321697) (lf 792711606051405838) (lf 6510321697) (lf 6510321697)) (node (lf 3277113) (lf 1044956066809102428) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384601) (lf 3375485) (lf 1384601) (lf 1384601)) (node (lf 3825606697) (lf 1008893185466564638) (lf 3825606697) (lf 3825606697)) (node (lf 1777865) (lf 9298122896727891165262) (lf 1777865) (lf 1777865)) (node (lf 15906676941) (lf 6789122477532624715798) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 1116988374025961518) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155279) (lf 963865983540953134) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933972369429) (lf 6124958620587021942796) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007675) (lf 972862188216320026) (lf 1007675) (lf 1007675))) (node (node (lf 120409073901723) (lf 1135024762902249558) (lf 120409073901723) (lf 120409073901723)) (node (lf 855785096552431766) (lf 9150512902146787754038) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 68725718605901) (lf 8560145011103226118156) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326231) (lf 828759094768107568) (lf 3326231) (lf 3326231))) (node (node (lf 105014032031887) (lf 136347495825436) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216672799) (lf 15435874388) (lf 69823216672799) (lf 69823216672799)) (node (lf 130307766132901) (lf 5903651739295679725588) (lf 130307766132901) (lf 130307766132901)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 123156108083344) (lf 8264961087021922041886) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624729795) (lf 126458870415456) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 8117306064141126238228) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 80999653353768227677749252) (lf 98965106622492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 117659287601196) (lf 11611234467) (lf 11611234467)) (node (lf 51132458639373) (lf 1144037459110920276) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210993) (lf 8117414151631694954518) (lf 7584210993) (lf 7584210993))) (node (node (lf 84023517438318590189256710) (lf 1089620) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 119858847760436) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564384967) (lf 675616916227932172) (lf 14564384967) (lf 14564384967)) (node (lf 8523817073) (lf 7969786161343779700768) (lf 8523817073) (lf 8523817073))) (node (node (lf 51129505521685) (lf 12214255644) (lf 51129505521685) (lf 51129505521685)) (node (lf 94905178124558541550665770) (lf 139650460008506) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034767) (lf 6789077437138304417806) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 8117450199120411656248) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1613957) (lf 3440993) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 138549069316126) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649892996) (lf 17046683760) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 892971) (lf 7010609506107596963860) (lf 892971) (lf 892971))) (node (node (lf 113810124972175) (lf 10604306462) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915728511147) (lf 9371954890327439704108) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 1144031961552912470) (lf 1695823) (lf 1695823)) (node (lf 8389566517) (lf 7010483408616565243930) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893719) (lf 16644087928) (lf 5972893719) (lf 5972893719)) (node (lf 31339638464533) (lf 963869283820683316) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930329) (lf 720652912501719052) (lf 136904298930329) (lf 136904298930329)) (node (lf 3514795) (lf 7305766425083811184672) (lf 3514795) (lf 3514795))) (node (node (lf 52229017165851) (lf 17046683676) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064504349) (lf 9371972912422530613306) (lf 33539064504349) (lf 33539064504349)) (node (lf 52232641437727) (lf 6493974567954688507918) (lf 52232641437727) (lf 52232641437727)) (node (lf 3375413) (lf 972881979425620030) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869320014184452) (lf 3408241) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8486285992611741450374) (lf 1144001175227105310) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 9298140910026889052236) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 8560262109091584475156) (lf 1941613) (lf 1941613))) (node (node (lf 11879456911) (lf 963864887183458348) (lf 11879456911) (lf 11879456911)) (node (lf 1433647) (lf 11677630510) (lf 1433647) (lf 1433647)) (node (lf 15101190345) (lf 792714904921833492) (lf 15101190345) (lf 15101190345)) (node (lf 8121032761) (lf 828747000140202010) (lf 8121032761) (lf 8121032761))) (node (node (lf 14564139161) (lf 119855693643860) (lf 14564139161) (lf 14564139161)) (node (lf 34638441930791) (lf 113261912113206) (lf 34638441930791) (lf 34638441930791)) (node (lf 14765744330) (lf 7969822179145682452492) (lf 14765744330) (lf 14765744330)) (node (lf 3260687) (lf 8117360116132747804708) (lf 3260687) (lf 3260687))) (node (node (lf 52231030431759) (lf 117655261069340) (lf 52231030431759) (lf 52231030431759)) (node (lf 138551150198964) (lf 117661569302606) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709890961569) (lf 7969849201842958352398) (lf 123709890961569) (lf 123709890961569)) (lf 3391803))) (node (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 11879653543) (lf 1035914783230836766) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 9298140911126400680014) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 7305631311597431685142) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 918833288956182580) (lf 1220629) (lf 1220629)) (node (lf 105015105872015) (lf 1035923579323858990) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132995510293) (lf 8117206980551277395980) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127525053) (lf 6125057710773940551712) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 981871590588432522) (lf 1117012563281772634) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11511025036863824265240) (lf 9371909859828724056118) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555767837) (lf 8117540246923703418892) (lf 53332555767837) (lf 53332555767837)) (node (lf 3490077) (lf 7969849220534656024624) (lf 3490077) (lf 3490077))) (node (node (lf 855771900802187406) (lf 1144050653250650140) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 105015911309471) (lf 17046683732) (lf 105015911309471) (lf 105015911309471)) (node (lf 129757943210148) (lf 6936669407425293664276) (lf 129757943210148) (lf 129757943210148)) (lf 3440973))))) (node (node (node (node (node (lf 155659) (lf 3440975) (lf 155659) (lf 155659)) (node (lf 18144022470673) (lf 774706004842872862) (lf 18144022470673) (lf 18144022470673)) (node (lf 105015642808479) (lf 136353804124246) (lf 105015642808479) (lf 105015642808479)) (node (lf 57731273252903) (lf 693635712783958036) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 15637749925) (lf 9372080983420424912926) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 1144027563506401358) (lf 13893214411) (lf 13893214411)) (node (lf 8523735143) (lf 8117306065240637866006) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980732527781374738436) (lf 1026919680013271092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651726) (lf 7896026217641687826484) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726246480931749908) (lf 6789068428839538032652) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104060407996) (lf 738678306127511584) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 18143888236557) (lf 1135043454599921784) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107974313) (lf 112162668904506) (lf 101717107974313) (lf 101717107974313)) (node (lf 68725718556701) (lf 5534689832924518449166) (lf 68725718556701) (lf 68725718556701)) (node (lf 3522847) (lf 8560172052492199690288) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 9371783745845017919518) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 126459138850916) (lf 55530505150531) (lf 55530505150531)) (node (lf 66528037642313) (lf 7010555462912068419604) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 774698310208405636) (lf 1105948) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550758563) (lf 11543642156) (lf 12550758563) (lf 12550758563)) (node (lf 12249124504285601103884) (lf 1144050653250650196) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 958515) (lf 8117450180428713984022) (lf 958515) (lf 958515))) (node (node (lf 118208171532435) (lf 14630821978) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318457409680) (lf 136351522422836) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287348821) (lf 7010456379322219577356) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389533793) (lf 7010591498306157215776) (lf 8389533793) (lf 8389533793))) (node (node (lf 51129237020685) (lf 13690830876) (lf 51129237020685) (lf 51129237020685)) (node (lf 105016045559979) (lf 927843785336537146) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690001951) (lf 7969669057857863204878) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440941) (lf 1044936275599802424) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1171591) (lf 3457381) (lf 1171591) (lf 1171591)) (node (lf 8412526040113757855876) (lf 927828390294700062) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821735768159698950) (lf 9371873843126332932172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811083) (lf 7231979442191768993812) (lf 811083) (lf 811083))) (node (node (lf 7600842271574581174406) (lf 86870344990750) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103915728511117) (lf 9371756733043346669614) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 9150612001129799385178) (lf 13893198023) (lf 13893198023)) (node (lf 2040039) (lf 8560009910810986151962) (lf 2040039) (lf 2040039))) (node (node (lf 5972959257) (lf 17046741118) (lf 5972959257) (lf 5972959257)) (node (lf 93091568025198314593222676) (lf 9371954894725486215220) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9150593986187843141784) (lf 8117315066942334484492) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3260681) (lf 8117450185926272122912) (lf 3260681) (lf 3260681))) (node (node (lf 52229017165839) (lf 1144026463994478620) (lf 52229017165839) (lf 52229017165839)) (node (lf 33538661785629) (lf 13690896460) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 7969714093854136991758) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 990899676470018116) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1187973) (lf 3473779) (lf 1187973) (lf 1187973)) (node (lf 2751782949) (lf 9298122870339612098590) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 1035941170838667342) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 7010456384819777716246) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879587985) (lf 1135001673023848492) (lf 11879587985) (lf 11879587985)) (node (lf 91277957943850287122169894) (lf 126455514972206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 113263389507728) (lf 846777891659677752) (lf 113263389507728) (lf 113263389507728)) (node (lf 16712016057) (lf 8560136011600552755226) (lf 16712016057) (lf 16712016057))) (node (node (lf 50029725442067) (lf 139646433132551) (lf 50029725442067) (lf 50029725442067)) (node (lf 11437260579666835947542) (lf 126456051843126) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1810525) (lf 7969840193544191967244) (lf 1810525) (lf 1810525)) (node (lf 3293461) (lf 990882084283973668) (lf 3293461) (lf 3293461))) (node (node (lf 88521357615247) (lf 1144034160575987740) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576148511) (lf 136353267253326) (lf 34638576148511) (lf 34638576148511)) (node (lf 843875) (lf 1044913185855619086) (lf 843875) (lf 843875)) (lf 3195197)))) (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 123705863954585) (lf 98966650126366) (lf 123705863954585) (lf 123705863954585)) (node (lf 1144019321196298414) (lf 125358956118106) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15638257863) (lf 6936696429023057936404) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 7896026213243641315372) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 1144031961552699476) (lf 13893198019) (lf 13893198019)) (node (lf 8523735087) (lf 8560036930209727168534) (lf 8523735087) (lf 8523735087))) (node (node (lf 83572884127876) (lf 12482723845) (lf 83572884127876) (lf 83572884127876)) (node (lf 62125695688749) (lf 102266661453876) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775720983) (lf 8117234002149041668108) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523604031) (lf 7969741125347505913888) (lf 8523604031) (lf 8523604031))) (node (node (lf 33537051025429) (lf 1134993975837704220) (lf 33537051025429) (lf 33537051025429)) (node (lf 833265998702641304) (lf 119859250413626) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 139103053766861) (lf 6936642382528994508814) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178789) (lf 8560280138883256778800) (lf 3178789) (lf 3178789)))) (node (node (node (lf 106501) (lf 3473755) (lf 106501) (lf 106501)) (node (lf 55528894341157) (lf 117658348077086) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 139653278580836) (lf 55531042086981) (lf 55531042086981)) (node (lf 1117020816129425576) (lf 6936804515414115024916) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 918828891648401540) (lf 123154228576284) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738501) (lf 9371927891819419615318) (lf 14832738501) (lf 14832738501)) (node (lf 679987) (lf 990874387702579222) (lf 679987) (lf 679987))) (node (node (lf 7896026202252887867526) (lf 15301640197) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959857203) (lf 9371864822732938641460) (lf 3959857203) (lf 3959857203)) (node (lf 103971162662587912732344344) (lf 8559982881516640485388) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162371) (lf 7010609512704666730528) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 14630469660) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 104466222637226) (lf 1116994970223018042) (lf 104466222637226) (lf 104466222637226)) (node (lf 52232909938767) (lf 5903651735997144842254) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408175) (lf 8117540273311982485564) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598023) (lf 3457383) (lf 598023) (lf 598023)) (node (lf 88859811084653856798556166) (lf 9150512888952648220702) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 1135019264605585484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 7969876226739257507860) (lf 1958125) (lf 1958125))) (node (node (lf 2214731791) (lf 1144001175831429150) (lf 2214731791) (lf 2214731791)) (node (lf 130303739076749) (lf 9297978763947629002798) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714383) (lf 1144039658134306916) (lf 16040714383) (lf 16040714383)) (node (lf 2089175) (lf 6789194537325686030362) (lf 2089175) (lf 2089175))) (node (node (lf 12416393367) (lf 963882479369502796) (lf 12416393367) (lf 12416393367)) (node (lf 103915996881045) (lf 102266795671606) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909840411) (lf 7231916387398939181068) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 8117540257918819696672) (lf 3195149) (lf 3195149))) (node (node (lf 52228882915351) (lf 117653516222492) (lf 52228882915351) (lf 52228882915351)) (node (lf 11658617006051033448476) (lf 125358016593996) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 53332690018337) (lf 7010510423617259749390) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178809) (lf 990900775981645894) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1253521) (lf 3473785) (lf 1253521) (lf 1253521)) (node (lf 3288670245) (lf 9150566932148176764958) (lf 3288670245) (lf 3288670245)) (node (lf 1646789) (lf 8043744299713359953998) (lf 1646789) (lf 1646789)) (node (lf 8389500973) (lf 693636812295585814) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 95666437783598) (lf 1543675923) (lf 1543675923)) (node (lf 97318524510351) (lf 139649654702126) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 104460249186366) (lf 5839167571) (lf 5839167571)) (node (lf 1024123) (lf 8117459189826991996954) (lf 1024123) (lf 1024123))) (node (node (lf 120407194820755) (lf 1008923973335646294) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819308727) (lf 139650191573046) (lf 12819308727) (lf 12819308727)) (node (lf 51133398294605) (lf 7231979437793722482700) (lf 51133398294605) (lf 51133398294605)) (node (lf 3227927) (lf 8117423167627042734118) (lf 3227927) (lf 3227927))) (node (node (lf 105014166282383) (lf 126451354222620) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216705567) (lf 14630469716) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280644) (lf 7969669061156398088212) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 123156108132504) (lf 9371756724247253647390) (lf 123156108132504) (lf 123156108132504)) (node (lf 4765294659) (lf 138553095848026) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 720657310548230164) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 24740957921293) (lf 95666571690012) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959775267) (lf 112161729380396) (lf 3959775267) (lf 3959775267)) (node (lf 14698504331) (lf 1144034160575987796) (lf 14698504331) (lf 14698504331)) (node (lf 17114718415) (lf 792716004097916950) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237015) (lf 13691297868) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 113261777895476) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12617996333166656897094) (lf 6936651388628737638412) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 8523849849) (lf 6789194540624220913696) (lf 8523849849) (lf 8523849849))) (node (node (lf 51131384569883) (lf 12080021532) (lf 51131384569883) (lf 51131384569883)) (node (lf 1116994424628641944) (lf 12483166266) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 138553297944780) (lf 5682272792713718054926) (lf 138553297944780) (lf 138553297944780)) (node (lf 3309861) (lf 855785090578890808) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3342687) (lf 1155205) (lf 1155205)) (node (lf 88255274414894044227608580) (lf 126454441230366) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412634141899923931268) (lf 139653412798566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 8117396136133673811988) (lf 909421) (lf 909421))) (node (node (lf 81605370651179753903570950) (lf 136348502523932) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 90673421238059478307651596) (lf 1144008871808499756) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832738445) (lf 1026938370301657174) (lf 14832738445) (lf 14832738445)) (node (lf 8121131061) (lf 6493974574551758274586) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677910037) (lf 1089648) (lf 1677910037) (lf 1677910037)) (node (lf 29140480991253) (lf 1116991671688134708) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622509721) (lf 7010483400919983849484) (lf 123709622509721) (lf 123709622509721)) (node (lf 3416479) (lf 846764697184600096) (lf 3416479) (lf 3416479))) (node (node (lf 18144022454295) (lf 917532) (lf 18144022454295) (lf 18144022454295)) (node (lf 104466155389082) (lf 981886980865081402) (lf 104466155389082) (lf 104466155389082)) (node (lf 52232909873183) (lf 8117261024846317568014) (lf 52232909873183) (lf 52232909873183)) (node (lf 3244337) (lf 8117459209618201296958) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598033) (lf 3457387) (lf 598033) (lf 598033)) (node (lf 100617059377319) (lf 1008893184392724510) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 9371909871923351961676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958059) (lf 8117459186528457113620) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 11543830572) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488486540) (lf 9150422825756193669166) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893214409) (lf 666609717308719116) (lf 13893214409) (lf 13893214409)) (node (lf 1761463) (lf 6936804518712649908250) (lf 1761463) (lf 1761463))) (node (node (lf 14563877013) (lf 1144026464598868044) (lf 14563877013) (lf 14563877013)) (node (lf 101167217803412) (lf 837769593765707830) (lf 101167217803412) (lf 101167217803412)) (node (lf 104576584816600607743361050) (lf 8560081960708442816524) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 8560280130087163756576) (lf 3162383) (lf 3162383))) (node (node (lf 34636696838159) (lf 138546787287068) (lf 34636696838159) (lf 34636696838159)) (node (lf 139100906021037) (lf 138552156323916) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510288929) (lf 828740403070435342) (lf 6510288929) (lf 6510288929)) (lf 3309881))) (node (node (node (lf 1646745) (lf 3391869) (lf 1646745) (lf 1646745)) (node (lf 7046832169) (lf 9371954882630858309662) (lf 7046832169) (lf 7046832169)) (node (lf 1908937) (lf 9371909873022863589454) (lf 1908937) (lf 1908937)) (node (lf 15906676909) (lf 6936696430122569564182) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 837768490630152197) (lf 10403094675) (lf 10403094675)) (node (lf 131404458762415) (lf 963865985285799982) (lf 131404458762415) (lf 131404458762415)) (node (lf 51133264076869) (lf 6493893502061884063756) (lf 51133264076869) (lf 51133264076869)) (node (lf 2072701) (lf 990876586725834778) (lf 2072701) (lf 2072701))) (node (node (lf 120409073868947) (lf 1144031962157006934) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 9371873831031705026614) (lf 1515577) (lf 1515577)) (node (lf 51133398229021) (lf 8117450174931155845132) (lf 51133398229021) (lf 51133398229021)) (node (lf 3375389) (lf 846773493277622320) (lf 3375389) (lf 3375389))) (node (node (lf 105014031999119) (lf 138546787516444) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216607263) (lf 917588) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108474179749) (lf 6051225691885624573972) (lf 128108474179749) (lf 128108474179749)) (lf 3260743)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 102265185058846) (lf 1335331) (lf 1335331)) (node (lf 111063963566275) (lf 15033303136) (lf 111063963566275) (lf 111063963566275)) (node (lf 62129454243913) (lf 7010510426915794632724) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000833945388945089052676) (lf 102258473926661) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550774955) (lf 119858310889516) (lf 12550774955) (lf 12550774955)) (node (lf 12249124504285601153092) (lf 125351842578516) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584161841) (lf 846759199626461206) (lf 7584161841) (lf 7584161841))) (node (node (lf 84023517546404981246148614) (lf 1106004) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97318524526737) (lf 123157382692916) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311441649815) (lf 5903651734897633214476) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523817057) (lf 8117360113933724549152) (lf 8523817057) (lf 8523817057))) (node (node (lf 33537319477261) (lf 100061195714588) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178124558541550665754) (lf 918836586081779770) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701915) (lf 6936651389728249266190) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 8560172056890246201400) (lf 3260711) (lf 3260711)))) (node (node (node (lf 122887) (lf 3514795) (lf 122887) (lf 122887)) (node (lf 6641602578041397330052) (lf 139648580960286) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 138555109113976) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 7231970434992514236436) (lf 909411) (lf 909411))) (node (node (lf 113811198828687) (lf 927828393717252126) (lf 113811198828687) (lf 113811198828687)) (node (lf 95119232770189) (lf 1035922479812231212) (lf 95119232770189) (lf 95119232770189)) (node (lf 43435743043599) (lf 9372081014206750490710) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852564565) (lf 7231844337501482516506) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214797333) (lf 16912449541) (lf 2214797333) (lf 2214797333)) (node (lf 33538661720085) (lf 9150548929844295155764) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867454570696) (lf 8560009903114404757516) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3383707) (lf 7969849211738563002400) (lf 3383707) (lf 3383707))) (node (node (lf 18144022421519) (lf 112155823800348) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860085) (lf 1144016568390123578) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 6789122473134578204686) (lf 69825364418591) (lf 69825364418591)) (node (lf 3424565) (lf 990896377935134782) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 8486322021408760414342) (lf 8043744273325080887326) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028807) (lf 9371954907919625748556) (lf 7047028807) (lf 7047028807)) (node (lf 7584194661) (lf 990873288190951444) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187983) (lf 981879285692973100) (lf 1187983) (lf 1187983)) (node (lf 34637904994343) (lf 117659421818926) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101190289) (lf 846758100450377748) (lf 15101190289) (lf 15101190289)) (node (lf 8120901689) (lf 7010609509406131847194) (lf 8120901689) (lf 8120901689))) (node (node (lf 7969822190145161576596) (lf 123154228576340) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638441930775) (lf 12214501430) (lf 34638441930775) (lf 34638441930775)) (node (lf 14765744282) (lf 8117396131735627300876) (lf 14765744282) (lf 14765744282)) (node (lf 3178773) (lf 8117423166527531106340) (lf 3178773) (lf 3178773))) (node (node (lf 86441664369572614550798358) (lf 1135024762163740700) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 138551150198956) (lf 119860592590926) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101304993) (lf 8117423154432903200782) (lf 15101304993) (lf 15101304993)) (lf 3440955))) (node (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 12416524455) (lf 9150620975343705309214) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 9371927887421373104206) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 7969714098252183502870) (lf 7584211047) (lf 7584211047))) (node (node (lf 29139004465171) (lf 98964972666932) (lf 29139004465171) (lf 29139004465171)) (node (lf 131404458745999) (lf 1144009971320356910) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135043605) (lf 639588119208902668) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980476124) (lf 6493992592248802672672) (lf 16980476124) (lf 16980476124))) (node (node (lf 981886983952621714) (lf 1117012563415990362) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11511308765289750364184) (lf 9371954895824997842998) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 53332555702301) (lf 972854491634925580) (lf 53332555702301) (lf 53332555702301)) (node (lf 3522845) (lf 8117423173124600873008) (lf 3522845) (lf 3522845))) (node (node (lf 855771900802154638) (lf 1144052852273938460) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 140200551866551) (lf 119861129461846) (lf 140200551866551) (lf 140200551866551)) (node (lf 1062977070777794724) (lf 7010456383720266088468) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p30050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30a63ac5bf18e94406335822f056943fe0268522a1fb3f547b385ed1f8d434e7a385ed1e0943060128493218131766b88e4903323d02627c15b0439275e29d90d2938b275c4e28c4f0ae6317287dc185033234aa87ccc350886302287bd0f7033a068468850f79cbe06646c14e7b9a6e38440d38f409b8b371473d81cb1d7d32562c2842f1dd927967618e81039637224ebc9d70b0a15dc64a49d793ae15bc4f24eed9ca23bb40c68d76a1eb28f4611820913751f6e2f3868b0496182a39fc73f0fb51ea642f87a89fb712047ed50f3807200ec1ac50f19d6e382c0c68d309fc70a547f150ef857a196a723c4f30b62154a404c85f101135d67268d7503323d126b7c039006e00f47238f3b033235ba876d0eb1a6a063475d50eb830a066469250e98dea0a541f2839c908f0d04423885f0f81439e422886d0f4d43963d887e0a00f401c35850e3807200ec870c38906ad2136426886d100d437e42f8846a1bb0fd45a750db8d0e18223a2c86b0e8a017286cca0b07da287a86bc84510da21ea411c14710454356410876b90e21daa869c53d00f543462218bd0a19f213c41748238a62208c435878d041542c60ac90b090c721e443186b08ec321cc3b050cd8f1a0832865c047009a1352641c0ef023931c6638859b0b3a167c63b4c7198e2320c2d78cb498e316c42da8c7098f331e42dd8ca8a19332bc2d18c7ea18f16942d48c6ea18b309460685b11801430e0a8812aa0830c641c187d30f6d1d3e820874ea183114c26a50bfa16e310a85ec32f06662c2a3e5c86d0f9542ee360886590da219435850b990d6208a3abc8710ead429e85c90a7195942e62d885bb18f942de5cd83e916d942d642787e0970b0f945c250b390e61d3a858c0e700f542be1f483ed159d42b6074807aa1571d3c439876ca153202c282474380ba08cc3c8874290633f943e4479390d61e4a0c0c5b109e6154c418883f0fc622341d086450e2105fe0c0802102fd429e2da8c74a14b09bc11850a38de60ccc0b58fed0aa642863f287f1106520664368818900b193440284c2a02b1bd40b485772029427e3f887e4909f217c427505b8dea0fa482d509d9ff621d284dc4f30b36154284cc0eb09da425e03c832aa0c3179c830509582320da2849c4430c1141be2bf867120dd4246239807a90ab21541da47478e8e017242ac6590ac51f4e43587d2900b215443c88048faf20d43eb508f89e61462846c4030e291cfe39f87a290af215c32648778b1a1c0a39bc73710ed422e151865aa1130a8c20183b6a10f0a8c20183ae905322144144543855205e41da453f81f204ca193c53f00ee150a191c32700e20c8a842c4050e29420e0ba856484ab095418550818926123c016460d8bce183283fc28104f617f2429c73f10a6193283ec64d05ce215443c87ae8f57200441f87aa8e7b1cf4418507b90f220aa83cc09302ee1254016448d891a122401644e989d220aa83bc02902f941d61eb867b05a5419683288888fff217c3ff50738b223fc2838c66520df11f4836c09b09453c5633e8f14a0d713c42b78550a0d319cc2fe5067817e0a8c20083068fbb0a8c183473b8cee3c5225fc5e70fba1f8439b873b0f5e212c42b82eb0c1a12fc326506590da2132831c291061e0b9a830c4430c19413e388904f05cd417e326882f10be215a82ec3fd075d3fde7fb8710a0b70ccc1ce5059852a0ccc1d250578aa241562519053905222143fd50519052221443a47b190be1ec2827c7b110be222a826c25b0d2a097a825c0f502214126025825b0d2a4072823c38300ba1f543a3c85b0e8d411620c8450a08700ec13d822304854106439878aa07f04ac36b812ca07b00e40aa807aa05b1844236902ca077088c12050399e7a117c7a250378cea18c278ac29f0cb53c26243865a9dfb09a41378efc84db09b478a82671e1109b613682731df940b6025902ca06b012c13f807a821b03dc086503384ea0df2818c0f702aa0432817c07300e2017c816c25f0056114a815c159042540a6026846d00f5409e16680a6a04b0d241c7502381ee0d340865021814e02a433e82d2a03f0ea40bd40a7806e029a354c6ad0d521934305885510f2212a3c8c8730f21407613d804b0446097a80dc2f1009609f413047f590e21fd280cc4e100f5405e37787db0fc61cfc39e88751062154c2aa86a50c761bea809c6f508fe05a4809873f0fb620a480ac3a30d5e155a809c7fb0945404611783c70e71403e3398700a01b1bc41fa8710a01711dc03d5009a0121bec43a873f0fb621841ce86490d61402631c863d0d620e74803c86510da1f7a802c0f502251ce62c2842f0d7e026c2f285f3108a1ce43d387fd0572192c252500380de1502800c4ef0a4e145a7ffc69b09a93ff60b7817300593fee44287da89d31cdc44344e589ca01cc2744ff9817e0c1a15cc67105713fde7f383a09feb19e42c94ff38916158a7f8c6790e093fbe37883ef02c60f0414983a09fdb05ac1d24feb8232077a7f4c4910ab93f9e4438fe590f21f7215cc09b05713f8e197839c9fc311cc3194fdf892215921c9c64d110e21e442a4391872601d41c84fdd86660e8a7edc6f309e215c42a84fd98de605ac1d04883910a220a2bdc09b035d08662bd8500842f085c03782189faf168c23e8443098518be0378075065518b631680790c5d) (ReplayFast.packedGroup 6 0x14628c9c3332325469e2948500a34b19b489051a38232110c28d412b829604aa8d0c8330e7a427c4468e470c8a40328cfc23d0bf90f261e486faa33b179c432519b87ce2efa812c6912049466615483b2a32f120423f8c44a32b1d2443a5193865a2c428c8c649227d463e27984f11915463608c908ea3170ccc1cf518982a204c28c3c7871065461632983aea307195c1d75181875a196a8bfc159072d3f3e2888fcea2fb01bc276517b82c60e7a8bcc3a902fd45de75681bf1bc545d60a6812a8a2f13bc28b5173847a19dc301517180de15228b7c32f074545b614983a0a2d71a6c32d5169875210428b3c3b50546104a8b2c29f075d458e11c82d2a163122c85851618aee15528afc6c310c9457686f85eea2b71cf42a9515982060f2c28386fb102621fa8abc419089d4556217850122a7127c8a8c7ff102143ae0b190eaa29f207435842a58b22446205dc2a501760c1a8a6d0a1105540fe07c903ea2970f2c37d514988621fcc02e45178a52145a8a3c6730dfd451639b8816a2871bc41f7832f0e22218c443514185460c2a89fc73d0d6144f633985faa13710bc84d513b8116030289cc28d0c6544de18383090542097a89ac5172267206441651318f761d02897c2a3075d44b61f787e510551b8e30c86e2a257022c06451298c32416633490589f4f1b7c36d8fa6a13715bc84d885aa24f08f41a95125910e448e83d885aa243414437d511f8cde1bea10cc42f0a4e13bc35f8218a23b047c88dc76b0e65446633c86fea22f022c06151158b1a444e2ae86510dfd44464458889109e206443885170c2a149437648698ad611fc434510f8d321c522bdc2090af544362f7910b8a02204c42451098cf2163c37f50eb852a43aa87dc4910b1a1572875c3c50df642741d040c781be031a86dc6790e014306279857508fe1542858c58b0ab9429627890a38902154284dc50120d7203c416506381f204aa82cc42f0bdd415e33386faa09f0a2c3194807900e206428b504781ba031a812c2911089408e20c8452a0430514823485b88fe216a25fc691097d404e2bb9012a03f1bc482750158de6415a804c6ef2011023e023808e9fdb006c8604fe388fe40527eec3e72145060637a81809faf00dc81047398ce21ce2723c6f51fd9320e3448fd69123067487d4885833643aa43cc6f51fc521ce0208c8290e3179c86d486d851242c2435c6f11c8d21a6379909a90cf00cc85248618d0a418a12ac2a104a9217e1f2905890b71bcc835485982aa408a42bc2852049210e042901e87431bd41d045ef8bca17ba082c031020918262f38608846700cc1194235806608d2118c033046110c601a8430814300bc050409d805e027204fc02f013d028e01780a2823f010408f411d80820472091c0410245048602081208237010408d41098062042205ac03f016902e601f80b8816f00fc05b424f8086093a128c04304a10936021824c821700c40854237806608da129c04304a5041e0188106907f1bd47ee4445808a1112223c045088d182e2f3860a8f4b21e43d2480d90f220323fbc87910851d2644287488f8f22143e34781910a1e02009c85b00251e7e42d879e8f2b216c3ca475390b61d4a3dcc85b0f711d7642d875c8fe3216c3fb473190d61cc23cec86b0f391dbe435876e8ec721ac3b147c58fe21f123d6c7f10f591e1e3f887868eff1fc43bf481d907e2072409c83f1025200641f88008f0b20fc3c2477d907e1df2422c85f10ad1efe43687be901f21b4407483790da21123f7c7ef106d1fce3f787f2904f1fbc41348358fde22423fcc7ef0ff11fb641a87ec8fd320d43f447bb906a1eea3d0c8350f411e5e41a87968fcf21cc3f3472f90e21cba3ccc8710f311ac643486b08e97219c358474990c21ac2326c8590c9901763a5805c8e831d2402e47338e820172009c73300251cd639a80128e631cc40095107885e19a435f84a5012a0b6411585f29fef0fb434786f102d20a547fb47e58fca1fc44478710905716e41f7816b073e1abc37883a10c961914388888710f220ac2ac439d8dea0e721d2c6f507490e7e37a839e87471bd41d146fb8dde1bea388c6f10e21155637985548ab31bcc2ac45518de615422a9c6f30aa5155e37985568be317942f845f38bca17ca808c67120211076026841ca207011c88150c38092430a846c699211940fe024903ea09309ec824504d80964132825c039209541160269044a0eb0a7c83a50678d36419a29fc0490a7d40ee13d903aa06300e4818502d850240b2086c0390219096e025825a84bb012c12e425f8096097a131c04b04c5114e026845288af013422b4451809a1142227c04d089d1156026845484c3012c130424180760902056c037015902a601b80a8822700e4089410f8072043a062c0470189032602380c8a00b00e4802412d809204b2097c049025d04ce02481328263012409840c7808e031a060c0470181030e02380c2815700dc05540af806e02ba088c039022104ae024812a822b00e408a423f807608fa123c03b048d090e01d8242848b00ec1224437807a10da21ac03d086910ee01e843a887300f421c443d807a10f2882c04722091cbe39780129d1f0464747408f81820234047865a9d1f092c7474f6b98762bb41878aaa8c0f3eb43038f6aa20b037c2649102883b10742285103811e)) (q (ReplayFast.packedGroup 6 0x3cfc22e8f3d08ca3d1422386111e1a118479d85f71e0208842f4845900de10a427684af1e8212cc0a7814b1e4e384473d833d09f208d2223c09f1e7e118479d845d1e7a11947a2807508b2408c82286c9248510b604280a88853027c79f84611e76117479e841908b210d426c844f04a31b4c228423580b2016c11a810b01571e5c3b3409fa482055c708815100de11643af809f14ae13b204fc0ab02ae054473c9241013e01d422c84d90a7a48bc3198f3b08b6183c79e40ab885a1d7c0ab81511cf2490404f84bd0a723844077815d1e4e01bc03a805b08b23c0419e842904a213642ed853d1e8218cc36687f509fa3cec21a8025082a10640558f3d055a08dc3c7802b088d1fd66468c8f0e3a322a216c75f02ae054473c9241013e384422c85e90fea295c21e8f3b085a10ac5e34a579cf212cc25b8f3b1e82116c27e8f3d099a3d0c6e181ff0b96076452b47f580ea14f431a425182ae38440ae8f271e020cf40a88e792482027c03a805b08b210a429e82511e8618cc3cd85150f223cf411a861104423c32214c75f02ae054473c9241013e3844037807508b21fd464c843d1e762f3c2148bf29933116425984b70c623cec7a086cd09fa328464c8721193d1fd627684b30972180a128c15702a239e4920809f02ba3c9c03a805b08b214f47a186330a2a181479e86111e1a0d8411082508ebf055c0a88e792482027c25e85391c2203bc0ae8f2700de01d422c8d37246a3cf422d8f3b196610d421e922f005617a4780833d082a1d7c22385151e85111e3fa924724761814223475f9c22016422c875f020a39ec2ed84eca4770164028804f0ed61cbc08f822106b648ea923c05900b6002400582350f1e1fd43b58447023e18141ad83612477097c7864cb39c22027c69b92351e7a116c79d84d919660c9a91ac4bd099a3d0c6e1807f247532ce26c849b1a6e027c70880ef08b212c425786ff1e8239ec9238f3d246a18c43668f430a2a172c6588cb30e3232d291ac05900ae016c91a52478832408c3148438813f12f402b84591e8a40e423184cd1e763d0c6e1841903b210d424d84b3095e34dc73d807f016e027c3acd0b30eb14916708805900ae126c2598d371cf601fc08391f7013d490629c845924823cec231845b1e8a3cf43078454a48301bc22c84e7248200ac0a88e7902ae3844077815d1e4e01d402c84af096610cc73d92450ea21d8c0828335067a090c780524582ae14e425784b31cf634dc9208433093600ac012845922ae3cf40a88e791c2203bc0ae8f2700de01d402c8057013e028c03f82ad1b8609040618f01036a3d0c19e8515020a482c08e524188b214e48ab903902a239e40ab8e1101de0574793805900ae016c21a849b095e12cc69b8e7b087248d62f485f71e020cf408287650ea61e5404f8009046914e603785370a724902855c419086914e629c850b02a239e40ab8e1101de0574793807500b2015c24d92451e7648d425784b31a6e39ec9239039099a3d0c6e181d900fe21cc855809ea48f12f4285805900b6116492186330c6a3cf430285e90bee3c0419e81050ebe1d943fa8795088e004411a52358a6e01bc91a52458a6e14e4037807508b2118c22d8f451e7a13ac921c44d0c65490622c84ec817301fc05c523f80ae016c1588314a47b016402b81d910e61dc43ae80b700fa01fc69b84b7015148e625e8f4308b2176c25b84af1a6e3cec22d8f3d099a370c03f923900ea05440ae81571cf23c9c708923b089a14e431952399b863d0c22c92390a8148ee02c805703b203bc05b875b0ede046c1ad8361205a3c3291cc07f00b2015c285851f1cf2076405b875b0ede047443980ed021e384291bc5db09d601c430786330d92115291ac45909d548ce0888e10a463020c06c80c2a1230a1412047f9807a424202ec74700ba1dc43fc811f001e1112917c5f7087948b620780bf082148ae8038878a4530ccc804522782aa0d62912c0dd05ea023a911c36d0261488627984ef192d487e1b6814f072d48762e287ef0ee9456635e9158a047119c811521b8782265a90cd21907760ef44c9521995260f1c4d0521785ea0374190471b8e3630ea90ac1570229484e1e68aa68663026c0d9422d866208b41a252118a4e040c2778504a41f0384057520d829a04c2905c7610ed94826042817ca40f08ac15c520587ee480e3478710a4030f5438091ff8ca60ed28fec103068547ee1398746a3571aec8d551f9879a447e35d911ea38f19a48e351f78ea61d928fac06f065147ce1fd82a3076d129623f84a4a3e3040c2834af98d1e2be28f7c8290eed47b633d91eb87ae1c028f4c0f902590e261c48354a3cf195c1db51e587de2e5a8f1c67b0e01478638f8c38a3bf1c5c61c51dd8456108430151db8136040c0d8501f8d1e407a8ecc10313f1475e11786c10be1475632583a4a3a717944325185a30a1c028e8c63d0df5473e14d8306a39b0a6c32d51cb82ca47262788552a38f10bc2f951c5847a0d628e1c7370df547060ef85d7211d46fe0598be4a37b1c9461c51bb82ca26da8dcc209136d468619983e72341461e8c381dea36f1edc8dac7d30709460e8c18714a367191c2a843c98d7a19bc1e4480d901a205a8d8c687233a22248064afd8d1e2bf28d7c1690301452e35e914aa35b1a3480651ab8cda1bea8d4c1190a52) (ReplayFast.packedGroup 6 0x40e42318f3b083210d428e854109b2113a007c011001e3c0401d8095046a3cfc04f805900ae016c22c828701463cec2fb922f0a72007c015807b0486090419a82ad01be12bc2718dc31cf6152403f809d0db21bac3a891b51e4d028e11a8f3f013e116c79e8459009d004611a8f3f013e11640088f3b08c6116c7a2804f1e7901462ed8540809f1b9428e85448023003c78082351e7e027c22c80111e5e0d3c0888029087210d42fb90390a3a150426c91568023003c780809f00223c9c1a681148023013c75e808100ae064c158809d0eaa1eec3a887d3001e3c0404f805900b648fc18d82dd00220e141c1833506b6412c0888e79004e0d84786827b04b5004622c86d90021013e04f85c88023189c7a282870bee18d2007c09f0146384410f82af00b6004400780a31c2202ac1408f0d04420dc419a82310f2e042c0828f3b00ae014402780810142108c215873501da1d621b8c09f022909762668454843f043c07b8ebc8217041479d8011055e003c0518e1101560a047868221013e0144027805b0ea21d343c9886704660cd4212811101da03dc39780811d79041600882af001e028c70880ab05023c34110809f00ae016c22c810f022a00a407b8335086a3af4118849b01021e4c08240ab8072027c22c807b003a043a051c00f012a03f40518e7b01563cec11a8f3f08b2176c25784ec8157028c04a80fd1cf6004411a8f3f08b2116c79e80ab1b86133491b40ab801e0044051809501fa39ec0558f0d04420abc02b8051009e016c03f82e10ebe219c11980ff084a10ac39881058ea20282055c2351e7e027c22c804b050201ec00c8d6f08b63cf47a1861108a61144285851f097a133473c923d1b85028e008800f055e08d479f809f00b2015c22c80a300120034110810b013a3c343a8804b05021d8c3fc81051e760cf411b8f270dd61522051c011001e0abc11a8f3f013e1164051821f067a3c9c14686eb0a9208dc79d80ab0ff108de11a8f3f09fa176c7a0421f80b2015c02d82310f2e1d9c3aa8105000e0272055c05700b61164023801f1b8610e403f85e90c1d028e07e8011001e0abc04f84590156028c79e845b1e761fe40248047003e39e46e1843501de12bc922410b80b2015c004800d0a79028e0078011013e013415780ab0ff23cec22c807b002e006411a8f3f00b2015c02d80a30eca041c085800701de03c419a833d013a39e475e8f270ea2147c37583950f2604b42298371046607c43028f0d085610a46e140a380ae016c3a98795014610ac11940ab80b2016c140828d1e1a3c9c110833d021602ac1184011a0723d142318f3b083208ac22c8010801f08ac22c800f1e8a40e42318f3b0832004621c84350cea17f2007c00f1c22105479d80df1b8601fc22d8f3d00e20abc11a8f3f013e015c22c8011085602843a8874d0f261e6c00680ef10ce39e419e851f1e4e1bac2a24011882a3cec06f8dc300fe0abc02b8051009e016c10f823300221e3c3c980ed0e5e1d4421180a0843f003c70884151e76037c6e1845b1e7a01c415782351e7e016c22c821f04423c34308825d05ba1d7c11b833d1e4e1bac319475f80fe116c79e8095046a3cfc02b84590f1e1e4c3ab87510172027425e92371cf50046157805700b608cc3c987510142108c3ac400f882a3cec06f8dc300fe01c41578057002203b4006800f0ebe1e4c3a880a108561d623afc071082a3cec06f8dc30022003407682af013e219c19a8110802301fc22d8f3d055e015c02d875f013a1d443a687930f3608cc11b821f0022088419a8f0d0c22027c22c8111209600a473c84530a1648ea3cdc45b1e7a014402784590bd2109439782211e1a1844318475f80fe027c02b805b022a1d7c19a87730eda1e5c8598237085602823afc2351e7e027c02c8459021e03d407b8e791d7a06540e58f41023a176c2858540882b105403f879a8b9303dc0874415882a0abc11a8f3f013e016402b805b08b210e421e8029093602843a887d309c6152436c86eb1e4e0e1419a833d2465105603882af00ae016c2f48415093602843a887930466087c006801104423c3427182351e7e027c22c85c90ebe39e220ac4150f37037c6e1441588b208d479f809f082a39e437285210a891d7e29085408eb30abc04a82351e7e027c02c805700a2013c02d845904661e3c3c887930e5e1f443a8809d021e384473d80ff0bb6152436c86eb070a3c9a307c09d04661e5c3aa44158bd20abc02d860f04661e3c04f8051009e116421a8029082a043c39780ef1c21183e08b80b100e208d479f8459043e003400882211e1a10d420d85c90832176c26f8f3d1e823d0c0ff855d098207645258a470ade29022e4c2351e7e027c02c805b08b215042a4850b0db21bac314923b1e4e097c3e7835b070514f604e91f7020d14e62fb843889b712bc21a423588ba3cf402684611e7611947a2809f00ae116411a9045097a13346e18539093612cc26d8d370ff201fc140828705163c347808f1b05c20abc05c8759014114e622e8f3d08c23cec223c459215510a602b805b05c201fc12780a121661e6a11ac45d1e7a11943078f44813f116404f8f3f08ba118479e8f3b083210e404f8f3f08c23cec22c806f08ba3cf4214844709da12bc7a084eb099a11347a18dc30b9208d473c81ff03b2143c5304235813e))) (q (q (ReplayFast.packedGroup 6 0x872106c74f04190b6e07282daa5471784951527582ae49d408752a785164a96075832a8837106c21a52a381d2313a950c0df0189402e145900aa4c7024c048865a8bf303a427644b181ca498a21bc4b10bf210da856c14d215920c6199836910620e7294fc64b0c8a14f294ec47d093d4a6e8a5832d23294a662348450a52f4a5c5348a530b5e29ca94bd29718ee16dc65752978b7a16cc63f52958d32196a184c15304250c06184865706010ba634282e8a527179c33f8852a52319cc383528f875e1e16329870688c7118c3c3888f201907863c281e0a51b036c88b47858f0a22322b1c025005205ec2b1528b877a0e7a944c0e1250f0214053528583d21582941c747104a14c2940d269023549fe03a8071043949f615f865aa4f701d40388212a4f308841265277803202a293ac01d002e055c23a807aa4e711a4266844e85b712dc21642d185a2194c16d49c182b62702938c021014d49be07080a8a4db038405344198832119c21a526b851a01ea934c7d70ee5499e32884d4a3d307948f45265810603640545263896602a24c5c2872051233e2a681d3032a262a466c8cf119a01ea930c6970e29497e23a85e10a8d497607b9246a4b7005c00e807aa4b3005400d807aa4af218c425860ca4ab1b243638452a293011420b9148a4a713641935031869640c2044c0870112196a4aec27b12b949460f58424a49f07d489d4cb385920c8a4e8c15123d1271606c80a6938300dc070807a89931324267865a803f0f6400f49bf8d2e32cc38a44d3938a134c4df85870b0627024dfc4d313a2162462444d38af215c42ba89be89a31344269865a8577144408e40a1855e0282159c2b30c7a0aea3a0c741249b1f5c1be51fb806604f4020846523f5430e07c90c2a49709c41af837ca4930094062524782ae043a801c0732005491601180c0800b1fc43a380050889490e25a84e6a01703ac8055241806a11843a344db88de136a442c8851a02062468445f18be21fde3fb884aa47f2e441f48b64a47b04dc077811a984f1874613523b801a08c291cc0d90106030216cc03b006e0b62040c0d3010202722a4c1570a9148de0a580f5021d48d60b48b98a44f0e449138396a467020c062522f8ee204721ccc07100de0e628fbc14d03da084a8fac153022946e61cf81ad236b1df43f151a581ee044a8cfcc391856455e30b8c3293d3187431089e8a21b2c64590842f162943363ab80b4a1833fec3de50ab804202a2849c1390239420e3948b24a09715b45f749ef93de18644f55039a37228e281bc3a31fd7192c2ab4f45a0d6141279ec669085e44324fac59b113b13cc2a948979136227403d4895912a225c03d49f18cf61bfa4f6c9ed13ea185c4f84f3b82aa0452784d131062931e63848c7118f135be0818bf0996707d426a4ca180ee01d43184c9f9066427c1cf4c998902155252bc47701d613aa523c64f0ca60c1a520c6770bf510e620c843892cb09fc12f495d844608fa4acc2a7075d200630182870bf510c635984308feb372c74181d71e850806024804704011e5e3cb83b48fe7122c2c585608f370edc3cbc6590ac91e561ea87008f1f43042ba91a48ed3179c849405584e601523b3c1191d051d960a781308ec71d14866475f8cee0b5a3acd08302ea19641db43b3810a0eca3a9c1751fbd1d4606a8315013a42cc3da474d8ffe127a3a1c8530f451cd686f882e8dd717bc30fc49f0c232004424460f865a1d2229ec809098514e611586028a3f0a4c1ce451d8446096a25cc2870c61118e1fa8fea888f0d641a98155021d10c631085ee8437056c074821a885319dc8cf44258106036405380a924620304211c4870d36028a20ac0db03ce084a1cac4fb021303bc08443718c621b1c31a4107854e0ed204fc45b082e041c04f8430869b10e421a86751e11090e23b84ec846f1d043dd831680ab010c019822100aa093c3cc878f0e66188c119423581d613b210fc07523e9042e08d800d049904160ac821c81db0ca4144828b0dd902ae34c840b0e29028e33e91cc813f1fcc3b440558066187c30b874280a701e403884ea809f01e4194401f8cf61c1a00cc4ad0972196a008c05300aa1b841c0400f801e3c6c075800f1e3608d479f809f08b2004479d846308b63d1479e828b205200dc00f801909d6132c26684c7247212ec32990370cfa184418583248033007c04f80111e76116c79e84631e8a003c78d828b205200e4708801908b2136411b84511e861b34858896512b216d44ae401f813e004479d845b1e7a118c7a2800f1e360a2c81480391c2200dc69b82351e7e116427685db046e3d0424e894c802300f40078f1b013e1164008828b205201ec79e8459046a3cfc00f809f086a013c02cc5410d921522027c0471b86012473c84d91e8607fc26081d9117d004601e800f1e36027c22c9039009a106403d8283088e12c42fe8438801f01640278f3d001e34dc22d8f3b096603940088037046a3cfc04f8459087a10d42a08545003e18ac4eb4059846a3cfc2908459046a3cfc0078d370022013c79e845b1e7612cc3728e7901ca027c21a801f0ff21b3c140828d0dae3c34793836100b1016e427874a80b32dac5b7871d16d1013e0078d370022116404f8235009e3cfa008c4591e8a40e42318f3b096642aa007c2351e7e027c22c800f1e8a) (ReplayFast.packedGroup 6 0x343a83ec5e70d16092c83e4ca98b7e32a29d9c5e5200d3fc62c78ff0a76305d484851b3a0f646ca9d7c58f0ac14e8e37a8fe527454eb60b4857303014eae27490a2864309f4190508b8d32422a027c073009d4ea633c879499d733ac30753a7a1824b2a9c5d38b076d4e962028758a7474e0c43153a188de10f29cfc16b1d35421e1ea9086a73b069468f539b87ae45929cccfa11e614e462b49390a39b19ec8e6539788e210f29cac6730c054e4e01e803b0c0510c635a842f221610c29c8c59d2149426e278909aa63b13bc98e538186661aec9c0538f88ca4a0a9c6c1750fe54e2e14f83e0a66f4cdc1d1538982d2155a9c3c6bb0dde4e16277919ca7071924356839ca70313bc804537f82d6058c4f3537d8ae2472297bc57125ed4dee0c68d3aa6f310bc94e537788024b9a9bac47d10894dce0e58de4a6e305a499e536f849a1e7e3cf8770a67b13c499e460b8cfe187430545ff8cee17fa9b6c6750bf54dae01880350a0d42ae03790aaa6d312442b0536790261f0a308c61126b94d9628088130d614d8e2f3868910894d860b48f3126bf42841d0535d8ade12929adc8291d354d66015843325c9469e27791a6a6af1a6c248865a886310bc2185355810a060a798c1691d3538fe79881991c7d40de4148ffb206d4d4e3bf81aca6a307a4109534f80ee01d431a51ef9d3647bc0d852bba5763a6a9a6c8290aad4d2e0c28edaa6931f7c9a3c5570c8e21929a2cedb234a38da9a1c4f1267f05a499f534182d229ca99fcfa11d354c7629485049f431bd4416883310ca427c32483a49d3715bc98e4dd79d36375c7d0533d8902155a14ecf591b9a07647424229853a08a299dc03b006e0b4299cc025005205ea6e8c1c71ba111ce8b9842908e610d299bc6ad10894c462b7931087330e648155335813619c415b53339c4e3b440c68d4ca66339046b481991e694cbe3388844a65b39fc0ec8dc6a657370473b81d91e6d3e6e0d281a71e693a6e7d084f909fa3e6a73acdc91d0207647aa4e339b7e3a7c0e38d9e9b7f070c0df8dda9b3b36746df4dd79c6613dc71a4dbf9e5a39d40ec8dbe9b3b375c74d81c71b394ca66f58e1703b2362a993cd3d19e6076468a415582aa1722992c29f07a60ed2991c3d322c94c8624085589b37071c6cd531f9c563b540c68d52a56b179c12592b4a6231afc2179311263b13c498b531b9db63cac0c38d5ea20f437c3ff9106a633066c0cf8d12a62f11fc2ab5315811202a2989c19b033e341a2f7c56f0bdd4c4639a85f2a617038c057530985120e5a2f7c6bf0cbe1884278842f08fe17bc39a85568f0b1e141da5307a60e4c240ce930aa25f0fec897423fa5ca08fc21a5077804a41da8b3d16707614c3e200912ea61b01cc03b8212a6174c240c88eb69cf73dfc71384f91ef9317662e8e7b033a068468553099bf2062c70553079e3e38ac0c28ed4a60b38dc76d818d1abd4c0e2b985291fa54c0682f8556a5ff0394943503ba0760c0c185828325d14bf618183010d36445a97dc62f25f3039c109509780e6425a7d0cfa11c6e13ec7ce52f789e2155a97ac049008e07fa236c46d25d947668ec8b4aa5e713c4332857325e3026c80a52efa59e0eda976c8010c6617ea11fd2e500f211cc11f85fca5d7199415b504f8cee0b0c2fe860308e6413a974c0dd0655495e2f3844324ae1ac41b1881d0a354b9e05f81fca5cb180c400823ea5c7213c30652e187fa0eda848c2a308020eda326c47f0c9a211484f882f1fc50a1604280ac8483090407b835921220d52120c447048201d4142810f06a94b7e3d887cca2c70a748b152dd82ea1e5a096c0f502594336866813102960d5296dc33302d613cc803918aa30312448c04497892e00b224ac4950ab94b662458f14a44f489c1a94229847208a280cc4e32031041e9678106a5af0a3431a52d585224402969c6690bca08bc14883c710a61e8c15c52d18c321f6a0f0c68f0b8202cc0f08710a59f008c013817c8e871bc4347829507da21143f0882f074a1abc2ab43b3861e0a443a182b6810f02b404383b28be3197c30b85f1259b185c3ed52cb865e0ef48bd451f865e0eec28f52578bce495a000c0410001001622e8004a49b09c4926514988b64522964c46909d546c637891b08af715fc2bd501588fe4052963c06f0b9105262328148a49704e492544638b7e118a896c5b92259426e35f909aa5870ccc961405d827a0172856c0492159028606a80a0857704f415d4563892a158a95bc47724850e5609e83948e371c8438d521b8776486a8d0c5b923414a3e0a892b6a4bf11dc827443788de10da911c3d5251d47e60ad925e8863197c2184081830e02023b4c6890ed102e606680b8a35b161c8fc50cd829e488a4e2c5c1235921ce09b887290bf1bd442f48598072216218cc0d1063243343d9451d8106271213dc27b0a39119e0a985c88873119c21c523381b248ca824c223209141162339044a07700ec81d52c58d3602fc18552c385260fa41ce4dd7837e070c6eb52c1833238ba95fc1690aa94af62da8554a57742841d152b989d21c4295bc521025d4ad643187c906c94ace07280aea56311d42a2405d8a2203cc08f4005808a1444000c05d000a00043b8811ea55f17ec1204233844208ca956c5350a45052613c81490e894aae0719286a553037489d474f81d2)) (q (ReplayFast.packedGroup 6 0x16fc656540995da1f6c61a488fa13e223c3f1873d09e616c438886430ab1501e60b81691375501604d94038ce2128aa00c61d0ed14ff605f8304a7f316345f853438e3a4d0c5fb470b8aee05a423f870b0d56155a385c16905261bd423f86710c9a1c2c2aa4fa19f42155a9ebc169262f15dc98b5343a6861c5c8aec71d18751d2e3a586db22b94d0e9eb86b507d20ccc38f871d19c6304c15289b726862f4a9ebd3d70e3e43ec67153d7a7f21ad41dc83e906661c745f28c1309e24f5a9fcc3b927fa0f649fc858d0e3a44248a38be518522a9c5e9868d0bca4b0c99787e0a7fb4ff433d93f90b1a1bfa9a3c4f102d24d1a9ffc6b506661bd43df886525a213c44d753fd87360f6a8e9cb1d164213c48e953fb8b762ffa9fcc71f010d4f5e9d1868d0b6a4f5a9b8c57326e14fd634685b50e214fae34685bb0e214b4635a833325a14f9e6ac8f25030e3b5a9ecc29b06094f569e9815d0bc54f4e95885e280b7179c02d87daa6cb213c3ed52f78bca10bc9b2518d8b0e160c4e1475f853e1d7a875c14b025d3f6605985c11bc1338e9ec808716c933861e387c785220c3c99a43438b0e43aa043c08707c61ad46708fd925ee100c5718ce307720f544d88b1f06f20cb408183430f821ef442787c727ea4f4a671c08719c24bdc2028a3319c63034367918c99c73f648078c1b19c2021c97b840319c54f4e3668c1ca31b300467689b0a24746342d99123102d33b62b984f10a5244ca670c9b119da0ee497b8b910666021c1f18ce108162b8c3668295183a0e743f0884f0c16307a676d3d517220ccc37a808707c61ad48078c1b0bca26c49e98c0d09e215cc67653d393624f548078c1b25ee021c670840b19c73fc457186cd179a1fdc60e4ce1a7aa4bdc5c88333010e0f8c51986cf02c633843ef93e7074a19ec9e94ce194660ccc37a93d90d6a1b641938c0109de14a408c886519c214fc67152eb852a0f0404d830f073a1cfc97553d5a5ee2e4404383e3184626c42c383c527024faa9a4c09b0ce21f843ff87a927a933ae2b98fa1269233aa9f1c69b23994b461bc912982060ef41a147f7a5a21fdc894518d8a5216cc8c64ce986661bcc0b593e3269233a29e2d09d0df5391e2d98e46a77f46b40b293c510e94c7635a931c888f0d6407b84469fc3040c72f4c818d021a3464044bb807a00dc25d447387ce4b2a218c529086108f68b98473085208f47f0802500e20a2c9df47cb87824b0a1b2c24b0fbe1f2c1b253f7804e05ea92bc68924ad4b8e971881a8b3315942cc855e8fcb1f941d253f584961f6c36e8364a7e73f9439b91d107394fc630e93ef90be42d43ed4599891616628c2c58722cb0f149c04feb86020a0489b4ced82d221947d087df19d133ae0b48ce99fd60e92043d3d916ca33b4674808719d630941fa83f314664ec45714ceb8db23f6467689b127c22c7c08193d916ca0cb41bc83910d6a461436686cf077230741938c010686179c277852919d61ef2043c6d91fb233b44d893e1163e040c9ec8b6506f20e440438e3107ae47d48d28113022a3c9c76c802100de061c0538d5a810f1b647ec8ced19d226c49ec8b65010e2c7c1c88379020638c48d283b0810f26c491193230b1e2a841d88bcd010e05d404d8a33042e35cc6b18d370386066c68c92371a1533a66768fd927b22d9435a8c0d09e24fbc61293e1163e0de41968ce9136215cc08193f10f7a0d0c1dc83c722ca2a829f8c6f31052183c323870f0aa133a67ec8ced27c230344d884f10de64f645b286b50db22c7c1c88379065a040c6748e310e9247d48d287bd1e4e3b640c48342a7df303427886f319da3f649ec8b650d6a461436683b907aa30744d88b1f0bce0de419681030c1e1ef41a15133823216cc0b2908f2266154a676cced25ed4cbe37a829308fa4cba9f6c4911ffd44a635a9128a7cf462c9f2c3b90e0133b65c88ced27d61b3460e85e727b22d9419986f50d6a13bc3a5884f27cd33b65c88ced14664f9460685b327d71b3c60053e5972233b49ec86d90d9e0c9c600852927c933b63678ceca7d30a0413053e78156307c571860b8496182a676c6f50db20c9c6768c009c8f0f9c19986f509e205ac9f185590c96191c8038e46a7cb30045b28a330b7a04641f38be11d42124429f856499db4f645b2852919da28cc7de83e501562b8a676c3330a5213bc35a83e7235233b48a753e387ce0ccc0b58fa0a7c30f541d786530f294f7e432873d0c8e155a9eed26303054f262b993c8a66f14a42d98ef4a5ef4bdc612510187820a4c3329336a1cf197c18791d721ce44029edc08524dd4f6660f86d10e3a30929d7c48b275d43061978293045e0e8c8608344a7af221c38853d5857208ac3018421094d42a635a84ef0a521d2485453d385262a829e8c865279f20b42a8506b8a0a41ac2a852f78e3a307a7ecd3cf184522060b585711fb21f8c84f873d11024bda9e7c723183d4bde37d863b25ed4f2627886b5065e05a41de93c90aae192c323900707454f3605f81fe8867195c16b441f8866107a24bc495092e1572530c5b114c14f2e14a83a2a7930cbc35a93c790661cf484f83a30c921ac29e2c82923914f0e32f8844a087410c18253c1a1820e7a9dfc0a905a14ef633d83d90e014eee0ba855ea7734e8c40b53b7a33a1f7a096c14b02594ed604d91a5050a) (ReplayFast.packedGroup 6 0x32645ce83d5165626f44c7810306b61b641c88161268a15f48588c24a53702b414282a9076948a603781108f0f0f1c3c351d781362ab28e9d00f185d471e61b86d3181545ae151916aa35313cc2d790a2a32346b45fe50f780ee087264cc0870e162ff22cec56d0b3a3262252c5770949211623f88449f3706647cd50598cea4d62153c2a725dd33a635f91c695cf1afc82c49df8cd6475a423c6bd25351bae23f86ea8f0f19ac8eb822f108d021e35a80870e4633a487b91910b0e0f148d486cd06661e1c33686fb10f621d47fd90e915be4e1c57347878f0e021c3918ce921ee46442c383c523521b3456c89df17a146a634c871507c64e028c8c0870e4626da87bc6cf19d133ae9e2917a99d350cc0434c4b8e4630f211ec66926f1077e87b8f551c2e069c69e408799d608f404387291876021c39489b7189633a43678a39207230141f3816303bd33a605586cd15d230c44efc3e521d20d943f086dd26c908f64ef8ceb222a1b3435a83330dea26ec61d8c350bce08f43058aed0d9e02ac6048a3d09de33a2305d0e9216a182a11ec9df19d64454366878717ae26ec2c2854b0db20ccc37a83b9077a0f045948aab047a30b43a584ef0d9e50621b2c33306ca43a28a7c3bd07822cac62193bd155933ae4ef870b1886207c88a8ce293bf33ac4ef8723182533ae199870b0d6a1e1c4ef8ceb09e21bdc2698723284a02aca094ceb937a2f641e28ce499d3401c8bd49df99d2277c67584ef0d9e2ffa87ac729182533ae87a8ceb19d2277c35a83330dea304c8a78a3122f61f7c8ce86cd1821453e67489df0d6a0ccc37a86cd015630449ff8ae0a1eb33ac67483bd0782305c58e93bd153d33ae4d78ce9866643d467583e50d6a13c42b98ce9229e33944ef8787145202ac56c50f5a1ea453c4ef86b509e215bc67486b506661bd44c486cd0156265487487df233a26d28a7c3b909e2277c35a83330dea453c2b7874b23224f2479883c1105a1b348ce8b23964630d49de8aa4a32326cc80789baa29f1e1c37a90f527920f0454b878717ae4ef458a50f58f0e269a672c4f10dea05a479891912575277e4ef87870e160ccc60c8c4317b2339459593bd137a05a4a088aac93bf1e1c38583330dea0ee460c8c4317b213c42b7900f0e9630ba4c7c37916551d2e35a85e525ee10bc334874a903f1ca461e4787903e277c3c387252452338a3c3c9df0f0e263c0438729147243d44db498f931e277e40f89df229e50b4043872918764424609514f8f0e1bd49e4914f010e1ca44db514f8dea1e1c9e4854b103e0cd435a80ab284641cc2c89147132a0ee487491d30fbd207ea19881ea1eb0f9c968481f903e1c2c621870b285d339637a93c91379207e37a878727921c2c4de47878f0e1c94671881f2452207c3c389df8e4a338c39194348f0f1e1c4ef9083010d277e1528b28903f1e1c3858b2a8f0f50c44ef8087103e1e1c392852d0d6a1b6419986f5042e1b3c19393b9221228f487a8c0919ca13bc8a791a8a7731c9435a8333182e2ffc51886790e0213bc9dc481f93be021c39486b509e215a42a594248f0f277c043872527bd077e27791a90232169c40f878703bd277e4c789df245350a435a86cf216226bc5ff8a310b0e0f1427783e7245150a635a84f10ae2152c391942493bf263c38589df216230624efc6b50e1613c42b88ce9147d263e15294290d9e50ac35a84f1131e15cc6748a3c931f263c72389dea86350c4392872319c650cca1ad4352162304a9c0d381180950d6055872328270ccc4db941315d150ce391870b187950c6a18942d010e1ca461d80870e5244249de86790e020ee46098729066613c435a86f5136e2a9c0b4829307461b343ef919d186150c6a1693df8e164f7c621942fa21230629efc0870ad213c435a870b06661bd462189bd277a19e43808169155a0ee4149883f0fbe4f7c3f1542da85202ac1529423285742c460b54238d9a152ca115429854a1c2c6215427849612faa11c6b5187630d430e9422a7730f9c8d483b92771509651c8ce91825508e19986f5182e2bb461a84f100b550862b985851795507e42f8b02a83b15a42be89aea837305c2b989baa82b01dca0a5419981244545ff51a98b4e46a2a0bc4f109de32ba9c9d3930b0e160c4d3539397ae16144dd51b58ce64e4a2bdc16322f646d42bd517180e645c27ffc0bf1ffd481e14983c1240d505603784e6a74f026c6b852d1a74e4b428bdc33307ce45eaa09c3e519d5504614992baa81f2c94562830f151550361bc8ac4a7ff187402d4ce987ce33a2874c33321d14ece617862118794eae32c93fca3a71efc19986f523a64b449ff85e513654dd6014810ea3ab3f9483d91d4a68f066c6f8528b82d24a2a8ead1d50ab14d0e3369374a3bb477415c4ceb82d233aa892d1250356068c69b51259e82067c6b84ceb8dea1ad42788cea8e171c7438b870b18753316892871099234fd42da93aa98b341ec2aa470b8e161c74625c9b707820ef455393bd16491c2e9a1900f0e3a1c7c38087030cba19ec33c8567183e2a9c2c6870a93c7021c64d470b8e3a4b0c3f1873d13c632444ea870b1895278e961871d06661bd435a8c5913c627ac27893b298b31ad496187e30e7a1f7c19986f5268e4b0c3f087ff0e3a3164662842f0136129a9fec69b27f9502e34d91ce995b)))) (q (q (q (ReplayFast.packedGroup 6 0x27723cdc1030b0a1e6a4f1ca430b7e3152463ca110b7e2cf239dc73b19aa44543648c39103e333239dc8c70e76326c67189e2918f1c3c46385c1187642c487d858d18d2272c622855f0aba1614328870507520f5c5598285274d231e61d858d118e157c2ae83a90ca21c12463d0b10b1a488c9dd855f0aba284446488c7131a290c52c9079020616144ac83d7276a281a3fbc3ff187a1fdc65bc6c923bd1fde3fb83ff196d32e665c85bf0b76293265cca630b8231ca65bcc3d14eb30142df8a3893c71b2461c47f787fe30f43fb8b96923f1b1c61847f78e2e30e40ba856509222f942dd86c918091e6e3878e488e771b248f043ff8f360ffc2028b9687ff2e5c3cd891f14721cec2d383ff0d8a1b3c61c872519750ffe1ff8b691fbe1b1461c840307523fc4366900f0d9e32e465b8af719161fdc62a473b87fe2da439d91150d8a278a39dcc1f1fbe1b3c248869707fe100c1d686cd0d8a3fa4858865b0ace197461d8c3907522da43778c0515d226dc5fb8c3117a6046427785e704961fdc4238c29164a1cec9098e8893c7278c61c491f94722f942de86cf18091e6e48f94630d9e1b34a3284bd28ce29d42de8cb919621e6c88786d10e2a1b148958af716d2193c61c824b07e202cc8588dcf18aa322c13087f720fe32da53ad46528ce298c53a8a59222a2a044c686cd14fa1aec2c3910f0da2460c5068b690772092c85890611486212c33691c2a8cf16ac2d18a62a8cb49845f25463923e2894a3186cf1765518e2de9261174d247e9d28b9683c30fdc0f0491d923a247c03d412b81ea04aaa30c721188112ee32c865309754b7e25e84e485d7425496f82eaa08309d4820528b865e4a2a8b6c3c122d9517e8679060a2c311fc8b050e58d164392a2ec46909cd516e33783cd0df5358e0cc8d62a19b06e46f04e89a19a111c80e8e88911f1a5c26a43a58b6213cc44791d5074a221c3228710a64313cc990542f88d2114a9e1c5bf0e21457e278915ea2df0ef40b4916e8c7717949e144a7852a50ba250c4a70c761282173c6850fb6092c34f82e68aeb19a435c85750df543961f290e90496439417354599ab638c40cc8f26a0c31a2483054578d461bea95ec4812579515636181030689514e8d283b4a8a31624336914aa38b3f7c34b83a90e2905561e99325238a055489348058d12110c2f388049fc315cc7f050c998e24322a27c50116dd51365b3808717294d162be9344a897188430c8c30a88f511c5b45449971a021c5b05447810e2e5aa22cb9b010e2db2a21c72315d151063918a38a87f1c8c602543d89e605ac2ac543b8e462962a1cc6cf17d919ae2f2866a855715f410485d8844b0894155528d878a26f21a1c3eb06850c8606e82f3064138fe0f3928c835f081c04c81ae9acb38fc6b2543787da0fcc5a74bad81361b8a5bccbad0e162de2a1ac52d19c5426e42d909b105e1b6c86f8ae68cd719ac8125433a0ca1c42a18c09b1a3950be1f583a0a85b16dca114acd959a0fa456b542b87de0e82a14c09b1aed50962178ea6a8473f6c2b89120a8371684762541989e210bc2b785068c2310bc3088ce88ef71ffc3bd52e3a5c6146a803c6f10666401c82d4a7f8c2e29faa09c42f1f8d504638c8c38a7ff03ac27350d78b062b9c86b86faa7bf1c9c61053bf9fca1cdc8e883a0a77315c49df52b98b624ae4435539197ee2fcc3108bf8a7032fec4d5857917dd4de6a0d85870ae226ba9b2c0c71b554d6603b80750c621bb239ac85b0e6a33a29a2c5a123954bc62358452a5df039c195526b88ee49aa8e9c57723a54a462488ffea3a719c497851c78af246a27a2d391020613c47a24ff3865a1b0c4314ce78046009c0c144c590121312085c76f0f3a042a4c7c07f016921be161895c8f871b24098410d82a60432088c0ad015e0a14985920f004201bc08893068f8334cc0d38e0c8f0f0094011823e8dc72b9c21786108a0b13ec24f45019896310c5fe87c10a02263c595832d137a1ad4380867b0ce64ecc5568787185d140628287c119322e743cb8bfd0a0a312c6218c99173a1f043e1858d184a14b44de8ff117b21614223822b23a61ad42178ce91092437c409886f0a02142427780fd18160d5436983770dc630da3e1cbfd137a3fc45ec85852522215400f8c2f050a0904556842f0056026c21d8d768a0b1f046258c430e061f045fe89bd1896310c64c8b9d0a0a03f40818b2b06b208ac8078c2f0f8633a48e347c3a5de2102282c7c11896310c64c8b9d0a0a339c5fe8c1909e226f42b992ef0d6a202c28393a90f85339e4de8c4b188632645ce8b2b078e47b4556450597fa306427886f30f821ad46258c4319322e7436c835b0a0a202c7f992ef07222cac673860ea5df20a460c8bfd27522f6474d816124013fce3e08c4b188632645ce8377131e0d4c1158ff3238f4ea45ec4ff39022437c5fe8ce923a514165fe84f1137a15cc3e086b51896310c28285070a5a30942c887c397b210bc8e947c197fa1ad44de8c4b188632645ce83b907aa263c595832d020647f43de87c310261f0460c86f30ae613c43a4931d0bce471a3e0c3b917fa32645ce8c4b18860f5459586b5137a263c19691fd0f861df43e087ff02060f5c5568ff317b2161404d81b102c23f7c5f5906f184a4b462c6855e9fe7312c621858f1fe6312c621858f17fa) (ReplayFast.packedGroup 6 0x19c035806d006e23d444a863500720a944764039802a23cc88a88f111de188432f8039007a17bc371842f031a395201bc431222a25f445a8c390cbe258c35f857309ea4ef44858103006e2554217847f22a6506201bc67b002a019c01b803b00d6164425d893089eb10c445a911512fa30e44b1857300d601b48da8635002a019c01d803d064a239418784f512aa16444498f830bda3d7227ac037007a5222218d485002e251c1528431085e245a218c4f5277a01ac03691b50c6a0a9488a8069007a1b3c2a2843112f2228c4b5443189e2186445988a9115a15bc218461980da01a42a286190a5225c44a788dd0cbe18845d6461980d601b48da8635007a3f14366861889eb46d444b86cf09e918663108619130913d6035806d0c6a10bc0348039007a151445584f50c42238c44d897089eb10bc01c803b007a3f1472a8f6519e213d427c83370e9522ae01e94911202228e2948fc4912f44548da806900ce01ac03686350d9e15144518897292223f448189010b224c0a451c06b00da46d431a91150072228c4b888ad129e25ac31081030b2215cc73048a380da01a42a2806b236a18d429482a50072254c47386211cb9226e2948e4e8c9b1bcc3264893807200dc6ab8e2d034e3e3a00bc937002a23a462a801712811bae7138d4d03323c6a00bc7210e3a1bac00b93bd127a24ac46a82a5290e438c48b8911121a50dc451833325d51bae00a806700d60ca200bc72100d2019c01b803b00d601b444d80170cf64cec83a82d5077224ac488828f11460a9437f83ed123a245c2c69361124d005e8da872118aa00e401e801711a22384152865f0d82236c44988d9020616142178f631c52163434f86eb11bd226e8da803900760c3c44d8981120a08bc70d88af12bd226e8da8037007a0a9445588b1045e23fc44d948911f922c601c8037120e22c44b089510206026c68248ab807200dc01d803d1a823d6c70d88e7013622ac45848e791ce2532455c42f013622aa498c32905a92486081931c92130cb485d48fb8ae21aec336912110b522be08188ae91cf22a408188fc91c722cc081890885b313c4648401791ce46d44714015a90a51fc01c8017002a00f4a4b91b51262248446a82d9277a19ec49b88a3122223ec37f8721020624ac152858d122e249c0c1842f1c012486a4b947f1242245c152892b0e4224da490d0f31242447448650f3a92e46d449894850772228c80890f311f54476a429497236a24c488e90e329312486a4d891105265214a4b91b512621afc2f2911d28fe401c27786c91241526ea429497236a24c4a43949991f640444515497a8fe31544a04e0182d23802a4ac2090ecd38ee0818e3aa92746d4498511da23a24f27b1c039007600f4a49842f1ec6394411781031125524e01c803711c622c404d81031a1d3f1e27d8fc6a923241c3108908a23b24dc38e947e92f7010488e497992f618844bc50bb8bca42eaa47ce131a720634760548d83a6072c741548b9b96073c6cc547fa8fe1b144a347678b4e1d9a64fcc9f0aa54dee70a937b1d855226217809b1a9d434e8698f56a90f0f54879547fa8fe251aa41cd091c1e061c6fe547fa8fe520ca42c06900ce01ac036891ca90724f448886d1010e2432a40cec109f637d2a3fd08d128d0b661eb82d89e7b1afc79e547d8e1e342a16cc29b0cf60b62185c04b008e196432a830aa8f705b4848524981be11a4266924908a151e61708314a8ef2bbca3ac3ef15a10e9619983a4882f105c2225463a6de046a06ec0dd28c551ce14687f8a8e31a7ca37c6dd187151b636d8c388ea309a415882e10ea10c6603f8318a8d703a4109546989de141a863c0e1061131e68638c78a3d305348f4546788ea151a645c1530e9d1c6e38d8c8a98a712dc9594ab99572026c629452f8a5e50d42984231855e08c2a32c0e9194d518e17a924ea8c303840ac9350a85f056497c541d859a1472126c26b06c2093255fc6810d0e2afa9bfc04700960c2a9a0c0db0611333e1d483dc8ccf19843338cce93234dfc9a08990a8230a0412f53b580ee01e41cb438f80ee01e41c751dfa3be30f28f0cc3d23c230929d3c28925494e2e1a58f3aa703513c620528d973a4a3462150d78d7e435a970cb9d07ca2dba933c209147d435e33390d6994f05341094ca3994618646535213841226f2642c67f0d0632128f0c7271885477e577830f155947662cd8c18a387323c63685af192d45763949460a1cf11d42754c9d993a308283fd1d9194941e614890e693fb27f45a68103194d412e6218c3d0e4631027fec9fd0e4627fa7a2c4770c653a2638b9410993b338c64e4dcf8e3e3352625cc4b187e50446204c4b9b9e1c5c6254dcfa2ba310a66acce317e13336154817125c1330623f8481178932ee9bc938099631ebc4d5904b17e11ebea0e89b10ae630323d2c7a50f5d326e570830f153d322e60f8719184531a69c583b098ab1c6449b4ab38afa3d1253aca9301362682503c64f24cd223e248888e93c71a5c24384d4931b18a45ca498ba85e3ffa463c4951ffa157a3fbcb9717361c8c5cc479b8076262a39dc73b0b4a16c4660473b9962167c65543ff87fe2e5c3fb873b187a30ec3cd879702ea29d23cdc79b180a169460f479b8b1a0f54884855f02ea0ea48d288c713c626343cd8c8b0b7e29624c6c98d0b7e)) (q (ReplayFast.packedGroup 6 0x16cc6614ff59fea360c68881911a593fd67fa8ef7034e381a7fac18d032a397a7ecc09b0cca11fc82a8f309f6b1ffc251428180960a0403d4f99817e44da7b2c209268a05949a988329ec70cb402d4f5d9e76045436393589eb713cc8e94f15921e1c0a727c8830e212bce34286830cfe2bca654c1a5033e385a62ac4df09ba01ea535c6510c9e432a530ca61195229aa530c5b914c1005e1878016959b2b3469b8f2f034a3842566cc5503362b32726c3f313291cfe39f883e95f735ac72181991e6d10c621883ef15f53506287820c96ff0f046a04afb95f62dfa539ca730b5a169c2d08cae94e73934539859b14d139362d2859f14bd2bee1f38bba95a7194c327937e95972b2c5dd8b7f07ca2bea565cacb15a60fcc5aa4acb87da0fa45654e29a48a096a638c5d10b9a3cfa482cc711209386e0b4894e9c03496492d81829ac739bc0df8db898f301e403a8540920b31e44828cc29a830a4c338864c867b393419e8f9899e30bec882865a99c7242441649519fca41ec0b4897d0aa6192c4a8478587aa1e12559c6c3156531566b18e3c975b0a541f683a096f314f44174afd82da0ec2566ce11033e342a50ec1a51a65187e30f8ce893af10bc8858ce8931f0f1c471c1030136238a4c3c6f32601261635692ba926f026c08185851a1d219e03b917c8f670a1c146835684b3262c2038659126e096496242bf8d0e1a0457e400981a21edc3d987930eae219c00480b48113039415f808924ed260601780d50e8d25fe020805d08ba446a106c13d0a624354106497d8ada4afa4bcc97d222a2b844be85e912f20a9456c497d8e522b8a4bccae515ba18842f78ae70dc6212440988dd031a26524b8c6430c7e4f424b5d43715920fa4568496397a60c3c56c49558b72154a4a7c8f90b3e456a473c82f1066042e84f88e6800f09a4085875b016a001c0049462927f10148c1493b87da480a49ac47f0aee1542499cfb51ebe17b47e0492f82d245b2492c72117ed246e38f8bf891f31c8438f88f90d8e30e2489c721172d243e7fa870091f322342cf88f70e4230c247bc6870e21234e9af933c913f026c3ff87a923ba1282422c6f31089226633a865b1e2a0aa482c802c8ef71df4358477981ca139a39cc08502f51a9e23784e6806b24ec01a86c5128a1c6449a46118ef606c201ac933127e0a94308891b11a619ec9de91ed0dfe1c042b3858d124a0ee40198031006a227c4aa8898806b0ee401780350d4e244c47b86c3129e20443ff84a08d4f00bc01881690d4e1de40d8461192360a940198935122a1844492858d228e1c0c49783b90e722282308c665005e00cc01a86f30ade184423f935d125e1ff43fd900f101e4a4c4a782930d86243c1ea88f892c319c4252495f841e084403d491187e62442253c3c5094d255619784f10d864dac9b3834492a700cc01a86c10be5254635783a28ef31de4278880f26d51a9e35386a5005e00c40b481b1206e1dda4a7c4f126d5231e34b908486db053c0f6836c900f110c34485af090213cc40384c2802b00544634497802a125a4a6c0152031251e00a90ac92830054805493d802a275a436c01510d924de00a9080891b00542464931802a40d2495c015205100b600a802c80f7005403d49278d1e4ae248ec06104252446125891089332b341f983ed16b1024e0498498922f1ae482b4911a0c241949f5490d8276046a1d9c6850765242e379915e8103034c040490781a251e2482c5c72191240e35d942c9203338c5bc48ff8d76508a47ec3c5229d0d0e35d8342915b15f445648f587ee51d2479c6b5234d237635f94188dc719a437146118cd218421b2c3e506c9207e38f881e91b31b0c46e43bb8776236244bc6692621116e06f8896882f116c20b48f184ce49e2477c0cd131d23b637a92da91d31afc97b48e78dea44021d9c6650765211e377884691cb13cc89948818d762202471c57723dd15ee1e0857a91c31bbc9a148df87ee3f6246ec32f2251236e36191fc91b31b0486048d58de64f22307c6b70c1d001609e800491a300d48a448b78b0e456245ac663253921be1a7886e8017076409b80ef0a2a002c91745a98b5228fc2d58bea8b5316b42d48a2a91670f148bd48b187aa44ba457c64b0c921bcc278915f279d22b63619210894f058c25348ab837236a204fc4fd01de04dc04f48a984d244c4a3c48a3838a07046d5454982ae152436485408ebb0054935444592fe22dc2bc898680171d743f880b70016111215dc0ef0575226e01780cd0e65225e26680c290c34acc05482cb01111e96148830f10c21e9499a489580e601c431946098d06110c30e8609109b21342614893802a18bc80547c3817e1a6c20091408e9716ec2e08a5e8c3305142e8820a8c1b1fcc932451388fa1a0c261450981163fb2184c0e906110ad63328291061e0ad2189c09706260aca281c5130c1913d60128029030512ee1e98352886329dc50e83e914450db61b687c3243d083609e811c8103061c106808080db14243528502802f0a441e093350e7e43a200ac015002e1b1449e4015926e0054391894080d718543504069861e4b52033c727237900e60cc81851a41005601c8015126d00f637f867b07b500ee14a90e4802b005449e8729125500e63628017802e251a01bc24b20c1005600b89470d8a524c8da801500d2) (ReplayFast.packedGroup 6 0x33da6eac5db09c9366e6ea8d9b1d2d4afe0ef92bf1cea070c92c52bfa57e071c0e1819d1b0d4afe99381a7265149e688a84e4a4ef49e40c381851a0d12ee0aa84b9097549a61e083c51555496e5fd872317f137e66fc8f5685d70fc41754a158352382c0c88eba9427284c3918a14a1e300e48784891912227940c581a11a0133ce06b8cf29a4b069c0d48d24a45f06340c8818f1ad10b5e33e82d6a2bf0b142ff50ef85ea411a6dacdb5137142167bb925b1e69402e3918a4e9e333c6469781a11df13c660c3818b1b09371643385469b6b1c8c4dd4da39b8a36d40dc81b71b453bc623a84ec93cb42149bd48aba1de402c45589e4876f0edc1ef4e259dee06dc7574e0b833a068c0c58dfc9a973fa40bf4d059c16352c682819f1c49382e78c8d31034a382a6f3cb0f16322c140438b269b5b457c6f38dac9cd73bc40e18e6a800f04ec0034d4b8332066c6a54f779eee49dc6b481871dc5487e0cb81ab1a3d3dde0c481a324d138ae80e83569c1348bc6fcce61033236126b6d21f1c5606840ce8d049a7f35b469f4d139a263ddc70440399bf200e40c38d049eef06646974e919eee3c640e18e9085530aa40624e2b9aa606647154dbf9b7e3992898c95915fa44c295dc993061e2652828d44517f5181e303861d2575181e61990510c0d4a7e94f8a3a9eb3063c7614e859d0a3d640e78ec6a57751345fa50eb81ea43aa94fc7231479414661f83bf1731106e20d9050800f0d8400342f185e20ca2022c0410089106e238841a9bcf070c6f3527d80f249f294ec07300de1512949c4790c6649f603a8544a1df402c73650ed809e087c2a242c9859243ba842c8911c0a061c6874885910a4214876939d1be937e601c8df8a4f3348c0cc8dfa9c8b287c1048b909adb4c646b681991c89344e0c281871a2549de0d0818b1a4919de33b92eca4d726e44cb8379133949a60cf8d2aa4b734ec0c98ec2a4b3346c0cc8df0a4973a047a081cd1d8549161de83cb1735487e78f921f1c153ece9228fb30336068c7304fb39f66067472252459e7238640d48f568867193c2194f9ba49649147cd8d0303563852925d24b033e066c0d18d0ea4974cc40ce81a11a113e6e0d48f9b1a75491669a8f9b1c1d48ee20281fe9a7f3ce470c81a51a7d373691d89ed9c3234fc0c68ec693d327a44f64a7988d61152467d11d14f234fc7ab8dcd1eb2233c763523b91223984917c19d0342344a90fc1a71a613d860d38d3e95cb3d84554497992f22b9286ec3ef21b93d865468c99152532163408c84867b0cf47b042cf859e49f28bed17d061e2aa28bec30f151a2a943058a92a2af43e45f44e698ce64b92022c04522f9309e7348c2718553bee57583e5173139ce0e08e4a9ce33c6c79081db1ce529fe505830f140529ee53d81b7037a3aca53dce7103863bea53cca7f14f6187453c4eb19d4e3ac42f68e8694ff188453f4e698c42455a6dacdb5037e39a2908ce6f1b2f071c6cb52038c6618b41439394a3fb06dc0e081c31dd5226e045845a8173226c3ab80b88097012c13e807aa3e300fc6d442a18ca60a8414d92ae849b088412651ef86c20e026dec28305120d4267bccf71b7a03346984de99b5637a26eac1bf038637528eeca1f07d228fa8e6c28305120d5a8decdbd1ce607647904cf781a6033c67b4c2398461c8c9ef51a3a34624b28dbc963152d46d6554830f15d523ae8258e890e3a30fa46bc8eb061e235a38dc71b23c1308e6118729187d37be09f8dee9bd336246fa81bf1bd1469e8db8314a3471c9c4a151998da246228bec03f1b4933ce06880d519e545b6077811ea2bf071c0df8eb2a2b7071c0df8df2a2b306fc68e4def828604dc73f41478272051c6f7515395420c3c571510b81be442a8a7c0f9025d363616f82e31b1945260f9853ea28325ac5774ec19a72064c76051379e2209ac795513585e609f412d47d184e20d7c92587cf0fa21dac3c8923b023544ce934837ca2634664016446d8ce611b489e512989e2253a442d085033e2212890cdc11d76072c73b50ed831e064c6815085a1da520a003c2e1000d36ae88e9085036e06f46d5511f934226240b589aea23b4474842948aa23b36bc73181d91d89446e5078b1f0412265a6a4d003189d002e22e800a89833524711818d1d9d002e260800a8ad7269c2b589ae85d7092c2de844305d5442e23784eca20313cc89a91a8a1e71b0c8f850e59736217c5b650e387ae41ca865c16b07491d760ac80e90eb9432627985b30aa5430614d90518cee196a47dc5b90ae21aec82888fb0e7a21fc44686fb0c6e1c4247dc5b90e3223ec2b890a517ca1c6437b871b212b13645e950519d121c641fa87cd8d962da2348c57126fa414488f44c58d2a4732175c0b30d22425417587cd0c961312856c13d0a2214c2005c0cd001513465178a3f0b6228c215ec2bd05921342048c08b01220c1a842c1b92919420619785b1115e415a83ad2cb1fce4f0a7aed2151eb93cf62c28f3ca0b313bc8d14f998d363e624e9c36513a5415e0b483a3214221aa81bcdff1d7a0664693502989e640a281ad29f100940a604d86650b62405280cc5b110b5128621787fb09413876081822f1c39402e08b89e5036e06fc6db4cc382d2327a513c991144d32d60c581851cbd29de12587a494e706340c38e1094c329cc5308a77196a))) (q (q (ReplayFast.packedGroup 6 0xf0e4d08993078626ea2eac5d50b9a17447a74bc395a22bb41e289948ba7172c2e945d59fa2175c7aa45d38ba617547a843a5a16e0e945b64b859b96075c7414b0396062e145e14e499f6630e270fd2591d0136465cb8169182533ee61c8b6906f22c92385d381171e2d8c3858c1498bf3924774818d1ae12af662f809b157933d67eb8e171a7a0634762489191220b7c1718cf49123224467d4d8d9b1a387c1708d909faf3f5c70381871a213f5e0cc81851a593ecea238bf69f1f207c61c4f879d5e4dcc77b4f6183a2075c7364f59a4963d640e081b71dd13d6673681bb1d4539ce7398df29e8b035c0698d549e6b3cd478f80d51a753cd606b80d31aa53a165ae8379162d39d61bc83649cd7019c61d4e5797ee30a42178bd29c6713c48354e259bca06e477b4e1988020c8a469c16911a5382e1f48b689c13037c88b4df983fe0ea40fc438b871601ea29cc6730a7137a65cb83ed15d10c6617183189ba33f9c49d4dcd80464fda6e2c32d11b536b639489b88c9b0a5432642f7a47e3092176c2ed05ee196a67ece7519fa3abc0df8de49b57074c6e14d978e5228ea6b1c96b25c245023abc75711dd35166a2911d1ac6070c6cb4da382d637326c9c0f92411335666a8c209a9738cc99548078db2201a178c27d05e115a62b491289a8b05846d54d2587d2432a483c45d21591d2e2da874a826f09a44834109826e0422244c13722d9051e09f81468467099c119441f8912107a282c4f90a0922a602188a8851b0a347a24d15854a139a67ec1c3038e36a247fc66111fd32d60de81c71b6d32ce86e8b6e91eb1ecc03d43eba8ee23d41f58b9c993b3e046e88f1a989307fc97a80f900590b0628e82c109912e0e4dc871d13792c0606d821c94f3395c53c8eee94f7477c390915294f306346bd4a3781d213aa515c6cf0d9228aa480cc2112023272515d15d142b30846e78c9c93cb15b42bf857d189126fe68a81a71bd522461708d4490c34da48818560900f1c749c044998932201c5e083e51705201e24c8b008ceb48c491c92650a3a121c9f14607884a127624e86070316068469646079d8a065469e45ff937a26bc2d889ac89970c7c18e807a832f132c2ff81971c2a062470241979c16065c6fa45ff899628540cd8f588997132c7078e0b1c81132e50a8f35030a3b8a256c14502723a62004c009062912a625484ad1d8a064470b44ad996a067470344a99dee397c0c28f54893b360c77b81871ea9106e4f288910836347c0d38df4883706540c88d02872f26f439089b085eb364c67e818d1b6d0b3e0c88d24844f008c1138fd682bb057471281bd038639b20aecec31d02073c7aa40a781be44ea04fc6c5013e055c958409f88360bd404f84b70939027e362849d24a61b14366849d2526126c16782f5072e05740538a7914f612cc04f829d01c61b34943915f184d027e4558de91b5644746d1819d1cd6027c908449d85ea0e5c0718d9b0d2e2182214d10f05da4a521cbc6c50852494c214869708ea0bd407280a70d9a10941cb442985ea1b140ae8429014e1b349189293093910a636282f5059e12dc96242cf8d8a0bd436680e508ea0b3c53c84cb099a3fb492980a8859f0bd407280a70d9a11d41678697084a278c1cbcfed01510b3e23a82f50d8a0394053852509ce439c25682cf072e4a1c871929e859f1b343f982ce872f15740bf42cf945628c451b8807145d057617a80e102b6084c053c0a702ba1b14368927d072d029e3628675196626fc61184d925aa1b1433a8cb305ea12a436680ab14f248cc0fc8085096e26fc6da8c230d9a4a4c36882f501ca3ecc05384ad0966309c2ff842924b60b3c8248de721624de43034cb3a5aa0bd425486750d8a250c1528326937f41cc193494387be0f741668356895302ac20284a9247511162228723128519d617a926505ea4b54072842d03f112a6930923285eb0bd420dc1510d8a4ac217ac67525aa32cc36286cd08364a4c193927d253a43b4195910f05da19f417a929509520a949b6929f184e0a7233ad2d50d8a1b3420d92930cea0c9c4df8d4a8ceb4b5465986c50d9a106c9498f87137e13643668dc5018e441488782fb252a19d433c8dac9b8b12744c44cb381561b148768cb29b5b36d461388ce9a9716446da4cb38d8a1b3420d929325aa3e1c4df82a51b6926fe2ed8d6d0d3e233e7048f571ec2386224eccf70d3e0a766d6829c883712748cc86cd093a26fc7c792610d2e1b4465986c5258a3fa492f8df924fa43b4952908d05da106c6a588cf112227c46da4cb381ba0bd4912840d196647fa6cdc47527fd106e20d8a4094f743bc8879046937f37e436292c51b8a26fc0a893d2937f1b149628df9093a1b347c7929324c21b344df917d1b3636d48a389e9131229ec742517d8752352a6e2c4751b893e3e3628475253a139a7c3c6c5064d37e624e86c502b64a74109449d893a1b1496a83270bb626fe7cd87031b6912761dc86c50da202ac87686cd25264a7419384750bb6139c9308405007a26fc6da9147132a4ef49cb89e922fa269c6ab8f8f093a3e1a4dfc6c51fd2498420292d5015643b436692931b3635b427a92f1137e194437f84d30d3e37e296ac6c523f14b1623a85db1b8900f601e83dca3cf10148ded1e70e2937362788c9e9b374c1c34f8dcc99ef366c8de4cf399e6) (ReplayFast.packedGroup 6 0x7f412c81fea19b501c6218c0915da305c5eb83ed0aee249a76bd0cd1dad48fe33685890df5433686680ab0d8a465436886c5247e49663918e48a4a72f1c0438b5aa47f2fe45758b6b07ca461285bcbd522fa305276bced7187a3b5c5ce8ed7247e412c5b78c0b17fa0ccc27790b70bce492e3638c36a18b43a45b7473f85261cfc99a4ed7a47e1c6476b90c51809060e07c8182a47f1b2c91cce892095096627a80f904b148ae26c8bd8a16b092c85a90e8a44b0fa45b1521b8d561ab48cd8556a4232db44888c34a4131bd419786c324552b3e8c58acea1af435c61751ff8e2e2f528d9cbeb1ef31c5c5f3453d8a7a3de48d9484d8496213483051d982d24fc28d9c6c50da2469e8288c3ea32b30143918c069ef314f47bc90cca19f15e48d4824b28bd433636287f69ef314f43628f790da239227bcc6c5078a1b347bc80ab0cc21bbc3918be715d630cc14a83e5284e43a27bcc6d10e462daa29ec53d181614f4604853d1f1d3aa622186890b5e12045bc8dd08a7b14f46218ea90a7a30f45ce8f79209542de37786bb0b0e465481b4f79986e2ff42c3903710f64e1c1998c858d962dba29ed0cd18760b9c75490cd11d62e6c64290b7214e3de48ab8be9182e20bc240853ca16f2fa42dd8c3508861b2c85b93eb1116202428990b117ad43367448ed70e321b2c862cb6917ee0fa48c24f8f8e323012754cea90d8e412a754cea90d8e3dee4758c3a9ef32fa46e88c169daf1c645cb4ea98d8e3a22749c6d516d1393e35d86bd1631389e38c8c129ba316bc8cc4dcf877a37426a4c5af09023522173ccd50d8a0b9a6a4c559219e5002654c50f0a1a3aa2640c57917c313cc2d7844321464404417884f0db61da2173c2e713612be635e83cb0df6211c43a864726990b9e1738c2490f3164c382447b9c9e21d2173c2e708f61c6c1ea930f15f21e9c90093e10e063004606816107c6159c95c47a782ea480223dcc1f0e361bc417386810e3a30848f68c01163e1e9c60690c509e6433433c911917e2159c3658b65065a227c38883f315c621e441691a90aa22f8423d916a90f32c7c5f886c310f1227e44488872366242a3d3c71b0e3a308417391ed15422c7c60086f122121b2c5e68bf12022306c33987a715c60a8c9ab84e48f4f2fc436184ef16ca0cb467087a710f346743638c1c8f5f18844ef454184fa4a92173cb91184a1504173887917e22a843d783c11f1d21e6600871b05ce4ef45f88c0d163e1ebc0b483bd065e1b0c8d342e7984a300417385419b9e3082173c71b22121c6c1738bf10d962d945e68aa10f9616141e0829301361f847fd84a118360bde339889e85cf0b9c38d86cb05ee4ef433d829b26ae320437a8ca90dfe478c38893f90772221c2778fe527062d947f98b1e85cf3354600871b22122b8c365840f1dae150417383231a923df45f88f810a1a143c7bd8e93083243ac7bc84fb1c4d0b9e3658ed70e364ef414a91e307721b1c43c87e10f62213c60f8b6505ce307285ad0b520c1469e279886b23371bd49e3519982d24c828bec4f327ad2c2601e870290f343a443c8b08a11f49dc84745418a820c9a8aec0f718b9433660690cd180137461f68dd110f1342e05f8d0a95f31a0457c515384ea469a81bc3c50cc2363635d86fa9a93454c60f4d0b8d36132c8e745418a82027c60f4a738752103a46dd03714e634dc0c28d0a8a8326c48ae88db1a921c6c2a0911918f2400c6a49275218a36322a0d17d02ae11d42a0517d8b264314254508f9c1a34cc0c68eb89953300461285bb17c1236e4d8871b22ba32a460f925d1a92400c8be90db2232159c0b08525180230946068bf10d02472495c882d0f7e206484783b911b63e3e3658f8e91b70ee41ea86cb163e2d94196835f11b545f62c9842d03bd32a68ae90c495f732a457d515d8e36400c8848ef0a19b2f347ad8aa09f1f30046128c0d17220bdc8d74f618d8e097a6c6c4b719e932a66548d3d03363442448cd8d0332224205cc03f017137866f08f971f023a947b8800781a2001a76bcb91184a0fb457140bba09a02ea717cd591c5e063476b448b8ca219542459314944b3aec0e78e76836f28940db8f429cfb143c2868e7c9cc7456475e81db1cc53bae6e081d31d7539ae6118e6a8ea301fc3a84e13828e37bc7094b3f984e30a4a258c38966f01dc03784ea966b3d846db81cd1b5114b659a852d0a4e2cfa59acb350a562cda73fc5d71cfd28960db8a249b7345747c741c588b6009493941bb838a06ec86641c59dd607146dc41b7836e47f473781c91ccd45b60758242a2b3073c0ea8e78a28317346e54e7f8b9a3b120dbc1bb036e3a926cfc1b9036e367a69ac35f12192eee8ad8d9496ab34f48ac8cfe837f378475281bf1e85288e69a81951d7510c62188bbb14460fd45aa40cf819e3c746e38f291cfe001c7874a259d8a073474140d781ae28926e9c0e5085928965b4919b1505035e5b483e907ea2892067d14101ae033c6e951419e3a03446e351298ca60c1288ecfa903423cba4a7c4f3129d440e2d291d8a1db1c84602485582ea215286eca9b13cb2a8c2178a968ad727942b550cb8baa2fb42968c06a15b486490d8a8aa0d71c845924fe7877a2c5a7d9cc050e42302a474c4ef11d11756295852717f1174e2e985d487170e341c543c3878649a454983cd1735)) (q (ReplayFast.packedGroup 6 0x13bc3408bcb163a0ef4361886515c201ac1ed8a9f201e045e8088c0e80d71a6c05f90fb163a0cbc1528bcb0cc624a458493e3091e124c2ef88e725ce07e41f18407022e4e8c5b187c910ba0da41b3824906ee4f64186831d063e24f403586ec91cf1bd40b08ce718921b1c1f18c11276e0e7a432c3bd07da48242f38864909b43ec5f742598daa096211ecc150e3a3062085c25505ce042c11e80ab0d9a1b445ca88e712562e9c5d98ad516ae1a2422184810b5e2132495d115171d239e3668b950da202ac88a86c5171e239c2b98b89171a110c2d791a9220220bc294884f15ae00dc5ac48e797562e945d788638b5e1204304423d82162e5c085825505ce08f44738ba917822ed45d884ef0d6a14a44318bb9090216bc2b98e332146040c4178b130ffe0a949de8ba316662a52431cbb510c62ec2473c10b05ce095411e85178e3a2e6211ec2a50a2e2ea45d18bb5176216144958bb90b5e429441787ff101222d411e85130842239c5de492b97620a945d185850b1a12542af91470dfe10ec0b98bbd0cf602b421794291529145e1528b89171a2e1c5c585bb0b0a145c5c79019105e1ffc40488b5047a144c2108b9311cf110c4c6913c8a2f2e2c1528b870b1a12548a3843b28262e4a15bc665061e0a4415b410b84aa0b9c08586d10a2e19263628e488a2f1b4436680ab222a2bcc36285170c9224ac0b49371090220cc473909f130a021c42f8aea930b4dc4417884f16d623544c293bd15225004547498596ce5004583492b96c61a0e0438c148c932fbc0b48b5f17ea19249f88ea915e919267548c8c8a2f1b1436886cd0156445428b8b5d010e2f9a28bcaf118ca31ac5b991d918cd042e12a82e70a2e445432482a5187a4ef44958683130a30640b493710902042a4c2d1c3192e323c55b8f5b18a124ae63f8c6d188e2ad440dc5731fb1145e88a86491256261428b8bed17ba1a349de82a517fe05a42b98481153a301c5a58bc88a2f192488a892b130a2f9434685bb168213bc9de82a5103615cc9b88481192220b41f488190a2e15cc0b48c39154e2d2e35a83c124362dfa28bcbd516b6145c36a90d090370a949de85bb0dea30545e5870b153e11f436a82930ce2304422193631036145a5a0c68d277a0a944fecbef178e2a6c2bb83c105262dfc3569056930b2f945fb8c050d1a4ef41528c1302d215cc9b892b9105e0fa45e986cb151a0f041498985265d24ae88a864912564ef456182a50e3a27f4a108bd51fb23052495c2a5277a2d04a10892a968324ac5a08b4b17c62ffc7ec8bc897c70a4c1e086cb17c63f648388b630ff63fec9614be397962d6c199905696971a0454f8a9d02d24ae475483e9154a1b545464b4197be2a647ec8bc492571a045ed8bed17de330454d81691255218e27788629667161483849fd8e3a2aa246cc09b0b0a35da324c64912be0a94584856713fa236463b8c8f195e2f8c5a048d993fa2d2c4fe922111fa329446c8b33199127f65fb89fd16362f745ff8be3877a13c459949fd964a2fdc27783bd13fa2ccc60946498c92257c15288fd17c631dc6478caf1682505c5994be397fa2cac47e922111b23064599c6c3065e05a48cd937091b331fc5998c4702d20cbc361919b22f9218e294858d2212451c9d98bd91e7a30ba324c95f0c92218c46c86490d022b0c3cd81690ae64ae41f4871d16d63aa4591c6d518652b0e38e8bf890c7257c29e8649854a2c242b3864917da2c6c5ff8bc90d860ef41978ce48c9327f432483db215a403c7ae886316322a2c58e8fd91629218e3408ac30206337c431464993fa1bdc15691e30772192458c8b1d275a3aa41f48b230daa2c12324d1e307721a041978ac310c619242f3905710cb1b1c60848638d8613bc19785bb0dea218c4328887105a1c448cc86cb24492b0e5f791af1d520fa45fa86d516bd27f67f38bdb162e2f7c8408bdc92bf1634584494197b62c5c54c8bc520222f8a495c8e71ba1236638e8c0691a70ef419786c323351eae2b988d287772b0c6688b4d13fa0eea3cdc71d1829183667087ab20e114f638e8be6874b2f143e38a98821720bc419810b15590d4638e8aea860b1a8c90d42559dae09545cd42c98b62331212ac2550da21b1476b91a684ab3b5c29e82e70c1a42bc7bd82551886305c0b483a4851f48dc0cb425589ba1a6c05f84912522013414785df250a257c12a8014851f42fc948849109ba137c26c86c708a612542b285670bb602fc34d82c91fda02a486681f302c201345fd88d90dda40b41a885c9234a328486092690c5e0d4c18285f5051e2f5c555934907410d46376815f128224ac3cd862b06a22f5c5558c2d20222ca246cc377071642f459483bd278223624a0c04d0dda057c816894127b143369e6923715990b2602683df07ba0b249ec838b205a1bb2857ced717871b2c7bd4bad843e2502581c7890c31183676b860d1ef52b3e3878cf48c1b0b9c29e8ed709b24334173853d0c1a177c7f4460d85ce14f426e84d909be3b5c36386cb1606103c97a860d02c2374c5d68bc307161bb430a8b6d215e2b3ca0f50af8fc2213ca044bc387ba49d25d6c5db24ba31721b2c3bd06c92c0e8578b028c1b07f40fd92370c1a236a567cacf21ca2f0a567cbad159d49d621691a515990e9660483a5182d49ce0ff914f03f9096620380bf25ea) (q (ReplayFast.packedGroup 6 0x1a46391866109e61bbc34884810b5e471c41786b118651a462bc8b3115f22dd2280d3a50d8a130e6098723182909562808c430a02302428082550d22095428084c28d63110c81a44c38a96429c5f484810d1a46a44178f7b10121b1c87c84c28d534c8c99283e302c24ae2352c6b7020601aa348c57317f5154657683f316d9140612a805b0a0215443528c0b17d616bc987909102c2100499183b9155a1a445fe46a580b642440b0930f0772100499186a517ba16d454e869117d91a9602d90910af20584435873d10fe1c6420093230f95154612a855118162fac8e3873d10fe15e431fcb2b229618e63308c3c8aa309543548f8f0af21bcc27991c70e7a1c647448b250c720cb43e6450184aa016c3b485510c7e302c5778beb238e1cf443f85af0a022ab231fc05b17d64c8c1fe8c0b15de4e048e3882f109e2dbc01b924a8aa315e431f8bdd0b6a1f8c56f8a9d0aa2140624085790de619bca2d85010d4a20bc85145518b6a1204379887d10ea20a42a886ab0d622a723f1d323264a0f8c0b092bd0e7a22349fa463f8af21bcc27987170e3218fc24091c7192220bc39e83e310fe4c8c4448aeb0fc62aa2444c6cb15d20fcc3f18a8c8c7f16c42bc8adb1ef218fc54c8889235a2f6a444c68f10ea220c38883f30d962d7231fd323264a0f8c0b0863e8ed309544448c0b165615e435e8beb238e20bc416873d109e203c43f83c92296412c3308667158241fc65294690842290430a86290ed2334a444c2551f1e15e427986a919221c647448ae910cb0fcc3e646b18cde409231cc87f0d7a452c31c86b08fc719bc280d45b0d46409212ac05b05ce095460b938d0eb20f8c20083fd0a02310c0ba875907c64e349928c0917d22fec5eb8aab27d6222c3ff8b33187514066218c0917d22ca45fd8aed27d64e4c08192111112203c98e86c7187d095602d82e704aa140460c938d17d605d49928bd917fa2ab48d6887d0ffe2ccc61e450184aa016c1738e2702ea4e343ac93b1264a0f8c38c85010d521a343f193eb18091f8e44387370fc64e4c35d91ad0df619b454b47e3910e1cdc4458a9b178e2b7433782910b12515c47047cb97ee46b4553450187724b7212ac05b05ce1f2c60c938d0eb210041fe825518162fac4328ac7165e2ce458685890cda140435d87e30df5219635e86ef17b22ff45b7938128a213bc196887b233a492a3f1c87d169a213c363803716911f2e02d82e704aa1c6460987190e2e4e343ac83e308020ff43548c051c9e4fac44387370f9648fc58a47cba8a22b645ea8b5b12221ad63638bd08d531c645f2463f97ba249c56d425587720f2c96e8b1c80d714a4719405b85ce0954085806b03062e3431f80ab054a1b345ca86d10d8a44545cc8b97171e2d3c5498b8715a22e2c35a861d0cc619fc37984f3049611fc14886a900b51e8e148907c8c7f1a5c3668b950e2a0f8c05586d10d8a44549de8b8d171e1bcc2798b99169e2b445c58b0f0d6a0de419692b4830701ac5ce806b171a0b9c12a810b00d6060c26c8a93170e2e2c27790fb171e16c48e9449399b6417a0c1cb8d030643ec5c78b9d277a16c45cc8b8b161e1ad42948573020638cc23f84d9170d060e33d82a50dfe4ef42c687a30d961f2c9f184930bbe2e1c5c5818307c62e7480c82c90d0620b431f87e283074f340c192e68f974ef42078b8b170e2e742d8901912d61f2c677882d0fc72c445ab919312151f2e2d8868112d633123d1c67b0dfe16345c746838d020b22035c2e70216095403586c50da21a0c386cbed2892301a341c697054a1c541f186cd01561b4436286830e1a05a43d183c1154e2aa45448a8d27e22a923d1c1690f461f2c8be8833213e24bc8c58a8c8f972f4c5ad8ad90c162f423d1caa917aa096461c470d8da21b1488a823c8d071a5c152871507c61b443629115277a379c11e928b0fc61cf48be9253216d08f65b1868317dd01ae11e806b1815101e14993350f4620a47fd8fe280d708f41738255021601ac386840700d64ef459587cb054a2f623e5c4f30f9305a43e4470d847a2ff2203c2a5187a2ab45ec82598cca45f42bb847f0136415211ec23d05ce0954085806b04b21c3415284068e1b0964035857302d221ac417882d054a1ea4407870d11e61c742108e57154e2f4c33992070c051c36035825909e205a42b9886b054a16c4419909f0f962a9c5e982930ce2026c497847f2566336c38689868f9701ac0b48573054a1a0495c83e90ae61f2c3658aa9109b3f645ea47cb8ae62a347ec8b5a84b301ac12c93bd09e205a458d82a517921f264698f3084b319ec035857309e205a42d8886b0e7a234c446893b277a2b1426c854b164a2c5437f86810592177c1f482591609123e38e8bf6880f05a46028bc9153a1a042bb836988fe2dfc1e0830486cf2b746e78b1885ef0c74574423d85ce0954085806b047a2fb41528bf70a961a044fe423d97da19ec38083b90dfe159c035854b0b6246bc7fb83e916be2b742ef825880d701ac11e8c130b1a4da424a9109228e1bfc0b9843b0cf602b45e98e5711b22a9a11ecbf700d743ec11e884d00d643ec60c93bd054a50845e58a9f07820a4c17b87cb06cd0bde04d87e11ff6128417b8c0e86cf1b2c5b1431f861e2b7a18ec97915d501ae03590fb17fd01ae87d823d109a43ec60c82a521f6) (ReplayFast.packedGroup 6 0x15dc45a4117822e2f2a479d1470f1e0bdc479890b054a01ae0359421178d242e24d8117198215dc28991d3121313cc2788bec91e7451c3c782a51eba0bdc9598ff48927095c354805b09260b9a473c82f0ce2026c7da406b978e2c545e48bcb17aa1b0c0818cc100d51a9658c8bf906f22d7a289ca8b15522a7454d88e30d8601aa08bca9f163a045c5f744938b22159c3c791ed0e6a0bdc1dc85130d4a124c0b08611111220bc3ff871d17ce2aa48388bd489270bdc2b386a50bbe124a352cb25180a304c5fb91970d4a30e2249d2b30ace239ca3d84010226124a473c2f70c1a1c745618aa925e62f52289c6fd0b221e3c8f6873511ce058428948e39516040c54d45138f1e0ee42c886b50a261cd235acb2518262a9c5e988e317ed144e2b382f70de218446608889105e1ffc4048513178a2a5c5e486650d621ad2289c51320e240a45ee451395322a7428986c708862a92308cbdf153e2c745e58bef20e2026c0818610916b41c486e88b48c1b2f7c54f8b1d1796183457048e78bbe239c95982f719e9239e0898029004e08fc7ae473597d62cac6058aad11ce451c617822f183216bc1528bd90e6a2ff2473c5910b1a2f6460c92210b5e474a470ce391ac2069c7d248d9861e2b72457ce391dba06447d2488b911616d42d88c72911731ec2dd8caa85ef0bdc2da85b117b9222666085550ab215dc2798bc88317222444581a103163482445ced5030e354a444ceb71e3e065469845f1a63617c40d0818b1a4517c62f88eb8908f211c444819d031637ea444d34b1c6d211e75c8f2b032238323e0c7c11c6e3cac0cc8d5e8f831f040ce81a11a0d17c60ca8d328aa3123c5fc42f7a7f62f7a12bc6a900b60b9c444825707aa4c3c8f685f10aa24f8490087950e06403c1f181f502c2281c2b3824109ba00ac22986c70c5e0bdc4938c070e3a30123d2c71d236917c61fe93e08aa30f548f693e124021e5480781f50482281c01584dd08a61b1c9c0425785ce1aa412b805a89272b3c46d43f39ab24b047924351a34a3e6a15fc41b0752317212bc88923da136415f83fd199a02b4249825706460d441f944938d960afa1f9cc1918262a7c5e58c9b013635543878d4c857f124c8f684d9111209f495985f1057e2bbc5448ae915be2b64164c665013616c4279857720290afe379832311160afc1f9847f059230146188aa70b6213cc2f382910ce215421f9cb5b152e2f245e887a512c6092c14885b1203d0b264238a8d153a0fcc1648a9a8be317c4570488b8de630dc5958bd9155a30f42f383c7076517c658e8c1918262a7c5b18c1117960f1c1f98a7689271b1c44491ed09b21b54445435189262bbc1a88ae889271bcc19185f10d1e22bc6028aa717a616c4279829108fe026c3388493126922be38e8aa9108e2f52317c62f1831222e13e888b15d2201c575488b86460e449c092b3115e222c67d8c05154e2f4c2d8809b1ac1222e9c0888b100e2aa2457cc13100e30522f8c6f316562f645568c3d23be0f1c2f8488b8722211c1878b5b162a2f245ea83790b623dd2444c58d02ea4da2423c30f0de6026c66c8d55076616c41e38b1a8f971bcc5458a9d152e2a8c19685b109e61794360913f12691e965ec83f316b51e3e2c693ba8d53055412a847b918e016a0aac47b178605522a8d05f1269095e83383230f86095c952415588f63dec02d82550f1e11ec0aa827d06463dac354855100b60954173878f08f6055413e86a90d8e0f8c7b58c0918762db461a8aed1556092c148901f0b62305c9c692dd17ae0ee43d245518eb230242a88c170b623e02354c47b188517c604d8cd90767026c23f83b282ab4c8c0aa93250d8e0f8c2008175182e310c15f8c090be216c4a1945f198762db46168c35259a2bb223dc47b0be21b2c74445f188f61b2c825447b88f63a242f8462f8f36304a2f8d38108f71e3c2f8825500b618bc02d86a908f61ae638c8ae888f71a3c23d87191f1e2da42d883f30e22221c39b87ca88f71a3c1cd86b90e322da46098bf707fe11ea35cc719154d1aa699286c702ea0afc38c8f8f182615e435445f18f1e095402d862f05ce17c461e8aef155a0f3435c87a910fa464235cc7c7245517c602d83d302aa4c943638b6f187a2bbc6178c370d7217c41158446900b0f34554427d880202fc833827d0f8518be20080bf20ce1f0c991827d8c5e09f497792728f1f1e3c7bd878f18761b2c173805b04aa1e3c621868118122ca45b6832d0d8e30d42f38805080213643ac8bd7182e31a4331847f0aee13cc2d88161130e22bc5fd4805986a2db437885510ea6305c27985b111ee221c61a85e71fe62fea23dc3f308f646b23c7c78f24711f8e58e8b6306f230523c7c2e704aa016c3f188050e323e3c59285b107961af43c79094900b1c643a98c128fc72cac61e82e700b6095436387e30af219848a58c37181621d42f384f31052211c5b783fd18d2058498b922a8fc71d4c60c45018a022dba3b4c3cb165514065958909185d095602d82550d8a10149d286cd0a0246f40b08c09187630fc61a8c1709e635245f446918c3a3d8a280c2550156095402d84050d9a1b142808691232a15e43b493230e4619843778be715522bac61984810b5e0a44402469180b6095428084050d9a1b148de86d102c246542bc86910ed330e45f28be11861)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fc826449382061a92242cf2d03323582241cb9906f22d3a1fecb3f1a7d0f267948e35033235721d5ce8517cd0e966c781851b610e8e06888a886cb01cc87b406b866601aa17bc18d1c8109568f3805a812f063472c406b89e6330a034c8670e9d004e0358069002609545ff8097180e0d94173810b054a1b148f689091792302c54e82f723a50d960358097180e1b140358fb2812f09540358bff0de6301458d80130d6e025c085890906ca101436886cd221e2d84601869115bd0d960358c050e3a302a12ac06900260d94034801305ce1e3c085409780d61ca4602406b80d6095404b86c521062c9a04bc2550d8a0e8c03580970baa0e9487a8ab30e522fda1d2cbf9156630521d1c06b00d2004c1b2c5c70663442427242e9a0d62caa12ac255165641ac0354255812e01ac12a833106ca168c2be88ad1016220c1d1871f27d60ba45cc83e908862c8c5b543a382062e7462093810dea0cbc85485e712510d9648d8bfc866301ac04b83650746149c559833086cb01a412a806b012e0d9488488ad1016220c2d183a527d60ba42218721172e30c41f48e92874b22b4408880917b2320c925436597fa2494035425580d6025c12a8365105a203c45683a3924a2ff212ac06b012e01a412a833198321c846094255a21247b4198872117a62a9c12a8bf686632ff45ec8aad04ab22b48a8906e812f01ac00983a317be166c279856d0de609545f3852b162e1adc04b8bdb115a040c4058e330c8e183c19843a38026095404b93a517122f9c5ed808706631b445ae42558d8a025e009806b17d61c845f2406b812e016c1738069002644543628405230602ac38a91e727360ee432781610dfe0a9435a85670c1a13cc6608557105e1ea412a85af00d6474c2494255874a2b6a04bc09704aa16bc279806907560b9c839805b0f1e004c8f6873500d2403c38187010ace194c82e87cb23a619aa12ac0690756403c173907300b61e3c8f68116812f01a41d5900f05ce41cc02d801323da2502034c06907922ca2034c0691812004c12a8727180901a60098255074601a41e48097248a2e6c36880ab0d9a2db457690b51869025e2d193a50d9a025c60b90f9066230d21e4c06900260954033c6c500cd0e8e0098be9002609543938be486cf15b44a843318d120cc21b2c56d23510cc62408b79235101a6009806904a90ba6456880d2001004e00986d124c21b142028de70026498420286d108f61b3436280ab07c60cc417480130da211ec36686c501564984202872918622e5c67d8ae906ca2da2174c2e9180d0cc61988b290e4a2c9a198d245066230fc6038b6b15d630cc5cc86bd065a1a2c1258295106216049f990091096140a198c72516da30d45768e7517350ba623d86d116d60cb41988aa9078e231c5cc829305d20e8c0b081691fbe3052198c6d116d60adc5cc83bd05d243a40558aea85d31f7c40788ad17f10ade202939a84af0f04149809b0ce2404a009c257002636e215acbc701362a6a159d219215a2c3a13ecc9b1825059e1fe8758816f1a1432640978b0215b460b4013812e004c8768256812f025c12b801304fa059c24380690cf21c843808c13164a2fdc1ed88ad22d6204c574886511f1025e12b80130b4a09f40b38487012e4f8c39091ed182637a46c88569016d09f60b39109012d08b69228b0f078a2ca20b3c01304ae43b40b3801304ae41ac116856b0e422e5c6098d9109e621ac4698bf6845b004c12b809702ce41ac8f6822d18262a9c5e983c710d219c404d847f105e1ffc3d484a5084209f457490670f860c344ae82b3045e4e54614427d878e1bc4347829125a60ae429c8c28845b1c8412b41678026095c116875321da0f6c2e385a502ce4a44959846910ce17e408a8afa845b12440098257012e4f8c3a990ed02cf169405b906b0b4a22b4405872111062e5c49d8ae8816f0d9c5c5409784ae01a62e3871a8027095c605827d1832166c2798501155a06d48e98bd90d52436c5568c0b09e6166c61e91d317b219e42438b2b097a0f6c1cd916b15de477c5fe82910b3615b41e389451292149c3618103115a38cc408880b102a121424187a90f62213c41487c500d20ad415b89f5045a30bc115809702ce004c39885fd0fd61d6c30a8629016e30dc17487db07f109f65958257181614041e48bfd115a20543bf880b1ff620443d481030afa2ab41e38c3d04fa0f6c5ce8ff1065e0a4c28f8bd907460f8c3e3833102c22bbc10192e684fb30f455681750d9609f49d78aef0f8e2f621e4caad1656310c2c083c9122221ea280c90b173a2cac19783bd0dea302c12b8c3d11e630642b684f30b3605a464f895113ea0f8c42e882f105a20cc3ff909f07464f2c31e86450c962bbc05f842328162f64186849f0d42108430a8a41185e140430b89298daa30da479c8f312162e7459583bd1816095c2488bfd27c622b4577880b1ff61b2c8624911901e22b45fe490ba3da23ca3b4c769188523ce12b86a98b8e4782289ccc72022316a249ca9b0ae6144a1d5c6a90926095c02d82e70f1e47b41d58734916b2f4c444c71d17a91f2e3788b1517922f3c5ad84f319c646a2335c7cb15190eae3c782f70de20ee4479816107520eac8d29147054a1bfc4a086b50c9e045c6608889105e1ffc45a8a97178e2c545e794211c3a19ac81d8ad8916b) (ReplayFast.packedGroup 6 0x6ce2998522824b0494592409380261b5c04941259872304c5cb88d517ed024e09281b303d22054009886b0d92024c36790fb041e058426c81ff27364f6c08a9381067a177c470870f0e6906ce40a886b0126004c092820f04221a2426c811504061b2487d86cf03e2155c2fc81b283e3004c40a886b0d92024c367938121f60494107811504221a2426c81f10406159c2ee81b30e9e0b54717870f0dfa09440f684011c32148c260844b083211349768b3f24061e9472b8f9e83674e0437886a50fc633ec278880716d62f545938aa9065a026c08186c3078e335c3bd81b283e339241ed82b303fe201c0f88e2e8423004c40a886b0d92024c87d86cf23da392440384d903fe48d438541f1a46a1f8a092c09310d6205426c82d9256608440b081f10026049490a86c921f61b3c9c0833d090a0fcc2008a72867b1a943f18cfb100e2f54593898f15510b660f8881510d6049433d83d70bb61c12108c1f1102a21ac0929215012613648f692b30bb6106a0f8c013102a21ac09292150126136436490fb0d9e07fc0b081f10bb60f6c0cb41ff9c92201c9c08de70e162dac5fc8b9917aa1b0c19684f107d24e620f8c8150cf6004c4358125242a024c26c90fb0d9e176c26f81f108350496049886b102a136400986c921f61b3c2f18567024a47b495981ff234a08440f99381090a1a943f18cfb09e2201c5ea8b271552198c04d9015092651f2108c013102a21ac0ff91a50126136409291ed25661b242918419089a1334236862d1bf20ff20ffc09310d6205426c8013024a47b495986c90d6e4ddc2b4908f06461b7c35490f0824b21ac2f185670126205426c80130d9243ec3678e49100e049495983db056608448078161234a4e8416c83bb1aca2b0c4f2884d1731049600980930d9e205443586c91c92201c26e84df0bc6136487d867b03e208448d284f5086a07fc0248127024a07cc9ee8c551a161a4c24c88012406309c6ba41ff8a4607fc26386288423004c04986cf102a21ac3648e49100e136487d841d211e33d49c086a50fc61c3c2788de716d62e645ea86c3065a4cfa0f8d265262a160434d840e8127205443580930f1e257a049c86b102a004c049821103e207942f08523054a51720f8c013102a21ac049820f022a1b240f886cf23da177c33582a5241d0b665a28c930a262aea16acd611dba063471c42519c62356c0c68ed883e3004c367801310d6024c10781150d92177c9c0852b1bce1c2c2da8fe10d4a22ba049c0130d9e004c43586c905b2469404981f105b2205497f867b0dfe21ac2ed809283e3176c3e085fb03bd024e009881510d60b648d281610d92178c16d85670b2211441dc86fd0756024c8f693810d6a2b0c29e88070c9a1842049c251234a392427a83db03fe201c04981f1098a0b5492f82c3209e4e045b58b9907d20cf2128c1f30752148c27a82508757469422883b902c229cc1d591ed0c5e4e0435a8ac30a7a201c326c4f10b6a2f548e98aa887574e043858d630756121216cc01310d61b2416c92150bb6193216cc013102a21ac36485e30ace164445490050dc24994959877903fa47b4237847707c61b4c89e82d91c924e0459f8de71c762b0a454c1f90a46037ca2e48918da22192435c0130d9e1b2443247ab87b621da344c4d9241d120e1d483da8757379c1d586a50d121eac2414869964e0ef45cc48659b72285242ec6c910191cd639a8f9490971b7c29842d9a7021f8c1d582d90d49211e3688c4a8c9b157c32684a88d6f424435b481580261b2440a48318602358a40ac013101b1b3c625441da00a07ec0fc86cf0dae103c91680df05fe401490a852308d2490c20e47db984639ac60f47ab877a0a543d54485890a1c3ca2c43c98dba1b6c1e441ff89ea07fc29184cd04a311a412846b7a00a1adc90a87db0a45202652382d487770eec5e045698ad2523a3f5cd1313d91f6e36992488f9737842e68ea11bba3e4c7b680071ef91cfe1e0873e8f8b06646bf47b19ebe3dfc1578d708eb3178c2e989008ea7061c6be474f8e9e064c0d28dfa8e9f341c0c78d228e6b38c40d38d5a86a30d443064731822a044c03792708e4f397c0d28d82863309d418c4725912236ea280cd4d03423c6a228c39115f617ec1f9c3f32626140220ec6d3083a114432d802500520bec91480c48e3f1c9438f8d328e4b06240cf8d22890b121471c45018a023c9238fc1931d711b8684785fb19e91af612885228b4735e40cc8e52828f051c2d142679dfa3c2c1338efe8d6f40148d281f88d5346d461c42f79ad20bdc77146a19cbe3f1c7e846919cc23f4c27d8fc88d132b24a068aea8cd73fd42fd8557a60a155c0ca81911a0d155e69181a71bf50b5614d855705a90cf61c88de7167e0cf2326c8470bf717ec3f14629a7c6103a306d0851eee487c51145fd822a01d403b86d30c6517ee1d585b5270117e63f185730d49068e2fc81a3033a37b22fcd3471d3914e606f85388bab3a0c7908f2d1e26001c6e545a39bde384c09e8dea8b0307fc0fe812726a915f6370938e8ad315a468681871c0515a60cc81851a51155e8e790490601089e79982271dc112962528e768a731334964452b97122f9c64c8b5c84ef09dc9c7451f8c5217ea281cf2f1dbe061471e4501943a3832252cded0332345a113c1871acd088e111822684ff)) (q (ReplayFast.packedGroup 6 0x352c8b483490c02199c48886fb10fa1ffc124813313ce16f423e850503a909266a583d3254a33cc12442878b8e0554a0a81310ace01cc06580eb01be03946a2884d17fa172435d814704ee352c8b482a3050e04cc4f383df0b7a20241f5809285470f844048aef18162dbc5f583f10b7a024a143c6d90b8e1b1c22a8035008a092213bc3b915f6302c2de8bea84931b1c6a28cf70db2352c8b483d30cde477c37d830110fa0924715884f0dce0a7434f8277190e418466940ed8b8e05544b18c4b0d96171c0aa84dd09be165c076928d08223f7c0afc2db0a7e4ce421a8287011605ec07b815f07ba2b3449a8afa82bf0e2c376815f11e90a1e4038d4b07ba0e2c8b986c70dda18c465085c90f6503b62cb8fdf0b8e055426e84df17fa1aec1e685970922159c16d853f01da44ec8b5865d0df621ec43f87bf0efa0a1c1518bd910d618e2151c2a302c20e2c99186c70dda224c97e8e2b01fa06c48eb8bd8850f124426f913b22d62ff426e83cd07360ea406e8e91050e2f644358afb094a18ac1ff81c30dce1a7c79c42878716111c37682870bea0dc2076c16117fa137426f83cd1a9645a40768bd910d646ac43d87bf0c7318ac1bb8b6f1b8a2caa315c6ed02be185462a862b21ad03b61c580ed26461b1c376869b11263faa1e6c769079a0e2c55686c709761bb21d2c3a50539168e2d18f488267323c65e8a6916fa2ed438f909d116504b609987eb025a1dea1d7c513075e171c4c788ff0c7120062dc87358b6a294231ccc4b0ace1b2c621854b11c230ea1d7c5c70ace27ac26c8639075e1cd474486c90a96200438c888a875f18e44f584d90b8e0ebc39ac1550c7f1b2474443af9d12159c36487190e6a258c8c78cb917ca4ee447d8aa70772324414f83e3075d18e64f584e109c613642e385670c7e263c625928d0a961b2494b86388c7f18fc4c7c15511ff1b24625463f9896159c364854b252e263c3b4863f14ba294c47f8a828c7f18fc4e1498f87161bb436384bb17fa263c51f49eb8a96165a31fc73d10fe18fa076c41301da4c8c8ef89eb15de0fc45b749eb9da244ec64e466f8cde19b455849e796ee311c5d4866d078a33aa4edd2990a4500de4ed83bb1fb620bc39e884f10fe46b44f38a0d16d229f401b8a6293cf19848a5872314264c8c50449dba876296a4ebcbe70e462f924eac16512a927268b381070481200638c8a391002059480b882b172d18e651f89c30e7a21fc31c8d8d17f9270e0b2937d2192323a4c7d3b91559227e44f900c931b0f9c8c2498782ca285a4c2cdb5136d25fe536872314dd25e68e692e892e34a7c540496ba53e28e21b4c16906d1258604d896092c728fc4a4ca390e3228f23d2c7a5270124d60ed84a48053044c08a8029129122a6454893492a333242d98cbc929301dc21a49458d5e4b8a1d5c48f0756287a16ac95905a92506a408ebe900b201461f493d81ee2bea49dc5690dbe423a49accbf0b66332a495ca670b6229c2494cc6f0b7e292a48dc1651831245e6048bfb16da455c61a8be909de44444e24911988e315c6318b7118c231443499145122d242e1ad81190a7e3a0a480c88708fe3162358c6b1105d23ce0b28a2691db0fbc8d748e18d021c6451e8b6d182e30241fa8165257123462e386c502a922be5dd9328915b22b44f085b313cd22b62dc85bf13b522a62dc8cac90d748dc08a8113234a01bc0108fdf01863512426c84d265a071c0e18da6909b45dc7a84815810e26720f8c1f10ad1201e1ef83c31a9502ee5fc8103164d02be057930b00e202ea400c3c5172d1fae0998cf48fc70fd45b647d18b8231d218fc31f15391f0651281bd038639923d2ce8915021c74542470b836e1c2c73191fd1ccd1dee7378d1d030e3a0a2fcc5f9187227e438b89f68bf317e47fe40bba4ca02b40578301004602ea3bcc1bf084a024a0eace731c2d07460e48e6283771de40dd81d5039207746d741bb8ef206ec76281d11b951de63bc877b1b563af23bdc1bd038e36ca3bcc1bb1e851d8e992929a826749940998d448ea726241f789a08e9f17042df89c88127024c6b9468d8d021a344e54133826242ac09945138a2626f239ccbfd17f61cd638c8bf68e4b2f645eb871917a5070609c81c08e3f161c81b470b837a456235ac13b0d69086e2f0821a83fb31240fe41c183821f42320c64112e11c1609e897e8dc311d468a46b787ce23b235ac26b23dd1a4e2de90588d1315b470d466b87de41d2326c56d1ec918a635f89d68c2307ac10945fb878a2e622fcce890e3a27ea2c0cc79065504fe09f87628a7b27544f5842f138514ae1cb89b68a2726dc38c89ba8a03004c10944078782101a27dc06500be13b224cc4991dcd131e07c8738898b0074030810e893334bc0cf8ec6892709ec1ab43b7804e043a154c3df076e4244154448f82ca058c5c74109a4160422242c4fb11a111462808f7e889b061c6a340979afa025c779444b86de104220ecd971471100638f93e687fb283c51d837914310fce39491b48777402c52643ab82d228c21d2c69f28d90cf61d28dc085b31d4c7a742cf859e34240ca8dfc84b728ac04f4227844e3b040cf81891a51088e111825a85ab44c40b8802c84a3123c5fe421185c60b7c39241ff9aae38b40cc8f228127392c0cc8f428027004c04986d70d920e420f8c6db0fd5) (ReplayFast.packedGroup 6 0x123c2dc847f0aaa0c045cb91a10f990c062b3847f0b1a123c2dc855506021cf44468833213e1a0480683af23c60ee441586cb169d0ebe36583a5969e206c5464301971646843658b5e857326f42c6859117b20ae45fe8c3d183231045ce881b155a4ef446a8b2a85930cbc08191b8857328fc5fe8c19173a23f49cf8833213e45ec6424211842200d42c882b9134e16344c489b7135e26ac2dc868110b61cf4446900d0e3a267436589b8857326f4108c035042216442c68bd91796164415c410787aa041c13b42b98ace28a45e98bc70b72059434091c90e7a223445a900d054f1b2c5ad42878c421b8a113c5c906a9084601a82110b1a164411383d707aa1bf45188a9f17de2c7408b809b020607c62c8858d03e20a9c01392cf02260a1a153d2e5047e00a483b82879a22340c0de8d00844f041c80791ed04ee045a108c287006a16442c682110dfa0f541eb8227054e28e438e8a3a854f0ee423f85670b7205942aa882f105a20cc3ff880f0efe1544278828d08420c049728023004e4b3c056811319e9089e01a83d7044e28e450182c90d9228ba113c3d707aa1bf41dc847f0b2216342b385b902ca1554417882d10661cf43ff87a9101e1dfc446822709e20a342108301272a147c153822b0c8a0ae455f4301853a476c88642a788424b9415383e30e210a36278896121e62a2a113c2b528062a6a108c58d020e403c11391ed04ee0e942dc81650aa2403c2c88277060230e414681f1234a0842180c71d18562aa48088b2684ef403c13b4227a01e16348f6822706020e96516838f946a280c8088a0e86031c0432994530b720a3214eca8b13ca43ca146c59103e22bea143c0350b1a30642b38bfd147e47b423f81651d3620bc3ff9405155909de1209200844f1b2c4e44045989a29145d08c5b09e216e40b283ef12aa011441993bd213e4b2c596421f86d21a742034211a01e089c36d86df0932100423b92d683ff291438e8a4283e347b49594045948a01145578833213e3fba096c833213e20ac7f7909b0772403c5514045989a29148e58c5a806b00d40224037933a26849f789b4806b00d401b812d0b8e05c6367805a82bf022c950412d8da202ac36686c5080a1b3c8f3926105b605c4950923b24e643ac03b8075282a053c3198261095e4db44c2807700ea18cc0099323043e04b41e481ff1aea3dac1089442825b30e48da8c2703fd013e3628984806f00dc022c15f130900de01a812d006e013c2c586c50da250543678131008a25aa046c6c512d5013e01b858b025a00d404686c50d9e156ca0a903f12d638243668807109a013c14d81f10da21a6494a84e721824adc9da829d050e467a046c6c50da2423470486cd282a418c4b5804f909a07c42738477009e02320f8c0eb112a02361d28cf6806f04b401a803702be09dc2cb84e3095612d425b808d0d9a25c46a28c3f246e07c4146893a84ef1b3470486d112e230fc180807704ee1b3c29f4301a0c638244268c3f0db609dc23b829c806f04b401a815f006e05fc2cb84e3095612d425b8301011b031c061808d252900de0af812d006a159c84680c70b2e12bc25584e1096a12dc01b830192d6351491b8cf5098616dc4eb40378da2423436683af0d9e14fc97683cd12fe0eec01b83010b5e0e3a1e6c62d04ee467c14e43af875a1c4c32d4301949e16bc532415f8d8a00d2096c0350d9a137426c84df0d8a1b443679261025a3f7c8a4815f187e0c0420191a68603493c13b8a3c82bf057c92c86cf24c23f7c8a486cd211a493ca208277909a09dc36d830082bf1b3c93083e302be1c342b38bf9173245945b5415f98721b3c9308fdf22921a5c36691c5211a4604927929f140e352c20c8453100a19dc0158c0716d630cc575862d167e098c747413388a6223a096c03524c21b3c36886c509b213740998c1724c21b3c34b86cd147a30242d9815f025a0a8e08c8b6c82bf0b6c83b92cf22f2142449e802c82670f8c261815f02fe0a8c099943e8547301c51d85b3025a04645b5415f82be0a8ca1f438f8e46298a151c15f0267510439185b316d20e3c099415f98724a7c60384f3187219842b381650b66432439e887f22962f545b58b2723a60e3c9928aa8806b00d44dd815f0b8e263a0afc0351376312c36486cb075e00d41518c170b16057c51e87e30fa20f841ef886b0fd60b6c29f8093079a10421efc38d07bd0f86098804505b61724049916915f50f7e3e886c7122d057e4b184df09ba0ebc01a82a3182e162c0af8fdf0fc621ac16d83e115f6333c049415f87161b1c3768fdf05b614fc1ef841102be0ee41e18353224e12e21efc4bb07be0f862df8c0887bf2f5c6048b6d15560464a1843cd8fa21fac16d8afb07521de40ea83f516f6040c585438f82320b6c29f890b1a3a3a940cf91791d3d0c0689c829c854700d462142878a7e382413bc84d0dbe3672124c74b125104ce08c812c81db031c17f8cf0806b23fc1d780350b16389c60c40358a26171c0aa8963189600d42e381550e323e3c36585bf16d20fd408c812d05b614fc4858d1d1d4a067c8b48e9e806b171c0aa8963189603b41d786cb282a171c0aa813118320a1c27386a700f211dc23486ed071e1b1c022803517f901162b291051a8900d635d86d9006a1bb4a0a81310b8e159c16d8e090b922134022814704ee))) (q (q (ReplayFast.packedGroup 6 0xde460344e18d864e1226fc5c70fb50efe11683bf1375137634793c2877f08b426e83bf1341032625e80c911bd1376116899689ab13c423f915489a3022c6a543df8d8613c419683de8373351491b81b889773b14772819b033e381c6969237084a35121b4c57706d112e607c917485ff45c4364900285f712cc9ed401983f607e491982fb05fe006225bc5470ba512960098996894705a434488f90d5e1cf44be864b0c861f9224cc1690ada2272247c583235511ce00989bc88ab115429a83f088ab14d41f4444799ea45e457d44379a8a22f2210d1dd07ea0f9c5ce425584aa060a205c08718711006367809f07e300d42f14109821221ca1f4c04921fd0f8688584d487bf190444f43cda01e478c5514183830605521e4d1ed11621e541ea86730e064c3c2c689c886ff04ec940837e86eb054c1aa430f86ea20c2146c30f051a2a0a10fc577043d091612280230159060e0098785030506f657686b903790eee23d8154837b2bfc38c8aee837306e470b8d8b03a637d20dcc1bd1b2a06e470341bd838e06f46c443afa08a136420c43a583f207ec20580c4872726444d288f317710e3e26881d1183216fc5ff428d851a2542187c28d14c616fc2d88a6c851b16e42df8caa84a3176c01a41d18b7216cc60541b7836e0744385424987e206fa0d8d29704924a5c3a585b10b7229220b8cbf5178e240447b416d82561d941aa411787ea28b2022c23d171d00d601a858d008a045c0af89af0b8e05c4009415f822e00d42c689af02be045c01a858d0c5d057e0228117006a16442c685c704a2004c9de879507aa4f84900929b0c9e194413b930f03ea00ac191815f282a172413e8d0482bf137492a84d4822f011401a8117051a1644362815f0da226ac0d889a082bf1b4405584050d9e479c930816d02be5054097923a851b045c18782b9061e0a3408b80350b221b2c4d586c9134e26dc4d0899d135a0fa4341430f822e26f2146c117051a0c064de82b9936e1c744dc428d822e011401a86cb0b22269c2c68591051a26f436491ed136e26ac4ce85ff05721a046628e4d20ce15043e142b98d1a1bcc4d5899d121226b44d48997198a1b0c19692570d8e26d2146c3d52402403c0b084470456269c4d588971365045e02280350b8e004c08b817182e208fe1ea893e825b08fc5c34117806a1644022828d0b8e060c08b8bd9170e2f4c09686cb111104b6929812c851b0114009803507aa4c3c2c881170ace4f8490083e302c22f645e98ad9124e1c745e4812d8d922f5208bc045002600d49de828d025a011408b85c703061b5c57293811c92206c28b429d8cc619c4553428d808a045c2e382518d92060a096c0350ace011408b8013277a2e2c5fe8bf715361a041b441178ace00d4022811700260f5423f91ed0e024804807865d02c2111c74d822b105e225c3ff906d1545045e08b825117f1045e0228013006a0f5498781b50b22171c2b386d923da1c049f09201201e09dc191929b07c607d40b08447005633cc21b832317fa2b7454d82b517ee2fcc493830f1a62353c6a8842b1045011601a8045022e04b211fd25317a904b6368858d025a2e3c362823c825b04b4108c9ab13421b4436281b1902a26e2096c5670b2204b40d88bc7162a1b0c3688a29170e1b3c5ad8e47179106c62b385910da204b436789090362283c50f87c9145906c64848165262e20b4419880f213e06c410886c51bce1c3436189211c8e2daa108cb4f171a33b43628b9883632c645af8473171504b636893bd025a2a5c5e384f1170e1b3c5148b5b05263f742d98bc8825b1b449de812d140606c451c881b143d06c69de8a031442296450d81690e7e1a741b4412da77a04b40d881651d3620bc3ff847f280a4ef4549808703e31b1455441b1874a2da2096c6cf025a2e2c5f6825917ed04b69de8a9a822f00d4022858d022e26bc2c881170da247b44c489b7134e264c4ce812d211a2652096c47f0cc61bcc187829107e241f436689b4822f16340968a310b1a16448f68107025a2fbc54f8b1d022e2f2c0818673013607c2096c58d0b2204b451681b10de647b40838a39141e28a408183c701360e3c33980af211229fc1918a0b076633643988cdc836347b4501412d825a05942c685910ace084411f81b10b661b3c5e441b1a3da041c2788211162a040c3628bd5078e2f4c2a9882f105a20cc86f880f0efe1ebc879892103622f3c2108bc9012a19cc057913d0bfa33d211fc1650ace11fc4738e9a842313c48f6810715162a5c74d882f105a1ffc40787bf051a0a74210900f272a0ee4368822b151a0cb4a2a412d8b1a16448f681070ace2fdc54d8bc7056a2c641e3847f025a200c3d687c7211a2b72096c665094504969028291072502be83b92cf047d011601a8211057201143a980350b2216344c489b7135e269c4d586810b723312022c2b90b2216340228a1f146228e45168a2902d2206c79884f114064ef44698a0e808b16442c6804518261e6c3408b8f07de123c0578b1d0cd61b245ff40af971e2f2c0bf93bd0d962a7c2088b630136005c69380af15c101162c6848f0b22159c2dc812517a62f1c5c391c923422d6c38e86cb008904962dc858d091e159c23f85551066427c1808551075e04945cb8c39277a04b21d7c71d1732206c4158aa9277a21a2180c5670b1a) (ReplayFast.packedGroup 6 0x5c21e4c72117f90a461ea900f17e609de13b8bfd0a122fc45f78107211a197c2f485e50de62a6c56e868505221b149c88b19079241e442083b910a641cc1f94107a7c21014083450d91b22a6a284c27717fa1b1427dc72917f109de390827687932a6c4ef8b1884ef2fc4561865f17de0a945e3847f04ee2a6c4d5809b0aee004c51685b920aa10ea13bc2a50d021c245f783d50792041c13b93e10e06480494d8323004e0f8c0f4856702c200d495c8535248e0c7c68289ce87bf16e41ef44e38e4e3ec226fcbc719da2f22254d21523ea00d221dc16522c1011636280ab09be2e6c21d8b990952142c36884e3222a05fc27d85dd143e01145a98b511336059499b4045808a448c5c544fb806a027c5cb44e3973233543948b9688772e6425486d1228e2d3c4d08b93143e126c5c584ef0a5233b42c28f3d171e18a430a91150ac608ac10b8e450876434a098c1310ecd137e37b87f689973fa4262c5df04a112a63678b8c892f05942bc90c8891b28ec1f78b98831f063c79b446d8c0e12a407e81b8888b06a46a544379d7a063c708441fa77a004a200d1c90aaa0fce23f8bc687e3304c2dc8a3887d70fac86c8a3e87d30e1c11d83528717171c39d8cc90b3632f2051cf451e42035469e408f8cae194c06f808e80930124051401b80361002192c01b07e1057e00d815e806b006c01a425180360942185c01b0eb9085600d8bac8403006c1c5419d8036132a054c01b18a9021e00d947280f7006c44c40658036270200ac01b0029018e00d849680c3006c4a6405f80361fe2026c01b10d9012600d848c808f006c81e402d803600b201dc01b00f500761e0803a8037018402f8047043a011c024801b00be0194367801d00c2018c97a8a3301522322023c049008e013428485db07d1013602485e107d101260ce80470036229c030805f0092087497a40498026171c9f0805a808f00740238049083e24e2024c6cf0d9a007402388cb09c6006c02f806524c2443c36884e72162151a023c93909c6171c00d88a700c2017c026804900c6019400992f5040217842ef84370a4638040aa88d126460c2c19288d7088a021c491401b80be019400d84eb09be011a054c7211199006e0ce85c707e60854453806100be0134024806300ca10dc70085410752006c273907302aa4ab4625401b914e171c026804914d6006c2ed87010b2d006e00d88a700be13640548550886f171c453805f00ca05d402d83e92162176c7f484e687e70854030805f26a1085621b806100be087421b88a700c2017c02680490b8e17842ef852304aa084a0cec01d1179011e2368938803b0fcc00e81b500c2017c0238049042a3514262819d05b615921f9c01d0a2206d4030805f0036136405485b1098a0fcc109856487e7144402380491a8a177c9b4401d8a2201340238049036a018402f801d00360fcc44784fa87e7006c453805f009a14442fd84d9015229ac023804907e6148c286897312ee16e44b684c50bfa4afc2c685168bfb0134024852312e6177c37f85168a1b013428885fb09b20fcc45380490b7e255c4b485850a1a177c6548fcd0a2a3aaa286c3f3009a011c024884d1cfa143428781c71b4917ee288804d00920fcc29184df0bf616fc2d389828bf725bc2d689768a23017c032851109d517d668e81cb19fd1446032805f0bea139a0cec8a7098a013402483f30a46011c67e884d115e067427c895b1e9a144474143f387e60184032805887e70fcc2fad0b10b6306d4030805f003a006c023804909f705f41098d4487e7006c453805f015206d4023804907e613ec2ed84c5257d165e29181548acb229c00e801b036a05ec023804916aa22bc57d819907521fd22adcf510f8a396a2a9c1c31b8510de023804903f210da2a8c4c51f35151e45388bb118a230445f88b9219e230a085c40502151506030805f003a006c023804900c601940be923b1c01147e1738a32886f011c0248436876b0f5c1da45178e3225d2284c5e300be1bfc53586e08617100c18544d58cd21352271d1a3127111b64a587211259107e030805f00c60194466871911950c2e1858ad321150fce02f891c87c347fc5ec431d8b8216dc6654225937217ec61f41f18a1200de36786cd006d021e74a8f8d0a1e3e2201bc0ab006e07c404f83bb0d8a138c34b87150e0610141dc808708f626544d089b90c1626d2043c5c700d2174a01bc1f1010e00dc24882e70d2e0eec36284e3044a0ee43948517186508963288878806f00dc043c6c509c61a5c2e3847b0e2a26ac20289a1010e26e201bc1f107761b1434b82e702e600dc339862d167e0c8c03483f31f2217447914173a0460f8201bc6970cb60b9c0f892b30776027c36286d1083e4e947ef816102e60894301862d025a432c18e8b3f1b023f1401b809b13ca0ad220fc59303e30eec36281f1054a0b563948cd483e307c436282b78d9a30ca0f8c605077619e436284d909be147c1dc81f11372004c1e08b990e0e101457e82d5056e12bc236841e8a3f1b1434b84e30a2f1c54055840515d61aa401d8b9889c7145c36286d116d61ca427145178da22da215bc2b7080a256412083b087770eec284c8c70a0b1b4432444df808e01344f184fa87771b1446386d1234e137c39189b90d9e0eea271c6d10d9e11ec4ce44998b3612621bccb1b16c2)) (q (ReplayFast.packedGroup 6 0x7941ad809501fa00c43b7814910e60aec025404d812a03f4119404b840e3be2004c0fd012a0bd420d818d18be00242ab804b06be39b40a680e901fa025410e841a8013025407e8c5f03ca0d6c0d282f7083606340ac82370426041400985c7066a0d2476580091daa4c2402682890db214ec3628459012e060c0a1850b0a620ca441082dd0ead002606682e304de0abc0044237812a08ce074841a8097025407e8c5f05ea106c07480fd012a106c0c6855706be39b40a6835d1d9a05040f285c7019a00fc1ad80310426004c19a82331daa012c22c849305ba4244477805b0eb6142c29990b90e8a025c1bd85308467033401f831904ea0b8c477875b0fa61d141c284590c4e0a0477c41e583ca06d407e8095031a088620d80db06b649ec109902b029a155c736836106be3b3462f82fd1c5108562f0809683cb03f404a818d05ea06d410a81e51cd9085607e809528ca106a103ca790a1640b2102c50f1ded07960ec8ef683770b1c03a80850b9236f41448e9905063a1c1638e9d06720a2c258915f1d622c820d0c90f0b2905f61b68071205501562378434808708840198269008603440be80550f6e08dc3c9879d0466186c127417d84e603441708055062d04f610a92a722da108c52b40078baa175c7b98de31d5a3e2c0038fa2806b177c01a412b8d8e1b4c2a2405f8516017a028c47500a1032e0f284b881334734195400f946604ac10b800f0117022c04c81c3038e34642128da0813306fc2128d7281173d0c73c8d3703b210946e1400f842e04ac0cd80f70db228cc4d8802f05d601040d0925d03763d0c0078f3f03b204f42878dc30a5e022c412817d02f60814941898101960264738913b222e0bbc9ab84cd096a148c5e4420584ca0814793903110b21b9c4ac8f6104d90816172827504d6256473891351e1906ee0178207040a067c0e18fab037e3ef48188f97062206ec13a826b1f023dc417992a88623117444d8fb8837701040dd9020834304ac1758a3313620c440d081c31f7d0c460cd89b1042e0c44818812b05d6010401780f70db228cc7a1800f1e4e49740ec813b05ca3cfc6e1850f01164a0c0be80cb1fd2445a172c27105ca3c02188c095224a4472175ca331d4a1b1436481b7980216fc612419b842e28cc4d881b7246e066c46d41b7836e28ca172c27504d63c6c4378f0c83770464941419b884a06ea0c4c4370312066c6ff429d984a0fdc1f783f515c62e448f98b6485331b1466a423b833a05a42bb829d08fe0a641e08a890476477c3a183ed0d561a8c3568fa08477067414c83c1154e2a241cd83c3077208ec1e64299833a02dc1b482990d0a1a0412c8aef0d9e0c7a14cc19d016e0da4149809b08fe0a742bb816915d20b941d08fb50fc102de2bb847f02d20c1414e8aa7016e2a2211dc2950d0a11fc0b486f50c761f8442f86d11519067695d89b6814b067414d867d05ae0b4c052823b00750a5e2e085bd13c1013e09f804f0a250a4617581190b7a110c4a2404f827e013a13bd41528d504fe09f89a908fa26e45c182770d9a1b3c4da8609135909de4d4813f1706126c13b9279135d09de2d786cf135904fe09f86ff0d8a126c148413f8d8a0e5c362849b052219cc4d989a90cf6264c36289ab085e1afc24d93a10b8e26f445288a1052e4ffc27380cb01d2178c13b86c9135e26b42af84950b7649742278fc31f0a3d247298441062204fa14bc4770d8e1b244da89ad0c2e16ec7e5429189ca37540af41af8a421b2ca33415f8bbe057a080c0ff17fa2cac0808c3d035e197c4de8c4300260f2c51f890309b22faa0d7c71b020303fc2a582a502020ee478a410181fe0a945958bfd137a309400981030c9a28fa07fcbfd17b215bc21784f101fe0a442a58101134a004c879839326b6202a080cbd90ade10bc23f84f109aa0a44360829f020220bc416873d21be203c43f8ce9052e141c19f8575035e27fa080c4d517b215bc23f84f107e60a4442d8e9b020211cc14f842f0cd2262487988b710222a1c0d7c3d70cf6441a080c54b02ca22b436989f30c2e27e207fc3f3052203fc2f68101101606bc62889c7052f13c42b990f2835f04043fd83f301fe17b42f5847f17fa15bc24f410197fa0a4419786c10bca1bcc278874881ff142432580ff1052040462889c709e215cc9c441018a12192c31e84fb17f903fe2848297053218f4148832f07e61b0442087770f7a14342f9895319d210ac21389d912ce004c2bb8169077a29741a28341020203fc13c872f035e1cca284c3f30a1213c42798c8f0d921b4c65145098a120a44420850d19d227649eb90a122dd14363de832f18a2271c1de94548a130a447fd916f138e0a447fd916f08fe19a44ec84fb885e15bc30f44d5937a0a445ec8bfd20222ab21f9c3f317b113062d9943c87e72ff4217856f09e20a445738849102643cc4de4291965e2ce4148882f1d362664009898685232ce4334856f085e11fc3a642778ade178c29284d482e322245ec40af815e2fda08bc209145902be8f68117020e26ac08b80af0d8a1b4435240af84ee2fcc00981170ce6451c0b884fb17e20a9425480af0da20e4484683230a1a3b3c71184c1030a483c78b41718d8a045e5fe8ac304ee2fcc5f7829117fa045c3908bf0822f0a948a386c70ace26ac00986cb16be28b408b85b902ca) (ReplayFast.packedGroup 6 0x1ec09d80f300820cd40da85c7006501f62e3805f0be218340088009011e025c0da801303ee0cd41a7807b010e0104079813b0067037c050850b023a1dcc3d080b5018a01f4076803f05e2062c79a80328143042c0c1403384e200cc2e3876d0ee21dac85987890e8e1164273849b0142082c69d40ed82760d8408d80cda49a1dca05ac2dd05fa093401f4097802203b4047c011011e025c00980b503e2007c1dd40b580be183400884c9074e48b204bc6d10dae00442e38183011f133c678808f0991017e008800901b6054c0f78212802300240088d71030e3d0406d81530a0200440048d71030e3d0491b8ea301e6054c06d81931f520d3c1a58f9500be0d6c1b08f6f0426002491b8ea3027601040a980db036a3efc05a811d012e0edc89a40979ebe09c46b88f7f0f62025a05ac50b0a1e14547dd8fb708d6184c12e409781aa1dcc3b887bb13020c6c22c869f05023f0202fc011001235c491b8ea303263ea41a58f9502760d3c7af8271066a03cc02f81b52266243202fc0091ae2061c9a08f40807f1134788401180220024306803f271617c201fc011001200fc802807b01e6017c306837706be04ec69a87730fae02d404b838304d609d40c5886f089a44da04bc011001200fc04b40b58022002401f900500f603cc02f8d350ee61f5c09d835f010e09c41c180978dbe485416c403f802218340048335069e0d2c2f8805f010e09c401f923700f5021e78281871a8501ee68d81871d01017e91b8f5880af48dc0fd40118012036c0a98011036a004c0f5821d0b8e00bc36780570e1e1b2436b938080af0cd46c18eaf03263ec41a7834b1ece3e94138803e809711e4140403f81e60d7c09d91331a6900469a080098012106c06d804d00220d6c01f80f3009606d40f78c5f06be0d8c2ab8159020a171c017850b00ae24c422c8533276a025c36c820c80af351c0c68e20805f00bc1d8805a80973fd420d80db0426056c04b82170b8e40ac2ab81350012013401f80f300220d6c0e7850f023a1dd4413884b08ba118453c8eed038a10641d786c9054a1b343d2403f9be2063468d402f8026016c0c19223264a11ec15440118012106c06d801118be07bc8fb82132056085c0ad85570b8e025c36f803f031a346c0178d7b00ba4354483402f8836036c0088c5f23ee002401f818d1a3648bc0f7902b0aae084c0ad80970dbe04d493d802f263e09d41c187cf0ed612242878ff4807f106c06d801118be07bc109813523ee00246f880f3007e046c0e78e5e807f0024687819305ee106c06d801118be47dc6f881ef2056155c109815b012e1b7c10b85c7026a49ec3b987750fae209c4838a79005e4c7c13a8382805f485c15e90ee8023002420d80db005e00fc10e82130b8e06d40f582551fea37c4285870f01e60044091403f883605340ac815b1be2155c04b80f3039a1b7c1bf8335002628643658a3a805f002420d80f1031a00bc0a6815902b6346c2ab8097039a1b7c1bf83350206004c516402f8012063420d80db043a084c2e381b503d609547fa8d1b0a161c3c91e80118ee61dd43f687ef0b8605a41fc40098836036c6958e05001200bc10981eb1cda004410a402f80122c0420d40099c0a34ac20d814d02b639b404b80090022085a004c135083605347368e051a5600240778057023e1dd4413815b012e05642ab81a505ee012c01f802e80af106c0ad8097029a0814736403f80ea09d41388ed5007e3b2a025c5c700ae212a017c135083605347368e051a560024077811f0ee2012c107804102b6025c0d282f7005e25ec920845d1dda29e488284cd08b6411421c8419007a031c01180210d2a01ea025c41b0b8e38140a68e6d01de01040ad809702b2155c09a80751a56069417b8009005e012c765803f263e035413a8ff50a1e25ec2be845d08c23be453c8eed0bee10e2025c41b02b208ac1ab403f85864ba2008c14301fa025420d80db0012069417b818d036a004c91e8ff5066a1dcc28787d7021200440ac820f0aae50d481983810d6a3b541388ecd1d960b0c190401181fa025419a8009247a1db43b083951dda1dcc3eb877101de01040a181a505ee106c0c68031043a171c0088557007e0e1c237803a802340cc76a805f1df209e4008857c807f0d240438ecb1df247ec23280d5041a3b5436c9308801303f404a841b031a0d6c0f2800901b6012c62f803f012e02d473680ef06be0d8c2ab8ecd02b2041449885c708b24ed47fa86d91a8102d607e80950012106c026c0db03d6329a01fc41b01b6056c01f86111cd900fe0258c5f007e0d7c2ab404b883607bc110403f8836036c0ad902b020a07bc2e38c5f04aa0d8c29989311d99002607e80950836002495180968013063407e8095083600fc004804d1cda012c0c680fd012a106c01f8009009a39b40ac81a505ee0d6c42b8ecb05ea03340f288730ee247ec1858ef8809b07b40be404b831a081201fc0fd012a106c00482f503ca06342ab804d23ee39b402580b50eb61dbc01f8873012e142c62785c704a902d607e80950012106c0258013031a155c02691f71cda0d8476682f500fe03340f2835b016a0b74249404b831a025407e85570836002402691f71cda0d8476682f500fe03340f2835b24f6084c0ad8097007e1d6c05a82dd04c21b34209403f831a0d8476680cd007e)))) (q (q (q (ReplayFast.packedGroup 6 0x5c00486c50a550026004870307aa01e466a808100da01f2040c29900f31bfc3289119228e01e443286cd0d9e18b459f855d0ad63f542e685d11fa647e47ab407d8d96104203cc6c500121c0c1dc83d52232007c8a386c90d9601e45cb86f516d22f4c6028c2917ee0ccc2bf852711d101e61f1872117b22dbc5568c2f173a302c1998293073a1f7c407821917f9002600486cb1121002637f864f0e2a002200bcdad136d002629588650d92002488c8079002e2f4c6028c3d0afe16947df40798e060f5400b8b971c1630f200bc8652232007c00b405f81ee018a004c70307aa446400f89b105ce085c02f8431050a002200bd099002d017e37f864f0e2a017c88c801f2131017e43286cb042e1c0c1ea8079002e035c81c8f410b963d0a00bc70307aa1bfc33d86530c9e44641cb801700be1b2417380798862066a00bc3970e060f5437f867b0ca6193c88c80790e422f645ce8aad16de005c2bd8aef147e3fe427240798dfe19ec88c8285072e1c0c1ea86530c9e01e4183809100f601b40bd843122b901ee0f3821680f30a141cb8acb14f601a4228406d8d920b9a02fc72117b22e745568b6f0afe005c000830715dd00160ac800480bb1b6416a404b863e3012024c1890a05011e15f8f9a807f000417a40338756447a017c47b021500962cf84a28047191c18240198bb6057a006c6f3076500260078c5c800b056c9ac4003859e0bda000c003084a0002001c00100121474002801300064c8ca0e80d9246e0034017802300321b448708db88047147400f89428033171c026814f00324ed425b40198dd2174a006c0010a3a004c004804d00064c8c09485210d9e1b243ac4009800607ec000851d000a004c991801f01b200242e3885d005d002610e810502a6250a002c001084a000400c800524ca48cc00980d909b20022002c02300020014001804d0a3a499433e8013001a0a6c06c804901f6054c10e80a50b8e01e401786d30d92097c91382c50605008e000851d0026007c001926501b21a6400c92510046083c38d40238026087405285c708d206cc01740198006015c0cb400da2c60bcc1144005800a0134147400580021094000800301b207ec0098005001308740828374800b171c36b802e8007000428e92650cfa020c06c8425002607bc0fb801f264a000c0029233081e00241f4819709ae133c044804706a50026932851d0cfa0b02002c00124ca10940f781f7017e0062001c3bb074900060118001004a00cc0018009246e39b40028ec3002618341a58edb028a0d3c76582711a56034c19a81b504161e243c5878d0ed61e443e9837d06b60d840068ecc8067023c050400d8a161b4c849901b001a08c40c5402580063bdc00285d11d85008e00180051d86002400080130c1a0d2c76d8145069e3b2c1388d2b01a60cd40da8ee900460df43e9878d04163bdc2e38ec30b9e07ec77980f5029606bc947402386be48dc73640058012036c0a9821d0002002400181ef01b6004c2e3802f000a3b54367802303de3ba436b8d63264a0c8a011c0db246e07bc77486d70046157c77b80bf0d9e00945b140058012000c06d9237000207bc77485c7005e1b5c011855f1dee2d8c00280bf0d9e00965ae85b516dd008e736815306be0d8c76d8ecd12621b249da40058006000400981ef1dd20c342e380db005e1b5c6958ac905be3b3413d8ecb055e2a3416883d30d9e358a000c0092682000c00492371cda34ac761860d004a0cd41a7834b1d963b6c0198001000a062c15781c11dd20bf4063400585e6411a000c03300060024306802506963b6c1a78ecb04e248dc73680df1dee4da4000835b06be3ba417e80c10046098c36986cd071d00067368ef7099a3bbc28a80df097a34ac76180d3027200140008ef308be055c0258ef88067000c004860d004a0d2c76d834f1d960cd46958ec3246e39b409c8ecd06c200cc2668ef702ba3bbc28a80cd024100ce76180d31cda0d8476180c705ba23c477b815d0f322c0a002cd2b1d86034c73684bd000a133477740258012000c91b921502ba3bdc7618ef30b9e178c51940038012017c306938b00be00940018009246e057401992370a72148a019c5d30a3d009600180090043055c008c47500b1000e02f85f1006601b402f801121de062c13a8f35001248dc03d813b01e6037c06380c305ba0bf4012803f06c2008416c8003010e071494c850b0c0a047c3cf825280071c1402e800326dd008600480df01860084923406d80be17c4004807d006648dc03d813b01e6171c25e806d0a1612740ae811d0ee21dd43f887ef0b8a133426c8523255a021c04b841703fe3d1c6bb809b010101b6004805f0be201f4019923700f604ec32e806c812f055c329864f08e24dd41a6406d8012017c91b809726d212f403d80f30b8e03f426684d9010e12740ae8515179229a452f811d14c6153c3b887750fe2209c20b849f0ffa203c38e890700da295204bc4bd00be01ec07985c70e1212740ae84cd010e145490e811c810f3d2c0c38d7a8067171c0198087011f11ec0c1408780be00440fb807b01e600243068013069e021c19a81b501da00fc02f801103ee01ec079813b036a142c08e876b0f1200cc05e849d001213341788523255a062c79a815700961864a388f568067017c004860d00260d3c043801103ee) (ReplayFast.packedGroup 6 0x30940468b2b07722ff406ec1030c9903660808c2e806b00d44b5408d806a023401a896281af006400640d38032451a043c159014900d606b8a3301a628a44c4800d006a035c51980d314522624043800c81af28e43908a3f0d8a1072069c0d31466107451c8a330e421b1451f40d381a628fc152808c81a70a944a440d18d9a23aa066c5df042d031e0638a3b0b723052063c71d07e103160ee81db1b51030e6db81d91cd903065a18a110b661b3c59e40b7801a2f4a05ac4e31c86069c6b540a5802651aa050c64f225102460488be4813b3efc0ec8dde812f05fc7f48e3e81232fa438c8bea80ff0ffc146406593d227bc61c4063a652456c6c381c3115d01060da84bb037206140c74031915224ac543402d8abe00c401680dd016900c6016855f10aa3a7401880411be2018c9558d1b034a2624052942f19f9018e01880410abe215474e80651d024be40738159014a02dc0318d1a80cb0304020c0310abe3a7402080b71a364aac07180638596122c17680e303760ca2020c55f08ce21540484031812e00c474a80a100fd00c674a8da9013a00c404b8065014900c604e8df100c63a542af83ad1b52215474e80c11d0200c468d82d10ebe10cc0d290430081030642a820303460242031c09d0abe05dc1ac823900c502762af885508ce024404bce9d10aa157c05b8d1b01823a0404e81a31b52025c963842c812f068c74a855f075a05dc42a867d01860b4c42c8e99095a03142098113055a0cd404b40c58346157c42c8e9904ea12b406182ad1d3a03441d6839b05ba44bc18a87b50fce031419a915307a21b64744944e818b514c0d140c38e264b62060c467251200c46f840b58abe215474e84251a3602d405bc1a5033e37c42338e80816b3a742af8e9510aa109468d82b1075a264c16b875f134e26cc9d09425135500b62af817902ee256424a802c814b3a6474e8df106aa0cec4cb40a19d3a0ac40508d1a8083265413d80408143157c94488551312147467e409d8abe3a5474e807f0562346c943806f25123a042e481a280ff3a746d48e950736157c0bc807f1d0202844c9407f81a2119c9368df11a36069403f8751013a3a2c3aa87e9079e0cd419f895d1d0d028674e819f25fe346a04bc35b06e640cc74587d50f7204da048ccfd131101961fd836b132a01061708e8a80633a546d480d1008200c474e82ad01c251849ed8e9902820cec13a927b00ca3c243a083a305ba0d6c1118e8a80cb11640328eab08c212cc753408f87c22f5a044c0ff18c1010602091f0810f17741284017801a44645e3400d93e2126c959800d0406021c24d801f002e00240098a03141e24dc5164087810e003410180091e7617c408a849b003e005c00991471eba4d3c78c86dd1475021e00491a4803f00241a88009050a1cc40cb401789364acc00b800d0406007c02381c903bd020e8088bf0803f00341048009228e007c7ae8cd4803f080c00492150bc5005e00483da801b00342c2857f0aee2fc488a8bee801b126c0048013228e003404a809b1546007c00b930d23ea10f464a8a9a802f007c8a3800d01362a8c24d80090026043400b8a05140210bc0818e51261a10f200bc01f001a020c04d87030752126c8a3800900264c3421e927b048e2a8c04380170d9243f48f48eb103b624ca043c00900264bec04d849b228e4c3421e927b15460e6431a8a9b085e3e747c194711f91020e00f8009002605fc3d5821680f31c84556401f801a026c00f8009234a238c70a401f8012004c006809b012a000420d90051156280a006c49b001a007c9598d3a803f00240099147241e4bec93d930d1aa61a7c1b88d84802f1b1c318400d893600248a3800d0012451c5928aa7045e30a2006c013001a483c93d82471a85003669d82451e090026006801700121bfc328870307720f5488c801f228e2f4c61480790aba304a03ccb97154e171c2bb840706d208ec03c8c3d0d0e30c43698b9700b630144768a3880f3179436286d10d9e02ac61c8b69180a28e435986b6801b005c38183b907aa446400f91472226020c043807915262e4c5c78b9d0bca01140068ad080f3007c88c870307aa005c8898083010e01e45f78a9b17fa0964a1c4079803e446438183d50772005c8898083010e022460c86d1003e446438183d50772005c8898083010e022454f809b228e303c2c284a11ff60a4c11e8b6300f20eac41f408990363cc455680b710661b44055909f151a45ec501408797b21b44362812c8107444c00b870307720f5488c801f228e1c24041807902e2451c00f91190e060f541dc80172226020c03c808717162e4c53a8b8f050e2e62043c6812226005c00f808717de0da454d4087a28e007c88c870307aa0ee400b9113010601e4340879b06d205a455185ef1551020e340808101062a4c54f912d1405020e1d5809b01062e2c5c98b8f0b0a3a6c41484a08107026c10f8c0f17de28c42c28fef1ff61282040cb87179644b4514407d8d0244b203cc0170012171c38183d50d92016a00bc9b70dfe197438183b907aa446400f9147002e269c4c989b3134204fc14986c5137a1a0403c86cb133901e62f2905b0fc221147f489ae802f0ae4004870307720f5488c801f228e269c4d989bd134226e409f85e50d66445436786d103e226bc4d6899d0d6e2622004c0091362)) (q (ReplayFast.packedGroup 6 0x640068036800b04b40959109026a1634004800500e203d42c6800d17a61634004801f07b6021c14292d0810f02340068047003a0fd41534071a21216344db8fe9026d001606991090b1a0024986927b23ea10f400b800526d204dc4db4005826a034c884858d261a49ec00491f5087a005c4d585e113124bec069830100121bfc381810b0c9e120c00284150fba26540ce83f71cf5005e0048017010e02940ad8071000b1b1c00240718c6a01c209bc04f134d04d62c689f0825b16344de800d22122f62095c12b0f1e03fc00989ae825703fc009895f135d04a68a689d4824f16fc2dc8bfe80e3375c038801d28dd04960468209181902ee27780ba8247048c18e8c7d10023222091ca710e6a2a1a090cc190e32305a08fcb9d0e322e6a071c01d1c91034600e89b681771b0c8a1405d845e20dc3df89df068e0d143128623065a408200ec01d0e52335402e80d101c602ea08ed30d24f618ca05dc0d1003a017405d811d0242047c09186f3132e264c4d986d10d9e1ebc2f2899d1212183c4204123898a451a090d11501c626ba08fd1ed01c626ac4d086d11029047602e80d10602038e262800c81770344262800880bb0074068805d017600249de82a50b1a05c408386d1025902ee00e872901a2335405d82a5134d02ee068801d0e52335405d82a502e102ee00e8013011a03443948cd501760a9436886cf09be2d6a05dd115006f0a945e5401d81a200dc25e801d036a038c55493bd137204745ea80bb023e308410b85ab0412385c59b8114823f26e49de80bb17f22c9c0da90730b22438c88a83b9173200cc0bf8c15065e16dc2b98da3000238148028b34823b26e424d800d098a4b7a071c01d006e12f406880e310ca0cc44dc80e3184208242d58c1502ca15b42ce88291072176436790ca81c726e40718c15023a0a945ea411d8b6e15dc21d905320e1038e4dc858d001a44245ea401d803a219401b80d118820234180801300124ef415285670b1a2aa45ea8bf9182a199404d84f10b6a405200ec0d101c6308420e89b9056e02ac00993bd15d61aa400993bd15521b4411f8b6b003a2e62071c03701a2445451d80ab0da21b3460a8aeb16d630cc37984811372004c9de823f15521aa477d86650f4500de07180d1006e21940468301002603fe00c8008806f038c01b8be7011a1b3c23d89b8806f038c068841d17ce00dc20f89b881c7038c60a80d101fe445443240ff81c606d406880ff18422f9c60a86cf0d2e3f7c60387150da226e410b8b6b2292525207fd1151829038e07185b90b6631043678c0681c7038c0da8be71732047426c8bd508fe047c6208681091a048460380ff0e7a223447b86d31865048626084e92785047e26c8bd508fe05ac36886cf24c2006c5b58c0707c6080c08c9187098104760b5886518421b3c9308c070da20f8c2798b6b066604648ea8783102e4702071c0e317ce30cc36688651882136434081710daa047462040e38de603442f3867f01c61b4443291ed18822f9c55484d90cca05c423f812515d622c415c92b301ea026c05d8d1081c72f9c33f80e3211a219426c938102e204765b5900d110e41ec07fc43b1371038e5758b6b0c0a034412591ed0d520c8c7b493e9203a3e448348c2681a3312c3ed80d10e46038c4238b6b023a2f9c1dd86cf0d9a498400d929f180e30cc846920d02322bac265824b01fe16cc74693e920363acc34f8e96823b312c36780e301a2198439186ef1896301c08e808d274a479c36680ff02c230cc27985af09021ac42ac411d81a21c8c6038c4b013e12f44238b6b01c61f6c0da81190b7a42341928aeb241a02cc9b240e398961b440688723173219843778c4b16d6203460380e315d602ac94f83e701a21c8c5fc91851b69038e16e811d17ce038c15b411d87760406206926081c72dac1258b99052a0f9425f822521d1034662586cf18961b4461f80d1211a4142068c7db1896034408083bb24c2103426580e301fd040661f8c3517d23024a008851103a04045b68c4b24b6469c34993a50119038e08e87db18964a7c61f80e318122db457685b30d9a006c61a920d0c3a092c75993e91d1904768468c4a80c31b5c03040ff8986305a038c69100e23f1427e8e5c80e313e4038406180c203fc26293bb0d92392207fc4c52162157c367811b1ba61b2408f821b24ba03fc1f1841122d2011c43b85f881ff157c08d811f04361b24858855d220a195432c86cf1fd201845b48c391b36326418380fe811f0b341424061823a1b2403086cf023e16344754061a162018436485370bba1b3c0908123011e00240524123801a23aa090c6c91705047e24a8fe90da6276a038c4f71ca9018608f86c921620c94299853724ba13146e98fe90d9e366c273807102420ae403041219ada1a7c467812b1129047e2af858d0d9e1b24475411d823e131408e411f898a157c0658127251e0c9208ed0b11fd2157ca0a90628237032c8618324821700245844109a77a1292080cc3f17d2305c4318c0881ff0ffc5b4808d04922ba207ec01324d503ee0e781d31b5103d690a84a923ea178a021c2e1008501de03b93b5044d012e13e91df129e012a079d1f510d503c6104941a81df0f041b340ed82c60b22073c09f0649038e1518c088153440c5ff859f18150186054806113f2013c4e340e19832) (ReplayFast.packedGroup 6 0x144d88a33042e01c4007911b168e16fc7a1400f812a00144d88a33042e0f643658abd001e16fc0494071800a2cec1ec8ab880df1b2c209916b082101267f4858f00923f7c2e4800510cd012601580711fd2163c00280790086085c015849100de0e240248afb0d92010c015808d000a0222024c005042e314c16d876327c610441f5804880df00147f48043042e478c6298afb008600ac0068005011a2c7c2d68b2a8087020c05e806f00e63fa403c86c90086020403b802b0b1e0014034823524e6103c94887010142184c81740839fd2001403c80590d920b9c04080770056163c03484ed08d24a446b1840f013501667f4858f000a11d4433805880873fa42c7800501063f7c0b7800d1fd212941ec858f050a01e436380050d920b9c0408077036a00ac25e8087014e01bc06f80eb229e043c939840f05ba4a4420c902f000e051c00286e7069214ac05585d10b9a34e47878dc71e063d4c0218f1c8157156c2d185d72282118413380b91a79010e1578042814f02047f48079000a163c00684a50d9200ac03b83d90d8e3f7c04382e70dfa42640da849100ea07d4207914925224d5c4c5844905f20804003c0070ba2173406740758136358c05f80751f31026e6388f430bae3ef2043c00501d2041412186ec81070bfc0028ef081031b2c03cc02b005101de00687a7094901d603a927280cb0034084402b801a00ac25293bd03e100ae36780050d8a0c9c66a800d042e00ac88d852d1ea21b441c88f2900ca169c1fe402b8d8a1a5c3678fe90b1e124400280790da20f5484393bd0f2e1b3403b8173240644f4120802b014e04ca03cc6c500bb1b44071403d800a0ba458f4029800a2192006c01b003200f419a800500ba004c0468079201e451c1dc8029001a02046128b9127f21bc4197816307de0e7c3ef86c70d9230742708c00810301e48a3800d22120cd4807800500520f6c2b383b90ce601740098217011a00f41048083173a2ff40b180ed02060fac040829b26ae46942d48e168107249402e8335002602341048079228e00a42b3900f0772244c1f780ec810337d44338114801b00a403c91470ace403c1dc8005066a01740098217011a00f4070817f00660204104800c8103001419a8013011a2e44606829d065e16e46d18bf0805301740028335002602340148083181a01e48f68081228e159c05783df010d020e014805d00f247b4040900f0e4202bc19a8013011a0ee406e8c128053017403c91ed010219cc00283350026085c04691090f0e02b40148bf1022e0ad40414029866a01e48f691090052017404080050026085c0468103016e026c0558aa0816f040c8848005066a004c0468bcd015708242d68e1681370174081833500f247b488480290ce61e1c0568013011a00f404d80050d92022468840838b5a34f2040d00f0ce6001419a8013042e023401e80e1184a484c556910917b22ff43c3809b020602b468180298052044c0138e6880f3001419a805d0026085c046803d00f230f460f90390b5a02041dc80830ace02ac8f691e5172e03b45fb40ab80ba001419a8013042e01e460f90391852023401e8c3d0b5a2a9c1178f07048e1b2c364807516d204c46024083a23202da040d1e3154e0f1c79b4079800a017404091e321b601e460d8aa101062f3203cc08123c6001419a805d0026085c01e8f5d00f2040c1e44079866a004c04682091c1e0f1c03c4081866a3d743648005066a0174009808d007a0204044c1b70b4e16b46054081800a0cd402e8013011a00f40409109011230946178bd917fa302c10c8527101e20f41554089800a0cd4009808d0d021c8460d8bcd17e230042f2901101762a848f68b908103001419a805d0026085c046803d01c2020422380930e420fd4043c6cb16c9020600283350026085c33a808102fe45e46c980af02060752040c005066a004c10b81b90e4235ba038c0050a550176002852b007b1b1400d8018806f1b1400e401b866a006c0098037136d006e36c800519aa1b6400e89b7011a1b6400d85a100ba0e6c00e803c80cb1b3c1bc405d8036169c40f86d90da21b3c386401b8412001410b86d9003600745fb403d87fe304a00dc335020650d470b92151ea1005e0bf80331d8900362d68ec4800b131415280170bc2005c00491f5000a1b148a3800d222a006c1cc930d087a042c0578dd70da249aa00dc017001247d400286c5228e003488a86d1015603f41c889950d9a1c0c1dc93a11bae02bc4d189d3133d005e15280050d8a001436691472742002400686d100360e44935853d0c5a01947cf400d854a00f4006850500090036002911523da423408380f5098a004c1919147001a46dc0888d6d261a49ec21e8016807b00743628004806f1b6400e4019803a30e2002c0d3054a0064381803701fe001401e854b015e03641808013018e007461c8bd3213630a201bc2a500ba00dc4d3405d806e26ac0698037136600142b780ff08fe00dc334842f132e01743fe849e80bb13c43798837101e33a446e8337217500de07f80d3054a1b64002803701ae004c046816501122c545e3891512322f3c5e985b90d820f1c0818573045e1004417882d10661ea43bf831300ba06b201bc0ff00260a94002854b01a6035c0448a9717a647b48f186810772020200fc6cb2311001600289af000a))) (q (q (ReplayFast.packedGroup 6 0x8e0028c3a804300141ee401b89a205ea00cc74f052e273200bc005023e2e5a007c0050e71003600281208013001465d40078e360016002806f0019001600693a9000a001c00b8365042e28dc0f88029000e0124002800d0d96085c00b8365146e07c407486c9020a1b1c1738c8b1c56006400d83e30012159c034867927ca003c0108721015200ac01e4021800a001c0348365146e121c10b92a3001a1b2c00b81f101d21b2408286c705ce322c3768e2b0032006c2078fff087e0f8c30a800f071630c4011887120ca23da00dc049000a001c10b82e7002e00340048c530ace0d9451b81f1191649fc977800f1f32358c9998a7b1b22012a00cc017000a001c0748105042e0d9451b81f124fe251c95181b525de07a403d830f0f95001e01086c5001a0024021800f000a164c00c800701ee491c01090310dda0034363834f0b9232842579394800f006400b92ff0066001c012804900362bea003c0330ace0084007801909ea05fc00680070d9600e401d86e90dca0d5c80e8051000a016426d8c7905424ff2028c005166e014201cc025003205840248017001e0c8c6b1840f00961baa003c021001a1b2c0198025001e006427a8ce702fe005c01c81f503e629cc0a3803b000e1bb41a48965274e33cc02993ab1315014e024800f000a2414272845700ad00ee3638020800f001409e80190072003c0bf81f303ea0084365800f0032339ca08802502fe06d437380068073006400780490dfa00ec9ee80f9028e498c01080330d8e0034365802509ea339c0bf8017000a026c0fe8d6312f202fc29c80df120a139402984eb0146156c24d84af04be11dc2eb85a3255e00e201dc0210d9600cc012800f003205fc002809b1ac6017434d86ed166e014c23b927301be00ea02ec03300421b1c00686cb004a0124007801919ce05fc00b8005071a1b9c13f8349274e453c0a3927300ea14e448284e50146015e2ad849b095e175c2d1803984da385c2428f4c80671b24010402580420014007801900da05fa010c00500ba219200dc00f0151006600c80210036003400b80eb0131008600d8021001a002400b800506461bf421484ab2131008600d800510ca00341a58065000a152409e86ec8037009400e86c5004a00cc390800d0012006c0248017001e30645ce81691d6e175c7698c53004200e2019c00d0012159c012801d0092005c007800515422e4460683c117e213c43628c2502521b2428f4023801a00242b380230092003c36586c51702304c5df838b00d632f2012c00d0012006c0248017001e00146c88c1f1d6e175c7698c5308ea152401c40238092005c5cb83c1154d006e00d8017001a314c004401b803600f400c800f000a008c00e802500663034362807080670074002806d009205a473f4025803a0ee400680090ace01240078005004a15a436592370d8a1b2417380a903f61c841f1802b9832302c0358b6e804b003400485670092005c007800504b628ac17380a90e422ab460c80ef10761764015807280470ee400680090092005c00780051b222a9c6098c1f04ae2f4c5fb803300ae0bfc01080770692423c0398d1f1bea03540a0800f000a304c2788049002e2a9c60f825717a60a4c2b38023095e439c75f81f109fe207c61e9007004a0fb4820407380e6012203bc017154e003c0248d9100ee0abc75a81991bed01de0028c1f001e01246c88d1f00e717447eb4021800a008202bc00d009215a4694834f055e3b22019c5250bae00cc25789408087003c00281a0807b00145cb8b91003a1c843628b9c8067347c75d82af069e3ad2015c04918161264419909f125e0f8c02b401b800a005c024801b011a08245508e450782003c092800d0012159c0158bf109e204a43628c2480370014024800f0066003468f801900360abc75a834f0692106c6fa908f0ace050413a808d007a335400e80f1182500f604683b9001a0cd400786f70db21b241c287d9106a00f46098b970e5630141f78180807b1b2436c808d077200f439086c500e500f600780050dee2e44396807d1819006e00b8005001e00cc5508049002e003c04680f1153d0066002800f1e2900360248017001e00140098043042e006c00682b307b600f2006c005001a2194002800d00323352006c6c50019006e00680050092004c3628cd5001e05fc00cc01b003100f60198eba801b003401e401b803600140248013042e010c00b800f211a0c8ca078f210e520302039c049001e0014530926702fe0e4c76240718e423062037c005001e164c0044065802e425a02cc017000a0162024c005136e00dc1cb401780924ef400991ed002d00ae0028cd4802f010c00282170056003c0068b1d00de2c6c2cd801680571b3c0154049a77a0122015c06500e21b5c03993bd0086001410b800f082200ac0198ebc80e70a7c1da40718cf6003c8f5817e80df00140068b1e80b3400c2c0400f801e00141984049801a265a021c005001a446a015c42100e1003e0028491001a3fa42c7802b0086085c02486fd00f23f7c037800f07aa05e48b583d70d96446c4cb91a5015a1b2429f8323281e1bac7388f210e1e285a007c02b008601e402c800f08421b2c038ccb30119003e2488fe90056010c02486fd00f23f7c0378005042e163c006809b0d9200145198217001e022c365853e801f) (ReplayFast.packedGroup 6 0x600280350001001600480db10c2084c0ad804d011a1b3c29186c9099a0012000c00901b6218404680190002023401881270af2306200cc8ad26d20062004c0110012009601d8016801302340048011006a009402e855f005213640d8846d008500260088009005614d4017402b864a004200fc0350085002600880250bc60094015802f011a007c004815c805744142b04025898a004601b9237007a02c40158cb1084a009401f89b1042e174c01b8151002100f601580250056085c0468cb100b900de015808d042e0094658815c804701040118da1038e39e2003c007037d00ce03a8063132e00b62228cfc8043012402d4013908600cc8b480f706de0d5a003c8a31709000e00980070006085a005c0170d960072001c003000e1314016805b008a0434009933902fe008401e930d014a053400590b127b5002e05a808d00163fa401b400b801601440ec8ded034e345a028cd8f034e33e2005cfaf1ad23eb47208dd900163a7201bc6bd089d006e03480c51bca075c75740078042004c001805b011a00f400384c7084a352a003c01700b6008400d8f9b006e1314003401b80b600f401080130006023480280f70035012e4df8e1e8083008c0e481dd1b31000e028800300820084012804a80a30084262804b8006014402d8013011a18340cb9005084a01b2001c013019a004c10b804b00b21364932805100b6004c00140598026014402d92310007008418480028097157c02d8013011a02940a6800900c901160ad80a48083016c009808d00f2008401e8885084a010419e81c700b6004c04687c11dd6401421288848077115400e40138026016a01cc06100b500d6362802f803a005a016c1e7012d008e0ed8058802f2fdc01180170b8e019c0034017804600bc0da8035187a005c040806f16d20fd40168e2711f615c469283b9172e459c0b092b90d0e247a016c03500ee30f200bc039180a00d461e80231d121b2c4db802f036a00d461e801709de008c7448039073601fc35d802d16d22c9419691b1123d00b60118587005e06d45b4811909de00d401c8017073601fc60f86bb00760944022945b154e0f4c0b6802c808b2da408c887b1032146429283248077005c01d80230b0e00bc0da8b69023200d461e83f509de00e41cd807f183e080c906804507a62a9c8d6887b10ea206444187810a3627140f1843f17ca02c49f640458f2e150c01684670b1649bc0388d1c807700d401d804a802f005c01a8c3d005e008c35d83ef0102016c2c383c502c64efc44393c30c8a18dc9e2942a807700d461e802f00460fdc01d839b010213744438fe5094e016a01dc035187a00e4011803b1f1d005e01a8016807700ec0228c1f004613648c68035187a00bc01c81b500fe1a3c60f806b00df00d403d8c3c80d705840da8b690a7e0464231806f1d5d011601a8c3d005e00e40da807f05ba307c011803b02c244ac03580450b06020c02b406b806a00e401781b500fe30f460f802313422e9c2c38082808b0b7401781b52256058401a8c3d183e05e402283a900fa020c622858b00d5020e05981e100de379203ec0230b0e272c05986f91bb501ae16e81b5225646fc6f24045805e00d461e83f705ba06d460f80230192272c62285870b163efa01dc035187a00bc1fb84dd110e1cdc60f87f317a6008c24783b90f2e2e5a01ac0350072011460f807d1956008c4ee803b005e2ecc0358af7068619b48588bc880d71024362840b16d1011603e8c1f007600bc011803500b601ac2048b69131a2edc858804480d71b4401a805b005e06d40118b69131a2b4408086cd174e01ac5ca407d806a00bc0408c1f00760f8c011805b092e1cf443f8b970ae21aec1e2807c810300e4602407da3a2220201cc0230d9e32dc61e402f983e02344db8039187a00ec367802e807302344db8709007218fc011407b80461c5c3658c3880f306d407940779d12008a03acd4b1b3a0cec03140738d8a001a038cdf3034a3a7a037c20304a101b68908d9f1b7d01a604e8ea280c3171c030803880cb3e1c07d80c280bb01747618dc903a63d5202eccb51c49016e10880428077443c367806f0d8a01c400e85c700b626da01ac03b00ca0c94367809f0d8a008c06886c50d9e00ec368807100ca0c9404f84050bb61494201805d0d9a00d45b4806d09b23fa45e98c130b122392032c071080a1b4436784030076017436686c500ea01cc26584d9241a4c34032907708a61784014806880eb01c420286c5006a01c420286d10d9e483403884050806017436886cd0d8a00740398b691fbe008c08c801d098616cc8dd8e6e80e70074036803480e3498402e86cd0d8a01c49d2801d1872304c0118c3117ca32040684071a11a01be362801d24c2017436886cd011a01b65b48ae9186201ac5f2403b8d8a00ea02ec6cf0d8a0172035c24b0d160a42034c0691d5632a4757406980d23f4428a8fcc80d332a47e74065803a008c00e8b6900ba034461c85670986094401a88e5023a49ec8bf85b31f4d017600e8c0480b307642a940058c5e06d400285b7236501160228b9e800b00140914031800a00c202bc0050121014e002872480a300141df404b800a06f2024c00511a1010e0028512807b0014116403b800a1f6a01cc00502a900ce0028cce805700142cc4029800a134a012c0050b29)) (q (ReplayFast.packedGroup 4 0x401a811b24ba02340018011008d000e000808d084a021407280050006004a010c019003a1b24024401980e6007200ac4e3016a06a40d58d10802700b4031400980120002008c1df0392076c0254003a04e0ea4001844b06ad00260bf8007802e001c00484cb216209da004c01d0012132c0108049271a04da004c6c90039001e012800701ce005a003c0170012132c0038e090001001e2658061000e013c3f989a68013005c0738015011a094400480051a8a06d400c83a9002242c4047801280330c940048d4524ba002400c83550065006637493d4802b002400381f8802335140da8dcd00b6017c95f40098012131400a85e3004e054409786d102ce00e2004c00113a20c92003c06102ea016a002c023000d000600884c5002e002493d930d011a001400c800100521b3c2af894700ca15340064029803200142af8035005100060008018805302344568127123500660049465003e00ac00480050022023400c85f5218e00c40c88028803300ac0088095098a0062018cd95039637ca015c009002210949a0801f098a3fd200cc005011a3fd40ca923700c9001600280350012004426285e106123bdc77a8e0709f2003a002c035000a0044046802f00321b241c787f3001e010c0298585005313140324019a8ca0022002c011098a) (q (ReplayFast.packedGroup 2 0x1540468309006a178400e800d000a1b240e8400980220084001808d00320024184800b0002032c01a8007098a38fc006800f00ae15cc2db801b07520052008c003004200641848007000200d42f084c527b60bec01784d90d9206c4002c019000e003400785730d41000e00c832500420064262800b0012) (ReplayFast.packedGroup 0 0xf8017004200640018007000241dc262800909b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30050 : (runProg 6 (evenMask 217) (s30050,get4 s30050 0) p30050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h96 h104 h106 h111 h120 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30050 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z757 u111 111),Z4905,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1593,(R (R Z5618 u32 32) u96 96),Z1593,Z1593⟩,⟨(R (R Z2610 u113 113) u122 122),Z7060,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩⟩,⟨⟨(R u1 Z180 1),Z3879,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1006 68),(R Z5052 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),(R Z5734 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),Z7198,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z452,Z4278,Z452,Z452⟩,⟨Z1176,Z5311,Z1176,Z1176⟩,⟨Z2157,Z6732,Z2157,Z2157⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7402,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R Z649 u78 78),Z4650,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1418,(R Z5505 u120 120),Z1418,Z1418⟩,⟨Z2364,Z6876,Z2364,Z2364⟩,⟨Z3460,(R Z7657 u111 111),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z4969 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R (R Z5635 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2677,Z7103,Z2677,Z2677⟩⟩,⟨⟨Z251,(R (R (R Z3997 u32 32) u78 78) u96 96),Z251,Z251⟩,⟨(R u117 Z1062 117),(R (R Z5120 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1946 u40 40),(R Z5778 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2882 u40 40),Z7260,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z518,(R (R Z4434 u32 32) u96 96),Z518,Z518⟩,⟨(R Z1229 u96 96),(R (R Z5346 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u123 Z2225 123),Z6767,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u64 Z3272 64),(R Z7431 u111 111),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z667,(R (R (R Z4813 u32 32) u78 78) u96 96),Z667,Z667⟩,⟨Z1471,Z5529,Z1471,Z1471⟩,⟨Z2405,Z6908,Z2405,Z2405⟩,⟨Z3505,Z7723,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3775,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z913,Z4991,Z913,Z913⟩,⟨Z1770,(R (R Z5651 u32 32) u96 96),Z1770,Z1770⟩,⟨(R u53 Z2727 53),Z7133,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z328,Z4088,Z328,Z328⟩,⟨Z1110,(R Z5189 u120 120),Z1110,Z1110⟩,⟨Z1995,(R Z5819 u120 120),Z1995,Z1995⟩,⟨(R u57 Z2955 57),Z7302,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4462 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1310,Z5389,Z1310,Z1310⟩,⟨(R Z2290 u106 106),Z6794,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3351,Z7457,Z3351,Z3351⟩⟩,⟨⟨Z711,(R Z4841 u78 78),Z711,Z711⟩,⟨Z1508,Z5585,Z1508,Z1508⟩,⟨Z2421,Z6936,Z2421,Z2421⟩,⟨Z3568,Z7792,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z968,Z5022,Z968,Z968⟩,⟨(R u4 Z1833 4),Z5697,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2755 53),Z7168,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4162,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1135,(R (R Z5239 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u104 Z2067 104),Z6213,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3072,Z7357,Z3072,Z3072⟩⟩,⟨⟨Z599,(R Z4566 u106 106),Z599,Z599⟩,⟨Z1349,(R (R Z5434 u32 32) u96 96),Z1349,Z1349⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6836 u111 111),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3413,Z7537,Z3413,Z3413⟩⟩,⟨⟨Z729,(R Z4875 u78 78),Z729,Z729⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5601 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u104 Z2498 104),(R Z7006 u111 111),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3684,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z762,Z4918,Z762,Z762⟩,⟨Z1597,(R (R Z5623 u32 32) u96 96),Z1597,Z1597⟩,⟨(R Z2634 u59 59),Z7066,(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨(R u65 Z208 65),Z3883,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1013 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),Z5752,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2818 53),Z7217,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z464,(R Z4298 u120 120),Z464,Z464⟩,⟨Z1180,Z5320,Z1180,Z1180⟩,⟨Z2162,Z6738,Z2162,Z2162⟩,⟨Z3211,Z7409,Z3211,Z3211⟩⟩,⟨⟨Z655,(R (R (R Z4738 u32 32) u78 78) u96 96),Z655,Z655⟩,⟨Z1424,(R (R Z5510 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2368,Z6885,Z2368,Z2368⟩,⟨Z3469,Z7678,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z4979 u32 32) u96 96),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1723,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1723,Z1723⟩,⟨Z2694,Z7110,Z2694,Z2694⟩⟩,⟨⟨(R Z276 u78 78),(R Z4002 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u117 Z1069 117),(R (R Z5124 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z1951 104),Z5789,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2925 57),Z7274,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z538,(R (R Z4440 u32 32) u96 96),Z538,Z538⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5350 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2245,Z6774,Z2245,Z2245⟩,⟨(R u64 Z3281 64),Z7439,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z671,(R (R (R Z4827 u32 32) u78 78) u96 96),Z671,Z671⟩,⟨Z1476,Z5541,Z1476,Z1476⟩,⟨Z2409,Z6913,Z2409,Z2409⟩,⟨Z3531,Z7737,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3782,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z917,Z5003,Z917,Z917⟩,⟨Z1792,(R Z5664 u106 106),Z1792,Z1792⟩,⟨(R u53 Z2732 53),Z7141,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z333,(R Z4108 u120 120),Z333,Z333⟩,⟨Z1117,(R (R Z5209 u32 32) u96 96),Z1117,Z1117⟩,⟨(R u104 Z2007 104),(R Z5834 u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u123 (R u121 Z3028 121) 123),Z7315,(R u123 (R u121 Z3028 121) 123),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4467 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1325,Z5411,Z1325,Z1325⟩,⟨(R Z2294 u106 106),Z6818,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3357,(R Z7465 u111 111),Z3357,Z3357⟩⟩,⟨⟨Z715,(R Z4850 u78 78),Z715,Z715⟩,⟨Z1518,(R (R Z5589 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2455,Z6942,Z2455,Z2455⟩,⟨Z3574,Z7813,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3840,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z976 4),Z5028,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5713 u106 106) u120 120),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2759 53),Z7180,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R Z4202 u32 32) u96 96),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1153,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1153,Z1153⟩,⟨(R (R u104 Z2080 104) u120 120),Z6497,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u123 Z3088 123),Z7366,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨Z609,(R Z4588 u106 106),Z609,Z609⟩,⟨(R Z1367 u59 59),(R (R (R Z5439 u32 32) u96 96) u120 120),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2349,Z6844,Z2349,Z2349⟩,⟨Z3420,(R Z7575 u111 111),Z3420,Z3420⟩⟩,⟨⟨Z734,(R Z4889 u78 78),Z734,Z734⟩,⟨Z1566,(R (R Z5606 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2560,Z7037,Z2560,Z2560⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z793,(R Z4948 u120 120),Z793,Z793⟩,⟨(R Z1602 u96 96),(R (R Z5627 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2649,Z7073,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z218 65),Z3892,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u53 Z1027 53),Z5097,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1911 117),(R (R Z5764 u106 106) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2822 53),Z7228,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4370 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1195,(R Z5336 u120 120),Z1195,Z1195⟩,⟨Z2198,(R Z6745 u111 111),Z2198,Z2198⟩,⟨(R Z3237 u59 59),Z7419,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z659,(R Z4750 u78 78),Z659,Z659⟩,⟨(R Z1442 u96 96),(R (R Z5514 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2388,Z6892,Z2388,Z2388⟩,⟨Z3489,(R Z7685 u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3739,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z885,(R (R Z4983 u32 32) u96 96),Z885,Z885⟩,⟨Z1734,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1734,Z1734⟩,⟨(R Z2715 u120 120),Z7119,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z281,(R Z4026 u78 78),Z281,Z281⟩,⟨Z1090,Z5137,Z1090,Z1090⟩,⟨(R u104 Z1962 104),(R Z5798 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R u57 Z2929 57) u59 59),Z7288,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨Z544,(R (R Z4446 u32 32) u96 96),Z544,Z544⟩,⟨(R u57 Z1244 57),Z5370,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2267,Z6781,Z2267,Z2267⟩,⟨Z3321,Z7445,Z3321,Z3321⟩⟩,⟨⟨Z677,(R (R (R Z4831 u32 32) u78 78) u96 96),Z677,Z677⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z5550 u106 106),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2413,Z6922,Z2413,Z2413⟩,⟨Z3540,(R Z7763 u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3791,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z941,Z5010,Z941,Z941⟩,⟨Z1814,(R Z5671 u106 106),Z1814,Z1814⟩,⟨(R u117 Z2740 117),Z7148,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4126,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1123,(R (R Z5222 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2016,Z5861,Z2016,Z2016⟩,⟨(R u123 (R u121 Z3038 121) 123),Z7334,(R u123 (R u121 Z3038 121) 123),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨(R u68 Z581 68),Z4490,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1335 u89 89),(R Z5421 u106 106),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2316,Z6824,Z2316,Z2316⟩,⟨Z3375,(R Z7480 u111 111),Z3375,Z3375⟩⟩,⟨⟨Z719,(R (R Z4860 u78 78) u106 106),Z719,Z719⟩,⟨(R Z1522 u32 32),(R (R Z5593 u32 32) u96 96),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u64 Z2464 64),Z6973,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3582,(R Z7843 u111 111),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3866,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z984 4),Z5034,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z5718,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),Z7186,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4222,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1160,(R Z5258 u106 106),Z1160,Z1160⟩,⟨(R u57 Z2089 57),Z6623,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7380 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z639,(R Z4606 u120 120),Z639,Z639⟩,⟨Z1375,Z5453,Z1375,Z1375⟩,⟨Z2354,Z6852,Z2354,Z2354⟩,⟨Z3427,(R Z7602 u111 111),Z3427,Z3427⟩⟩,⟨⟨Z742,(R Z4895 u78 78),Z742,Z742⟩,⟨Z1570,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1570,Z1570⟩,⟨Z2582,Z7049,Z2582,Z2582⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z4953 u32 32) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u65 Z1689 65),(R (R Z5631 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z7080,Z2668,Z2668⟩⟩,⟨⟨Z243,(R Z3985 u78 78),Z243,Z243⟩,⟨(R u53 Z1043 53),(R (R Z5116 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1919,(R Z5768 u106 106),Z1919,Z1919⟩,⟨(R u117 Z2847 117),Z7244,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z512,(R (R Z4423 u32 32) u96 96),Z512,Z512⟩,⟨(R Z1207 u32 32),(R (R (R Z5342 u32 32) u96 96) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2212 u59 59),Z6755,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u64 Z3266 64),Z7424,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z663,(R Z4798 u78 78),Z663,Z663⟩,⟨(R Z1446 u96 96),(R (R Z5518 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6902,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3498,Z7703,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3758,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z895,(R (R (R Z4987 u32 32) u96 96) u120 120),Z895,Z895⟩,⟨(R Z1762 u106 106),(R (R (R Z5647 u32 32) u96 96) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2722 53),(R Z7125 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z304,Z4056,Z304,Z304⟩,⟨Z1101,Z5158,Z1101,Z1101⟩,⟨(R u104 Z1966 104),(R Z5807 u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2951 57),Z7296,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1299,(R Z5381 u106 106),Z1299,Z1299⟩,⟨Z2278,Z6788,Z2278,Z2278⟩,⟨Z3333,Z7451,Z3333,Z3333⟩⟩,⟨⟨Z707,(R (R (R Z4835 u32 32) u78 78) u96 96),Z707,Z707⟩,⟨Z1500,Z5565,Z1500,Z1500⟩,⟨Z2417,(R Z6929 u111 111),Z2417,Z2417⟩,⟨Z3548,(R Z7779 u111 111),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3809,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z954,(R (R Z5017 u106 106) u120 120),Z954,Z954⟩,⟨Z1818,(R Z5683 u120 120),Z1818,Z1818⟩,⟨(R u117 Z2751 117),Z7163,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4142,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1127,(R (R Z5235 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u104 Z2058 104),Z5981,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3052,Z7344,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z589 68),(R Z4514 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1339 u89 89) u122 122),Z5428,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2321,Z6829,Z2321,Z2321⟩,⟨Z3384,(R Z7486 u111 111),Z3384,Z3384⟩⟩,⟨⟨Z723,(R (R Z4867 u78 78) u106 106),Z723,Z723⟩,⟨Z1544,(R (R Z5597 u32 32) u96 96),Z1544,Z1544⟩,⟨(R Z2476 u40 40),Z6997,(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3875,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z990 4),Z5042,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z5725,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2787 117),Z7193,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4261 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1166,(R Z5294 u120 120),Z1166,Z1166⟩,⟨Z2149,Z6721,Z2149,Z2149⟩,⟨(R u64 Z3174 64),Z7393,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z645,Z4626,Z645,Z645⟩,⟨Z1398,(R Z5466 u106 106),Z1398,Z1398⟩,⟨Z2358,(R Z6860 u111 111),Z2358,Z2358⟩,⟨Z3454,Z7652,Z3454,Z3454⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4900 u78 78) u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1576 u32 32),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2605,Z7056,Z2605,Z2605⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3679,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,(R (R Z4908 u32 32) u96 96),Z758,Z758⟩,⟨Z1594,(R (R Z5620 u32 32) u96 96),Z1594,Z1594⟩,⟨(R (R Z2611 u113 113) u122 122),Z7063,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩⟩,⟨⟨(R u65 Z202 65),Z3880,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1008 68),(R Z5053 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1888 53),Z5737,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2809 53),(R Z7199 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z459,Z4282,Z459,Z459⟩,⟨Z1177,Z5312,Z1177,Z1177⟩,⟨Z2158,Z6733,Z2158,Z2158⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),Z7406,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R Z650 u78 78),Z4672,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1419 u32 32),Z5507,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2365,(R Z6878 u111 111),Z2365,Z2365⟩,⟨Z3462,Z7663,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4972,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1713,(R (R Z5636 u32 32) u96 96),Z1713,Z1713⟩,⟨Z2678,Z7107,Z2678,Z2678⟩⟩,⟨⟨Z254,(R (R (R Z3998 u32 32) u78 78) u96 96),Z254,Z254⟩,⟨(R u117 Z1064 117),(R (R Z5121 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u40 40),(R Z5782 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2916 57),Z7261,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z519,(R (R Z4436 u32 32) u96 96),Z519,Z519⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5347 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R Z2237 u105 105) u111 111),Z6768,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨(R u64 Z3275 64),Z7432,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z668,(R (R Z4816 u78 78) u106 106),Z668,Z668⟩,⟨Z1472,Z5531,Z1472,Z1472⟩,⟨Z2406,Z6909,Z2406,Z2406⟩,⟨Z3527,(R Z7724 u111 111),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3776,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z914,(R Z4998 u120 120),Z914,Z914⟩,⟨Z1782,(R (R Z5652 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u53 Z2728 53),(R Z7134 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z329,Z4092,Z329,Z329⟩,⟨Z1113,Z5191,Z1113,Z1113⟩,⟨(R Z1998 u40 40),Z5822,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z2956 57),Z7303,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4464 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1311,(R Z5393 u120 120),Z1311,Z1311⟩,⟨(R Z2291 u106 106),Z6802,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3352,(R Z7458 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z712,(R (R Z4845 u78 78) u120 120),Z712,Z712⟩,⟨Z1509,Z5586,Z1509,Z1509⟩,⟨Z2424,Z6937,Z2424,Z2424⟩,⟨Z3569,(R Z7800 u111 111),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z969,(R Z5025 u120 120),Z969,Z969⟩,⟨(R u4 Z1834 4),Z5701,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2756 53),Z7173,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4166,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1137,(R (R Z5240 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u104 Z2071 104),Z6273,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z3076 u59 59),Z7358,(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨Z602,(R Z4578 u106 106),Z602,Z602⟩,⟨Z1358,(R (R Z5435 u32 32) u96 96),Z1358,Z1358⟩,⟨(R (R Z2346 u105 105) u125 125),Z6839,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3415,Z7542,Z3415,Z3415⟩⟩,⟨⟨Z730,(R (R Z4879 u78 78) u120 120),Z730,Z730⟩,⟨Z1553,(R (R Z5602 u32 32) u96 96),Z1553,Z1553⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z7028 u111 111),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z783 u32 32),(R (R Z4924 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1599,(R (R Z5624 u32 32) u96 96),Z1599,Z1599⟩,⟨(R Z2635 u59 59),Z7070,(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨(R u65 Z212 65),Z3884,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1015 68),(R (R Z5075 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),(R (R Z5757 u106 106) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2819 53),Z7223,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z466,Z4302,Z466,Z466⟩,⟨Z1181,Z5325,Z1181,Z1181⟩,⟨Z2189,Z6739,Z2189,Z2189⟩,⟨(R u64 Z3219 64),Z7411,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z656,(R Z4743 u78 78),Z656,Z656⟩,⟨Z1435,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1435,Z1435⟩,⟨Z2376,Z6886,Z2376,Z2376⟩,⟨Z3470,(R Z7679 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R (R Z4980 u32 32) u96 96),Z864,Z864⟩,⟨Z1724,(R (R Z5640 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2707,Z7114,Z2707,Z2707⟩⟩,⟨⟨Z277,(R (R Z4010 u78 78) u106 106),Z277,Z277⟩,⟨Z1070,(R (R Z5125 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u104 Z1952 104),(R Z5792 u120 120),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2926 57),Z7283,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z540,(R (R Z4442 u32 32) u96 96),Z540,Z540⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5351 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2248,Z6775,Z2248,Z2248⟩,⟨(R u64 (R Z3286 u32 32) 64),Z7440,(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩,⟨⟨Z672,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z672,Z672⟩,⟨Z1481,(R Z5542 u106 106),Z1481,Z1481⟩,⟨Z2410,(R Z6914 u111 111),Z2410,Z2410⟩,⟨Z3533,(R Z7738 u111 111),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3786,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z935,Z5004,Z935,Z935⟩,⟨Z1796,(R (R Z5668 u106 106) u120 120),Z1796,Z1796⟩,⟨(R u53 Z2735 53),(R Z7142 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,⟨Z1118,Z5215,Z1118,Z1118⟩,⟨(R u104 Z2009 104),Z5837,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u123 (R u121 Z3029 121) 123),Z7316,(R u123 (R u121 Z3029 121) 123),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4468 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1326,(R Z5414 u120 120),Z1326,Z1326⟩,⟨Z2295,Z6819,Z2295,Z2295⟩,⟨Z3359,Z7470,Z3359,Z3359⟩⟩,⟨⟨Z716,(R (R Z4855 u78 78) u120 120),Z716,Z716⟩,⟨Z1519,(R (R Z5590 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u64 Z2457 64),(R Z6943 u111 111),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3575,(R Z7815 u111 111),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3854,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z978 4),Z5029,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R Z5714 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),Z7181,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z4204 u32 32) u96 96),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1155,(R (R Z5244 u32 32) u96 96),Z1155,Z1155⟩,⟨(R (R u104 Z2081 104) u120 120),Z6515,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3098,(R Z7367 u111 111),Z3098,Z3098⟩⟩,⟨⟨Z615,Z4590,Z615,Z615⟩,⟨Z1372,(R (R Z5440 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2350,(R Z6845 u111 111),Z2350,Z2350⟩,⟨Z3422,Z7593,Z3422,Z3422⟩⟩,⟨⟨Z736,(R (R Z4890 u78 78) u120 120),Z736,Z736⟩,⟨Z1567,(R (R Z5607 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2573,Z7038,Z2573,Z2573⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4949,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1604 u96 96),(R (R (R Z5628 u32 32) u96 96) u120 120),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u123 Z2659 123),Z7077,(R u123 Z2659 123),(R u123 Z2659 123)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3978 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u53 Z1032 53),(R (R Z5102 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),(R Z5765 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2844 117),Z7229,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4373,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1198,Z5339,Z1198,Z1198⟩,⟨Z2204,Z6746,Z2204,Z2204⟩,⟨(R u123 Z3255 123),(R Z7420 u111 111),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z660,(R (R (R Z4755 u32 32) u78 78) u96 96),Z660,Z660⟩,⟨(R Z1443 u96 96),(R (R Z5515 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6897,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3491,Z7700,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3741,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z887,(R (R Z4984 u32 32) u96 96),Z887,Z887⟩,⟨Z1744,(R (R Z5644 u32 32) u96 96),Z1744,Z1744⟩,⟨(R Z2717 u120 120),Z7120,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z301,(R (R Z4034 u78 78) u120 120),Z301,Z301⟩,⟨Z1097,(R Z5144 u120 120),Z1097,Z1097⟩,⟨(R u104 Z1963 104),Z5800,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2948 57),(R Z7290 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z545,(R (R Z4449 u32 32) u96 96),Z545,Z545⟩,⟨(R u57 Z1248 57),Z5372,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2273,Z6782,Z2273,Z2273⟩,⟨Z3323,Z7448,Z3323,Z3323⟩⟩,⟨⟨Z678,(R (R (R Z4832 u32 32) u78 78) u96 96),Z678,Z678⟩,⟨(R Z1497 u125 125),(R Z5555 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2414,Z6923,Z2414,Z2414⟩,⟨Z3545,Z7764,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3801,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z942,Z5011,Z942,Z942⟩,⟨Z1815,Z5673,Z1815,Z1815⟩,⟨(R u117 Z2741 117),(R Z7149 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4137 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1124,Z5228,Z1124,Z1124⟩,⟨Z2022,(R Z5865 u120 120),Z2022,Z2022⟩,⟨(R u123 (R u121 Z3039 121) 123),Z7338,(R u123 (R u121 Z3039 121) 123),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4498 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1336 u89 89) u122 122),Z5423,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2318,Z6825,Z2318,Z2318⟩,⟨Z3376,Z7481,Z3376,Z3376⟩⟩,⟨⟨Z720,(R (R Z4863 u78 78) u106 106),Z720,Z720⟩,⟨Z1531,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1531,Z1531⟩,⟨(R u64 Z2466 64),Z6977,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3583,Z7844,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3868,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z986 4),Z5035,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),(R Z5721 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),Z7190,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4238 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1161,Z5263,Z1161,Z1161⟩,⟨(R u57 Z2095 57),Z6716,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7388,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z640,(R Z4608 u120 120),Z640,Z640⟩,⟨(R u123 Z1385 123),(R Z5454 u106 106),(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2355,(R Z6853 u111 111),Z2355,Z2355⟩,⟨Z3428,(R Z7624 u111 111),Z3428,Z3428⟩⟩,⟨⟨Z743,(R Z4897 u78 78),Z743,Z743⟩,⟨Z1571,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1571,Z1571⟩,⟨Z2585,(R Z7050 u111 111),Z2585,Z2585⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z809 u96 96),(R Z4956 u106 106),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1692 65),(R (R Z5632 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z7083,Z2669,Z2669⟩⟩,⟨⟨Z248,(R Z3986 u78 78),Z248,Z248⟩,⟨(R u117 Z1053 117),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,(R (R Z5770 u106 106) u120 120),Z1924,Z1924⟩,⟨(R u117 Z2848 117),(R Z7245 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z514,(R (R (R Z4429 u32 32) u96 96) u106 106),Z514,Z514⟩,⟨(R Z1208 u32 32),(R (R Z5343 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2215 u59 59),Z6760,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u64 Z3267 64),Z7425,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z664,(R Z4799 u78 78),Z664,Z664⟩,⟨Z1447,(R (R Z5519 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2402,Z6905,Z2402,Z2402⟩,⟨Z3500,Z7707,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3759,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z901,(R (R Z4988 u32 32) u96 96),Z901,Z901⟩,⟨(R Z1763 u106 106),(R (R (R Z5648 u32 32) u96 96) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2724 53),Z7126,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z310,Z4064,Z310,Z310⟩,⟨Z1102,Z5169,Z1102,Z1102⟩,⟨Z1975,(R Z5812 u120 120),Z1975,Z1975⟩,⟨(R u57 Z2952 57),Z7297,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4457 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1300,Z5383,Z1300,Z1300⟩,⟨Z2285,Z6789,Z2285,Z2285⟩,⟨Z3335,Z7453,Z3335,Z3335⟩⟩,⟨⟨Z708,(R (R (R Z4836 u32 32) u78 78) u96 96),Z708,Z708⟩,⟨Z1505,Z5571,Z1505,Z1505⟩,⟨Z2418,Z6933,Z2418,Z2418⟩,⟨Z3550,Z7787,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3823,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z964,(R Z5018 u106 106),Z964,Z964⟩,⟨(R u4 Z1822 4),Z5684,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z7164 u111 111),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4150 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1128,(R (R Z5236 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u104 Z2060 104),(R Z6017 u111 111),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u64 Z3069 64),Z7349,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4556 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1341,(R (R Z5431 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2330,Z6830,Z2330,Z2330⟩,⟨Z3385,Z7504,Z3385,Z3385⟩⟩,⟨⟨Z724,(R Z4868 u78 78),Z724,Z724⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z5598 u32 32) u96 96) u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u104 Z2491 104),(R Z6998 u111 111),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3876,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z999 68),Z5044,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R Z5728 u120 120),Z1871,Z1871⟩,⟨(R u117 Z2788 117),Z7194,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4262 u32 32) u96 96),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1169,Z5297,Z1169,Z1169⟩,⟨Z2151,Z6722,Z2151,Z2151⟩,⟨Z3183,(R Z7395 u111 111),Z3183,Z3183⟩⟩,⟨⟨(R Z646 u78 78),(R Z4634 u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1403,(R Z5471 u106 106),Z1403,Z1403⟩,⟨Z2359,Z6865,Z2359,Z2359⟩,⟨Z3455,Z7653,Z3455,Z3455⟩⟩,⟨⟨(R Z754 u111 111),(R Z4901 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1590,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1590,Z1590⟩,⟨(R (R Z2607 u113 113) u122 122),Z7057,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3682,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z759,(R Z4911 u106 106),Z759,Z759⟩,⟨Z1595,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1595,Z1595⟩,⟨Z2613,Z7064,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z206 65),Z3881,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1010 68),Z5054,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1891 53),Z5746,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2810 53),Z7200,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z461,Z4286,Z461,Z461⟩,⟨Z1178,(R (R Z5314 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2159,Z6736,Z2159,Z2159⟩,⟨(R (R Z3208 u125 125) u128 128),Z7407,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z653,(R Z4694 u120 120),Z653,Z653⟩,⟨(R Z1420 u32 32),Z5508,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2366,Z6879,Z2366,Z2366⟩,⟨Z3465,(R Z7664 u111 111),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z4975 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1715,(R (R Z5637 u32 32) u96 96),Z1715,Z1715⟩,⟨Z2679,Z7108,Z2679,Z2679⟩⟩,⟨⟨Z270,(R (R (R Z3999 u32 32) u78 78) u96 96),Z270,Z270⟩,⟨(R u117 Z1065 117),(R (R Z5122 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1949,(R (R Z5785 u106 106) u120 120),Z1949,Z1949⟩,⟨(R u57 Z2917 57),(R Z7262 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z526,(R (R Z4437 u32 32) u96 96),Z526,Z526⟩,⟨(R Z1231 u120 120),(R (R (R Z5348 u32 32) u96 96) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2242,Z6769,Z2242,Z2242⟩,⟨(R u64 Z3276 64),Z7434,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z669,(R Z4825 u78 78),Z669,Z669⟩,⟨Z1473,(R Z5532 u106 106),Z1473,Z1473⟩,⟨Z2407,Z6910,Z2407,Z2407⟩,⟨Z3528,(R Z7727 u111 111),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3778,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z915,Z4999,Z915,Z915⟩,⟨Z1787,(R Z5659 u120 120),Z1787,Z1787⟩,⟨(R u53 Z2729 53),Z7135,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z330,Z4104,Z330,Z330⟩,⟨Z1114,(R (R Z5195 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2003,(R Z5824 u120 120),Z2003,Z2003⟩,⟨(R u123 (R u121 Z3026 121) 123),(R Z7304 u111 111),(R u123 (R u121 Z3026 121) 123),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4465 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1313,Z5394,Z1313,Z1313⟩,⟨(R Z2292 u106 106),Z6809,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3353,Z7459,Z3353,Z3353⟩⟩,⟨⟨Z713,(R Z4847 u78 78),Z713,Z713⟩,⟨Z1510,(R (R Z5587 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2426,Z6938,Z2426,Z2426⟩,⟨Z3570,Z7810,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z970,Z5026,Z970,Z970⟩,⟨(R u4 Z1838 4),(R Z5709 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),Z7178,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4178,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1138,(R (R Z5241 u32 32) u96 96),Z1138,Z1138⟩,⟨(R (R u104 Z2077 104) u120 120),Z6329,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u123 Z3086 123),(R Z7359 u111 111),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z603,(R Z4586 u106 106),Z603,Z603⟩,⟨(R Z1363 u59 59),(R (R Z5436 u32 32) u96 96),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),Z6840,(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,⟨Z3417,Z7544,Z3417,Z3417⟩⟩,⟨⟨Z732,(R Z4881 u78 78),Z732,Z732⟩,⟨Z1564,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7031 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z784 u32 32),(R Z4933 u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1600 u96 96),(R (R Z5625 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2639 u59 59),Z7071,(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨(R u65 Z213 65),Z3885,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1016 68),(R (R Z5089 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),(R Z5758 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2820 53),(R Z7224 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4318 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1182,Z5326,Z1182,Z1182⟩,⟨Z2194,Z6743,Z2194,Z2194⟩,⟨(R u64 Z3220 64),Z7414,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z657,(R (R Z4747 u78 78) u120 120),Z657,Z657⟩,⟨Z1436,(R (R Z5512 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2377,Z6888,Z2377,Z2377⟩,⟨Z3471,(R Z7682 u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z869,(R (R (R Z4981 u32 32) u96 96) u106 106),Z869,Z869⟩,⟨Z1726,(R (R Z5641 u32 32) u96 96),Z1726,Z1726⟩,⟨(R Z2713 u120 120),Z7116,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4014 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1076,(R (R Z5126 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u104 Z1954 104),Z5794,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2927 57),(R Z7284 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z541,(R (R Z4444 u32 32) u96 96),Z541,Z541⟩,⟨(R u57 Z1239 57),Z5360,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,(R Z6776 u111 111),Z2254,Z2254⟩,⟨(R u64 (R Z3287 u32 32) 64),(R Z7441 u111 111),(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩,⟨⟨Z675,(R (R (R Z4829 u32 32) u78 78) u96 96),Z675,Z675⟩,⟨Z1487,(R Z5544 u106 106),Z1487,Z1487⟩,⟨Z2411,Z6915,Z2411,Z2411⟩,⟨Z3534,Z7750,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z938,(R Z5008 u120 120),Z938,Z938⟩,⟨Z1808,(R Z5669 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2736 53),Z7143,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4118,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1119,Z5219,Z1119,Z1119⟩,⟨(R u104 Z2010 104),(R Z5849 u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u123 (R u121 Z3036 121) 123),Z7328,(R u123 (R u121 Z3036 121) 123),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4474 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1328,Z5416,Z1328,Z1328⟩,⟨Z2299,Z6820,Z2299,Z2299⟩,⟨Z3372,(R Z7471 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z717,(R Z4858 u78 78),Z717,Z717⟩,⟨Z1520,(R (R Z5591 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u64 Z2460 64),Z6944,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3577,Z7823,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3861,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z980 4),(R Z5032 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),(R Z5716 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),Z7184,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,Z4206,Z387,Z387⟩,⟨Z1157,(R (R Z5245 u32 32) u96 96),Z1157,Z1157⟩,⟨(R (R u104 Z2082 104) u120 120),Z6581,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R (R Z3104 u122 122) u128 128),Z7373,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z637,Z4592,Z637,Z637⟩,⟨Z1373,(R (R Z5441 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2352,Z6846,Z2352,Z2352⟩,⟨Z3424,Z7600,Z3424,Z3424⟩⟩,⟨⟨Z737,(R Z4891 u78 78),Z737,Z737⟩,⟨Z1568,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1568,Z1568⟩,⟨Z2576,Z7043,Z2576,Z2576⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z806 u78 78),Z4950,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1659,(R (R Z5629 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2666,Z7078,Z2666,Z2666⟩⟩,⟨⟨Z228,(R Z3982 u78 78),Z228,Z228⟩,⟨(R u53 Z1038 53),Z5114,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),(R Z5766 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2845 117),Z7234,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4421 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1203 u32 32),(R (R Z5340 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2207,Z6749,Z2207,Z2207⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7421,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z661,(R (R (R Z4771 u32 32) u78 78) u96 96),Z661,Z661⟩,⟨Z1444,(R (R Z5516 u32 32) u96 96),Z1444,Z1444⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6898 u111 111),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3493,Z7701,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3756,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z888,(R (R Z4985 u32 32) u96 96),Z888,Z888⟩,⟨(R Z1760 u106 106),(R (R Z5645 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2718 u120 120),Z7123,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z302,(R Z4038 u78 78),Z302,Z302⟩,⟨Z1098,Z5147,Z1098,Z1098⟩,⟨(R u104 Z1964 104),Z5801,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u57 Z2949 57),Z7293,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z546,(R (R (R Z4453 u32 32) u96 96) u120 120),Z546,Z546⟩,⟨Z1288,(R Z5373 u106 106),Z1288,Z1288⟩,⟨Z2274,Z6783,Z2274,Z2274⟩,⟨Z3325,Z7449,Z3325,Z3325⟩⟩,⟨⟨Z705,(R (R (R Z4833 u32 32) u78 78) u96 96),Z705,Z705⟩,⟨(R (R Z1498 u89 89) u125 125),Z5558,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2415,Z6924,Z2415,Z2415⟩,⟨Z3546,Z7772,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3803,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z944,(R Z5012 u106 106),Z944,Z944⟩,⟨Z1816,(R Z5676 u120 120),Z1816,Z1816⟩,⟨(R u117 Z2744 117),Z7150,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4138 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1125,(R Z5231 u120 120),Z1125,Z1125⟩,⟨(R Z2029 u111 111),(R Z5871 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u123 (R u121 Z3040 121) 123),Z7339,(R u123 (R u121 Z3040 121) 123),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨(R u68 Z586 68),Z4502,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1337 u89 89) u122 122),Z5424,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2319,(R Z6826 u111 111),Z2319,Z2319⟩,⟨Z3378,(R Z7483 u111 111),Z3378,Z3378⟩⟩,⟨⟨Z721,(R (R (R Z4864 u78 78) u106 106) u120 120),Z721,Z721⟩,⟨Z1533,(R (R Z5595 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u64 Z2470 64),(R Z6979 u111 111),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3585,(R Z7849 u111 111),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3873,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z987 4),(R Z5038 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5723,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2785 117),Z7191,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4242,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1163,(R Z5268 u106 106),Z1163,Z1163⟩,⟨Z2140,Z6718,Z2140,Z2140⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7389 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z641,Z4616,Z641,Z641⟩,⟨(R Z1388 u89 89),Z5461,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2356,Z6854,Z2356,Z2356⟩,⟨Z3430,(R Z7640 u111 111),Z3430,Z3430⟩⟩,⟨⟨Z745,(R (R Z4898 u78 78) u120 120),Z745,Z745⟩,⟨Z1572,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1572,Z1572⟩,⟨Z2599,Z7053,Z2599,Z2599⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z810 u78 78) u96 96),Z4959,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u65 Z1698 65),(R (R Z5633 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,Z7091,Z2671,Z2671⟩⟩,⟨⟨Z249,(R Z3988 u78 78),Z249,Z249⟩,⟨(R u117 Z1056 117),(R (R Z5118 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1942,(R Z5773 u106 106),Z1942,Z1942⟩,⟨(R u64 Z2868 64),Z7253,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z515,(R (R (R Z4430 u32 32) u96 96) u106 106),Z515,Z515⟩,⟨Z1209,(R (R Z5344 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u123 Z2223 123),(R Z6761 u111 111),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u64 Z3269 64),Z7429,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z665,(R (R (R Z4800 u32 32) u78 78) u96 96),Z665,Z665⟩,⟨Z1469,(R (R Z5520 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2403,Z6906,Z2403,Z2403⟩,⟨Z3501,Z7708,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3760,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z908,(R (R Z4989 u32 32) u96 96),Z908,Z908⟩,⟨(R Z1764 u106 106),(R (R (R Z5649 u32 32) u96 96) u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2725 53),Z7128,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z316,(R (R Z4072 u32 32) u96 96),Z316,Z316⟩,⟨Z1104,Z5177,Z1104,Z1104⟩,⟨Z1977,(R Z5813 u120 120),Z1977,Z1977⟩,⟨(R u57 Z2953 57),Z7298,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4458 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1302,(R Z5386 u120 120),Z1302,Z1302⟩,⟨Z2287,(R Z6790 u111 111),Z2287,Z2287⟩,⟨Z3337,Z7454,Z3337,Z3337⟩⟩,⟨⟨Z709,(R (R (R Z4837 u32 32) u78 78) u96 96),Z709,Z709⟩,⟨Z1506,Z5576,Z1506,Z1506⟩,⟨Z2419,Z6934,Z2419,Z2419⟩,⟨Z3563,(R Z7788 u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3827,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z966,(R Z5020 u106 106),Z966,Z966⟩,⟨(R u4 Z1827 4),Z5685,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,Z7165,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z366 68),Z4154,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1129,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1129,Z1129⟩,⟨(R u104 Z2061 104),Z6121,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u64 Z3070 64),(R Z7350 u111 111),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4558 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1346,(R (R Z5432 u32 32) u96 96),Z1346,Z1346⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),Z6834,(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,⟨Z3386,Z7508,Z3386,Z3386⟩⟩,⟨⟨Z725,(R (R Z4872 u78 78) u120 120),Z725,Z725⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5599 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2493,Z7004,Z2493,Z2493⟩,Z3591⟩⟩,⟨⟨⟨Z175,Z3877,Z175,Z175⟩,⟨(R u68 Z1002 68),(R Z5047 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),Z5730,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2789 117),Z7195,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z440,Z4266,Z440,Z440⟩,⟨Z1172,(R Z5303 u120 120),Z1172,Z1172⟩,⟨Z2154,Z6727,Z2154,Z2154⟩,⟨Z3204,Z7398,Z3204,Z3204⟩⟩,⟨⟨(R Z647 u78 78),Z4638,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1415 u32 32),Z5480,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2361,Z6874,Z2361,Z2361⟩,⟨Z3456,Z7655,Z3456,Z3456⟩⟩,⟨⟨(R Z755 u111 111),(R Z4902 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1591,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1591,Z1591⟩,⟨(R (R Z2608 u113 113) u122 122),Z7058,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3683,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z760,(R Z4917 u120 120),Z760,Z760⟩,⟨Z1596,(R (R Z5622 u32 32) u96 96),Z1596,Z1596⟩,⟨Z2623,(R Z7065 u111 111),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z207 65),Z3882,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1012 68),Z5056,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),(R Z5749 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2817 53),Z7211,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z462,Z4290,Z462,Z462⟩,⟨Z1179,Z5318,Z1179,Z1179⟩,⟨Z2161,Z6737,Z2161,Z2161⟩,⟨(R (R Z3209 u122 122) u125 125),(R Z7408 u111 111),(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z654,Z4724,Z654,Z654⟩,⟨Z1422,(R (R Z5509 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2367,Z6884,Z2367,Z2367⟩,⟨Z3467,Z7665,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z4978,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,(R (R Z5638 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2683,Z7109,Z2683,Z2683⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u117 Z1067 117),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u40 40),(R Z5787 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2918 57),Z7268,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z532,(R (R Z4438 u32 32) u96 96),Z532,Z532⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5349 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2243,Z6770,Z2243,Z2243⟩,⟨(R u64 Z3278 64),Z7435,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z670,(R (R (R Z4826 u32 32) u78 78) u96 96),Z670,Z670⟩,⟨Z1475,(R Z5538 u120 120),Z1475,Z1475⟩,⟨Z2408,Z6912,Z2408,Z2408⟩,⟨Z3530,(R Z7730 u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3780,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z916,(R Z5002 u106 106),Z916,Z916⟩,⟨Z1791,Z5662,Z1791,Z1791⟩,⟨(R u53 Z2731 53),Z7137,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z332,(R Z4106 u120 120),Z332,Z332⟩,⟨Z1116,Z5207,Z1116,Z1116⟩,⟨(R u104 Z2004 104),Z5825,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u123 (R u121 Z3027 121) 123),Z7305,(R u123 (R u121 Z3027 121) 123),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4466 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1314,Z5402,Z1314,Z1314⟩,⟨Z2293,Z6814,Z2293,Z2293⟩,⟨Z3355,Z7464,Z3355,Z3355⟩⟩,⟨⟨Z714,(R Z4848 u78 78),Z714,Z714⟩,⟨Z1517,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1517,Z1517⟩,⟨Z2454,Z6941,Z2454,Z2454⟩,⟨Z3572,(R Z7812 u111 111),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3839,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z973 4),Z5027,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R Z5712 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),Z7179,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4182,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1151,(R (R Z5242 u32 32) u96 96),Z1151,Z1151⟩,⟨(R (R u104 Z2079 104) u120 120),Z6493,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u123 Z3087 123),Z7360,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z606,(R Z4587 u106 106),Z606,Z606⟩,⟨(R Z1364 u59 59),(R (R Z5438 u32 32) u96 96),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2348,Z6843,Z2348,Z2348⟩,⟨Z3418,(R Z7561 u111 111),Z3418,Z3418⟩⟩,⟨⟨Z733,(R Z4882 u78 78),Z733,Z733⟩,⟨Z1565,(R (R Z5605 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7034 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z791,(R (R Z4939 u32 32) u96 96),Z791,Z791⟩,⟨(R Z1601 u96 96),(R (R Z5626 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u123 Z2647 123),Z7072,(R u123 Z2647 123),(R u123 Z2647 123)⟩⟩,⟨⟨(R u65 Z214 65),Z3886,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1023,Z5093,Z1023,Z1023⟩,⟨(R u117 Z1909 117),(R Z5760 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2821 53),Z7225,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4369 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1186,(R (R Z5327 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2196,Z6744,Z2196,Z2196⟩,⟨(R u64 Z3221 64),Z7418,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z658,(R Z4749 u78 78),Z658,Z658⟩,⟨(R Z1441 u96 96),(R (R Z5513 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2382,Z6891,Z2382,Z2382⟩,⟨Z3488,Z7683,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3738,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z882,(R (R Z4982 u32 32) u96 96),Z882,Z882⟩,⟨Z1729,(R (R Z5642 u32 32) u96 96),Z1729,Z1729⟩,⟨(R Z2714 u120 120),Z7118,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4022 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1088,Z5135,Z1088,Z1088⟩,⟨(R u104 Z1961 104),Z5795,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2928 57),(R Z7287 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z543,(R (R Z4445 u32 32) u96 96),Z543,Z543⟩,⟨(R u57 Z1242 57),Z5362,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2264,Z6777,Z2264,Z2264⟩,⟨Z3317,Z7444,Z3317,Z3317⟩⟩,⟨⟨Z676,(R (R (R Z4830 u32 32) u78 78) u96 96),Z676,Z676⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z5548 u106 106),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2412,Z6917,Z2412,Z2412⟩,⟨Z3538,Z7759,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3789,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z940,Z5009,Z940,Z940⟩,⟨Z1813,(R Z5670 u106 106),Z1813,Z1813⟩,⟨(R u117 Z2737 117),Z7147,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4120,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1121,Z5220,Z1121,Z1121⟩,⟨(R u104 Z2013 104),(R Z5859 u120 120),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u123 (R u121 Z3037 121) 123),Z7332,(R u123 (R u121 Z3037 121) 123),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨(R u68 Z580 68),Z4478,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1331,(R (R Z5418 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2310,Z6821,Z2310,Z2310⟩,⟨Z3373,Z7479,Z3373,Z3373⟩⟩,⟨⟨Z718,(R (R Z4859 u78 78) u106 106),Z718,Z718⟩,⟨(R Z1521 u32 32),(R (R Z5592 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2461,Z6962,Z2461,Z2461⟩,⟨Z3581,(R Z7827 u111 111),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3862,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z982 4),Z5033,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5717,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2762 53),(R Z7185 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4214 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1158,(R (R Z5246 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u57 Z2086 57),(R Z6589 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7379,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z638,Z4596,Z638,Z638⟩,⟨(R u123 Z1374 123),(R (R Z5442 u32 32) u96 96),(R u123 Z1374 123),(R u123 Z1374 123)⟩,⟨Z2353,Z6848,Z2353,Z2353⟩,⟨Z3425,Z7601,Z3425,Z3425⟩⟩,⟨⟨Z739,(R (R Z4894 u78 78) u120 120),Z739,Z739⟩,⟨Z1569,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1569,Z1569⟩,⟨Z2581,Z7048,Z2581,Z2581⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z807 u78 78) u96 96),Z4951,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u1 Z1663 1),(R (R Z5630 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,(R Z7079 u111 111),Z2667,Z2667⟩⟩,⟨⟨Z242,(R Z3984 u78 78),Z242,Z242⟩,⟨(R u53 Z1041 53),(R (R Z5115 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1917 117),(R Z5767 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2846 117),(R Z7235 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z493,(R (R Z4422 u32 32) u96 96),Z493,Z493⟩,⟨Z1205,(R (R Z5341 u32 32) u96 96),Z1205,Z1205⟩,⟨(R Z2210 u59 59),Z6754,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u64 Z3265 64),Z7423,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z662,(R (R (R Z4786 u32 32) u78 78) u96 96),Z662,Z662⟩,⟨(R Z1445 u96 96),(R (R (R Z5517 u32 32) u96 96) u120 120),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6901,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3495,(R Z7702 u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3757,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z890,(R (R Z4986 u32 32) u96 96),Z890,Z890⟩,⟨Z1761,(R (R Z5646 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u53 Z2721 53),Z7124,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z303,(R Z4040 u78 78),Z303,Z303⟩,⟨Z1100,(R Z5156 u106 106),Z1100,Z1100⟩,⟨(R u104 Z1965 104),(R Z5803 u120 120),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2950 57),Z7295,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1296,(R Z5379 u106 106),Z1296,Z1296⟩,⟨Z2275,Z6784,Z2275,Z2275⟩,⟨Z3331,(R Z7450 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z706,(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),Z706,Z706⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5562 u120 120),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2416,Z6928,Z2416,Z2416⟩,⟨Z3547,Z7778,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3806,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z948,(R Z5014 u106 106),Z948,Z948⟩,⟨Z1817,Z5679,Z1817,Z1817⟩,⟨(R u117 Z2745 117),Z7154,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4140 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1126,Z5232,Z1126,Z1126⟩,⟨(R u104 Z2057 104),Z5957,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u123 (R u121 Z3041 121) 123),Z7343,(R u123 (R u121 Z3041 121) 123),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨(R u68 Z587 68),Z4512,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z5427 u120 120),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2320,Z6827,Z2320,Z2320⟩,⟨Z3382,Z7484,Z3382,Z3382⟩⟩,⟨⟨Z722,(R (R Z4866 u78 78) u106 106),Z722,Z722⟩,⟨Z1535,(R (R Z5596 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u64 Z2473 64),(R Z6989 u111 111),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3874,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z989 4),Z5041,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5724,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2786 117),Z7192,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4257,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1164,(R Z5281 u120 120),Z1164,Z1164⟩,⟨Z2147,Z6719,Z2147,Z2147⟩,⟨Z3158,(R Z7392 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z644,Z4620,Z644,Z644⟩,⟨Z1394,Z5463,Z1394,Z1394⟩,⟨Z2357,Z6859,Z2357,Z2357⟩,⟨Z3451,(R Z7649 u111 111),Z3451,Z3451⟩⟩,⟨⟨Z748,(R (R Z4899 u78 78) u120 120),Z748,Z748⟩,⟨Z1573,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),Z1573,Z1573⟩,⟨Z2602,Z7054,Z2602,Z2602⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,(R (R Z4966 u32 32) u96 96),Z811,Z811⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R (R Z5634 u32 32) u96 96) u120 120),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2672,Z7098,Z2672,Z2672⟩⟩,⟨⟨Z250,(R Z3993 u78 78),Z250,Z250⟩,⟨(R u117 Z1058 117),(R (R Z5119 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1945 u40 40),(R (R Z5775 u106 106) u120 120),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u64 Z2877 64),(R Z7254 u111 111),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z517,(R (R (R Z4432 u32 32) u96 96) u106 106),Z517,Z517⟩,⟨Z1211,(R (R Z5345 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2224,Z6764,Z2224,Z2224⟩,⟨(R u64 Z3270 64),Z7430,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z666,(R (R Z4803 u78 78) u106 106),Z666,Z666⟩,⟨Z1470,(R Z5528 u120 120),Z1470,Z1470⟩,⟨Z2404,Z6907,Z2404,Z2404⟩,⟨Z3503,Z7710,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z911,(R (R Z4990 u32 32) u96 96),Z911,Z911⟩,⟨Z1765,(R (R Z5650 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u53 Z2726 53),Z7129,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z327,Z4080,Z327,Z327⟩,⟨Z1108,(R Z5183 u120 120),Z1108,Z1108⟩,⟨Z1990,Z5816,Z1990,Z1990⟩,⟨(R u57 Z2954 57),Z7299,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4461 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1305,Z5387,Z1305,Z1305⟩,⟨(R Z2289 u106 106),Z6791,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3341,Z7456,Z3341,Z3341⟩⟩,⟨⟨Z710,(R (R Z4839 u78 78) u106 106),Z710,Z710⟩,⟨Z1507,(R Z5583 u120 120),Z1507,Z1507⟩,⟨Z2420,Z6935,Z2420,Z2420⟩,⟨Z3566,(R Z7791 u111 111),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3830,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z967,Z5021,Z967,Z967⟩,⟨(R u4 Z1828 4),Z5692,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2754 53),(R Z7167 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4158,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1134,(R (R Z5238 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u104 Z2065 104),Z6129,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u64 Z3071 64),Z7353,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z595,(R Z4562 u106 106),Z595,Z595⟩,⟨Z1347,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1347,Z1347⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),Z6835,(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,⟨Z3412,Z7535,Z3412,Z3412⟩⟩,⟨⟨Z728,(R Z4874 u78 78),Z728,Z728⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5600 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u104 Z2495 104),Z7005,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3878,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1004 68),Z5048,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),Z5731,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),Z7197,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z446,(R Z4274 u106 106),Z446,Z446⟩,⟨Z1175,(R Z5309 u120 120),Z1175,Z1175⟩,⟨Z2156,(R Z6728 u111 111),Z2156,Z2156⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z7399,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R Z648 u78 78),Z4640,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1417 u32 32),Z5493,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2363,(R Z6875 u111 111),Z2363,Z2363⟩,⟨Z3458,Z7656,Z3458,Z3458⟩⟩,⟨⟨(R Z756 u111 111),(R Z4903 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1592,(R (R Z5617 u32 32) u96 96),Z1592,Z1592⟩,⟨(R Z2609 u113 113),Z7059,(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30050 ok30050)
